# Differential Transcendence of the American Put

Research by UNSW alumni **Alex Reddel, Anthony Sukkar and Zachariah Shublaq**. They derived these results with extensive AI assistance from **GPT 6.3 astra**.

Black–Scholes gives an explicit formula for a European put. Early exercise introduces a moving boundary for the American put. **Lean 4 verifies two differential transcendence theorems** in the no-dividend model for every positive strike, interest rate, and volatility.

- **Option price.** Fix any stock price above the perpetual exercise level. No nonzero polynomial ODE in maturity holds on any open interval of positive maturities where that stock price is strictly above the exercise boundary.
- **Exercise boundary.** No nonzero polynomial ODE in time to maturity holds on any open interval of positive maturities.

The exclusion holds at **every finite derivative order**, with arbitrary complex coefficients, even on arbitrarily short intervals within the stated domains. It rules out both algebraic functions of maturity and solutions of linear ODEs with rational coefficients.

[Theorems](#theorems) · [Lean declarations](AmericanPut/MainTheorem.lean) · [Build and verify](#build-and-verify)

## Theorems

### Shared hypotheses

In the Black–Scholes model without dividends, let $K,r,\sigma\in\mathbb R$ be the strike, interest rate, and volatility, with $K>0$, $r>0$, and $\sigma>0$. Write $t$ for time to maturity and set $b_\infty=2rK/(\sigma^2+2r)$.

Let $\Phi$ be the standard normal cumulative distribution function. For $S,L,u>0$, define

```math
\begin{aligned}
d_2(S,L,u) &= \frac{\log(S/L)+(r-\sigma^2/2)u}{\sigma\sqrt{u}},\\
d_1(S,L,u) &= d_2(S,L,u)+\sigma\sqrt{u}.
\end{aligned}
```

For a boundary $b\colon\mathbb R\to\mathbb R$, let $E(S,t)$ be the European put price and $V_b(S,t)$ the price given by the early-exercise premium formula. For $S,t>0$, these are

```math
\begin{aligned}
E(S,t) &= K e^{-rt}\Phi\bigl(-d_2(S,K,t)\bigr)-S\Phi\bigl(-d_1(S,K,t)\bigr),\\
V_b(S,t) &= E(S,t)+rK\int_0^t e^{-ru}\Phi\bigl(-d_2(S,b(t-u),u)\bigr)\,du.
\end{aligned}
```

Both theorems quantify over boundaries $b$ satisfying all of the following conditions. [Lean definition of `IsExerciseBoundary`](AmericanPut/Boundary.lean#L57)

- $b$ is continuous and nonincreasing on $[0,\infty)$.
- $b(0)=K$ and $K>b(t)>0$ for every $t>0$.
- $\lim_{t\to\infty}b(t)=b_\infty$.
- $K-b(t)=V_b(b(t),t)$ for every $t>0$.

### Differential algebraicity and transcendence

A function $f\colon\mathbb R\to\mathbb R$ is *differentially algebraic on* $I\subseteq\mathbb R$ if there exist an order $n\in\mathbb N$ and a nonzero polynomial $Q\in\mathbb C[T,Y_0,\ldots,Y_n]$ such that

```math
\forall\,t\in I,\qquad Q\bigl(t,f^{(0)}(t),\ldots,f^{(n)}(t)\bigr)=0.
```

Here $f^{(j)}$ denotes Lean's `iteratedDeriv j f`, with $f^{(0)}=f$, and the real arguments of $Q$ are embedded in $\mathbb C$.

The negation of this condition defines *differential transcendence on* $I$. [Lean definition of `DifferentiallyTranscendentalOn`](AmericanPut/Boundary.lean#L76)

### Theorem 1. Put price at a fixed stock price

For every $K,r,\sigma$ and $b$ satisfying the shared hypotheses, every fixed $S\in\mathbb R$ with $S>b_\infty$, and every nonempty set $I$ open in $\mathbb R$ with

```math
I\subseteq\left\{t\in\mathbb R\mid t>0\ \text{and}\ S>b(t)\right\},
```

the function $t\mapsto V_b(S,t)$ is differentially transcendental on $I$. [`AmericanPut.putPrice_differentiallyTranscendental`](AmericanPut/MainTheorem.lean#L31)

### Theorem 2. Exercise boundary

For every $K,r,\sigma$ and $b$ satisfying the shared hypotheses, and every nonempty set $I$ open in $\mathbb R$ with $I\subseteq(0,\infty)$, the function $t\mapsto b(t)$ is differentially transcendental on $I$. [`AmericanPut.theoremA`](AmericanPut/MainTheorem.lean#L20)

## Build and verify

With Elan installed, clone the repository and build it with Lake. The project pins Lean and Mathlib to version 4.36.0.

```sh
git clone https://github.com/alexreddel/american-put-lean.git
cd american-put-lean
lake exe cache get
lake build
```

To inspect the axiom dependencies of the two main theorems, run the following from the repository root.

```sh
lake env lean --stdin <<'LEAN'
import AmericanPut

#print axioms AmericanPut.theoremA
#print axioms AmericanPut.putPrice_differentiallyTranscendental
LEAN
```

Both theorems depend only on Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
