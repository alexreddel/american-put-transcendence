# Differential Transcendence of the American Put

Research by UNSW alumni **Alex Reddel, Anthony Sukkar and Zachariah Shublaq**.

Black–Scholes gives an explicit formula for a European put. Early exercise introduces a moving boundary for the American put. **Lean 4 verifies two differential transcendence theorems** for the American put defined by Brownian optimal stopping in the no-dividend model.

- **Option price.** Fix any stock price above the perpetual exercise level. No nonzero polynomial ODE in maturity holds on any open interval of positive maturities where that stock price is strictly above the exercise boundary.
- **Exercise boundary.** No nonzero polynomial ODE in time to maturity holds on any open interval of positive maturities.

The exclusion holds at **every finite derivative order**, with arbitrary complex coefficients, even on arbitrarily short intervals within the stated domains. It rules out both algebraic functions of maturity and solutions of linear ODEs with rational coefficients.

[Theorems](#theorems) · [Lean declarations](AmericanPut/Stochastic/MainTheorem.lean) · [Build and verify](#build-and-verify)

## Theorems

### Model and contract

Let $K>0$, $r>0$ and $\sigma>0$ be the strike, risk-free rate and volatility, respectively. For initial spot $S\ge 0$, the risk-neutral stock process without dividends is

```math
S_u = S\exp\bigl((r-\sigma^2/2)u+\sigma W_u\bigr), \qquad u\ge 0,
```

where $W$ is standard Brownian motion with its usual filtration. For time to maturity $t\ge 0$, define the put price and exercise boundary by

```math
\begin{aligned}
V(S,t) &= \sup_{0\le\tau\le t}\mathbb E\bigl[e^{-r\tau}(K-S_\tau)^+\bigr],\\
b(t) &= \sup\left\{S\in[0,K]\mid V(S,t)=K-S\right\}.
\end{aligned}
```

The first supremum ranges over stopping times of the usual Brownian filtration and $x^+=\max(x,0)$. The Lean model uses MathFin's construction of Brownian motion and stopping value. [Lean definitions](AmericanPut/Stochastic/Bridge.lean) · [MathFin](https://github.com/formal-applied-math/formal-mathfin)

### Differential algebraicity and transcendence

A function $f\colon\mathbb R\to\mathbb R$ is *differentially algebraic on* $I\subseteq\mathbb R$ if there exist an order $n\in\mathbb N$ and a nonzero polynomial $Q\in\mathbb C[T,Y_0,\ldots,Y_n]$ such that

```math
\forall\,t\in I,\qquad Q\bigl(t,f^{(0)}(t),\ldots,f^{(n)}(t)\bigr)=0.
```

Here $f^{(j)}$ denotes Lean's `iteratedDeriv j f`, with $f^{(0)}=f$, and the real arguments of $Q$ are embedded in $\mathbb C$.

The negation of this condition defines *differential transcendence on* $I$. [Lean definition of `DifferentiallyTranscendentalOn`](AmericanPut/Boundary.lean#L76)

### Theorem 1. Put price at a fixed stock price

For every positive $K,r,\sigma$, every fixed stock price $S$ and every nonempty set $I$ open in $\mathbb R$ with

```math
I\subseteq\left\{t\in\mathbb R\mid t>0\ \text{and}\ S>b(t)\right\},
```

the function $t\mapsto V(S,t)$ is differentially transcendental on $I$. [`optimalStoppingPut_differentiallyTranscendental`](AmericanPut/Stochastic/MainTheorem.lean#L33)

### Theorem 2. Exercise boundary

For every positive $K,r,\sigma$ and every nonempty set $I$ open in $\mathbb R$ with $I\subseteq(0,\infty)$, the function $t\mapsto b(t)$ is differentially transcendental on $I$. [`optimalStoppingBoundary_differentiallyTranscendental`](AmericanPut/Stochastic/MainTheorem.lean#L44)

Lean proves the early-exercise premium formula and the perpetual limit $\lim_{t\to\infty}b(t)=2rK/(\sigma^2+2r)$ from this stopping model. [Premium identity](AmericanPut/Stochastic/MainTheorem.lean#L22) · [Perpetual limit](AmericanPut/Stochastic/Bridge.lean#L104) · [Analytic theorem statements](THEOREMS.md)

## Build and verify

With Elan installed, clone the repository and build it with Lake. The project pins Lean and Mathlib to version 4.36.0.

```sh
git clone https://github.com/alexreddel/american-put-transcendence.git
cd american-put-transcendence
lake exe cache get
lake build
```

To inspect the axiom dependencies of the two main theorems, run the following from the repository root.

```sh
lake env lean --stdin <<'LEAN'
import AmericanPut.Stochastic.MainTheorem

#print axioms AmericanPut.Stochastic.optimalStoppingPut_eq_premiumPut
#print axioms AmericanPut.Stochastic.optimalStoppingPut_differentiallyTranscendental
#print axioms AmericanPut.Stochastic.optimalStoppingBoundary_differentiallyTranscendental
LEAN
```

These theorems depend only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.
