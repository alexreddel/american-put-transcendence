# Differential Transcendence of the American Put

Research by UNSW alumni **Alex Reddel, Anthony Sukkar and Zachariah Shublaq**.

**Fix the stock price and vary time to maturity.** In Black–Scholes without dividends, the American put price satisfies no nonzero polynomial ODE of any finite order on any nonempty open interval in the continuation region, where $S>b(t)$ and waiting is optimal. In the exercise region the price is simply $K-S$. [Lean price theorem](AmericanPut/MainTheorem.lean#L31) · [Exercise-region price](AmericanPut/Analysis/PriceAnalyticity.lean#L45)

The European put has an exact Black–Scholes formula built from elementary functions and the standard normal CDF $\Phi$. The theorem rules out any such formula for the American put on a continuation interval. Elementary functions and $\Phi$ each satisfy polynomial differential equations (for example, $\Phi''(x)+x\Phi'(x)=0$), and finite combinations by arithmetic and composition retain that property. [Closure under arithmetic and composition, Propositions 3.6 and 3.8](https://arxiv.org/html/2301.02512v3#S3.SS2)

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

### Connection to optimal stopping

For the actual Black–Scholes put, the boundary is continuous, nonincreasing in time to maturity, strictly between $0$ and $K$ at positive maturities and equal to $K$ at expiry. Peskir gives these properties in calendar time. Chen–Chadam prove convergence to the perpetual boundary, whose level $b_\infty=2rK/(\sigma^2+2r)$ is given by Carr–Jarrow–Myneni. Their premium representation identifies $V_b$ with the option price in continuation, and value matching at $S=b(t)$ gives $K-b(t)=V_b(b(t),t)$. Peskir also characterizes the optimal-stopping boundary by that integral equation. [Peskir (2005), (2.17), (2.18), (2.21) and Theorem 3.1](https://eprints.maths.manchester.ac.uk/408/) · [Chen–Chadam (2007), Theorems 2.2–2.3](https://sites.pitt.edu/~chadam/papers/2CC9-30-05.pdf#page=7) · [Carr–Jarrow–Myneni (1992), §I, (11)–(12) in the author PDF](https://engineering.nyu.edu/sites/default/files/2019-01/CarrMathFinanceApr92-a.pdf#page=7)

The Lean development starts from these conditions as `IsExerciseBoundary` and proves the results for the price defined by the premium formula. The classical results identify that price and boundary with the optimal-stopping model. [Boundary specification](AmericanPut/Boundary.lean#L57)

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

Robert Martin’s 12 December 2026 note proves differential transcendence of the optimal exercise boundary for every constant dividend yield $q\ge 0$, including the zero-dividend case of Theorem 2. [Hypertranscendence of the American put exercise boundary](https://github.com/robertmartin8/AmericanPutConvexity/blob/5dabcb0a3c4988d05079d1fe40fc4634218ac69e/docs/hypertranscendence.md)

## Proof sketch

1. A polynomial differential identity on a local interval extends by real analyticity. For the boundary it extends to all positive maturities. For the fixed-stock price it extends throughout the connected continuation interval, which contains all sufficiently large maturities. [Boundary identity](AmericanPut/Boundary.lean#L124) · [Price identity](AmericanPut/Analysis/PriceAnalyticity.lean#L70)
2. Subtract the perpetual limits and normalize the decaying differences. The boundary transform comes from Hedenmalm’s Laplace identity for the normalized boundary gap. Inversion along a short part of the first branch cut approximates each time derivative with an exponentially small error. Expanding the cut density near its endpoint gives long-maturity series in powers of $t^{-1/2}$. Comparing terms at the leading exponential order in the putative ODE forces a nonzero differential relation on the corresponding formal series. [Hedenmalm (2006), preprint (2.9)](https://arxiv.org/pdf/math/0412332#page=10) · [Boundary series](AmericanPut/BoundaryObstruction.lean#L78) · [Price series](AmericanPut/Analysis/PriceCutTransfer.lean#L63)
3. The formal relation becomes a convolution identity after Borel transformation. Continuing it across successive cuts forces the boundary jump coefficients at large indices into a fixed finitely generated field with smaller radicals adjoined. At each sufficiently large prime $p$, the jump recurrence recovers $\sqrt p$ from the coefficient at that cut and the smaller radicals. Induction would then put infinitely many prime square roots in a single finitely generated field over $\mathbb Q$, whose algebraic part is a finite extension of $\mathbb Q$. [Continuation across cuts](AmericanPut/Analysis/BankTransfer.lean#L103) · [Boundary arithmetic](AmericanPut/Arithmetic/Obstruction.lean#L25)
4. The price jump carries a multiplier $M(\lambda)=\sin(d\sqrt\lambda)/\sqrt\lambda$, with $d>0$ the distance to the perpetual boundary in the normalized spatial coordinate. For primes $p\equiv 3\pmod 4$, two coefficients of the weighted jump at shift $(p+1)/4$ determine the multiplier and its slope there. They give both sine and cosine, which the double-angle identities transport to shift $p+1$. If the multiplier vanishes there, its slope is nonzero, so the second coefficient still recovers the leading jump amplitude. The price recurrence then recovers $\sqrt p$ after adjoining smaller radicals. This would force square roots of squarefree integers with arbitrarily large prime factors into the finitely generated field, again a contradiction. [Price cut](AmericanPut/Analysis/PriceCutTransfer.lean#L20) · [Two coefficients](AmericanPut/Formal/PriceQuadratic.lean#L129) · [Prime recovery](AmericanPut/Arithmetic/PriceObstruction.lean#L155) · [Field obstruction](AmericanPut/Arithmetic/PricePrimeRoots.lean#L142)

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
import AmericanPut

#print axioms AmericanPut.theoremA
#print axioms AmericanPut.putPrice_differentiallyTranscendental
LEAN
```

Both theorems depend only on Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

AI tools assisted with the research and Lean formalization.
