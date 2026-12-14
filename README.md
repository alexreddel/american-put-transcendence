# Differential Transcendence of the American Put

Research by UNSW alumni **Alex Reddel, Anthony Sukkar and Zachariah Shublaq**.

**Fix the stock price and vary time to maturity.** In Black–Scholes without dividends, the American put price satisfies no nonzero polynomial ODE of any finite order on any nonempty open interval in the continuation region, where $S>b(t)$ and waiting is optimal. In the exercise region the price is simply $K-S$. [Lean price theorem](AmericanPut/Stochastic/MainTheorem.lean#L33) · [Exercise-region price](AmericanPut/Analysis/PriceAnalyticity.lean#L45)

The European put has an exact Black–Scholes formula built from elementary functions and the standard normal CDF $\Phi$. The theorem rules out any such formula for the American put on a continuation interval. Elementary functions and $\Phi$ each satisfy polynomial differential equations (for example, $\Phi''(x)+x\Phi'(x)=0$), and finite combinations by arithmetic and composition retain that property. [Closure under arithmetic and composition, Propositions 3.6 and 3.8](https://arxiv.org/html/2301.02512v3#S3.SS2)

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

### Connection to optimal stopping

For the actual Black–Scholes put, the boundary is continuous, nonincreasing in time to maturity, strictly between $0$ and $K$ at positive maturities and equal to $K$ at expiry. Peskir gives these properties in calendar time. Chen–Chadam prove convergence to the perpetual boundary, whose level $b_\infty=2rK/(\sigma^2+2r)$ is given by Carr–Jarrow–Myneni. Their premium representation identifies the price in continuation with $V_b$, the European price plus the early-exercise premium. Value matching at $S=b(t)$ gives $K-b(t)=V_b(b(t),t)$. Peskir also characterizes the optimal-stopping boundary by that integral equation. [Peskir (2005), (2.17), (2.18), (2.21) and Theorem 3.1](https://eprints.maths.manchester.ac.uk/408/) · [Chen–Chadam (2007), Theorems 2.2–2.3](https://sites.pitt.edu/~chadam/papers/2CC9-30-05.pdf#page=7) · [Carr–Jarrow–Myneni (1992), §I, (11)–(12) in the author PDF](https://engineering.nyu.edu/sites/default/files/2019-01/CarrMathFinanceApr92-a.pdf#page=7)

The analytic proofs start from these conditions as `IsExerciseBoundary`. The Lean stopping model also derives the conditions and price identity from its Brownian definitions. [Boundary specification](AmericanPut/Boundary.lean#L57) · [Formal stopping bridge](AmericanPut/Stochastic/MainTheorem.lean#L22)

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

Robert Martin’s 12 December 2026 note proves differential transcendence of the optimal exercise boundary for every constant dividend yield $q\ge 0$, including the zero-dividend case of Theorem 2. [Hypertranscendence of the American put exercise boundary](https://github.com/robertmartin8/AmericanPutConvexity/blob/5dabcb0a3c4988d05079d1fe40fc4634218ac69e/docs/hypertranscendence.md)

[Analytic theorem statements](THEOREMS.md)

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
import AmericanPut.Stochastic.MainTheorem

#print axioms AmericanPut.Stochastic.optimalStoppingPut_eq_premiumPut
#print axioms AmericanPut.Stochastic.optimalStoppingPut_differentiallyTranscendental
#print axioms AmericanPut.Stochastic.optimalStoppingBoundary_differentiallyTranscendental
LEAN
```

These theorems depend only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

AI tools assisted with the research and Lean formalization.
