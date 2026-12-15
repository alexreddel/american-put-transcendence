# Non-existence of Closed-Form Solutions for the American Put Option

Research by UNSW alumni **Alex Reddel, Anthony Sukkar and Zachariah Shublaq**.

## Theorems

In Black–Scholes without dividends, let $K>0$, $r>0$ and $\sigma>0$ be the constant strike, risk-free rate and volatility. Write $V(S,t)$ for the American put price at stock price $S$ and time to maturity $t$, and $b(t)$ for the optimal exercise boundary.

### Theorem 1. Differential transcendence of the American put price

Fix the stock price $S$ and vary time to maturity. The function $t\mapsto V(S,t)$ is differentially transcendental on every nonempty open set $I\subseteq\mathbb R$ of continuation maturities, where

```math
I\subseteq\{t\in\mathbb R\mid t>0\ \text{and}\ S>b(t)\}.
```

[Lean declaration `optimalStoppingPut_differentiallyTranscendental`](AmericanPut/Stochastic/MainTheorem.lean#L33)

### Theorem 2. Differential transcendence of the optimal exercise boundary

The function $t\mapsto b(t)$ is differentially transcendental on every nonempty open set $I\subseteq(0,\infty)$.

[Lean declaration `optimalStoppingBoundary_differentiallyTranscendental`](AmericanPut/Stochastic/MainTheorem.lean#L44)

In both results, no nonzero polynomial ordinary differential equation of any finite order holds throughout $I$.

We formalised both theorems in Lean 4. We used AI tools extensively to assist with the mathematical research and the Lean formalisation.

## What the theorems imply

For $S>0$ and $t>0$, the Black–Scholes formula for the European put without dividends is

```math
\begin{aligned}
E(S,t) &= K e^{-rt}\Phi(-d_2)-S\Phi(-d_1),\\
d_1 &= \frac{\log(S/K)+(r+\sigma^2/2)t}{\sigma\sqrt{t}},
\qquad d_2=d_1-\sigma\sqrt{t}.
\end{aligned}
```

The formula uses elementary functions and the standard normal CDF $\Phi$, which satisfies $\Phi''(x)+x\Phi'(x)=0$. These functions are differentially algebraic. Finite arithmetic and composition of univariate differentially algebraic functions preserve that property wherever the expressions are defined. [Closure under arithmetic and composition, Propositions 3.6 and 3.8](https://arxiv.org/html/2301.02512v3#S3.SS2)

Theorem 1 rules out any such finite formula for the American put price at fixed $S$ on any open interval of continuation maturities. Theorem 2 gives the same obstruction for the exercise boundary on any open interval of positive maturities. In the exercise region $0\le S\le b(t)$, you just get the payoff $V(S,t)=K-S$. [Exercise-region price](AmericanPut/Analysis/PriceAnalyticity.lean#L45)

## Mathematical setup and hypotheses

### Differential algebraicity and transcendence

A function $f\colon\mathbb R\to\mathbb R$ is differentially algebraic on $I$ if some $n\in\mathbb N$ and some nonzero polynomial $Q\in\mathbb C[T,Y_0,\ldots,Y_n]$ satisfy

```math
Q\bigl(t,f^{(0)}(t),\ldots,f^{(n)}(t)\bigr)=0
\qquad\text{for every }t\in I.
```

The arguments of $Q$ are viewed as complex numbers, and $f^{(j)}$ denotes Lean's `iteratedDeriv j f` with $f^{(0)}=f$. Differential transcendence on $I$ says that no such $Q$ exists. [Lean definition](AmericanPut/Boundary.lean#L76)

### Exercise boundary and early-exercise premium

- The boundary is continuous and nonincreasing on $[0,\infty)$, with $b(0)=K$ and $0<b(t)<K$ for $t>0$. Peskir gives these properties in calendar time. [Peskir (2005), (2.17), (2.18) and (2.21)](https://eprints.maths.manchester.ac.uk/408/)
- As $t\to\infty$, $b(t)$ tends to the perpetual exercise level $b_\infty=2rK/(\sigma^2+2r)$. [Chen–Chadam (2007), Theorems 2.2–2.3](https://sites.pitt.edu/~chadam/papers/2CC9-30-05.pdf#page=7) · [Carr–Jarrow–Myneni (1992), §I, (11)–(12)](https://engineering.nyu.edu/sites/default/files/2019-01/CarrMathFinanceApr92-a.pdf#page=7)
- Write $V_b$ for the European price plus the early-exercise premium. Value matching gives $K-b(t)=V_b(b(t),t)$ for $t>0$. [Premium formula and analytic theorem statements](THEOREMS.md)

### Connection to optimal stopping

With no dividends and initial stock price $S\ge0$, the risk-neutral stock process is

```math
S_u=S\exp\bigl((r-\sigma^2/2)u+\sigma W_u\bigr),\qquad u\ge0,
```

where $W$ is standard Brownian motion. For $t\ge0$, the price and boundary are

```math
\begin{aligned}
V(S,t)&=\sup_{0\le\tau\le t}\mathbb E\bigl[e^{-r\tau}(K-S_\tau)^+\bigr],\\
b(t)&=\sup\{S\in[0,K]\mid V(S,t)=K-S\}.
\end{aligned}
```

The first supremum ranges over stopping times of the usual Brownian filtration, and $x^+=\max(x,0)$. Lean uses MathFin's construction of Brownian motion and stopping value. [Lean definitions](AmericanPut/Stochastic/Bridge.lean) · [MathFin](https://github.com/formal-applied-math/formal-mathfin)

The analytic proofs take the boundary properties and value matching as hypotheses. Starting from the Brownian model, the stopping-model proofs derive those conditions and show that $V(S,t)=V_b(S,t)$ for $S>0$ and $t>0$. [Boundary specification](AmericanPut/Boundary.lean#L57) · [Formal price identity](AmericanPut/Stochastic/MainTheorem.lean#L22) · [Formal boundary conditions](AmericanPut/Stochastic/MainTheorem.lean#L27)

## Related work

The early-exercise premium gives an exact way to express the price once you know the boundary. Kim, Jacka and Carr–Jarrow–Myneni derived the premium representation independently, and Peskir characterised the boundary as the unique solution of the resulting nonlinear integral equation in the appropriate class. The literature also includes analytic approximations and infinite-series representations. [Carr–Jarrow–Myneni (1992)](https://engineering.nyu.edu/sites/default/files/2019-01/CarrMathFinanceApr92-a.pdf#page=4) · [Peskir (2005), Theorem 3.1](https://personalpages.manchester.ac.uk/staff/goran.peskir/american.pdf) · [Barone–Adesi and Whaley (1987)](https://doi.org/10.1111/j.1540-6261.1987.tb02569.x) · [Zhu (2006)](https://www.tandfonline.com/doi/abs/10.1080/14697680600699811)

Charlie Yan conjectured differential transcendence of the boundary in the special case $q=0$ and $2r=\sigma^2$. Robert Martin's 12 December 2026 note proves the boundary result for every constant dividend yield $q\ge0$, covering our Theorem 2 when $q=0$. Our Theorem 1 concerns the price itself at fixed stock price in the no-dividend model. [Yan, Conjecture 8.2](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7435319) · [Martin, *Hypertranscendence of the American put exercise boundary*](https://github.com/robertmartin8/AmericanPutConvexity/blob/5dabcb0a3c4988d05079d1fe40fc4634218ac69e/docs/hypertranscendence.md)

## Proof sketch

1. Suppose a polynomial ODE holds on a small interval. Real analyticity carries the identity to all positive maturities for the boundary. For the fixed-stock price it carries the identity throughout the connected continuation interval, which contains all sufficiently large maturities. [Boundary identity](AmericanPut/Boundary.lean#L124) · [Price identity](AmericanPut/Analysis/PriceAnalyticity.lean#L70)
2. Subtract the perpetual limits and normalise the decaying differences. Hedenmalm's Laplace identity gives the boundary transform. Inversion along a short segment of the first branch cut approximates each time derivative with exponentially small error. Expanding the cut density near its endpoint gives long-maturity series in powers of $t^{-1/2}$. At the leading exponential order, the proposed ODE would force a nonzero differential relation on the formal series. [Hedenmalm (2006), preprint (2.9)](https://arxiv.org/pdf/math/0412332#page=10) · [Boundary series](AmericanPut/BoundaryObstruction.lean#L78) · [Price series](AmericanPut/Analysis/PriceCutTransfer.lean#L63)
3. Borel transformation turns that formal relation into a convolution identity. Across successive cuts, it forces the boundary jump coefficients at large indices into a fixed finitely generated field with smaller radicals adjoined. The jump recurrence then recovers $\sqrt p$ for each sufficiently large prime $p$. Induction would put infinitely many prime square roots in a finitely generated field over $\mathbb Q$, whose algebraic part is a finite extension of $\mathbb Q$. [Continuation across cuts](AmericanPut/Analysis/BankTransfer.lean#L103) · [Boundary arithmetic](AmericanPut/Arithmetic/Obstruction.lean#L25)
4. The price has one extra wrinkle. Its jump carries the multiplier $M(\lambda)=\sin(d\sqrt\lambda)/\sqrt\lambda$, where $d>0$ is the distance to the perpetual boundary in normalised spatial coordinates. For primes $p\equiv3\pmod4$, two coefficients determine the multiplier and its slope at shift $(p+1)/4$. Double-angle identities transport the sine and cosine information to shift $p+1$. If the multiplier vanishes there, the slope is nonzero and the second coefficient still recovers the leading jump amplitude. Recovering $\sqrt p$ after adjoining the smaller radicals again forces square roots of squarefree integers with arbitrarily large prime factors into the finitely generated field. [Price cut](AmericanPut/Analysis/PriceCutTransfer.lean#L20) · [Two coefficients](AmericanPut/Formal/PriceQuadratic.lean#L129) · [Prime recovery](AmericanPut/Arithmetic/PriceObstruction.lean#L155) · [Field obstruction](AmericanPut/Arithmetic/PricePrimeRoots.lean#L142)

## Lean formalisation and verification

With Elan installed, clone the repository and build it with Lake. The project pins Lean and Mathlib to version 4.36.0.

```sh
git clone https://github.com/alexreddel/american-put-transcendence.git
cd american-put-transcendence
lake exe cache get
lake build
```

To see what Lean is relying on, run the following from the repository root. The price identity and both transcendence theorems use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. [Optimal-stopping theorems](AmericanPut/Stochastic/MainTheorem.lean) · [Analytic theorems](AmericanPut/MainTheorem.lean)

```sh
lake env lean --stdin <<'LEAN'
import AmericanPut.Stochastic.MainTheorem

#print axioms AmericanPut.Stochastic.optimalStoppingPut_eq_premiumPut
#print axioms AmericanPut.Stochastic.optimalStoppingPut_differentiallyTranscendental
#print axioms AmericanPut.Stochastic.optimalStoppingBoundary_differentiallyTranscendental
LEAN
```

## AI acknowledgement

We used 6.3 Astra and 6.2 Sol for this work.
