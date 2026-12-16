# Non-existence of Closed-Form Solutions for the American Put Option

Research by UNSW alumni Alex Reddel, Anthony Sukkar and Zachariah Shublaq.

Does the American put have a closed-form price, like the European put? In the Black–Scholes model with any constant dividend yield $q\ge0$, we prove differential transcendence of the price in time to maturity and of the optimal exercise boundary. Both results are formalised in Lean 4.

We heavily used AI for this - mainly ChatGPT/codex.

## Theorems

Fix a strike $K>0$, interest rate $r>0$, volatility $\sigma>0$ and constant dividend yield $q\ge0$. Write $V(S,t)$ for the American put price at stock price $S$ and time to maturity $t$, and $b(t)$ for the optimal exercise boundary.

### Theorem 1. Differential transcendence of the American put price

Fix the stock price $S$ and vary time to maturity. The function $t\mapsto V(S,t)$ is differentially transcendental on every nonempty open set $I\subseteq\mathbb R$ of continuation maturities, where

```math
I\subseteq\{t\in\mathbb R\mid t>0\ \text{and}\ S>b(t)\}.
```

There are continuation maturities at fixed $S$ exactly when $S>b_\infty$, the perpetual exercise level. [Lean price theorem](AmericanPut/Stochastic/MainTheorem.lean#L44) · [Continuation criterion under the boundary conditions](AmericanPut/Dividends/Model.lean#L136)

### Theorem 2. Differential transcendence of the optimal exercise boundary

The function $t\mapsto b(t)$ is differentially transcendental on every nonempty open set $I\subseteq(0,\infty)$.

[Lean boundary theorem](AmericanPut/Stochastic/MainTheorem.lean#L57)

In both results, no nonzero polynomial ordinary differential equation of any finite order holds throughout $I$.

We used AI tools extensively to assist with our mathematical research and Lean formalisation.

## What the theorems imply

For $S>0$ and $t>0$, the Black–Scholes formula for the European put is

```math
\begin{aligned}
E(S,t) &= K e^{-rt}\Phi(-d_2)-S e^{-qt}\Phi(-d_1),\\
d_1 &= \frac{\log(S/K)+(r-q+\sigma^2/2)t}{\sigma\sqrt{t}},
\qquad d_2=d_1-\sigma\sqrt{t}.
\end{aligned}
```

The formula uses elementary functions and the standard normal CDF $\Phi$, which satisfies $\Phi''(x)+x\Phi'(x)=0$. These functions are differentially algebraic. Finite arithmetic and composition of univariate differentially algebraic functions preserve that property wherever the expressions are defined. [Closure under arithmetic and composition, Propositions 3.6 and 3.8](https://arxiv.org/html/2301.02512v3#S3.SS2)

So no finite formula of this kind gives the American put price at fixed $S$ on any open interval of continuation maturities. The same goes for the exercise boundary on any open interval of positive maturities. In the exercise region $0\le S\le b(t)$ for $t>0$, you just get the payoff $V(S,t)=K-S$. [Exercise-region payoff in Lean](AmericanPut/Stochastic/ExerciseSet.lean#L132)

## Mathematical setup and hypotheses

### Differential algebraicity and transcendence

A function $f\colon\mathbb R\to\mathbb R$ is differentially algebraic on $I$ if some $n\in\mathbb N$ and some nonzero polynomial $Q\in\mathbb C[T,Y_0,\ldots,Y_n]$ satisfy

```math
Q\bigl(t,f^{(0)}(t),\ldots,f^{(n)}(t)\bigr)=0
\qquad\text{for every }t\in I.
```

The arguments of $Q$ are viewed as complex numbers, and $f^{(j)}$ denotes Lean's `iteratedDeriv j f` with $f^{(0)}=f$. Differential transcendence on $I$ says that no such $Q$ exists. [Lean definition](AmericanPut/Boundary.lean#L76)

### Exercise boundary and early-exercise premium

- The boundary is continuous and nonincreasing at positive maturities, with $0<b(t)<K$. The contact threshold at expiry is $b(0)=K$. Its right limit is $K$ if $q\le r$ and $rK/q$ if $q>r$. [Lean boundary hypotheses](AmericanPut/Dividends/Model.lean#L89) · [Peskir (2005), (2.17), (2.18) and (2.21), for $q=0$](https://eprints.maths.manchester.ac.uk/408/)
- As $t\to\infty$, $b(t)$ tends to $b_\infty=K\beta/(1+\beta)$, where $\beta>0$ solves $(\sigma^2/2)\beta^2-(r-q-\sigma^2/2)\beta-r=0$. When $q=0$ this gives $b_\infty=2rK/(\sigma^2+2r)$. [Chen–Chadam (2007), Theorems 2.2–2.3](https://sites.pitt.edu/~chadam/papers/2CC9-30-05.pdf#page=7) · [Carr–Jarrow–Myneni (1992), §I, (11)–(12)](https://engineering.nyu.edu/sites/default/files/2019-01/CarrMathFinanceApr92-a.pdf#page=7)
- The early-exercise premium uses the source $rK-qS_u$ in the exercise region. Writing $V_b$ for the European price plus the premium gives the value-matching equation $V_b(b(t),t)=K-b(t)$ for $t>0$. [Premium formula and technical hypotheses](THEOREMS.md#early-exercise-premium-with-dividends)

### Connection to optimal stopping

The Lean statements use a version of Brownian motion with continuous paths and strongly measurable evaluations, with stopping times taken in its natural filtration. We prove the boundary properties and derive the early-exercise premium formula for the stopping value by taking the limit of Bermudan prices. [Premium representation in Lean](AmericanPut/Stochastic/ContinuousPremium.lean#L18) · [Technical statements](THEOREMS.md)

## Related work

The early-exercise premium gives an exact way to express the price once you know the boundary. Kim, Jacka and Carr–Jarrow–Myneni derived the premium representation independently, and Peskir characterised the boundary as the unique solution of the resulting nonlinear integral equation in the appropriate class. The literature also includes analytic approximations and infinite-series representations. [Carr–Jarrow–Myneni (1992)](https://engineering.nyu.edu/sites/default/files/2019-01/CarrMathFinanceApr92-a.pdf#page=4) · [Peskir (2005), Theorem 3.1](https://personalpages.manchester.ac.uk/staff/goran.peskir/american.pdf) · [Barone–Adesi and Whaley (1987)](https://doi.org/10.1111/j.1540-6261.1987.tb02569.x) · [Zhu (2006)](https://www.tandfonline.com/doi/abs/10.1080/14697680600699811)

Charlie Yan conjectured differential transcendence of the boundary in the special case $q=0$ and $2r=\sigma^2$. [Yan, Conjecture 8.2](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7435319)

## Proof sketch

Here is how our cut argument works. The numbered steps link to the $q=0$ formalisation.

1. Suppose a polynomial ODE holds on a small interval. Real analyticity carries the identity to all positive maturities for the boundary. For the fixed-stock price it carries the identity throughout the connected continuation interval, which contains all sufficiently large maturities. [Boundary identity](AmericanPut/Boundary.lean#L124) · [Price identity](AmericanPut/Analysis/PriceAnalyticity.lean#L71)
2. Subtract the perpetual limits and normalise the decaying differences. Hedenmalm's Laplace identity gives the boundary transform. Inversion along a short segment of the first branch cut approximates each time derivative with exponentially small error. Expanding the cut density near its endpoint gives long-maturity series in powers of $t^{-1/2}$. At the leading exponential order, the proposed ODE would force a nonzero differential relation on the formal series. [Hedenmalm (2006), preprint (2.9)](https://arxiv.org/pdf/math/0412332#page=10) · [Boundary series](AmericanPut/BoundaryObstruction.lean#L78) · [Price series](AmericanPut/Analysis/PriceCutTransfer.lean#L63)
3. Borel transformation turns that formal relation into a convolution identity. Across successive cuts, it forces the boundary jump coefficients at large indices into a fixed finitely generated field with smaller radicals adjoined. The jump recurrence then recovers $\sqrt p$ for each sufficiently large prime $p$. Induction would put infinitely many prime square roots in a finitely generated field over $\mathbb Q$, whose algebraic part is a finite extension of $\mathbb Q$. [Continuation across cuts](AmericanPut/Analysis/BankTransfer.lean#L103) · [Boundary arithmetic](AmericanPut/Arithmetic/Obstruction.lean#L25)
4. The price has one extra wrinkle. Its jump carries the multiplier $M(\lambda)=\sin(d\sqrt\lambda)/\sqrt\lambda$, where $d>0$ is the distance to the perpetual boundary in normalised spatial coordinates. For primes $p\equiv3\pmod4$, two coefficients determine the multiplier and its slope at shift $(p+1)/4$. Double-angle identities transport the sine and cosine information to shift $p+1$. If the multiplier vanishes there, the slope is nonzero and the second coefficient still recovers the leading jump amplitude. Recovering $\sqrt p$ after adjoining the smaller radicals again forces square roots of squarefree integers with arbitrarily large prime factors into the finitely generated field. [Price cut](AmericanPut/Analysis/PriceCutTransfer.lean#L20) · [Two coefficients](AmericanPut/Formal/PriceQuadratic.lean#L129) · [Prime recovery](AmericanPut/Arithmetic/PriceObstruction.lean#L155) · [Field obstruction](AmericanPut/Arithmetic/PricePrimeRoots.lean#L142)

For $q>0$, the source $rK-qS$ gives two exponential terms in heat coordinates. Their normalised amplitudes differ by one, so the quadratic jump identity is independent of $q$. Starting from the premium formula, Lean derives the heat balance, transform identity and cut estimates, and obtains analyticity of the price in continuation from analyticity of the boundary. [First boundary jump](AmericanPut/Dividends/BankKernel.lean#L33) · [Dividend-price analyticity](AmericanPut/Dividends/PriceAnalyticity.lean#L129)

## Lean formalisation and verification

With Elan installed, run these commands from the repository root. The package uses Lean 4.36 with Mathlib as its sole direct dependency. [Main package](AmericanPut.lean)

```sh
lake exe cache get
lake build
```

The Brownian stopping theorems use the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. You can check them from the repository root. [Brownian theorems](AmericanPut/Stochastic/MainTheorem.lean) · [Zero-dividend analytic proofs](AmericanPut/MainTheorem.lean)

```sh
lake env lean --stdin <<'LEAN'
import AmericanPut.Stochastic.MainTheorem

#print axioms AmericanPut.Stochastic.brownianExerciseBoundary_differentiallyTranscendental
#print axioms AmericanPut.Stochastic.optimalStoppingPut_differentiallyTranscendental
LEAN
```

## AI acknowledgement

We used 6.3 Astra and 6.2 Sol for this work.
