# Theorem statements and hypotheses

Let $K>0$ be the strike, $r>0$ the risk-free rate, $\sigma>0$ the volatility and $q\ge0$ the constant dividend yield. Time $t$ means time to maturity. [Project overview](README.md#theorems)

## The Brownian stopping model

Lean uses the natural filtration of a real Brownian motion on a probability space. The declarations require continuity of every sample path and strong measurability at every fixed time. Write $V(S,t)$ for the optimal stopping value and $b(t)$ for the upper endpoint of the exercise set. [Stopping value and threshold](AmericanPut/Stochastic/Bridge.lean#L36)

- At any fixed stock price $S$, the function $t\mapsto V(S,t)$ is differentially transcendental on every nonempty open $I\subseteq\{t>0:S>b(t)\}$. In the exercise region $0\le S\le b(t)$ at positive maturity, $V(S,t)=K-S$. [Price theorem](AmericanPut/Stochastic/MainTheorem.lean#L44) · [Exercise-region value](AmericanPut/Stochastic/ExerciseSet.lean#L132)
- The function $t\mapsto b(t)$ is differentially transcendental on every nonempty open $I\subseteq(0,\infty)$. [Boundary theorem](AmericanPut/Stochastic/MainTheorem.lean#L57)

Lean derives the early-exercise premium representation by passing from the exact premium on a finite Bermudan grid to continuous exercise. The representation gives the continuation heat equation and the spatial inequality used to prove boundary continuity and the expiry limit. Value matching and maturity monotonicity then yield the regularity needed for the two transcendence proofs. [Continuous premium representation](AmericanPut/Stochastic/ContinuousPremium.lean#L18) · [Boundary geometry from the premium](AmericanPut/Stochastic/StoppingPremiumGeometry.lean#L83) · [Regularity from the premium](AmericanPut/Dividends/PremiumTheorems.lean#L43)

## Exercise boundary

The stopping boundary is nonincreasing on $[0,\infty)$ and continuous on $(0,\infty)$, with $b(0)=K$ and $0<b(t)<K$ for $t>0$. Set $a=\sigma^2/2$ and $\mu=r-q-a$. The boundary converges to the perpetual exercise level $B$ as $t\to\infty$, where

```math
B=\frac{K\beta}{1+\beta},
\qquad
\beta=\frac{\mu+\sqrt{\mu^2+4ar}}{2a}.
```

Here $\beta$ is the positive root of $a\beta^2-\mu\beta-r=0$. The right limit at expiry is

```math
b(0^+)=
\begin{cases}
K & \text{if } q\le r,\\
rK/q & \text{if } q>r.
\end{cases}
```

Thus when $q>r$, the threshold at expiry is $K$ and its right limit is strictly smaller. The continuation set at fixed $S$ is nonempty exactly when $S>B$. When nonempty, it is an open interval containing all sufficiently large maturities. [Boundary conditions](AmericanPut/Dividends/Model.lean#L89) · [Continuation criterion](AmericanPut/Dividends/Model.lean#L136)

### Early-exercise premium with dividends

Let $\Phi$ be the standard normal CDF. For $S,L,u>0$, set

```math
d_2(S,L,u)=\frac{\log(S/L)+(r-q-\sigma^2/2)u}{\sigma\sqrt{u}},
\qquad
d_1(S,L,u)=d_2(S,L,u)+\sigma\sqrt{u}.
```

For $S,t>0$, the Black–Scholes formula for the European put and the premium formula evaluated at a boundary $b$ are

```math
\begin{aligned}
E_q(S,t) &=
 K e^{-rt}\Phi\bigl(-d_2(S,K,t)\bigr)
 - S e^{-qt}\Phi\bigl(-d_1(S,K,t)\bigr),\\
V_b(S,t) &= E_q(S,t) + \int_0^t
 \Bigl[rK e^{-ru}\Phi\bigl(-d_2(S,b(t-u),u)\bigr)
 - qS e^{-qu}\Phi\bigl(-d_1(S,b(t-u),u)\bigr)\Bigr]\,du.
\end{aligned}
```

For the Brownian stopping boundary, $V_b=V$ at positive stock prices and maturities, with value matching $V_b(b(t),t)=K-b(t)$. The heat-integral form of $V_b$ also holds for any candidate boundary that is positive at every positive maturity. [Lean premium formula](AmericanPut/Dividends/Premium.lean) · [Heat-integral representation](AmericanPut/Dividends/HeatPremium.lean#L197) · [Value matching from optimal stopping](AmericanPut/Stochastic/PremiumIdentification.lean#L15)

## Deterministic versions

The premium-equation versions take a curve $b$ satisfying the boundary conditions above, value matching $V_b(b(t),t)=K-b(t)$ for $t>0$, and maturity monotonicity of $V_b(S,\cdot)$ on $[0,\infty)$ for each $S>0$. They give the same conclusions for $b$ and $V_b$ on the respective sets of maturities. [Boundary theorem](AmericanPut/Dividends/PremiumTheorems.lean#L67) · [Price theorem](AmericanPut/Dividends/PremiumTheorems.lean#L78)

The lower-level heat theorems use `BoundaryHeatData`. Here $u(t)$ is the scaled log distance of $b$ from $B$ in normalised time, and $H(y,t)$ is the normalised difference between the perpetual price and $V_b$. The hypotheses are the boundary conditions above, $H(y,t)=0$ for $y\le0$, $H(y,t)\ge0$ for $y>0$ at every $t\ge0$, and uniform local holomorphic extensions of $u$ along each tail $t\ge\varepsilon>0$. For each such tail, there are $\rho>0$ and $M\ge0$ so that the extension at $t$ is holomorphic on the disc of radius $2\rho$, bounded by $M$ on the circle of radius $\rho$, and agrees with $u$ on $(t-\rho,t+\rho)$. [Boundary gap](AmericanPut/Dividends/BoundaryCoordinates.lean#L14) · [Common heat data](AmericanPut/Dividends/MainTheorem.lean#L21) · [Uniform extensions](AmericanPut/Dividends/BoundaryCoordinates.lean#L158)

Value matching gives strict positivity of the exercise source at the boundary for $t>0$. The exercise-side Stieltjes identity includes both the strike Gaussian and the initial strip between $b(0^+)$ and $K$. It upgrades a half-Hölder estimate to a Lipschitz bound on each positive time tail. The resulting reflected velocity solves the Dirichlet mild equation, which gives the uniform holomorphic extensions. The exercise-region identity and the perpetual upper bound give the sign conditions on $H$. [Strict exercise source](AmericanPut/Dividends/ExerciseCarry.lean#L200) · [Exercise-side identity](AmericanPut/Dividends/PremiumVelocity.lean#L106) · [Lipschitz bound](AmericanPut/Dividends/PremiumVelocity.lean#L181) · [Moving-wall extensions](AmericanPut/Dividends/StefanWallExtensions.lean) · [Price bounds](AmericanPut/Dividends/MainTheorem.lean#L29)

The analytic proofs derive the Gaussian mild heat identity, the real-ray transform identity and the cut estimates for the differential obstruction. The first jump has nonzero slope by a first-moment balance and the positive initial tail beyond the source strip. At a fixed spot the price cut includes $\sin(d\sqrt{\lambda})/\sqrt{\lambda}$, where $d$ is the normalised log-spot distance above $B$. The price is analytic on continuation, and the $j$th derivative of its fixed-spot gap is bounded by $C_j e^t$ for sufficiently large normalised time $t$. [Boundary obstruction](AmericanPut/Dividends/MainTheorem.lean#L116) · [Price obstruction](AmericanPut/Dividends/MainTheorem.lean#L126) · [Mild heat identity](AmericanPut/Dividends/HeatGap.lean#L188) · [First moment](AmericanPut/Dividends/LeadingSlope.lean) · [Sine multiplier](AmericanPut/Analysis/PriceTransform.lean#L72) · [Price analyticity](AmericanPut/Dividends/PriceAnalyticity.lean#L129)

## Differential transcendence

For $f\colon\mathbb R\to\mathbb R$ and $I\subseteq\mathbb R$, differential transcendence on $I$ means that for every integer $n\ge 0$ and every nonzero polynomial $Q\in\mathbb C[T,Y_0,\ldots,Y_n]$, there exists $t\in I$ such that

```math
Q\bigl(t,f^{(0)}(t),\ldots,f^{(n)}(t)\bigr)\ne 0.
```

The arguments of $Q$ are viewed as complex numbers. Here $f^{(j)}$ is Lean's `iteratedDeriv j f`, with $f^{(0)}=f$. [Lean definition](AmericanPut/Boundary.lean#L76)

## Zero-yield analytic theorems

For $q=0$, Lean proves the analytic theorems below for a boundary satisfying the stated conditions and a price given by the premium equation. The perpetual exercise level simplifies to

```math
b_\infty = \frac{2rK}{\sigma^2+2r}.
```

### Price and boundary hypothesis

Write $E_0$ for the European put formula above at $q=0$. The price for a boundary $b\colon\mathbb R\to\mathbb R$ is given by the zero-yield premium formula. [Lean price definition](AmericanPut/Analysis/HeatGaussian.lean#L317)

```math
V_b(S,t) = E_0(S,t) + rK\int_0^t e^{-ru}\Phi\bigl(-d_2(S,b(t-u),u)\bigr)\,du
\qquad (S>0,\ t>0).
```

Both theorems assume that $b$ satisfies [`IsExerciseBoundary`](AmericanPut/Boundary.lean#L57). This requires all of the following.

- $b$ is continuous and nonincreasing on $[0,\infty)$.
- $b(0)=K$ and $K>b(t)>0$ for every $t>0$.
- $\lim_{t\to\infty} b(t)=b_\infty$.
- $K-b(t)=V_b(b(t),t)$ for every $t>0$.

### Exercise boundary

[`AmericanPut.theoremA`](AmericanPut/MainTheorem.lean#L20) states that for every choice of $K,r,\sigma$ and $b$ satisfying the hypotheses above, $b$ is differentially transcendental on every nonempty set $I$ that is open in $\mathbb R$ and satisfies $I\subseteq(0,\infty)$.

### Price at a fixed stock price

[`AmericanPut.putPrice_differentiallyTranscendental`](AmericanPut/MainTheorem.lean#L31) states that for every choice of $K,r,\sigma$ and $b$ satisfying the same hypotheses, and for every fixed real stock price $S>b_\infty$, the function $t\mapsto V_b(S,t)$ is differentially transcendental on every nonempty set $I$ that is open in $\mathbb R$ and contained in the [continuation maturities](AmericanPut/Analysis/PriceAnalyticity.lean#L22) at $S$.

```math
I \subseteq \left\{ t\in\mathbb R \mid t>0 \text{ and } S>b(t) \right\}.
```
