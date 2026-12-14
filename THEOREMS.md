# Analytic theorem statements

The analytic theorems formulate differential transcendence in terms of the early-exercise premium equation. The optimal-stopping theorems derive that equation and the boundary conditions from the Brownian model. [Optimal-stopping theorems](README.md#theorems)

The model has no dividends. Let $K>0$ be the strike, $r>0$ the interest rate and $\sigma>0$ the volatility. The perpetual exercise level is

```math
b_\infty = \frac{2rK}{\sigma^2+2r}.
```

## Price and boundary hypothesis

Let $\Phi$ be the standard normal cumulative distribution function. For stock price $S>0$, level $L>0$, and elapsed time $u>0$, set

```math
d_2(S,L,u) = \frac{\log(S/L)+(r-\sigma^2/2)u}{\sigma\sqrt{u}},
\qquad
d_1(S,L,u) = d_2(S,L,u)+\sigma\sqrt{u}.
```

The European put price $E$ and the price $V_b$ given by [`premiumPut`](AmericanPut/Analysis/HeatGaussian.lean#L317) for a boundary $b\colon\mathbb R\to\mathbb R$ are

```math
E(S,t) = K e^{-rt}\Phi\bigl(-d_2(S,K,t)\bigr)
          - S\Phi\bigl(-d_1(S,K,t)\bigr),
```

```math
V_b(S,t) = E(S,t) + rK\int_0^t e^{-ru}\Phi\bigl(-d_2(S,b(t-u),u)\bigr)\,du
\qquad (S>0,\ t>0).
```

Both theorems assume that $b$ satisfies [`IsExerciseBoundary`](AmericanPut/Boundary.lean#L57). This requires all of the following.

- $b$ is continuous and nonincreasing on $[0,\infty)$.
- $b(0)=K$ and $K>b(t)>0$ for every $t>0$.
- $\lim_{t\to\infty} b(t)=b_\infty$.
- $K-b(t)=V_b(b(t),t)$ for every $t>0$.

## Differential transcendence

For $f\colon\mathbb R\to\mathbb R$ and $I\subseteq\mathbb R$, [`DifferentiallyTranscendentalOn`](AmericanPut/Boundary.lean#L74) means that for every integer $n\ge 0$ and every nonzero polynomial $Q\in\mathbb C[T,Y_0,\ldots,Y_n]$, there exists $t\in I$ such that

```math
Q\bigl(t,f^{(0)}(t),\ldots,f^{(n)}(t)\bigr)\ne 0.
```

The arguments of $Q$ are viewed as complex numbers. Here $f^{(j)}$ is Lean's `iteratedDeriv j f`, with $f^{(0)}=f$.

## Exercise boundary

[`AmericanPut.theoremA`](AmericanPut/MainTheorem.lean#L20) states that for every choice of $K,r,\sigma$ and $b$ satisfying the hypotheses above, $b$ is differentially transcendental on every nonempty set $I$ that is open in $\mathbb R$ and satisfies $I\subseteq(0,\infty)$.

## Price at a fixed stock price

[`AmericanPut.putPrice_differentiallyTranscendental`](AmericanPut/MainTheorem.lean#L31) states that for every choice of $K,r,\sigma$ and $b$ satisfying the same hypotheses, and for every fixed real stock price $S>b_\infty$, the function $t\mapsto V_b(S,t)$ is differentially transcendental on every nonempty set $I$ that is open in $\mathbb R$ and contained in the [continuation maturities](AmericanPut/Analysis/PriceAnalyticity.lean#L21) at $S$.

```math
I \subseteq \left\{ t\in\mathbb R \mid t>0 \text{ and } S>b(t) \right\}.
```
