# American Put Differential Transcendence

> **The American put exercise boundary and the fixed-stock price in the continuation region satisfy no nonzero polynomial differential equation in time to maturity. Both proofs are checked in Lean 4.**

An American put can be exercised before expiry. Its exercise boundary $b(t)$ is the stock price that separates immediate exercise from holding the option when $t$ units of time remain. The mathematical property proved here is called *differential transcendence*.

[Exact theorem statements](THEOREMS.md) · [Lean declarations](AmericanPut/MainTheorem.lean) · [Build and verify](#build-and-verify)

## What the theorems rule out

Even on an arbitrarily short open interval within the applicable domain, there is no identity of the form

```math
Q\bigl(t,f^{(0)}(t),\ldots,f^{(n)}(t)\bigr)=0,
```

where $f^{(0)}=f$, $n$ is any finite derivative order, and $Q$ is any nonzero polynomial with complex coefficients. This includes linear ODEs with rational functions of maturity as coefficients, by clearing denominators.

| Function of maturity | Where the result holds | Lean theorem |
| --- | --- | --- |
| Exercise boundary $b(t)$ | Every nonempty open set of positive maturities. | [`theoremA`](AmericanPut/MainTheorem.lean#L20) |
| Put price $V_b(S,t)$ at fixed stock price $S$ | For every $S>b_\infty$, on every nonempty open set where $t>0$ and $S>b(t)$. Here $b_\infty$ is the perpetual exercise boundary. | [`putPrice_differentiallyTranscendental`](AmericanPut/MainTheorem.lean#L31) |

The model has no dividends and assumes positive strike, interest rate, and volatility. Both Lean declarations take a continuous, nonincreasing boundary satisfying the early-exercise premium equation and the stated expiry, interior, and perpetual-limit conditions. The price is defined by the corresponding premium formula. [Boundary hypothesis](AmericanPut/Boundary.lean#L57) · [Full statements and formulas](THEOREMS.md)

## How the proof works

1. **Derive holomorphic regularity.** The early-exercise premium equation yields a heat-flow formulation in log-stock coordinates. This gives controlled holomorphic extensions of the boundary away from expiry. [Boundary regularity](AmericanPut/Analysis/ExerciseBoundaryExtensions.lean#L14)
2. **Transfer a hypothetical ODE to formal series.** Laplace inversion along a branch cut gives large-maturity asymptotic expansions for the normalized boundary gap and the price. A polynomial differential identity would yield a polynomial relation for the associated formal series. [Boundary reduction](AmericanPut/BoundaryObstruction.lean#L45) · [Price reduction](AmericanPut/PriceObstruction.lean#L68)
3. **Detect new prime square roots.** The jump recurrences introduce square roots at prime indices. The formal relation would require these roots to lie in a fixed, finitely generated field after adjoining the smaller radicals. The arithmetic lemmas rule this out. [Boundary obstruction](AmericanPut/Arithmetic/Obstruction.lean#L25) · [Price obstruction](AmericanPut/Arithmetic/PricePrimeRoots.lean#L142)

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
