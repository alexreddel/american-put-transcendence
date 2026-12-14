# American put differential transcendence

A Lean 4 formalization for the American put in the Black–Scholes model without dividends, with positive strike, interest rate, and volatility.

## Main theorems

See [Main theorem statements](THEOREMS.md) for the exact hypotheses and conclusions of the declarations in [AmericanPut/MainTheorem.lean](AmericanPut/MainTheorem.lean).

| Declaration | Result |
| --- | --- |
| [`AmericanPut.theoremA`](AmericanPut/MainTheorem.lean#L20) | The exercise boundary $b(t)$ is differentially transcendental on every nonempty open set of positive maturities. |
| [`AmericanPut.putPrice_differentiallyTranscendental`](AmericanPut/MainTheorem.lean#L31) | For each fixed stock price $S > b_\infty$, the put price is differentially transcendental in maturity on every nonempty open set where $t > 0$ and $b(t) < S$. |

Differential transcendence excludes every nonzero polynomial in maturity, the function, and finitely many of its time derivatives, with complex coefficients. The formalization characterizes the boundary by the early-exercise premium equation and defines the price using the corresponding premium formula.

## Build

With Elan installed, run these commands from the repository root. The project pins Lean and Mathlib to version 4.36.0.

```sh
lake exe cache get
lake build
```

## Verify the proofs

```lean
import AmericanPut

#print axioms AmericanPut.theoremA
#print axioms AmericanPut.putPrice_differentiallyTranscendental
```

Both theorems depend only on Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
