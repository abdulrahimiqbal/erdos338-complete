module

public import Mathlib
public import Erdos338

/-!
# Solution Module for Erdős Problem #338 — Complete Formalization (Parts 1, 2, and 3)

Imports the complete, sorry-free proof development in `Erdos338` covering all declarations in
`Challenge.lean` and `comparator.json`:

- `Erdos338.Part1`: Part 1 local-to-global theorem (`erdos_338`, upgraded with our uniform
  `f_erdos338 h` bound) and finite-deletion theorems (`basis_after_finite_removal`,
  `same_order_after_finite_removal`).
- `Erdos338.SupportPeeling`, `FiniteKneser`, `UniformLocal`, `InfiniteKneser`, `MainCore`,
  `Records`, `Main`: Part 2 uniform boundedness (`bounded_by_order`), HHP (2007) Conjecture 1,
  and explicit lower bounds `f(3) ≥ 7`, `f(4) ≥ 16`.
- `Erdos338.EqOrderObstruction`: Part 3 Borel complexity separation (`locallyComplete_isGδ`,
  `eq_order_continuous_fin_reduction`, `eq_order_not_isGδ`) and exact `h = 2` 3-AP midpoint
  characterization (`eq_order_two_iff_double_or_three_ap`).
-/
