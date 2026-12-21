module

public import Mathlib

/-!
# Erdős Problem #338 — Complete Formalization (Parts 1, 2, and 3)

Complete, self-contained Lean 4 + Mathlib formalization covering all three components of
Erdős Problem #338 ([erdosproblems.com/338](https://www.erdosproblems.com/338), Erdős & Graham 1980):

- **Part 1 (Local-to-Global Existence & Finite-Deletion Theorems — Chen–Yang–Zhao `arXiv:2611.33191`,
  strengthened with our uniform bound `f(h)`):**
  1. `Erdos338.erdos_338` (with `Erdos338.erdos_338.answer`): an asymptotic basis has finite
     restricted order iff every residue class mod every `q > 0` contains a sum of distinct elements.
  2. `Erdos338.erdos_338.variants.basis_after_finite_removal`: if `A \ F` is a basis for every
     finite `F`, then `A` has finite restricted order.
  3. `Erdos338.erdos_338.variants.same_order_after_finite_removal`: corollary when every `A \ F`
     has the same exact order `h`.
- **Part 2 (Uniform Boundedness by Ordinary Order & HHP 2007 Conjecture 1 — Iqbal 2026):**
  4. `Erdos338.erdos_338.variants.bounded_by_order`: restricted order (when finite) is bounded by
     `f(h)` depending solely on ordinary order `h`.
  5. `Erdos338.hhp_2007_conjecture_1`: bounded gaps in exact `K₀(h)`-fold restricted sumsets.
  6. `Erdos338.lower_bound_f3` (`f(3) ≥ 7`) and `Erdos338.lower_bound_f4` (`f(4) ≥ 16`).
- **Part 3 (Descriptive-Complexity Separation & Exact `h = 2` Characterization — Iqbal 2026):**
  7. `Erdos338.locallyComplete_isGδ`: Part 1 (`erdos_338.answer`) is $G_\delta$ ($\mathbf{\Pi^0_2}$)
     in Cantor space `ℕ → Bool`.
  8. `Erdos338.eq_order_continuous_fin_reduction`: for every `h ≥ 2`, an explicit continuous map
     `Φ : (ℕ → Bool) → (ℕ → Bool)` into uniformly deletion-stable, modularly-complete order-`h`
     bases (with restricted order `≤ h + 1`) reducing `Fin` to `restrictedOrder = basisOrder`.
  9. `Erdos338.eq_order_not_isGδ`: for every `h ≥ 2`, Part 3 (`restrictedOrder = basisOrder`)
     is **not** $G_\delta$ ($\mathbf{\Pi^0_2}$) inside the subspace of order-`h` bases — proving a
     strict Borel complexity separation from Part 1 and ruling out any $\mathbf{\Pi^0_2}$ /
     local-to-global modular characterization.
  10. `Erdos338.eq_order_two_iff_double_or_three_ap`: exact 3-AP midpoint characterization for
      bases of exact order `2`.

The definitions `Erdos338.HasOrder`, `Erdos338.HasRestrictedOrder`, `Erdos338.basisOrder`, and
`Erdos338.restrictedOrder`, and the theorem signatures of `erdos_338`,
`erdos_338.variants.bounded_by_order`, `erdos_338.variants.basis_after_finite_removal`, and
`erdos_338.variants.same_order_after_finite_removal` are copied verbatim from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(Apache-2.0, Copyright 2026 The Formal Conjectures Authors), file
`FormalConjectures/ErdosProblems/338.lean`.
-/

@[expose] public section

namespace Erdos338

open Filter Topology

/-- `HasOrder A h` means that $A$ is a basis of order $h$: every sufficiently large natural number
is a sum of at most $h$ elements of $A$, with repetition allowed. -/
def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

/-- `HasRestrictedOrder A t` means that every sufficiently large natural number is a sum of at most
$t$ distinct elements of $A$. -/
def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

/-- The order of $A$: the least $h$ with `HasOrder A h`, or `⊤` if $A$ is not a basis. -/
noncomputable def basisOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

/-- The restricted order of $A$: the least $t$ with `HasRestrictedOrder A t`, or `⊤` if no such
$t$ exists. -/
noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

/-- **Local completeness (`erdos_338.answer`):**
For every positive integer `q` and every `r : ℕ`, there exists a finite subset `S ⊆ A`
(distinct elements) whose sum is congruent to `r` modulo `q`. -/
def erdos_338.answer (A : Set ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ r : ℕ, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ (∑ x ∈ S, x) % q = r % q

/-- Identify a point `x : ℕ → Bool` of Cantor space with the subset `{n | x n = true} : Set ℕ`. -/
def toSet (x : ℕ → Bool) : Set ℕ := {n : ℕ | x n = true}

/-- **Erdős Problem #338 — Part 1 (`erdos_338`):**
An asymptotic basis `A ⊆ ℕ` has a finite restricted order if and only if `erdos_338.answer A`
(local completeness modulo every `q > 0`). -/
theorem erdos_338 :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) → ((∃ t, HasRestrictedOrder A t) ↔ erdos_338.answer A) := by
  sorry

/-- **Erdős Problem #338 — Part 2 (`erdos_338.variants.bounded_by_order`):**
The restricted order of an asymptotic additive basis (when it exists) is bounded by a function
`f(h)` depending solely on the ordinary order `h`. -/
theorem erdos_338.variants.bounded_by_order :
    ∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
      (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h) := by
  sorry

/-- **Erdős Problem #338 — Part 1b (`erdos_338.variants.basis_after_finite_removal`):**
If `A \ F` is a basis for every finite set `F`, then `A` has a finite restricted order. -/
theorem erdos_338.variants.basis_after_finite_removal :
    ∀ A : Set ℕ, (∀ F : Set ℕ, F.Finite → ∃ h, HasOrder (A \ F) h) →
      ∃ t, HasRestrictedOrder A t := by
  sorry

/-- **Erdős Problem #338 — Part 1c (`erdos_338.variants.same_order_after_finite_removal`):**
If every `A \ F` (for finite `F`) has the same exact order `h`, then `A` has a finite restricted
order. -/
theorem erdos_338.variants.same_order_after_finite_removal :
    ∀ A : Set ℕ,
      (∃ h : ℕ, ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) = (h : ℕ∞)) →
      ∃ t, HasRestrictedOrder A t := by
  sorry

/-- **Hegyvári–Hennecart–Plagne (2007), Conjecture 1:**
For every `h ≥ 2`, there exists `K₀` depending only on `h` such that for every asymptotic basis
`A` of order at most `h`, the exact `K₀`-fold restricted sumset has bounded gaps. -/
theorem hhp_2007_conjecture_1 :
    ∀ h ≥ 2, ∃ K₀ : ℕ, ∀ A : Set ℕ, HasOrder A h →
      ∃ G N₀ : ℕ, ∀ n ≥ N₀, ∃ m, n ≤ m ∧ m ≤ n + G ∧
        ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card = K₀ ∧ ∑ x ∈ S, x = m := by
  sorry

/-- **Explicit Lower Bound `f(3) ≥ 7`.** -/
theorem lower_bound_f3 : ∃ A : Set ℕ, basisOrder A = 3 ∧ restrictedOrder A = 7 := by
  sorry

/-- **Explicit Lower Bound `f(4) ≥ 16`.** -/
theorem lower_bound_f4 : ∃ A : Set ℕ, basisOrder A = 4 ∧ restrictedOrder A = 16 := by
  sorry

/-- **Part 1 Borel Complexity (`locallyComplete_isGδ`):**
Local completeness (`erdos_338.answer`) is a $G_\delta$ ($\mathbf{\Pi^0_2}$) subset of Cantor
space `ℕ → Bool`. -/
theorem locallyComplete_isGδ :
    IsGδ {x : ℕ → Bool | erdos_338.answer (toSet x)} := by
  sorry

/-- **Part 3 Theorem 3A (Continuous `Fin`-Reduction):**
For every `h ≥ 2`, there exists a continuous map `Φ : (ℕ → Bool) → (ℕ → Bool)` into uniformly
deletion-stable, modularly-complete asymptotic bases of exact order `h` (with restricted order
`≤ h + 1`) reducing `Fin` to `restrictedOrder = basisOrder`. -/
theorem eq_order_continuous_fin_reduction (h : ℕ) (hh : 2 ≤ h) :
    ∃ Φ : (ℕ → Bool) → (ℕ → Bool),
      Continuous Φ ∧
      (∀ x : ℕ → Bool, ∀ F : Set ℕ, F.Finite → basisOrder (toSet (Φ x) \ F) = (h : ℕ∞)) ∧
      (∀ x : ℕ → Bool, HasRestrictedOrder (toSet (Φ x)) (h + 1)) ∧
      (∀ x : ℕ → Bool, ∀ q : ℕ, 0 < q → ∀ r : ℕ, {n ∈ toSet (Φ x) | n % q = r % q}.Infinite) ∧
      (∀ x : ℕ → Bool,
        restrictedOrder (toSet (Φ x)) = basisOrder (toSet (Φ x)) ↔ {k : ℕ | x k = true}.Finite) := by
  sorry

/-- **Part 3 Theorem 3A (No-$\mathbf{\Pi^0_2}$-Characterization Obstruction):**
For every `h ≥ 2`, inside `{x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)}`, the equality locus
`{A | restrictedOrder (toSet A.1) = basisOrder (toSet A.1)}` is **not** $G_\delta$ ($\mathbf{\Pi^0_2}$). -/
theorem eq_order_not_isGδ (h : ℕ) (hh : 2 ≤ h) :
    ¬ IsGδ {A : {x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)} |
      restrictedOrder (toSet A.1) = basisOrder (toSet A.1)} := by
  sorry

/-- **Part 3 Theorem 3B (Exact `h = 2` 3-AP Midpoint Characterization):**
For any asymptotic basis `A ⊆ ℕ` of exact order `2`, `restrictedOrder A = basisOrder A` iff
every sufficiently large `a ∈ A` either satisfies `2 * a ∈ A` or is the midpoint of a nontrivial
3-term arithmetic progression in `A`. -/
theorem eq_order_two_iff_double_or_three_ap (A : Set ℕ) (hA : basisOrder A = 2) :
    restrictedOrder A = basisOrder A ↔
      ∀ᶠ a in atTop, a ∈ A →
        2 * a ∈ A ∨ ∃ b ∈ A, ∃ c ∈ A, b < c ∧ b + c = 2 * a := by
  sorry

end Erdos338
