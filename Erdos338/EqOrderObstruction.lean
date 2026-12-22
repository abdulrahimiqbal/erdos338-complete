module

public import Erdos338.Part1
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.LocallyCompact


/-!
# Erdős Problem #338 — Part 3 (`eq_order`): Descriptive Complexity Obstruction & `h = 2` Characterization

This module establishes two original theorems explaining the exact mathematical structure of
Part 3 of Erdős Problem #338 (`restrictedOrder A = basisOrder A`):

1. **Theorem 3A — Strict Borel Complexity Separation & No-$\mathbf{\Pi^0_2}$-Characterization
   Theorem (for every `h ≥ 2`):**
   - `locallyComplete_isGδ`: Part 1 (`erdos_338.answer`) is a $G_\delta$ ($\mathbf{\Pi^0_2}$)
     subset of Cantor space `ℕ → Bool` (which is why a local-to-global modular criterion exists).
   - `phi_continuous`, `phi_basisOrder_sdiff_finite`, `phi_hasRestrictedOrder_succ`,
     `phi_every_residue_infinitely_often`, `phi_eq_order_iff_fin`:
     For every `h ≥ 2`, we construct an explicit continuous map `phi h : (ℕ → Bool) → (ℕ → Bool)`
     mapping Cantor space into uniformly deletion-stable, modularly-complete bases of exact order
     `h` (with `restrictedOrder ∈ {h, h + 1}`) such that
       `restrictedOrder (toSet (phi h x)) = basisOrder (toSet (phi h x)) ↔ {k | x k = true}.Finite`.
   - `eq_order_not_isGδ`: Using Baire Category in Cantor space `ℕ → Bool`, for every `h ≥ 2`,
     `{A : {x : ℕ → Bool // basisOrder (toSet x) = h} | restrictedOrder (toSet A.1) = basisOrder (toSet A.1)}`
     is **not** a $G_\delta$ ($\mathbf{\Pi^0_2}$) set in the subspace of exact-order-`h` bases.
     Consequently, `eq_order_not_isGδ` excludes any characterization whose defining predicate is
     $G_\delta$ on the subspace of exact-order-`h` bases, while `eq_order_continuous_fin_reduction`
     excludes any criterion determined solely by infinite residue-class occupancy modulo `q > 0`
     or by finite-deletion ordinary orders `basisOrder (A \ F)`.

2. **Theorem 3B — Exact `h = 2` 3-AP Midpoint Characterization (`eq_order_two_iff_double_or_three_ap`):**
   For any asymptotic basis `A ⊆ ℕ` of exact order `2`,
     `restrictedOrder A = basisOrder A ↔ ∀ᶠ a in atTop, a ∈ A → 2 * a ∈ A ∨ ∃ b ∈ A, ∃ c ∈ A, b < c ∧ b + c = 2 * a`.
-/

@[expose] public section


namespace Erdos338

open Filter Topology
open scoped BigOperators

/-! ### Section 1: Basic Order Helpers & Cantor Space Identification -/

/-- Identify a point `x : ℕ → Bool` of Cantor space with the subset `{n | x n = true} : Set ℕ`. -/
def toSet (x : ℕ → Bool) : Set ℕ := {n : ℕ | x n = true}

/-- Any restricted `t`-representation is in particular an ordinary `t`-representation. -/
lemma hasOrder_of_hasRestrictedOrder {A : Set ℕ} {t : ℕ} (ht : HasRestrictedOrder A t) :
    HasOrder A t := by
  refine ht.mono fun m ⟨S, hSA, hSc, hSs⟩ => ?_
  refine ⟨S.val, ?_, ?_, ?_⟩
  · intro x hx
    exact hSA x (Finset.mem_def.mpr hx)
  · exact hSc
  · change (S.val.map id).sum = m at hSs
    rwa [Multiset.map_id] at hSs

/-- Ordinary order is always at most restricted order. -/
lemma basisOrder_le_restrictedOrder (A : Set ℕ) : basisOrder A ≤ restrictedOrder A := by
  rw [basisOrder, restrictedOrder]
  refine le_iInf₂ fun t ht => ?_
  exact iInf₂_le t (hasOrder_of_hasRestrictedOrder ht)

/-- If `HasOrder A h` and `¬ HasOrder A j` for all `j < h`, then `basisOrder A = h`. -/
lemma basisOrder_eq_of_minimal {A : Set ℕ} {h : ℕ}
    (hA : HasOrder A h) (hmin : ∀ j < h, ¬ HasOrder A j) :
    basisOrder A = (h : ℕ∞) := by
  apply le_antisymm
  · exact iInf₂_le h hA
  · refine le_iInf₂ fun j hj => ?_
    by_contra hlt
    have : j < h := by
      have hnot : ¬ (h : ℕ∞) ≤ (j : ℕ∞) := hlt
      have : ¬ h ≤ j := fun hle => hnot (Nat.cast_le.mpr hle)
      omega
    exact hmin j this hj

/-- If `HasRestrictedOrder A t` and `¬ HasRestrictedOrder A j` for all `j < t`,
then `restrictedOrder A = t`. -/
lemma restrictedOrder_eq_of_minimal {A : Set ℕ} {t : ℕ}
    (hA : HasRestrictedOrder A t) (hmin : ∀ j < t, ¬ HasRestrictedOrder A j) :
    restrictedOrder A = (t : ℕ∞) := by
  apply le_antisymm
  · exact iInf₂_le t hA
  · refine le_iInf₂ fun j hj => ?_
    by_contra hlt
    have : j < t := by
      have hnot : ¬ (t : ℕ∞) ≤ (j : ℕ∞) := hlt
      have : ¬ t ≤ j := fun hle => hnot (Nat.cast_le.mpr hle)
      omega
    exact hmin j this hj

/-- If `restrictedOrder A = (t : ℕ∞)`, then `HasRestrictedOrder A t`. -/
lemma hasRestrictedOrder_of_restrictedOrder_eq {A : Set ℕ} {t : ℕ}
    (hA : restrictedOrder A = (t : ℕ∞)) :
    HasRestrictedOrder A t := by
  by_contra hnot
  have hle : ((t + 1 : ℕ) : ℕ∞) ≤ restrictedOrder A := by
    rw [restrictedOrder]
    refine le_iInf₂ fun k hk => ?_
    have hk_ne : k ≠ t := fun heq => hnot (heq ▸ hk)
    have hk_not_lt : ¬ k < t := by
      intro hlt
      have hle' : restrictedOrder A ≤ (k : ℕ∞) := iInf₂_le k hk
      rw [hA] at hle'
      have : t ≤ k := Nat.cast_le.mp hle'
      omega
    exact Nat.cast_le.mpr (by omega)
  rw [hA] at hle
  have : t + 1 ≤ t := Nat.cast_le.mp hle
  omega

/-- Monotonicity of `HasOrder` in `h`. -/
lemma hasOrder_mono {A : Set ℕ} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (hA : HasOrder A h₁) :
    HasOrder A h₂ :=
  hA.mono fun _ ⟨S, hSA, hSc, hSs⟩ => ⟨S, hSA, le_trans hSc hle, hSs⟩

/-- Monotonicity of `HasRestrictedOrder` in `t`. -/
lemma hasRestrictedOrder_mono {A : Set ℕ} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hA : HasRestrictedOrder A t₁) : HasRestrictedOrder A t₂ :=
  hA.mono fun _ ⟨S, hSA, hSc, hSs⟩ => ⟨S, hSA, le_trans hSc hle, hSs⟩

/-! ### Section 2: Part 1 (`erdos_338.answer`) Is $G_\delta$ ($\mathbf{\Pi^0_2}$) in Cantor Space -/

/-- For a fixed finset `S : Finset ℕ`, the cylinder `{x : ℕ → Bool | ∀ a ∈ S, x a = true}`
is open in Cantor space `ℕ → Bool`. -/
private lemma isOpen_finset_subset_toSet (S : Finset ℕ) :
    IsOpen {x : ℕ → Bool | ∀ a ∈ S, x a = true} := by
  have heq : {x : ℕ → Bool | ∀ a ∈ S, x a = true} =
      ⋂ a ∈ (S : Set ℕ), (fun x : ℕ → Bool => x a) ⁻¹' {true} := by
    ext x
    simp
  rw [heq]
  exact Set.Finite.isOpen_biInter (Finset.finite_toSet S) fun a _ =>
    (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply a)

/-- **Contrast Theorem (Part 1 Complexity):**
Local completeness (`erdos_338.answer`) is a $G_\delta$ ($\mathbf{\Pi^0_2}$) subset of Cantor
space `ℕ → Bool`. -/
theorem locallyComplete_isGδ :
    IsGδ {x : ℕ → Bool | erdos_338.answer (toSet x)} := by
  have heq : {x : ℕ → Bool | erdos_338.answer (toSet x)} =
      ⋂ p : ℕ × ℕ,
        if 0 < p.1 then
          ⋃ S : {S : Finset ℕ // (∑ a ∈ S, a) % p.1 = p.2 % p.1},
            {x : ℕ → Bool | ∀ a ∈ S.1, x a = true}
        else
          Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, erdos_338.answer, toSet]
    constructor
    · intro h ⟨q, r⟩
      by_cases hq : 0 < q
      · simp only [hq, ↓reduceIte]
        rcases h q hq r with ⟨S, hSx, hSmod⟩
        exact Set.mem_iUnion.mpr ⟨⟨S, hSmod⟩, hSx⟩
      · simp only [hq, ↓reduceIte]
        exact Set.mem_univ x
    · intro h q hq r
      have hqr := h ⟨q, r⟩
      simp only [hq, ↓reduceIte] at hqr
      rcases Set.mem_iUnion.mp hqr with ⟨⟨S, hSmod⟩, hSx⟩
      exact ⟨S, hSx, hSmod⟩
  rw [heq]
  refine IsGδ.iInter_of_isOpen fun p => ?_
  by_cases hq : 0 < p.1
  · simp only [hq, ↓reduceIte]
    exact isOpen_iUnion fun S => isOpen_finset_subset_toSet S.1
  · simp only [hq, ↓reduceIte]
    exact isOpen_univ

/-! ### Section 3: Exact Interval Sumset Lemmas -/

/-- Triangular number `h * (h - 1) / 2`. -/
def triC (h : ℕ) : ℕ := h * (h - 1) / 2

lemma two_mul_triC (h : ℕ) : 2 * triC h = h * (h - 1) := by
  dsimp [triC]
  induction h with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [Nat.add_sub_cancel, hmul, ← ih]
    omega

lemma triC_succ (h : ℕ) : triC (h + 1) = triC h + h := by
  have h1 := two_mul_triC (h + 1)
  have h2 := two_mul_triC h
  have h3 : (h + 1) * h = h * (h - 1) + 2 * h := by
    cases h with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [Nat.add_sub_cancel] at h1
  omega

lemma triC_le_sq (h : ℕ) : triC h ≤ h ^ 2 := by
  have h1 := two_mul_triC h
  have h2 : h * (h - 1) ≤ h * h := Nat.mul_le_mul_left h (Nat.sub_le h 1)
  have h3 : h * h = h ^ 2 := (sq h).symm
  omega

/-- Every integer in `[h * L, h * U]` is a sum of `h` elements (with repetition) from `[L, U]`. -/
lemma interval_ord_sumset {L U : ℕ} (hLU : L ≤ U) :
    ∀ h : ℕ, 1 ≤ h → ∀ m : ℕ, h * L ≤ m → m ≤ h * U →
      ∃ S : Multiset ℕ, (∀ a ∈ S, L ≤ a ∧ a ≤ U) ∧ S.card = h ∧ S.sum = m := by
  intro h
  induction h with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ m hmL hmU
    cases k with
    | zero =>
      refine ⟨{m}, ?_, by simp, by simp⟩
      intro a ha
      simp only [Multiset.mem_singleton] at ha
      subst ha
      omega
    | succ j =>
      set h' := j + 1
      let a : ℕ := min U (m - h' * L)
      have hL1 : (h' + 1) * L = h' * L + L := by ring
      have haL : L ≤ a := by
        dsimp [a]
        exact le_min hLU (by omega)
      have haU : a ≤ U := min_le_left _ _
      have ha_le_m : a ≤ m := le_trans (min_le_right _ _) (Nat.sub_le _ _)
      have hm'_L : h' * L ≤ m - a := by
        dsimp [a]
        have : min U (m - h' * L) ≤ m - h' * L := min_le_right _ _
        omega
      have hm'_U : m - a ≤ h' * U := by
        dsimp [a]
        rcases le_total U (m - h' * L) with hle | hle
        · rw [min_eq_left hle]
          have : (h' + 1) * U = h' * U + U := by ring
          omega
        · rw [min_eq_right hle]
          have : h' * L ≤ h' * U := Nat.mul_le_mul_left h' hLU
          omega
      rcases ih (by omega) (m - a) hm'_L hm'_U with ⟨S', hS'mem, hS'c, hS's⟩
      refine ⟨a ::ₘ S', ?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact ⟨haL, haU⟩
        · exact hS'mem x hx'
      · rw [Multiset.card_cons, hS'c]
      · rw [Multiset.sum_cons, hS's]
        exact Nat.add_sub_of_le ha_le_m

/-- Every integer in `[h * L + triC h, h * U - triC h]` is a sum of `h` **distinct** elements
from `[L, U]` whenever `L + h ≤ U + 1`. -/
lemma interval_res_sumset :
    ∀ h : ℕ, ∀ L U m : ℕ,
      L + h ≤ U + 1 →
      h * L + triC h ≤ m →
      m + triC h ≤ h * U →
      ∃ S : Finset ℕ, (∀ a ∈ S, L ≤ a ∧ a ≤ U) ∧ S.card = h ∧ ∑ a ∈ S, a = m := by
  intro h
  induction h with
  | zero =>
    intro L U m _ hmL hmU
    have hm0 : m = 0 := by
      simp only [zero_mul, triC, Nat.zero_div, add_zero] at hmL hmU
      omega
    subst hm0
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro L U m hlen hmL hmU
    have htri : triC (k + 1) = triC k + k := triC_succ k
    let low : ℕ := k * L + triC k
    let a : ℕ := min U (m - low)
    have hlow_le : low + (L + k) ≤ m := by
      have : (k + 1) * L + triC (k + 1) = low + (L + k) := by
        dsimp [low]; rw [htri]; ring
      omega
    have ha_ge : L + k ≤ a := by
      dsimp [a]
      exact le_min (by omega) (by omega)
    have haU : a ≤ U := min_le_left _ _
    have haL : L ≤ a := by omega
    have ha_le_m : a ≤ m := by
      have : a ≤ m - low := min_le_right _ _
      omega
    -- Case k = 0 separately to avoid `a - 1` underflow when `a = 0`
    cases k with
    | zero =>
      refine ⟨{m}, ?_, by simp, by simp⟩
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      simp only [zero_add, one_mul, triC, Nat.sub_self, mul_zero, Nat.zero_div, add_zero] at hmL hmU
      exact ⟨hmL, hmU⟩
    | succ j =>
      set k' := j + 1
      have ha_pos : 1 ≤ a := by omega
      have hlen' : L + k' ≤ (a - 1) + 1 := by omega
      have hm'_L : k' * L + triC k' ≤ m - a := by
        have ha_sub : a ≤ m - low := min_le_right _ _
        have hlow_m : low ≤ m := by omega
        change low ≤ m - a
        omega
      have hm'_U : (m - a) + triC k' ≤ k' * (a - 1) := by
        dsimp [a]
        rcases le_total U (m - low) with hle | hle
        · rw [min_eq_left hle]
          have h1 : (k' + 1) * U = k' * (U - 1) + k' + U := by
            have hU1 : 1 ≤ U := by omega
            have : k' * U = k' * (U - 1) + k' := by
              conv_lhs => rw [show U = (U - 1) + 1 by omega]
              ring
            linarith
          have htri' : triC (k' + 1) = triC k' + k' := triC_succ k'
          omega
        · rw [min_eq_right hle]
          have hlow_m : low ≤ m := by omega
          have hma : m - (m - low) = low := Nat.sub_sub_self hlow_m
          rw [hma]
          have h2 : k' * L + k' * (k' - 1) ≤ k' * (m - low - 1) := by
            have h3 : L + (k' - 1) ≤ m - low - 1 := by omega
            calc k' * L + k' * (k' - 1) = k' * (L + (k' - 1)) := by ring
              _ ≤ k' * (m - low - 1) := Nat.mul_le_mul_left k' h3
          have htri2 := two_mul_triC k'
          have hlow_eq : low = k' * L + triC k' := rfl
          calc low + triC k' = k' * L + 2 * triC k' := by rw [hlow_eq]; ring
            _ = k' * L + k' * (k' - 1) := by rw [htri2]
            _ ≤ k' * (m - low - 1) := h2
      rcases ih L (a - 1) (m - a) hlen' hm'_L hm'_U with ⟨S', hS'mem, hS'c, hS's⟩
      have ha_not : a ∉ S' := by
        intro hmem
        have := (hS'mem a hmem).2
        omega
      refine ⟨insert a S', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨haL, haU⟩
        · have := hS'mem x hx'
          exact ⟨this.1, by omega⟩
      · rw [Finset.card_insert_of_notMem ha_not, hS'c]
      · rw [Finset.sum_insert ha_not, hS's]
        exact Nat.add_sub_of_le ha_le_m

/-- Sum of `k` distinct natural numbers is at least `triC k`. -/
private lemma sum_ge_triC (T : Finset ℕ) : triC T.card ≤ ∑ x ∈ T, x := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hne : T.Nonempty
    · let m := T.max' hne
      have hmT : m ∈ T := Finset.max'_mem T hne
      let T' := T.erase m
      have hssub : T' ⊂ T := Finset.erase_ssubset hmT
      have hih := ih T' hssub
      have hcard : T.card = T'.card + 1 := (Finset.card_erase_add_one hmT).symm
      have hm_ge : T'.card ≤ m := by
        have hsub : T' ⊆ Finset.range m := by
          intro x hx
          rw [Finset.mem_range]
          have hxT : x ∈ T := Finset.mem_of_mem_erase hx
          have hne_x : x ≠ m := Finset.ne_of_mem_erase hx
          have hle_x : x ≤ m := Finset.le_max' T x hxT
          omega
        calc T'.card ≤ (Finset.range m).card := Finset.card_le_card hsub
          _ = m := Finset.card_range m
      have hsum : ∑ x ∈ T, x = m + ∑ x ∈ T', x := (Finset.add_sum_erase T id hmT).symm
      rw [hcard, triC_succ, hsum]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [triC]

/-- Upper bound on the sum of at most `h` distinct naturals each at most `M`. -/
lemma sum_distinct_le_top (S : Finset ℕ) (h M : ℕ)
    (hSM : ∀ a ∈ S, a ≤ M) (hSc : S.card ≤ h) (hhM : h ≤ M) :
    ∑ a ∈ S, a + triC h ≤ h * M := by
  let T : Finset ℕ := S.image (fun a => M - a)
  have hinj : Set.InjOn (fun a => M - a) (S : Set ℕ) := by
    intro a ha b hb hab
    have haM := hSM a ha
    have hbM := hSM b hb
    dsimp at hab
    omega
  have hTc : T.card = S.card := Finset.card_image_of_injOn hinj
  have hTsum : ∑ y ∈ T, y = ∑ a ∈ S, (M - a) := Finset.sum_image hinj
  have hsum_add : (∑ a ∈ S, a) + ∑ a ∈ S, (M - a) = S.card * M := by
    rw [← Finset.sum_add_distrib]
    have : ∀ a ∈ S, a + (M - a) = M := fun a ha => Nat.add_sub_cancel' (hSM a ha)
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have htri_S : triC S.card ≤ ∑ a ∈ S, (M - a) := by
    rw [← hTsum, ← hTc]
    exact sum_ge_triC T
  -- Show `S.card * M - triC S.card ≤ h * M - triC h` since `S.card ≤ h ≤ M`
  have hmono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
      k₁ * M + triC k₂ ≤ k₂ * M + triC k₁ := by
    intro k₁ k₂ hle hM
    induction hle with
    | refl => exact le_rfl
    | @step k h1k ih =>
      have hkM : k ≤ M := by omega
      have hih := ih hkM
      rw [triC_succ]
      have : (k + 1) * M = k * M + M := by ring
      linarith
  have hstep := hmono S.card h hSc hhM
  linarith

/-! ### Section 4: The Continuous Reduction `phi h : (ℕ → Bool) → (ℕ → Bool)` -/

/-- Scale sequence `n_k = (10 * h^3)^(k + 1)` for the continuous reduction `phi h`. -/
def gapScale (h k : ℕ) : ℕ := (10 * h ^ 3) ^ (k + 1)

/-- Gap interval `I_k = (n_k, h * n_k]`. -/
def inGap (h k n : ℕ) : Prop := gapScale h k < n ∧ n ≤ h * gapScale h k

/-- Bridge block `P_k = (n_k, n_k + triC h] ⊆ I_k`. -/
def inBridge (h k n : ℕ) : Prop := gapScale h k < n ∧ n ≤ gapScale h k + triC h

instance (h k n : ℕ) : Decidable (inGap h k n) := by
  unfold inGap; infer_instance

instance (h k n : ℕ) : Decidable (inBridge h k n) := by
  unfold inBridge; infer_instance

private lemma cube_ge_sq {h : ℕ} (hh : 2 ≤ h) : 2 * h ^ 2 ≤ h ^ 3 := by
  calc 2 * h ^ 2 ≤ h * h ^ 2 := Nat.mul_le_mul_right (h ^ 2) hh
    _ = h ^ 3 := by ring

private lemma cube_ge_eight {h : ℕ} (hh : 2 ≤ h) : 8 ≤ h ^ 3 := by
  have := cube_ge_sq hh
  nlinarith

private lemma ten_cube_gt_h {h : ℕ} (hh : 2 ≤ h) : h < 10 * h ^ 3 := by
  have := cube_ge_sq hh
  nlinarith

lemma gapScale_ge_base {h : ℕ} (hh : 2 ≤ h) (k : ℕ) : 10 * h ^ 3 ≤ gapScale h k := by
  dsimp [gapScale]
  have hbase : 1 ≤ 10 * h ^ 3 := by
    have := cube_ge_eight hh
    omega
  calc 10 * h ^ 3 = (10 * h ^ 3) ^ 1 := (pow_one _).symm
    _ ≤ (10 * h ^ 3) ^ (k + 1) := Nat.pow_le_pow_right hbase (Nat.succ_le_succ (Nat.zero_le k))

lemma gapScale_succ (h k : ℕ) : gapScale h (k + 1) = (10 * h ^ 3) * gapScale h k := by
  dsimp [gapScale]
  rw [pow_succ']

lemma lt_gapScale {h : ℕ} (hh : 2 ≤ h) (k : ℕ) : k < gapScale h k := by
  induction k with
  | zero =>
    have := gapScale_ge_base hh 0
    have := cube_ge_eight hh
    omega
  | succ j ih =>
    rw [gapScale_succ]
    have h80 : 80 ≤ 10 * h ^ 3 := by
      have := cube_ge_eight hh
      omega
    nlinarith

lemma h_mul_gapScale_lt_succ {h : ℕ} (hh : 2 ≤ h) (k : ℕ) :
    h * gapScale h k < gapScale h (k + 1) := by
  rw [gapScale_succ]
  have hpos : 0 < gapScale h k := by
    have := gapScale_ge_base hh k
    have := cube_ge_eight hh
    omega
  exact Nat.mul_lt_mul_of_pos_right (ten_cube_gt_h hh) hpos

lemma gapScale_mono {h : ℕ} (hh : 2 ≤ h) {j k : ℕ} (hjk : j ≤ k) :
    gapScale h j ≤ gapScale h k := by
  dsimp [gapScale]
  have hbase : 1 ≤ 10 * h ^ 3 := by
    have := cube_ge_eight hh
    omega
  exact Nat.pow_le_pow_right hbase (Nat.succ_le_succ hjk)

lemma h_mul_gapScale_le_of_lt {h : ℕ} (hh : 2 ≤ h) {j k : ℕ} (hjk : j < k) :
    h * gapScale h j < gapScale h k := by
  have h1 : h * gapScale h j < gapScale h (j + 1) := h_mul_gapScale_lt_succ hh j
  have h2 : gapScale h (j + 1) ≤ gapScale h k := gapScale_mono hh hjk
  omega

lemma inGap_unique {h : ℕ} (hh : 2 ≤ h) {j k n : ℕ}
    (hj : inGap h j n) (hk : inGap h k n) : j = k := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have := h_mul_gapScale_le_of_lt hh hlt
    exact absurd (lt_of_le_of_lt hj.2 this) (not_lt.mpr (le_of_lt hk.1))
  · rfl
  · have := h_mul_gapScale_le_of_lt hh hgt
    exact absurd (lt_of_le_of_lt hk.2 this) (not_lt.mpr (le_of_lt hj.1))

/-- **Explicit Continuous Reduction $\Phi_h : (\mathbb{N} \to \mathrm{Bool}) \to (\mathbb{N} \to \mathrm{Bool})$:**
Excludes each gap `I_k = (n_k, h * n_k]`, except re-including the bridge `P_k = (n_k, n_k + triC h]`
whenever `x k = false`. Each coordinate `phi h x n` inspects only `k < n`. -/
def phi (h : ℕ) (x : ℕ → Bool) (n : ℕ) : Bool :=
  if ∃ k ∈ Finset.range n, inGap h k n ∧ ¬ (inBridge h k n ∧ x k = false) then
    false
  else
    true

/-- `phi h` is continuous on Cantor space `ℕ → Bool`. -/
theorem phi_continuous (h : ℕ) : Continuous (phi h) := by
  rw [continuous_pi_iff]
  intro n
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨{y : ℕ → Bool | ∀ k ∈ Finset.range n, y k = x k}, ?_, ?_, fun _ _ => rfl⟩
  · intro y hy
    have heq : phi h y n = phi h x n := by
      unfold phi
      congr 1
      apply propext
      constructor
      · rintro ⟨k, hk, hgap, hnb⟩
        exact ⟨k, hk, hgap, by rw [← hy k hk]; exact hnb⟩
      · rintro ⟨k, hk, hgap, hnb⟩
        exact ⟨k, hk, hgap, by rw [hy k hk]; exact hnb⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, heq]
    exact hx
  · have hopen : {y : ℕ → Bool | ∀ k ∈ Finset.range n, y k = x k} =
        ⋂ k ∈ (Finset.range n : Set ℕ), (fun y : ℕ → Bool => y k) ⁻¹' {x k} := by
      ext y; simp
    rw [hopen]
    exact Set.Finite.isOpen_biInter (Finset.finite_toSet (Finset.range n)) fun k _ =>
      (isOpen_discrete ({x k} : Set Bool)).preimage (continuous_apply k)

lemma mem_toSet_phi_iff {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) (n : ℕ) :
    n ∈ toSet (phi h x) ↔ ∀ k : ℕ, inGap h k n → inBridge h k n ∧ x k = false := by
  simp only [toSet, Set.mem_ofPred_eq, phi]
  split_ifs with hex
  · simp only [false_iff]
    intro hall
    rcases hex with ⟨k, _, hgap, hnb⟩
    exact hnb (hall k hgap)
  · simp only [true_iff]
    intro k hgap
    have hkn : k ∈ Finset.range n := Finset.mem_range.mpr (lt_trans (lt_gapScale hh k) hgap.1)
    by_contra hnb
    exact hex ⟨k, hkn, hgap, hnb⟩

/-- Every element in the solid interval `[h * gapScale h k + 1, gapScale h (k + 1)]` lies in
`toSet (phi h x)` for EVERY `x`. -/
lemma solid_interval_subset_phi {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) (k m : ℕ)
    (hmL : h * gapScale h k + 1 ≤ m) (hmU : m ≤ gapScale h (k + 1)) :
    m ∈ toSet (phi h x) := by
  rw [mem_toSet_phi_iff hh]
  intro j ⟨hgap1, hgap2⟩
  rcases le_or_gt j k with hjk | hjk
  · have h1 : gapScale h j ≤ gapScale h k := gapScale_mono hh hjk
    have h2 : h * gapScale h j ≤ h * gapScale h k := Nat.mul_le_mul_left h h1
    omega
  · have h1 : gapScale h (k + 1) ≤ gapScale h j := gapScale_mono hh hjk
    omega

/-- When `x (k + 1) = false`, the extended solid interval
`[h * gapScale h k + 1, gapScale h (k + 1) + triC h]` lies in `toSet (phi h x)`. -/
lemma extended_interval_subset_phi {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) (k m : ℕ)
    (hx : x (k + 1) = false)
    (hmL : h * gapScale h k + 1 ≤ m) (hmU : m ≤ gapScale h (k + 1) + triC h) :
    m ∈ toSet (phi h x) := by
  rw [mem_toSet_phi_iff hh]
  intro j ⟨hgap1, hgap2⟩
  rcases lt_trichotomy j (k + 1) with hlt | rfl | hgt
  · have hle : j ≤ k := Nat.lt_succ_iff.mp hlt
    have h1 : h * gapScale h j ≤ h * gapScale h k := Nat.mul_le_mul_left h (gapScale_mono hh hle)
    omega
  · exact ⟨⟨hgap1, hmU⟩, hx⟩
  · have h1 : gapScale h (k + 2) ≤ gapScale h j := gapScale_mono hh hgt
    have h2 : h * gapScale h (k + 1) < gapScale h (k + 2) := h_mul_gapScale_lt_succ hh (k + 1)
    have h3 : triC h ≤ h ^ 2 := triC_le_sq h
    have h4 : 10 * h ^ 3 ≤ gapScale h (k + 1) := gapScale_ge_base hh (k + 1)
    have hcube : 2 * h ^ 2 ≤ h ^ 3 := cube_ge_sq hh
    have h5 : gapScale h (k + 1) + triC h ≤ h * gapScale h (k + 1) := by nlinarith
    omega

/-- Every `a ∈ toSet (phi h x)` with `a ≤ h * gapScale h k` satisfies `a ≤ gapScale h k + triC h`,
and if `x k = true`, it satisfies `a ≤ gapScale h k`. -/
lemma phi_le_in_gap {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) (k a : ℕ)
    (ha : a ∈ toSet (phi h x)) (ha_le : a ≤ h * gapScale h k) :
    a ≤ gapScale h k + triC h := by
  by_cases hgt : gapScale h k < a
  · exact ((mem_toSet_phi_iff hh x a).mp ha k ⟨hgt, ha_le⟩).1.2
  · omega

lemma phi_le_in_gap_of_true {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) (k a : ℕ)
    (hx : x k = true) (ha : a ∈ toSet (phi h x)) (ha_le : a ≤ h * gapScale h k) :
    a ≤ gapScale h k := by
  by_contra hgt
  push Not at hgt
  have hfalse := ((mem_toSet_phi_iff hh x a).mp ha k ⟨hgt, ha_le⟩).2
  rw [hx] at hfalse
  exact Bool.noConfusion hfalse

/-- `toSet (phi h x)` never has ordinary order `< h` (for any `x`). -/
lemma phi_not_hasOrder_lt {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) {j : ℕ} (hj : j < h) :
    ¬ HasOrder (toSet (phi h x)) j := by
  intro hord
  rw [HasOrder, Filter.eventually_atTop] at hord
  rcases hord with ⟨N₀, hN₀⟩
  let k := N₀
  have hge : N₀ ≤ h * gapScale h k := by
    have := lt_gapScale hh k
    nlinarith
  rcases hN₀ (h * gapScale h k) hge with ⟨S, hSA, hSc, hSs⟩
  have hS_ub : ∀ a ∈ S, a ≤ gapScale h k + triC h := by
    intro a haS
    have ha_le : a ≤ h * gapScale h k := by
      rw [← hSs]
      exact Multiset.le_sum_of_mem haS
    exact phi_le_in_gap hh x k a (hSA a haS) ha_le
  have hsum_le : S.sum ≤ S.card * (gapScale h k + triC h) := by
    clear hSs hSc hSA
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      have ha := hS_ub a (Multiset.mem_cons_self a s)
      have hs := ih (fun b hb => hS_ub b (Multiset.mem_cons_of_mem hb))
      omega
  have hcard_le : S.card ≤ h - 1 := by omega
  have h1 : S.sum ≤ (h - 1) * (gapScale h k + triC h) :=
    le_trans hsum_le (Nat.mul_le_mul_right _ hcard_le)
  have htri : triC h ≤ h ^ 2 := triC_le_sq h
  have hsc : 10 * h ^ 3 ≤ gapScale h k := gapScale_ge_base hh k
  have h2 : (h - 1) * (gapScale h k + triC h) < h * gapScale h k := by
    have hmul : (h - 1) * gapScale h k + gapScale h k = h * gapScale h k := by
      cases h with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    have h3 : (h - 1) * triC h < gapScale h k := by nlinarith
    have h4 : (h - 1) * (gapScale h k + triC h) = (h - 1) * gapScale h k + (h - 1) * triC h := by
      ring
    omega
  omega

/-- For EVERY finite set `F`, `toSet (phi h x) \ F` still has ordinary order `≤ h`. -/
lemma phi_hasOrder_sdiff_finite {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) (F : Set ℕ) (hF : F.Finite) :
    HasOrder (toSet (phi h x) \ F) h := by
  classical
  let Ffin : Finset ℕ := hF.toFinset
  let B : ℕ := Ffin.sup id
  have hnotF : ∀ m : ℕ, B < m → m ∉ F := by
    intro m hm hmem
    have hle : m ≤ B := Finset.le_sup (f := id) (hF.mem_toFinset.mpr hmem)
    omega
  -- Choose threshold k₀ so that h * gapScale h k₀ > B
  let k₀ : ℕ := B + 1
  rw [HasOrder, Filter.eventually_atTop]
  refine ⟨h * gapScale h k₀ + 1, fun m hm => ?_⟩
  have hm_notF : m ∉ F := by
    apply hnotF
    have h0 : B < k₀ := Nat.lt_succ_self B
    have h1 : k₀ < gapScale h k₀ := lt_gapScale hh k₀
    have h2 : gapScale h k₀ ≤ h * gapScale h k₀ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  by_cases hm_in : m ∈ toSet (phi h x)
  · refine ⟨{m}, ?_, by simp; omega, by simp⟩
    intro a ha
    simp only [Multiset.mem_singleton] at ha
    subst ha
    exact ⟨hm_in, hm_notF⟩
  · -- m ∉ toSet (phi h x), so m lies in some gap I_k with k ≥ k₀ + 1
    have hex_gap : ∃ k : ℕ, inGap h k m := by
      by_contra hno
      push Not at hno
      exact hm_in ((mem_toSet_phi_iff hh x m).mpr fun k hgap => absurd hgap (hno k))
    rcases hex_gap with ⟨k, hgap1, hgap2⟩
    have hk_gt : k₀ < k := by
      by_contra hle
      push Not at hle
      have h1 : h * gapScale h k ≤ h * gapScale h k₀ :=
        Nat.mul_le_mul_left h (gapScale_mono hh hle)
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj_ge : k₀ ≤ j := by omega
    let L : ℕ := h * gapScale h j + 1
    let U : ℕ := gapScale h (j + 1)
    have hLU : L ≤ U := by
      have := h_mul_gapScale_lt_succ hh j
      omega
    have hmL : h * L ≤ m := by
      have hsc : gapScale h (j + 1) = (10 * h ^ 3) * gapScale h j := gapScale_succ h j
      have h1 : h * L = h ^ 2 * gapScale h j + h := by dsimp [L]; ring
      have h2 : h ≤ gapScale h j := by
        have := gapScale_ge_base hh j
        have := ten_cube_gt_h hh
        omega
      have h3 : (h ^ 2 + 1) * gapScale h j ≤ (10 * h ^ 3) * gapScale h j := by
        apply Nat.mul_le_mul_right
        have := cube_ge_sq hh
        nlinarith
      have h4 : h * L ≤ U := by
        dsimp only [U]
        rw [hsc]
        linarith
      exact le_trans h4 (le_of_lt hgap1)
    have hmU : m ≤ h * U := hgap2
    rcases interval_ord_sumset hLU h (by omega) m hmL hmU with ⟨S, hSmem, hSc, hSs⟩
    refine ⟨S, ?_, by omega, hSs⟩
    intro a haS
    have ha := hSmem a haS
    refine ⟨solid_interval_subset_phi hh x j a ha.1 ha.2, hnotF a ?_⟩
    have h0 : B < k₀ := Nat.lt_succ_self B
    have h1 : gapScale h k₀ ≤ gapScale h j := gapScale_mono hh hj_ge
    have h2 : k₀ < gapScale h k₀ := lt_gapScale hh k₀
    have h3 : gapScale h j ≤ h * gapScale h j := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : h * gapScale h j + 1 ≤ a := ha.1
    omega

/-- **Uniform Deletion-Stability of `phi h x`:**
For every `h ≥ 2`, every `x : ℕ → Bool`, and every finite set `F`, `toSet (phi h x) \ F` has exact
ordinary order `h`. -/
theorem phi_basisOrder_sdiff_finite {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool)
    (F : Set ℕ) (hF : F.Finite) :
    basisOrder (toSet (phi h x) \ F) = (h : ℕ∞) := by
  refine basisOrder_eq_of_minimal (phi_hasOrder_sdiff_finite hh x F hF) fun j hj hord => ?_
  have hmono : HasOrder (toSet (phi h x)) j :=
    hord.mono fun m ⟨S, hS, hSc, hSs⟩ => ⟨S, fun a ha => (hS a ha).1, hSc, hSs⟩
  exact phi_not_hasOrder_lt hh x hj hmono

/-- For every `h ≥ 2` and every `x : ℕ → Bool`, `toSet (phi h x)` has exact ordinary order `h`. -/
theorem phi_basisOrder {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) :
    basisOrder (toSet (phi h x)) = (h : ℕ∞) := by
  have := phi_basisOrder_sdiff_finite hh x ∅ Set.finite_empty
  rwa [Set.sdiff_empty] at this

/-- For every `h ≥ 2` and every `x : ℕ → Bool`, `toSet (phi h x)` has restricted order `≤ h + 1`. -/
theorem phi_hasRestrictedOrder_succ {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) :
    HasRestrictedOrder (toSet (phi h x)) (h + 1) := by
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨h * gapScale h 0 + 1, fun m hm => ?_⟩
  by_cases hm_in : m ∈ toSet (phi h x)
  · refine ⟨{m}, ?_, by simp, by simp⟩
    intro a ha
    simp only [Finset.mem_singleton] at ha
    subst ha; exact hm_in
  · have hex_gap : ∃ k : ℕ, inGap h k m := by
      by_contra hno
      push Not at hno
      exact hm_in ((mem_toSet_phi_iff hh x m).mpr fun k hgap => absurd hgap (hno k))
    rcases hex_gap with ⟨k, hgap1, hgap2⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    let L : ℕ := h * gapScale h j + 1
    let U : ℕ := gapScale h (j + 1)
    have hsc : U = (10 * h ^ 3) * gapScale h j := gapScale_succ h j
    have hbase : 10 * h ^ 3 ≤ gapScale h j := gapScale_ge_base hh j
    have hcube : 2 * h ^ 2 ≤ h ^ 3 := cube_ge_sq hh
    have htri : triC (h + 1) ≤ (h + 1) ^ 2 := triC_le_sq (h + 1)
    have hlen : L + (h + 1) ≤ U + 1 := by
      have h1 : h + 1 ≤ gapScale h j := by nlinarith
      have h2 : (h + 1) * gapScale h j ≤ (10 * h ^ 3) * gapScale h j :=
        Nat.mul_le_mul_right _ (by nlinarith)
      dsimp only [L]
      rw [hsc]
      linarith
    have hmL : (h + 1) * L + triC (h + 1) ≤ m := by
      have h1 : (h + 1) * L = (h + 1) * h * gapScale h j + (h + 1) := by dsimp [L]; ring
      have h2 : (h + 1) + triC (h + 1) ≤ gapScale h j := by nlinarith
      have h3 : ((h + 1) * h + 1) * gapScale h j ≤ (10 * h ^ 3) * gapScale h j :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have h4 : (h + 1) * L + triC (h + 1) ≤ U := by
        rw [hsc]
        linarith
      exact le_trans h4 (le_of_lt hgap1)
    have hmU : m + triC (h + 1) ≤ (h + 1) * U := by
      have hUge : 10 * h ^ 3 ≤ U := gapScale_ge_base hh (j + 1)
      have h1 : triC (h + 1) ≤ U := by nlinarith
      have h2 : h * U + triC (h + 1) ≤ (h + 1) * U := by
        have : (h + 1) * U = h * U + U := by ring
        omega
      exact le_trans (Nat.add_le_add_right hgap2 _) h2
    rcases interval_res_sumset (h + 1) L U m hlen hmL hmU with ⟨S, hSmem, hSc, hSs⟩
    exact ⟨S, fun a ha => solid_interval_subset_phi hh x j a (hSmem a ha).1 (hSmem a ha).2,
      by omega, hSs⟩

/-- Every residue class modulo every `q > 0` occurs infinitely often in `toSet (phi h x)`. -/
theorem phi_every_residue_infinitely_often {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool)
    (q : ℕ) (hq : 0 < q) (r : ℕ) :
    {n ∈ toSet (phi h x) | n % q = r % q}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  let k : ℕ := M + q
  let L : ℕ := h * gapScale h k + 1
  let U : ℕ := gapScale h (k + 1)
  let m : ℕ := (L / q + 1) * q + r % q
  have hm_ge_L : L ≤ m := by
    have h1 : L < (L / q + 1) * q := by
      have := Nat.div_add_mod L q
      have := Nat.mod_lt L hq
      nlinarith
    omega
  have hm_le_U : m ≤ U := by
    have h1 : (L / q + 1) * q ≤ L + q := by
      have := Nat.div_mul_le_self L q
      have : (L / q + 1) * q = L / q * q + q := by ring
      omega
    have h2 : r % q < q := Nat.mod_lt r hq
    have hsc : U = (10 * h ^ 3) * gapScale h k := gapScale_succ h k
    have hkq : q ≤ k := by omega
    have hklt : k < gapScale h k := lt_gapScale hh k
    have hcube : 2 * h ^ 2 ≤ h ^ 3 := cube_ge_sq hh
    have hmul : (h + 3) * gapScale h k ≤ (10 * h ^ 3) * gapScale h k :=
      Nat.mul_le_mul_right _ (by nlinarith)
    have hpos : 1 ≤ gapScale h k := by
      have := gapScale_ge_base hh k
      have := cube_ge_eight hh
      omega
    have hsum_step : (h + 3) * gapScale h k = h * gapScale h k + 3 * gapScale h k := by ring
    dsimp only [m, L] at *
    linarith
  have hm_mod : m % q = r % q := by
    dsimp [m]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_mod]
  have hm_gt : M < m := by
    have h0 : M ≤ k := Nat.le_add_right M q
    have hklt : k < gapScale h k := lt_gapScale hh k
    have hle : gapScale h k ≤ h * gapScale h k := Nat.le_mul_of_pos_left _ (by omega)
    have h1 : h * gapScale h k + 1 ≤ m := hm_ge_L
    omega
  exact ⟨m, ⟨solid_interval_subset_phi hh x k m hm_ge_L hm_le_U, hm_mod⟩, hm_gt⟩

/-- **Exact Reduction of `Fin` (`phi_eq_order_iff_fin`):**
For every `h ≥ 2` and every `x : ℕ → Bool`,
`restrictedOrder (toSet (phi h x)) = basisOrder (toSet (phi h x))` if and only if
`{k : ℕ | x k = true}` is finite. -/
theorem phi_eq_order_iff_fin {h : ℕ} (hh : 2 ≤ h) (x : ℕ → Bool) :
    restrictedOrder (toSet (phi h x)) = basisOrder (toSet (phi h x)) ↔
      {k : ℕ | x k = true}.Finite := by
  rw [phi_basisOrder hh x]
  constructor
  · -- (→) If restrictedOrder = h, then only finitely many k can have x k = true
    intro hreq
    have hres : HasRestrictedOrder (toSet (phi h x)) h :=
      hasRestrictedOrder_of_restrictedOrder_eq hreq
    rw [HasRestrictedOrder, Filter.eventually_atTop] at hres
    rcases hres with ⟨N₀, hN₀⟩
    refine Set.Finite.subset (Set.finite_lt_nat N₀) ?_
    intro k hk
    change k < N₀
    by_contra hge
    push Not at hge
    have hge_m : N₀ ≤ h * gapScale h k := by
      have := lt_gapScale hh k
      nlinarith
    rcases hN₀ (h * gapScale h k) hge_m with ⟨S, hSA, hSc, hSs⟩
    have hS_le : ∀ a ∈ S, a ≤ gapScale h k := by
      intro a haS
      have ha_le : a ≤ h * gapScale h k := by
        rw [← hSs]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) haS
      exact phi_le_in_gap_of_true hh x k a hk (hSA a haS) ha_le
    have hh_le_sc : h ≤ gapScale h k := by
      have := gapScale_ge_base hh k
      have := ten_cube_gt_h hh
      omega
    have hbound := sum_distinct_le_top S h (gapScale h k) hS_le hSc hh_le_sc
    have htri_pos : 1 ≤ triC h := by
      have h2 := two_mul_triC h
      have : 2 ≤ h * (h - 1) := by
        cases h with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ p => simp only [Nat.add_sub_cancel]; nlinarith
      omega
    omega
  · -- (←) If {k | x k = true} is finite, then for all large k we have x k = false,
    -- so the extended interval [h * n_{k-1} + 1, n_k + triC h] covers I_k by h distinct elements.
    intro hfin
    have hres : HasRestrictedOrder (toSet (phi h x)) h := by
      classical
      let K : ℕ := hfin.toFinset.sup id
      have hx_false : ∀ k : ℕ, K < k → x k = false := by
        intro k hk
        cases hxk : x k with
        | false => rfl
        | true =>
          have hle : k ≤ K := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hxk)
          omega
      rw [HasRestrictedOrder, Filter.eventually_atTop]
      refine ⟨h * gapScale h K + 1, fun m hm => ?_⟩
      by_cases hm_in : m ∈ toSet (phi h x)
      · refine ⟨{m}, ?_, by simp; omega, by simp⟩
        intro a ha
        simp only [Finset.mem_singleton] at ha
        subst ha; exact hm_in
      · have hex_gap : ∃ k : ℕ, inGap h k m := by
          by_contra hno
          push Not at hno
          exact hm_in ((mem_toSet_phi_iff hh x m).mpr fun k hgap => absurd hgap (hno k))
        rcases hex_gap with ⟨k, hgap1, hgap2⟩
        have hk_gt : K < k := by
          by_contra hle
          push Not at hle
          have h1 : h * gapScale h k ≤ h * gapScale h K :=
            Nat.mul_le_mul_left h (gapScale_mono hh hle)
          omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hxj : x (j + 1) = false := hx_false (j + 1) hk_gt
        let L : ℕ := h * gapScale h j + 1
        let U : ℕ := gapScale h (j + 1) + triC h
        have hsc : gapScale h (j + 1) = (10 * h ^ 3) * gapScale h j := gapScale_succ h j
        have hbase : 10 * h ^ 3 ≤ gapScale h j := gapScale_ge_base hh j
        have hcube : 2 * h ^ 2 ≤ h ^ 3 := cube_ge_sq hh
        have htri : triC h ≤ h ^ 2 := triC_le_sq h
        have hlen : L + h ≤ U + 1 := by
          have h1 : h ≤ gapScale h j := by
            have := ten_cube_gt_h hh
            omega
          have h2 : (h + 1) * gapScale h j ≤ (10 * h ^ 3) * gapScale h j :=
            Nat.mul_le_mul_right _ (by nlinarith)
          dsimp only [L, U]
          rw [hsc]
          linarith
        have hmL : h * L + triC h ≤ m := by
          have h1 : h * L = h ^ 2 * gapScale h j + h := by dsimp [L]; ring
          have h2 : h + triC h ≤ gapScale h j := by nlinarith
          have h3 : (h ^ 2 + 1) * gapScale h j ≤ (10 * h ^ 3) * gapScale h j :=
            Nat.mul_le_mul_right _ (by nlinarith)
          have h4 : h * L + triC h ≤ gapScale h (j + 1) := by
            rw [hsc]
            linarith
          exact le_trans h4 (le_of_lt hgap1)
        have hmU : m + triC h ≤ h * U := by
          have h1 : h * U = h * gapScale h (j + 1) + h * triC h := by dsimp [U]; ring
          have h2 : triC h ≤ h * triC h := Nat.le_mul_of_pos_left _ (by omega)
          omega
        rcases interval_res_sumset h L U m hlen hmL hmU with ⟨S, hSmem, hSc, hSs⟩
        exact ⟨S,
          fun a ha => extended_interval_subset_phi hh x j a hxj (hSmem a ha).1 (hSmem a ha).2,
          by omega, hSs⟩
    apply le_antisymm
    · exact iInf₂_le h hres
    · rw [← phi_basisOrder hh x]
      exact basisOrder_le_restrictedOrder _

/-! ### Section 5: Baire Category Proof that `Fin` (and Hence Part 3) Is Not $G_\delta$ -/

/-- `Fin = {x : ℕ → Bool | {k | x k = true}.Finite}` is dense in Cantor space `ℕ → Bool`. -/
private lemma dense_fin_cantor : Dense {x : ℕ → Bool | {k : ℕ | x k = true}.Finite} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rw [isOpen_pi_iff] at hU
  rcases hU x hxU with ⟨I, u, hu, hsub⟩
  let y : ℕ → Bool := fun k => if k ∈ I then x k else false
  have hyU : y ∈ U := by
    apply hsub
    intro k hk
    have hkI : k ∈ I := Finset.mem_coe.mp hk
    simp only [y, hkI, ↓reduceIte]
    exact (hu k hkI).2
  have hyFin : {k : ℕ | y k = true}.Finite := by
    refine Set.Finite.subset (Finset.finite_toSet I) ?_
    intro k hk
    change k ∈ I
    dsimp [y] at hk
    by_contra hkI
    simp only [hkI, ↓reduceIte] at hk
    exact Bool.noConfusion hk
  exact ⟨y, hyU, hyFin⟩

/-- For each `N : ℕ`, `{x : ℕ → Bool | ∃ k ≥ N, x k = true}` is open and dense in `ℕ → Bool`. -/
private lemma isOpen_dense_exists_true_ge (N : ℕ) :
    IsOpen {x : ℕ → Bool | ∃ k ≥ N, x k = true} ∧
    Dense {x : ℕ → Bool | ∃ k ≥ N, x k = true} := by
  constructor
  · have heq : {x : ℕ → Bool | ∃ k ≥ N, x k = true} =
        ⋃ k : {k : ℕ // N ≤ k}, (fun x : ℕ → Bool => x k.1) ⁻¹' {true} := by
      ext x
      simp
    rw [heq]
    exact isOpen_iUnion fun k =>
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply k.1)
  · rw [dense_iff_inter_open]
    intro U hU ⟨x, hxU⟩
    rw [isOpen_pi_iff] at hU
    rcases hU x hxU with ⟨I, u, hu, hsub⟩
    let k₀ : ℕ := max N (I.sup id + 1)
    have hk₀_notI : k₀ ∉ I := by
      intro hmem
      have hle : k₀ ≤ I.sup id := Finset.le_sup (f := id) hmem
      have : I.sup id + 1 ≤ k₀ := le_max_right _ _
      omega
    let y : ℕ → Bool := fun k => if k = k₀ then true else x k
    have hyU : y ∈ U := by
      apply hsub
      intro k hk
      have hkI : k ∈ I := Finset.mem_coe.mp hk
      have hne : k ≠ k₀ := fun heq => hk₀_notI (heq ▸ hkI)
      simp only [y, hne, ↓reduceIte]
      exact (hu k hkI).2
    refine ⟨y, hyU, k₀, le_max_left _ _, ?_⟩
    simp [y]

/-- `Fin = {x : ℕ → Bool | {k | x k = true}.Finite}` is **not** a $G_\delta$ set in Cantor space
`ℕ → Bool` (by Baire Category). -/
theorem not_isGδ_fin_cantor : ¬ IsGδ {x : ℕ → Bool | {k : ℕ | x k = true}.Finite} := by
  intro hGδ
  have hInf_eq : {x : ℕ → Bool | {k : ℕ | x k = true}.Infinite} =
      ⋂ N : ℕ, {x : ℕ → Bool | ∃ k ≥ N, x k = true} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.infinite_iff_exists_gt]
    constructor
    · intro h N
      rcases h N with ⟨k, hk, hgt⟩
      exact ⟨k, le_of_lt hgt, hk⟩
    · intro h N
      rcases h (N + 1) with ⟨k, hge, hk⟩
      exact ⟨k, hk, by omega⟩
  have hInf_Gδ : IsGδ {x : ℕ → Bool | {k : ℕ | x k = true}.Infinite} := by
    rw [hInf_eq]
    exact IsGδ.iInter_of_isOpen fun N => (isOpen_dense_exists_true_ge N).1
  have hInf_dense : Dense {x : ℕ → Bool | {k : ℕ | x k = true}.Infinite} := by
    rw [hInf_eq]
    exact dense_iInter_of_isOpen (fun N => (isOpen_dense_exists_true_ge N).1)
      (fun N => (isOpen_dense_exists_true_ge N).2)
  have hInter_dense : Dense ({x : ℕ → Bool | {k : ℕ | x k = true}.Finite} ∩
      {x : ℕ → Bool | {k : ℕ | x k = true}.Infinite}) :=
    dense_fin_cantor.inter_of_Gδ hGδ hInf_Gδ hInf_dense
  have hempty : ({x : ℕ → Bool | {k : ℕ | x k = true}.Finite} ∩
      {x : ℕ → Bool | {k : ℕ | x k = true}.Infinite}) = ∅ := by
    ext x
    exact ⟨fun ⟨hfin, hinf⟩ => hinf hfin, False.elim⟩
  rw [hempty] at hInter_dense
  have hne : (∅ : Set (ℕ → Bool)).Nonempty := hInter_dense.nonempty
  exact Set.not_nonempty_empty hne

/-- **Theorem 3A — No-$\mathbf{\Pi^0_2}$-Characterization Obstruction for Part 3:**
For every `h ≥ 2`, inside the subspace `{x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)}` of
asymptotic bases of exact order `h`, the Part 3 equality locus
`{A | restrictedOrder (toSet A.1) = basisOrder (toSet A.1)}` is **not** a $G_\delta$
($\mathbf{\Pi^0_2}$) set. -/
theorem eq_order_not_isGδ (h : ℕ) (hh : 2 ≤ h) :
    ¬ IsGδ {A : {x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)} |
      restrictedOrder (toSet A.1) = basisOrder (toSet A.1)} := by
  intro hGδ
  let ψ : (ℕ → Bool) → {x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)} :=
    fun x => ⟨phi h x, phi_basisOrder hh x⟩
  have hψ_cont : Continuous ψ := (phi_continuous h).subtype_mk (phi_basisOrder hh)
  have hpre : IsGδ (ψ ⁻¹' {A : {x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)} |
      restrictedOrder (toSet A.1) = basisOrder (toSet A.1)}) :=
    hGδ.preimage hψ_cont
  have hpre_eq : ψ ⁻¹' {A : {x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)} |
      restrictedOrder (toSet A.1) = basisOrder (toSet A.1)} =
      {x : ℕ → Bool | {k : ℕ | x k = true}.Finite} := by
    ext x
    exact phi_eq_order_iff_fin hh x
  rw [hpre_eq] at hpre
  exact not_isGδ_fin_cantor hpre

/-- **Theorem 3A (Packaged Continuous `Fin`-Reduction):**
For every `h ≥ 2`, there exists a continuous map `Φ : (ℕ → Bool) → (ℕ → Bool)` into uniformly
deletion-stable, modularly-complete asymptotic bases of exact ordinary order `h` (with restricted
order `≤ h + 1`) that continuously reduces `Fin = {x | {k | x k = true}.Finite}` to Part 3
(`restrictedOrder = basisOrder`). -/
theorem eq_order_continuous_fin_reduction (h : ℕ) (hh : 2 ≤ h) :
    ∃ Φ : (ℕ → Bool) → (ℕ → Bool),
      Continuous Φ ∧
      (∀ x : ℕ → Bool, ∀ F : Set ℕ, F.Finite → basisOrder (toSet (Φ x) \ F) = (h : ℕ∞)) ∧
      (∀ x : ℕ → Bool, HasRestrictedOrder (toSet (Φ x)) (h + 1)) ∧
      (∀ x : ℕ → Bool, ∀ q : ℕ, 0 < q → ∀ r : ℕ, {n ∈ toSet (Φ x) | n % q = r % q}.Infinite) ∧
      (∀ x : ℕ → Bool,
        restrictedOrder (toSet (Φ x)) = basisOrder (toSet (Φ x)) ↔ {k : ℕ | x k = true}.Finite) :=
  ⟨phi h,
   phi_continuous h,
   fun x F hF => phi_basisOrder_sdiff_finite hh x F hF,
   fun x => phi_hasRestrictedOrder_succ hh x,
   fun x q hq r => phi_every_residue_infinitely_often hh x q hq r,
   fun x => phi_eq_order_iff_fin hh x⟩

/-! ### Section 6: Theorem 3B — Exact `h = 2` 3-AP Midpoint Characterization -/

/-- **Theorem 3B — Exact `h = 2` 3-AP Midpoint Characterization:**
For any asymptotic basis `A ⊆ ℕ` of exact ordinary order `2`, `restrictedOrder A = basisOrder A`
if and only if every sufficiently large element `a ∈ A` either satisfies `2 * a ∈ A` or is the
midpoint of a nontrivial 3-term arithmetic progression `(b, a, c)` in `A`. -/
theorem eq_order_two_iff_double_or_three_ap (A : Set ℕ) (hA : basisOrder A = 2) :
    restrictedOrder A = basisOrder A ↔
      ∀ᶠ a in atTop, a ∈ A →
        2 * a ∈ A ∨ ∃ b ∈ A, ∃ c ∈ A, b < c ∧ b + c = 2 * a := by
  have hord2 : HasOrder A 2 := hasOrder_of_basisOrder_eq (by exact_mod_cast hA)
  constructor
  · intro heq
    have hres2 : HasRestrictedOrder A 2 :=
      hasRestrictedOrder_of_restrictedOrder_eq (by rw [heq]; exact_mod_cast hA)
    rw [HasRestrictedOrder, Filter.eventually_atTop] at hres2
    rcases hres2 with ⟨N₀, hN₀⟩
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ 1, fun a ha _ => ?_⟩
    have h2a_ge : N₀ ≤ 2 * a := by
      have := le_trans (le_max_left N₀ 1) ha
      omega
    have h2a_pos : 1 ≤ 2 * a := by
      have := le_trans (le_max_right N₀ 1) ha
      omega
    rcases hN₀ (2 * a) h2a_ge with ⟨S, hSA, hSc, hSs⟩
    have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcard_cases with h0 | h1 | h2
    · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
      subst hSe; simp at hSs; omega
    · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
      simp only [Finset.sum_singleton] at hSs
      rw [← hSs]
      exact Or.inl (hSA x (by simp))
    · rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, rfl⟩
      rw [Finset.sum_pair hxy] at hSs
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact Or.inr ⟨x, hSA x (by simp), y, hSA y (by simp), hlt, hSs⟩
      · exact Or.inr ⟨y, hSA y (by simp), x, hSA x (by simp), hgt, by omega⟩
  · intro hap
    rw [HasOrder, Filter.eventually_atTop] at hord2
    rcases hord2 with ⟨N₁, hN₁⟩
    rw [Filter.eventually_atTop] at hap
    rcases hap with ⟨N₂, hN₂⟩
    have hres2 : HasRestrictedOrder A 2 := by
      rw [HasRestrictedOrder, Filter.eventually_atTop]
      refine ⟨max N₁ (2 * N₂ + 1), fun m hm => ?_⟩
      have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
      have hm2 : 2 * N₂ + 1 ≤ m := le_trans (le_max_right _ _) hm
      rcases hN₁ m hm1 with ⟨T, hTA, hTc, hTs⟩
      have hcard_cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
      rcases hcard_cases with h0 | h1 | h2
      · have hTe : T = 0 := Multiset.card_eq_zero.mp h0
        subst hTe; simp at hTs; omega
      · rcases Multiset.card_eq_one.mp h1 with ⟨x, rfl⟩
        simp only [Multiset.sum_singleton] at hTs
        subst hTs
        exact ⟨{x}, fun y hy => by simp only [Finset.mem_singleton] at hy; rw [hy]; exact hTA x (by simp),
          by simp, by simp⟩
      · rcases Multiset.card_eq_two.mp h2 with ⟨x, y, rfl⟩
        simp only [Multiset.sum_pair] at hTs
        by_cases hxy : x = y
        · subst hxy
          have hx_ge : N₂ ≤ x := by omega
          have hxA : x ∈ A := hTA x (by simp)
          rcases hN₂ x hx_ge hxA with h2xA | ⟨b, hbA, c, hcA, hbc, hsum⟩
          · refine ⟨{2 * x}, fun z hz => ?_, by simp, by simp; omega⟩
            simp only [Finset.mem_singleton] at hz; rw [hz]; exact h2xA
          · refine ⟨{b, c}, fun z hz => ?_, ?_, ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hbA
              · exact hcA
            · rw [Finset.card_pair (ne_of_lt hbc)]
            · rw [Finset.sum_pair (ne_of_lt hbc)]; omega
        · refine ⟨{x, y}, fun z hz => ?_, ?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzx | hzy
            · rw [hzx]; exact hTA x (by simp)
            · rw [hzy]; exact hTA y (by simp)
          · rw [Finset.card_pair hxy]
          · rw [Finset.sum_pair hxy]; exact hTs
    apply le_antisymm
    · rw [hA]
      exact iInf₂_le 2 hres2
    · exact basisOrder_le_restrictedOrder A

end Erdos338
