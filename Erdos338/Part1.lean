module

public import Erdos338.MainCore
public import Erdos338.InfiniteKneser


/-!
# Erdős Problem #338 — Part 1 (Local-to-Global Characterization & Finite-Deletion Theorems)

This module formalizes all three remaining open Part 1 theorems of
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/338.lean` on top of our
already-verified `Erdos338.MainCore` and `Erdos338.InfiniteKneser` engine:

1. **`Erdos338.erdos_338`** (with `Erdos338.erdos_338.answer`):
   An asymptotic basis `A ⊆ ℕ` has a finite restricted order if and only if `A` is *locally
   complete*: for every `q > 0` and every `r : ℕ`, there exists a finite subset `S ⊆ A`
   whose sum is congruent to `r` modulo `q` (Chen–Yang–Zhao, `arXiv:2611.33191`, Theorem 2).
   In fact we prove the quantitative strengthening: if `HasOrder A h` and `erdos_338.answer A`,
   then `HasRestrictedOrder A (f_erdos338 h)` uniformly in `A`.
2. **`Erdos338.erdos_338.variants.basis_after_finite_removal`**:
   If `A \ F` is an asymptotic basis for every finite set `F`, then `A` has a finite restricted
   order (Chen–Yang–Zhao, `arXiv:2611.33191`, Theorem 1).
3. **`Erdos338.erdos_338.variants.same_order_after_finite_removal`**:
   Corollary when every `A \ F` has the same exact order `h`.
-/

@[expose] public section


namespace Erdos338

open Filter
open scoped BigOperators Pointwise

/-- **Local completeness (`erdos_338.answer`):**
For every positive integer `q` and every `r : ℕ`, there exists a finite subset `S ⊆ A`
(distinct elements) whose sum is congruent to `r` modulo `q`. -/
def erdos_338.answer (A : Set ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ r : ℕ, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ (∑ x ∈ S, x) % q = r % q

/-- Lifting a `Fin a`-indexed sequence of infinite residue classes modulo `g` to a `Finset`
of distinct elements of `A'` disjoint from a given `Finset` `F`. -/
private lemma distinct_lift_of_infinite {g : ℕ} [NeZero g] {A' : Set ℕ}
    {S : Finset (ZMod g)}
    (hS : ∀ r ∈ S, {x ∈ A' | (x : ZMod g) = r}.Infinite) :
    ∀ (a : ℕ) (s : Fin a → ZMod g) (F : Finset ℕ),
      (∀ i, s i ∈ S) →
      ∃ Y : Finset ℕ,
        (∀ x ∈ Y, x ∈ A') ∧
        Disjoint Y F ∧
        Y.card = a ∧
        ((∑ x ∈ Y, x : ℕ) : ZMod g) = ∑ i : Fin a, s i := by
  intro a
  induction a with
  | zero =>
    intro s F _
    exact ⟨∅, by simp, Finset.disjoint_empty_left F, by simp, by simp⟩
  | succ k ih =>
    intro s F hs
    let s' : Fin k → ZMod g := fun i => s i.succ
    rcases ih s' F (fun i => hs i.succ) with ⟨Y', hY'A', hdisj', hcard', hsum'⟩
    have hinf : {x ∈ A' | (x : ZMod g) = s 0}.Infinite := hS (s 0) (hs 0)
    have hdiff : ({x ∈ A' | (x : ZMod g) = s 0} \ ((Y' ∪ F : Finset ℕ) : Set ℕ)).Infinite :=
      hinf.sdiff (Finset.finite_toSet (Y' ∪ F))
    rcases hdiff.nonempty with ⟨y, ⟨⟨hyA', hyMod⟩, hyNot⟩⟩
    have hyNotY' : y ∉ Y' := fun h => hyNot (Finset.mem_coe.mpr (Finset.mem_union_left F h))
    have hyNotF : y ∉ F := fun h => hyNot (Finset.mem_coe.mpr (Finset.mem_union_right Y' h))
    refine ⟨insert y Y', ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hyA'
      · exact hY'A' x hx'
    · exact Finset.disjoint_insert_left.mpr ⟨hyNotF, hdisj'⟩
    · rw [Finset.card_insert_of_notMem hyNotY', hcard']
    · rw [Finset.sum_insert hyNotY', Nat.cast_add, hyMod, hsum', Fin.sum_univ_succ]

/-- Removing `0` from `A` preserves local completeness (`erdos_338.answer`). -/
lemma locally_complete_diff_zero {A : Set ℕ} (hlc : erdos_338.answer A) :
    erdos_338.answer (A \ {0}) := by
  intro q hq r
  rcases hlc q hq r with ⟨S, hSA, hSmod⟩
  refine ⟨S.erase 0, ?_, ?_⟩
  · intro x hx
    exact ⟨hSA x (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩
  · by_cases h0 : (0 : ℕ) ∈ S
    · have hsum : ∑ x ∈ S.erase 0, x = ∑ x ∈ S, x := by
        have h1 := Finset.add_sum_erase S (fun x => x) h0
        omega
      rw [hsum]
      exact hSmod
    · rw [Finset.erase_eq_of_notMem h0]
      exact hSmod

/-- Necessity: any set with a finite restricted order is locally complete. -/
lemma locally_complete_of_hasRestrictedOrder {A : Set ℕ} (hres : ∃ t, HasRestrictedOrder A t) :
    erdos_338.answer A := by
  rcases hres with ⟨t, ht⟩
  rw [HasRestrictedOrder, Filter.eventually_atTop] at ht
  rcases ht with ⟨N₀, hN₀⟩
  intro q hq r
  let m : ℕ := (N₀ / q + 1) * q + r % q
  have hm_ge : N₀ ≤ m := by
    have h1 : N₀ < (N₀ / q + 1) * q := by
      have := Nat.div_add_mod N₀ q
      have := Nat.mod_lt N₀ hq
      nlinarith
    omega
  have hm_mod : m % q = r % q := by
    dsimp [m]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_mod]
  rcases hN₀ m hm_ge with ⟨S, hSA, _, hSs⟩
  exact ⟨S, hSA, by rw [hSs, hm_mod]⟩

/-- **Quantitative Local-to-Global Theorem (Uniform Strengthening of CYZ26 Theorem 2):**
Assuming `KneserInfiniteAP`, if `A` is an asymptotic basis of order at most `h` and is locally
complete (`erdos_338.answer A`), then `A` has restricted order at most `f_erdos338 h`
(depending ONLY on `h`, independent of `A`). -/
theorem hasRestrictedOrder_of_hasOrder_and_locally_complete (hkneser : KneserInfiniteAP)
    (A : Set ℕ) (h : ℕ) (hA : HasOrder A h) (hlc : erdos_338.answer A) :
    HasRestrictedOrder A (f_erdos338 h) := by
  classical
  match h with
  | 0 =>
    exfalso
    rw [HasOrder, Filter.eventually_atTop] at hA
    rcases hA with ⟨N₁, hN₁⟩
    rcases hN₁ (max N₁ 1) (le_max_left _ _) with ⟨T, _, hTc, hTs⟩
    have hT0 : T = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hTc)
    subst hT0
    simp at hTs
    have : 1 ≤ max N₁ 1 := le_max_right _ _
    omega
  | 1 =>
    dsimp [f_erdos338]
    rw [HasOrder, Filter.eventually_atTop] at hA
    rw [HasRestrictedOrder, Filter.eventually_atTop]
    rcases hA with ⟨N₁, hN₁⟩
    refine ⟨max N₁ 1, fun m hm => ?_⟩
    rcases hN₁ m (le_trans (le_max_left _ _) hm) with ⟨T, hTA, hTc, hTs⟩
    have hm_pos : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hT_ne : T ≠ 0 := by
      intro h0; subst h0; simp at hTs; omega
    have hT_card1 : T.card = 1 := by
      have : 0 < T.card := Multiset.card_pos.mpr hT_ne
      omega
    rcases Multiset.card_eq_one.mp hT_card1 with ⟨x, rfl⟩
    simp at hTs
    subst hTs
    exact ⟨{x}, fun y hy => by simp only [Finset.mem_singleton] at hy; rw [hy]; exact hTA x (by simp),
      by simp, by simp⟩
  | h' + 2 =>
    set h := h' + 2
    have hh : 1 ≤ h := by omega
    have hf_eq : f_erdos338 h = K_bound h (H_local h) + H_local h := rfl
    rw [hf_eq]
    let A' : Set ℕ := A \ {0}
    have hA'_ord : HasOrder A' h := hasOrder_diff_zero hA
    have h0_not : (0 : ℕ) ∉ A' := fun hmem => hmem.2 rfl
    have hA'_lc : erdos_338.answer A' := locally_complete_diff_zero hlc
    suffices hgoal : HasRestrictedOrder A' (K_bound h (H_local h) + H_local h) by
      exact hasRestrictedOrder_mono_set Set.sdiff_subset hgoal
    -- Step 1: Uniform arithmetic progression avoiding arbitrary b-element subsets
    rcases uniform_ap_avoiding_F hkneser hh hA'_ord h0_not (H_local h) with
      ⟨g, N₀, a, hg_pos, ha_lt, hAP⟩
    have : NeZero g := ⟨Nat.ne_of_gt hg_pos⟩
    -- Step 2: Partition A' mod g into infinite classes S and finite exceptional set Efin
    let S : Finset (ZMod g) :=
      Finset.univ.filter (fun r => {x ∈ A' | (x : ZMod g) = r}.Infinite)
    let Eset : Set ℕ := {x ∈ A' | (x : ZMod g) ∉ S}
    have hEfin : Eset.Finite := by
      have hsub : Eset ⊆ ⋃ r ∈ (Finset.univ.filter (· ∉ S) : Finset (ZMod g)),
          {x ∈ A' | (x : ZMod g) = r} := by
        intro x hx
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩) ⟨hx.1, rfl⟩
      refine Set.Finite.subset ?_ hsub
      refine Set.Finite.biUnion (Finset.finite_toSet _) (fun r hr => ?_)
      have hrNotS : r ∉ S := (Finset.mem_filter.mp hr).2
      have hnotInf : ¬ {x ∈ A' | (x : ZMod g) = r}.Infinite := by
        intro hinf
        exact hrNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf⟩)
      exact Set.not_infinite.mp hnotInf
    let Efin : Finset ℕ := hEfin.toFinset
    let ι := {x : ℕ // x ∈ Efin}
    let val : ι → ZMod g := fun u => ((u.1 : ℕ) : ZMod g)
    have hE_iff : ∀ x : ℕ, x ∈ Efin ↔ x ∈ A' ∧ (x : ZMod g) ∉ S := fun x => hEfin.mem_toFinset
    -- Ordinary h-cover hypothesis for Lemma 4
    have hcover : ∀ r : ZMod g, ∃ (s : ZMod g) (j : ℕ) (y : Fin j → ZMod g),
        s ∈ S ∧ j ≤ h - 1 ∧
        (∀ i, y i ∈ S ∨ ∃ u : ι, val u = y i) ∧
        s + ∑ i, y i = r := by
      rw [HasOrder, Filter.eventually_atTop] at hA'_ord
      rcases hA'_ord with ⟨N₁, hN₁⟩
      let B₀ : ℕ := Efin.sup id
      intro r
      let m : ℕ := (max N₁ (h * B₀ + 1) / g + 1) * g + r.val
      have hm_ge1 : N₁ ≤ m := by
        have h1 : max N₁ (h * B₀ + 1) < (max N₁ (h * B₀ + 1) / g + 1) * g := by
          have := Nat.div_add_mod (max N₁ (h * B₀ + 1)) g
          have := Nat.mod_lt (max N₁ (h * B₀ + 1)) hg_pos
          nlinarith
        have h2 : N₁ ≤ max N₁ (h * B₀ + 1) := le_max_left _ _
        omega
      have hm_gtB : h * B₀ < m := by
        have h1 : max N₁ (h * B₀ + 1) < (max N₁ (h * B₀ + 1) / g + 1) * g := by
          have := Nat.div_add_mod (max N₁ (h * B₀ + 1)) g
          have := Nat.mod_lt (max N₁ (h * B₀ + 1)) hg_pos
          nlinarith
        have h2 : h * B₀ + 1 ≤ max N₁ (h * B₀ + 1) := le_max_right _ _
        omega
      have hm_cast : ((m : ℕ) : ZMod g) = r := by
        dsimp [m]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
      rcases hN₁ m hm_ge1 with ⟨T, hTA', hTc, hTs⟩
      have hex_notE : ∃ x₀ ∈ T, x₀ ∉ Efin := by
        by_contra hall
        push Not at hall
        have hTle : ∀ U : Multiset ℕ, (∀ x ∈ U, x ∈ Efin) → U.sum ≤ U.card * B₀ := by
          intro U
          induction U using Multiset.induction_on with
          | empty => intro _; simp
          | cons a u ih =>
            intro hU
            rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
            have ha : a ≤ B₀ := Finset.le_sup (f := id) (hU a (Multiset.mem_cons_self a u))
            have hu : u.sum ≤ u.card * B₀ := ih (fun x hx => hU x (Multiset.mem_cons_of_mem hx))
            omega
        have hle := le_trans (hTle T hall) (Nat.mul_le_mul_right B₀ hTc)
        omega
      rcases hex_notE with ⟨x₀, hx₀T, hx₀notE⟩
      have hx₀S : ((x₀ : ℕ) : ZMod g) ∈ S := by
        by_contra hnotS
        exact hx₀notE ((hE_iff x₀).mpr ⟨hTA' x₀ hx₀T, hnotS⟩)
      let T' : Multiset ℕ := T.erase x₀
      have hcons : x₀ ::ₘ T' = T := Multiset.cons_erase hx₀T
      have hT'c : T'.card ≤ h - 1 := by
        have h1 : (x₀ ::ₘ T').card = T.card := congrArg Multiset.card hcons
        rw [Multiset.card_cons] at h1
        omega
      let L : List ℕ := T'.toList
      have hLcoe : (L : Multiset ℕ) = T' := Multiset.coe_toList T'
      have hLlen : L.length = T'.card := by rw [← Multiset.coe_card, hLcoe]
      have hLsum : L.sum = T'.sum := by rw [← hLcoe, Multiset.sum_coe]
      have hsum_fin_list : ∀ xs : List ℕ, (∑ i : Fin xs.length, xs.get i) = xs.sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs' ih =>
          change ∑ i : Fin (xs'.length + 1), (x :: xs').get i = (x :: xs').sum
          rw [Fin.sum_univ_succ, List.sum_cons, ← ih]
          rfl
      refine ⟨((x₀ : ℕ) : ZMod g), L.length, fun i => ((L.get i : ℕ) : ZMod g),
        hx₀S, by omega, ?_, ?_⟩
      · intro i
        have hmemT' : L.get i ∈ T' := by
          rw [← hLcoe, Multiset.mem_coe]
          exact List.get_mem L i
        have hmemA' : L.get i ∈ A' := hTA' _ (Multiset.mem_of_mem_erase hmemT')
        by_cases hS : ((L.get i : ℕ) : ZMod g) ∈ S
        · exact Or.inl hS
        · exact Or.inr ⟨⟨L.get i, (hE_iff _).mpr ⟨hmemA', hS⟩⟩, rfl⟩
      · have hsum_list : (∑ i : Fin L.length, ((L.get i : ℕ) : ZMod g)) = ((L.sum : ℕ) : ZMod g) := by
          rw [← Nat.cast_sum, hsum_fin_list L]
        rw [hsum_list, hLsum, ← Nat.cast_add]
        have hTsum_eq : x₀ + T'.sum = m := by
          rw [← Multiset.sum_cons, hcons, hTs]
        rw [hTsum_eq, hm_cast]
    -- Generating hypothesis hgen directly from local completeness of A'
    have hgen : ∀ r : ZMod g, ∃ (a : ℕ) (s : Fin a → ZMod g) (U : Finset ι),
        (∀ i, s i ∈ S) ∧ (∑ i, s i) + ∑ u ∈ U, val u = r := by
      intro r
      rcases hA'_lc g hg_pos r.val with ⟨F, hFA', hFmod⟩
      have hF_cast : ((∑ x ∈ F, x : ℕ) : ZMod g) = r := by
        apply ZMod.val_injective
        rw [ZMod.val_natCast, hFmod, Nat.mod_eq_of_lt r.val_lt]
      let FE : Finset ℕ := F.filter (· ∈ Efin)
      let FS : Finset ℕ := F.filter (· ∉ Efin)
      have hdisj : Disjoint FE FS := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : FE ∪ FS = F := Finset.filter_union_filter_not_eq _ F
      let U : Finset ι := Finset.univ.filter (fun u => u.1 ∈ FE)
      have hFE_eq : FE = U.image Subtype.val := by
        ext x
        simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, hx, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact hu
      have hU_sum : ((∑ x ∈ FE, x : ℕ) : ZMod g) = ∑ u ∈ U, val u := by
        rw [hFE_eq, Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h), Nat.cast_sum]
      let eqS : FS ≃ Fin FS.card := FS.equivFin
      let svec : Fin FS.card → ZMod g := fun i => (((eqS.symm i : ℕ)) : ZMod g)
      have hsvec_mem : ∀ i, svec i ∈ S := by
        intro i
        have hmem := (eqS.symm i).property
        have hmemA' := hFA' _ (Finset.mem_filter.mp hmem).1
        have hnotE := (Finset.mem_filter.mp hmem).2
        by_contra hnotS
        exact hnotE ((hE_iff _).mpr ⟨hmemA', hnotS⟩)
      have hsvec_sum : ∑ i : Fin FS.card, svec i = ((∑ x ∈ FS, x : ℕ) : ZMod g) := by
        rw [Nat.cast_sum]
        symm
        rw [← Finset.sum_coe_sort FS (fun x => ((x : ℕ) : ZMod g))]
        exact Fintype.sum_equiv eqS (fun x : FS => ((x : ℕ) : ZMod g)) svec (fun x => by
          dsimp [svec]; rw [Equiv.symm_apply_apply])
      refine ⟨FS.card, svec, U, hsvec_mem, ?_⟩
      rw [hsvec_sum, ← hU_sum, ← Nat.cast_add, add_comm, ← Finset.sum_union hdisj, hunion, hF_cast]
    -- Step 3: Uniform Finite-Group Completeness (Lemma 4)
    have hcomp : grpRes S val (H_local h) = Finset.univ :=
      uniform_finite_group_completeness S val h hh hcover hgen
    -- Step 4: Lift representative finsets of size ≤ H_local h for every residue mod g
    have hS_inf : ∀ r ∈ S, {x ∈ A' | (x : ZMod g) = r}.Infinite :=
      fun r hr => (Finset.mem_filter.mp hr).2
    have hex_Ev : ∀ v : ZMod g, ∃ E : Finset ℕ,
        (∀ x ∈ E, x ∈ A') ∧ E.card ≤ H_local h ∧
        ((∑ x ∈ E, x : ℕ) : ZMod g) = v - ((a : ℕ) : ZMod g) := by
      intro v
      have hmem : v - ((a : ℕ) : ZMod g) ∈ grpRes S val (H_local h) := by
        rw [hcomp]; exact Finset.mem_univ _
      rcases mem_grpRes.mp hmem with ⟨av, sv, Uv, hsv, hlen, hsum⟩
      let UE : Finset ℕ := Uv.image Subtype.val
      have hUE_card : UE.card = Uv.card := Finset.card_image_of_injective Uv Subtype.val_injective
      have hUE_sum : ((∑ x ∈ UE, x : ℕ) : ZMod g) = ∑ u ∈ Uv, val u := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h), Nat.cast_sum]
      rcases distinct_lift_of_infinite hS_inf av sv UE hsv with
        ⟨Yv, hYvA', hdisjY, hYvc, hYvs⟩
      refine ⟨Yv ∪ UE, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hxY | hxU
        · exact hYvA' x hxY
        · rcases Finset.mem_image.mp hxU with ⟨u, _, rfl⟩
          exact ((hE_iff u.1).mp u.2).1
      · rw [Finset.card_union_of_disjoint hdisjY, hYvc, hUE_card]
        exact hlen
      · rw [Finset.sum_union hdisjY, Nat.cast_add, hYvs, hUE_sum, hsum]
    choose Ev hEvA' hEvCard hEvSum using hex_Ev
    -- Step 5: Assemble for all sufficiently large n ≥ M₀
    let M₀ : ℕ := N₀ + (Finset.univ : Finset (ZMod g)).sup (fun v => ∑ x ∈ Ev v, x)
    rw [HasRestrictedOrder, Filter.eventually_atTop]
    refine ⟨M₀, fun n hn => ?_⟩
    set v : ZMod g := (n : ZMod g)
    set ev : ℕ := ∑ x ∈ Ev v, x
    have hev_le : ev ≤ (Finset.univ : Finset (ZMod g)).sup (fun w => ∑ x ∈ Ev w, x) :=
      Finset.le_sup (f := fun w => ∑ x ∈ Ev w, x) (Finset.mem_univ v)
    have hn_sub_ge : N₀ ≤ n - ev := by omega
    have hn_sub_add : (n - ev) + ev = n := Nat.sub_add_cancel (by omega)
    have hn_sub_cast : (((n - ev : ℕ)) : ZMod g) = ((a : ℕ) : ZMod g) := by
      have h1 : (((n - ev : ℕ)) : ZMod g) + ((ev : ℕ) : ZMod g) = v := by
        rw [← Nat.cast_add, hn_sub_add]
      have h2 : ((ev : ℕ) : ZMod g) = v - ((a : ℕ) : ZMod g) := hEvSum v
      rw [h2] at h1
      calc (((n - ev : ℕ)) : ZMod g)
          = ((((n - ev : ℕ)) : ZMod g) + (v - ((a : ℕ) : ZMod g))) - (v - ((a : ℕ) : ZMod g)) := by
            abel
        _ = v - (v - ((a : ℕ) : ZMod g)) := by rw [h1]
        _ = ((a : ℕ) : ZMod g) := by abel
    have hn_sub_mod : (n - ev) % g = a := by
      have hval := congrArg ZMod.val hn_sub_cast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt] at hval
      exact hval
    rcases hAP (Ev v) (hEvA' v) (hEvCard v) (n - ev) hn_sub_ge hn_sub_mod with
      ⟨Un, hUnA', hUnc, hUns⟩
    have hdisj_Un_Ev : Disjoint Un (Ev v) := by
      rw [Finset.disjoint_left]
      intro x hxU hxE
      exact (hUnA' x hxU).2 hxE
    refine ⟨Un ∪ Ev v, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxU | hxE
      · exact (hUnA' x hxU).1
      · exact hEvA' v x hxE
    · rw [Finset.card_union_of_disjoint hdisj_Un_Ev]
      have := hEvCard v
      omega
    · rw [Finset.sum_union hdisj_Un_Ev, hUns]
      exact hn_sub_add

/-- **Erdős Problem #338 — Part 1 (`erdos_338`):**
An asymptotic basis `A ⊆ ℕ` has a finite restricted order if and only if `erdos_338.answer A`
(local completeness modulo every `q > 0`). -/
theorem erdos_338 :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) → ((∃ t, HasRestrictedOrder A t) ↔ erdos_338.answer A) := by
  intro A ⟨h, hA⟩
  constructor
  · exact locally_complete_of_hasRestrictedOrder
  · intro hlc
    exact ⟨f_erdos338 h,
      hasRestrictedOrder_of_hasOrder_and_locally_complete kneser_infinite_ap A h hA hlc⟩

/-- If `A \ F` is a basis for every finite set `F`, then `A` is locally complete. -/
lemma locally_complete_of_basis_after_finite_removal {A : Set ℕ}
    (hdel : ∀ F : Set ℕ, F.Finite → ∃ h, HasOrder (A \ F) h) :
    erdos_338.answer A := by
  classical
  intro q hq r
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let S : Finset (ZMod q) :=
    Finset.univ.filter (fun c => {x ∈ A | (x : ZMod q) = c}.Infinite)
  let Fbad : Set ℕ := {x ∈ A | (x : ZMod q) ∉ S}
  have hFbad : Fbad.Finite := by
    have hsub : Fbad ⊆ ⋃ c ∈ (Finset.univ.filter (· ∉ S) : Finset (ZMod q)),
        {x ∈ A | (x : ZMod q) = c} := by
      intro x hx
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩) ⟨hx.1, rfl⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) (fun c hc => ?_)
    have hcNotS : c ∉ S := (Finset.mem_filter.mp hc).2
    have hnotInf : ¬ {x ∈ A | (x : ZMod q) = c}.Infinite := fun hinf =>
      hcNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf⟩)
    exact Set.not_infinite.mp hnotInf
  rcases hdel Fbad hFbad with ⟨h, hord⟩
  rw [HasOrder, Filter.eventually_atTop] at hord
  rcases hord with ⟨N₁, hN₁⟩
  let m : ℕ := (N₁ / q + 1) * q + r % q
  have hm_ge : N₁ ≤ m := by
    have h1 : N₁ < (N₁ / q + 1) * q := by
      have := Nat.div_add_mod N₁ q
      have := Nat.mod_lt N₁ hq
      nlinarith
    omega
  have hm_mod : m % q = r % q := by
    dsimp [m]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_mod]
  rcases hN₁ m hm_ge with ⟨T, hTA, _, hTs⟩
  let L : List ℕ := T.toList
  have hLcoe : (L : Multiset ℕ) = T := Multiset.coe_toList T
  have hLsum : L.sum = T.sum := by rw [← hLcoe, Multiset.sum_coe]
  have hsum_fin_list : ∀ xs : List ℕ, (∑ i : Fin xs.length, xs.get i) = xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs' ih =>
      change ∑ i : Fin (xs'.length + 1), (x :: xs').get i = (x :: xs').sum
      rw [Fin.sum_univ_succ, List.sum_cons, ← ih]
      rfl
  let svec : Fin L.length → ZMod q := fun i => ((L.get i : ℕ) : ZMod q)
  have hsvec_mem : ∀ i, svec i ∈ S := by
    intro i
    have hmemT : L.get i ∈ T := by
      rw [← hLcoe, Multiset.mem_coe]
      exact List.get_mem L i
    have hmemDiff : L.get i ∈ A \ Fbad := hTA _ hmemT
    by_contra hnotS
    exact hmemDiff.2 ⟨hmemDiff.1, hnotS⟩
  have hS_inf : ∀ c ∈ S, {x ∈ A | (x : ZMod q) = c}.Infinite :=
    fun c hc => (Finset.mem_filter.mp hc).2
  rcases distinct_lift_of_infinite hS_inf L.length svec ∅ hsvec_mem with
    ⟨Y, hYA, _, _, hYsum⟩
  refine ⟨Y, hYA, ?_⟩
  have hLcast : (∑ i : Fin L.length, svec i) = ((m : ℕ) : ZMod q) := by
    have hsum_eq : (∑ i : Fin L.length, ((L.get i : ℕ) : ZMod q)) = ((L.sum : ℕ) : ZMod q) := by
      rw [← Nat.cast_sum, hsum_fin_list L]
    change (∑ i : Fin L.length, ((L.get i : ℕ) : ZMod q)) = ((m : ℕ) : ZMod q)
    rw [hsum_eq, hLsum, hTs]
  have hYcast : ((∑ x ∈ Y, x : ℕ) : ZMod q) = ((m : ℕ) : ZMod q) := by
    rw [hYsum, hLcast]
  have hval := congrArg ZMod.val hYcast
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  rw [hval, hm_mod]

/-- **Erdős Problem #338 — Finite-Deletion Theorem (`erdos_338.variants.basis_after_finite_removal`):**
If `A \ F` is an asymptotic basis for every finite set `F`, then `A` has a finite restricted order. -/
theorem erdos_338.variants.basis_after_finite_removal :
    ∀ A : Set ℕ, (∀ F : Set ℕ, F.Finite → ∃ h, HasOrder (A \ F) h) →
      ∃ t, HasRestrictedOrder A t := by
  intro A hdel
  have hA : ∃ h, HasOrder A h := by
    rcases hdel ∅ Set.finite_empty with ⟨h, hh⟩
    rw [Set.sdiff_empty] at hh
    exact ⟨h, hh⟩
  exact (erdos_338 A hA).mpr (locally_complete_of_basis_after_finite_removal hdel)

/-- If `basisOrder B = (h : ℕ∞)`, then `B` is an asymptotic basis (in fact `HasOrder B h`). -/
lemma hasOrder_of_basisOrder_eq {B : Set ℕ} {h : ℕ} (hB : basisOrder B = (h : ℕ∞)) :
    HasOrder B h := by
  by_contra hnot
  have hle : ((h + 1 : ℕ) : ℕ∞) ≤ basisOrder B := by
    rw [basisOrder]
    refine le_iInf₂ fun k hk => ?_
    have hk_ne : k ≠ h := fun heq => hnot (heq ▸ hk)
    have hk_not_lt : ¬ k < h := by
      intro hlt
      have hle' : basisOrder B ≤ (k : ℕ∞) := iInf₂_le k hk
      rw [hB] at hle'
      have : h ≤ k := Nat.cast_le.mp hle'
      omega
    exact Nat.cast_le.mpr (by omega)
  rw [hB] at hle
  have : h + 1 ≤ h := Nat.cast_le.mp hle
  omega

/-- **Erdős Problem #338 — Same-Order Finite-Deletion Corollary
(`erdos_338.variants.same_order_after_finite_removal`):**
If every `A \ F` (for finite `F`) has the same exact order `h`, then `A` has a finite restricted
order. -/
theorem erdos_338.variants.same_order_after_finite_removal :
    ∀ A : Set ℕ,
      (∃ h : ℕ, ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) = (h : ℕ∞)) →
      ∃ t, HasRestrictedOrder A t := by
  intro A ⟨h, hF⟩
  exact erdos_338.variants.basis_after_finite_removal A fun F hFin =>
    ⟨h, hasOrder_of_basisOrder_eq (hF F hFin)⟩

end Erdos338
