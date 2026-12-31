# Erdős Problem #338: Restricted Order Existence, Uniform Order Bounds, Order-2 Equality, and Higher-Order Obstructions

> **Rolu Labs Research** · Formal Mathematics Catalog: [rolulabs.xyz/research/formal-math](https://rolulabs.xyz/research/formal-math) · Linked upstream: [`google-deepmind/formal-conjectures#10456`](https://github.com/google-deepmind/formal-conjectures/pull/10456)

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000029.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000029)
[![Lean Build & Axiom Audit](https://github.com/abdulrahimiqbal/erdos338-complete/actions/workflows/build.yml/badge.svg)](https://github.com/abdulrahimiqbal/erdos338-complete/actions/workflows/build.yml)
[![Palomar Mechanical Preflight](https://github.com/abdulrahimiqbal/erdos338-complete/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/abdulrahimiqbal/erdos338-complete/actions/workflows/palomar-preflight.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Sorry-free **Lean 4.36.0 + Mathlib** formalization covering **Part 1** (existence and finite-deletion theorems) and **Part 2** (uniform boundedness by ordinary order and HHP 2007 Conjecture 1) of Erdős Problem #338 ([`erdosproblems.com/338`](https://www.erdosproblems.com/338); Erdős & Graham, 1980, p. 52), together with original **Part 3** results characterizing equality (`restrictedOrder A = basisOrder A`) at ordinary order $2$ and establishing obstructions to specified classes of criteria for every order $h \ge 2$. A general characterization of equality at higher orders $h \ge 3$ is outside the scope of this formalization.

The Part 1 and Part 2 statements match [`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/338.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/338.lean) verbatim and extend our previously merged & Palomar-verified Part 2 formalization ([`PALOMAR-2026-12-16-000018`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000018&version=1), [`formal-conjectures#10456`](https://github.com/google-deepmind/formal-conjectures/pull/10456)). The Part 3 results (`locallyComplete_isGδ`, `eq_order_continuous_fin_reduction`, `eq_order_not_isGδ`, and `eq_order_two_iff_double_or_three_ap`) are original mathematical results first presented and proved directly in this repository (no separate external paper exists).

## Verified Theorems (`Challenge.lean` / `Solution.lean`)

### Part 1 — Existence Characterization & Finite-Deletion Theorems *(Chen–Yang–Zhao `arXiv:2611.33191`, strengthened to uniform bound `f(h)`)*
1. **`Erdos338.erdos_338`** *(with `Erdos338.erdos_338.answer` = local completeness)*:
   An asymptotic basis $A \subseteq \mathbb{N}$ has a finite restricted order iff for every $q > 0$ and every $r \in \mathbb{N}$, some finite subset $S \subseteq A$ has $\sum_{x \in S} x \equiv r \pmod q$. (In fact, `hasRestrictedOrder_of_hasOrder_and_locally_complete` upgrades this to the uniform bound `f_erdos338 h` depending only on $h$.)
2. **`Erdos338.erdos_338.variants.basis_after_finite_removal`**:
   If $A \setminus F$ is an asymptotic basis for every finite set $F$, then $A$ has a finite restricted order.
3. **`Erdos338.erdos_338.variants.same_order_after_finite_removal`**:
   If every $A \setminus F$ (for finite $F$) has the same exact order $h$, then $A$ has a finite restricted order.

### Part 2 — Uniform Boundedness by Ordinary Order & HHP (2007) Conjecture 1 *(carried over from `PALOMAR-2026-12-16-000018`)*
4. **`Erdos338.erdos_338.variants.bounded_by_order`**:
   There exists $f : \mathbb{N} \to \mathbb{N}$ such that every asymptotic basis of order $\le h$ possessing a finite restricted order has restricted order $\le f(h)$.
5. **`Erdos338.hhp_2007_conjecture_1`**:
   Resolves Conjecture 1 of Hegyvári, Hennecart, and Plagne (*Combin. Probab. Comput.* 16(5) (2007), 747–756, DOI [`10.1017/S0963548306008224`](https://doi.org/10.1017/S0963548306008224)): for every $h \ge 2$, there exists $K_0(h)$ such that the exact $K_0(h)$-fold restricted sumset of every order-$h$ basis has bounded gaps.
6. **`Erdos338.lower_bound_f3`** and **`Erdos338.lower_bound_f4`**:
   Certify the existence of asymptotic bases with exact ordinary and restricted order pairs $(3, 7)$ and $(4, 16)$, respectively (giving $f(3) \ge 7$ and $f(4) \ge 16$; additional properties of the witnesses `A3` and `A4` are proved separately in `Erdos338/Records.lean` as `record_f3_ge_7` and `record_f4_ge_16` and are not part of the compared statements).

### Part 3 — Descriptive Complexity Obstruction & Exact $h = 2$ Characterization *(newly added here)*
7. **`Erdos338.locallyComplete_isGδ`**:
   Part 1 (`erdos_338.answer`) is a $G_\delta$ ($\mathbf{\Pi^0_2}$) subset of Cantor space `ℕ → Bool`.
8. **`Erdos338.eq_order_continuous_fin_reduction`**:
   For every $h \ge 2$, there exists an explicit continuous map $\Phi_h : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ whose entire image consists of bases satisfying $\text{basisOrder}(\Phi_h(x) \setminus F) = h$ for every finite $F$, $\text{HasRestrictedOrder}(\Phi_h(x), h + 1)$, and $\{n \in \Phi_h(x) : n \equiv r \pmod q\}$ infinite for every $q > 0$ and $r$, while
   $$\text{restrictedOrder}(\Phi_h(x)) = \text{basisOrder}(\Phi_h(x)) \iff \{k \in \mathbb{N} : x(k) = \mathrm{true}\} \text{ is finite}.$$
   Because every basis in the image of $\Phi_h$ hits every residue class modulo every $q > 0$ infinitely often and has identical finite-deletion ordinary orders $h$, this excludes any criterion determined solely by infinite residue-class occupancy modulo $q$ or by finite-deletion ordinary orders `basisOrder (A \ F)`.
9. **`Erdos338.eq_order_not_isGδ`**:
   By Baire Category in Cantor space, for every $h \ge 2$, the Part 3 equality locus is **not** a $G_\delta$ ($\mathbf{\Pi^0_2}$) subset of the subspace of exact-order-$h$ bases — excluding any characterization whose defining predicate is $G_\delta$ on the subspace of exact-order-$h$ bases (including local completeness `erdos_338.answer`).
10. **`Erdos338.eq_order_two_iff_double_or_three_ap`**:
    For any asymptotic basis $A$ of exact order $2$, $\text{restrictedOrder}(A) = 2$ iff all sufficiently large $a \in A$ either satisfy $2a \in A$ or are the midpoint of a nontrivial 3-term arithmetic progression in $A$.

## Reproduction & Axiom Audit

```bash
git clone https://github.com/abdulrahimiqbal/erdos338-complete.git
cd erdos338-complete
lake exe cache get
lake build Erdos338 Challenge Solution
lake env lean CheckAxioms.lean
```

All 11 theorems depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide`.
