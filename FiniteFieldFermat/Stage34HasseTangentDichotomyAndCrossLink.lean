import FiniteFieldFermat.Stage31OddCharGlynnF25Degeneration
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Stage 34: Hasse–Schmidt `k`-th Directional Derivatives of Segre Tangent Polynomials,
Characteristic-`p` Multiples `t = m · p` Dichotomy, and Cross-Verification

This module upgrades Stage 33's first-order Segre tangent gradient `tangentGrad` to the
division-free **Hasse–Schmidt `k`-th directional derivative** `hasseTangentDeriv k T v w`
over an arbitrary field `F`, establishing an exact characteristic-`p` dichotomy for all
multiples `t = m · p` (reaching beyond the Ball–De Beule barrier `r = 2p - 3` to the
self-dual midpoint `t = 2p = 10` at `r = 12` over `𝔽₂₅`) and cross-verifying with
Stage 16, Stage 31, Stage 32, and Stage 33:

1. **Hasse–Schmidt `k`-th Directional Derivative (`hasseTangentDeriv`)**:
   - `hasseTangentDeriv k T v w = ∑ S ∈ univ.powersetCard k, (∏ j ∈ univ \ S, T j v) * (∏ i ∈ S, T i w)`.
   - Backward cross-verification with Stage 33: `hasseTangentDeriv_one_eq_tangentGrad`.
   - Generalized Hasse–Euler identity: `hasseTangentDeriv_self` (`= (choose |ι| k : F) * tangentPoly T v`).
2. **Univariate Shift-Polynomial & Unique-Root Non-Vanishing**:
   - `hasseShiftPoly k T v u` evaluates at `c : F` to `hasseTangentDeriv k T v (u + c • v)`,
     has degree `≤ k`, and has `k`-th coefficient `(choose |ι| k : F) * tangentPoly T v`.
   - `exists_hasseTangentDeriv_ne_zero_of_unique_root`: if `T i₀ v = 0`, `∀ j ≠ i₀, T j v ≠ 0`,
     `T i₀ ≠ 0`, `(choose (|ι| - 1) (k - 1) : F) ≠ 0`, and `F` has at least `k` elements,
     then `∃ w, hasseTangentDeriv k T v w ≠ 0`.
3. **Exact Hasse–Schmidt Critical-Point Dichotomy & Cross-Verification with Stage 16/32**:
   - **Case 1 (`no_hasseCritical_of_choose_ne_zero`)**: if `(choose (|ι| - 1) (k - 1) : F) ≠ 0`
     AND `(choose |ι| k : F) ≠ 0`, then **NO** `k`-th Hasse critical point exists outside `U`!
   - **Case 2 (`hasseCritical_tangent_nonzero`, `not_isArcExtension_of_hasseCritical`,
     `dualTargetPoint_not_hasseCritical`)**: if `(choose (|ι| - 1) (k - 1) : F) ≠ 0`, then every
     `k`-th Hasse critical point `v ∉ span(E)` lies on **ZERO** tangent hyperplanes, satisfies
     `¬ IsArcExtension p v`, and is **forbidden** as a Stage 16/32 `dualTargetPoint`.
4. **Characteristic-`p` Multiples `t = m · p` via Lucas's Theorem & `𝔽₂₅` Midpoint (`t = 10`)**:
   - `char_p_choose_mul_sub_one_eq_one`: in `CharP F p` (`p` prime, `m ≥ 1`),
     `(Nat.choose (m * p - 1) (p - 1) : F) = 1 ≠ 0` and `(Nat.choose (m * p) p : F) = (m : F)`.
   - `char_p_no_pth_hasseCritical_of_not_dvd`: for `|ι| = m * p` with `(m : F) ≠ 0`,
     **NO `p`-th Hasse critical point exists outside `U`**!
   - `char_p_mul_tangentGrad_eq_zero_iff_sum_roots_eq_zero`: extends Stage 33's first-order
     pencil criterion to ALL multiples `|ι| = m * p`.
   - `F25_t10_no_fifth_hasseCritical`: explicit instantiation on `Stage31.F25` at `t = 2 · 5 = 10`
     (the tangent count of a hypothetical `27`-arc at the `𝔽₂₅` self-dual midpoint `r = 12`).

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage34

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage31

section HasseDirectionalDerivative

variable {F : Type*} [Field F]

/-- Product of tangent hyperplane linear forms `∏ i, T i v`. -/
def tangentPoly {ι : Type*} [Fintype ι] {r : ℕ}
    (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v : Fin (r + 1) → F) : F :=
  ∏ i : ι, T i v

/-- Coordinate-free gradient `dg_E|_v = ∑ i, (∏ j ≠ i, T j v) • T i`. -/
def tangentGrad {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v : Fin (r + 1) → F) :
    (Fin (r + 1) → F) →ₗ[F] F :=
  ∑ i : ι, (∏ j ∈ Finset.univ.erase i, T j v) • T i


/-! ### Part 1: Hasse–Schmidt `k`-th Directional Derivative & Backward Cross-Verification -/

/-- The division-free **Hasse–Schmidt `k`-th directional derivative** of `tangentPoly T` at `v`
in direction `w`:
`hasseTangentDeriv k T v w = ∑ S ∈ univ.powersetCard k, (∏ j ∈ univ \ S, T j v) * (∏ i ∈ S, T i w)`. -/
def hasseTangentDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (k : ℕ) (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v w : Fin (r + 1) → F) : F :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
    (∏ j ∈ Finset.univ \ S, T j v) * (∏ i ∈ S, T i w)

/-- **Backward Cross-Verification with Stage 33**:
`hasseTangentDeriv 1 T v w` equals Stage 33's `tangentGrad T v w`. -/
theorem hasseTangentDeriv_one_eq_tangentGrad {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v w : Fin (r + 1) → F) :
    hasseTangentDeriv 1 T v w = tangentGrad T v w := by
  unfold hasseTangentDeriv tangentGrad
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsdiff : (Finset.univ : Finset ι) \ {i} = Finset.univ.erase i := by
    ext j; simp [Finset.mem_erase, and_comm]
  simp only [Function.Embedding.coeFn_mk, hsdiff, Finset.prod_singleton]

/-- **Generalized Hasse–Euler Identity**:
`hasseTangentDeriv k T v v = (Nat.choose (Fintype.card ι) k : F) * tangentPoly T v`. -/
theorem hasseTangentDeriv_self {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (k : ℕ) (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v : Fin (r + 1) → F) :
    hasseTangentDeriv k T v v = (Nat.choose (Fintype.card ι) k : F) * tangentPoly T v := by
  unfold hasseTangentDeriv tangentPoly
  have hterm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard k,
      (∏ j ∈ Finset.univ \ S, T j v) * (∏ i ∈ S, T i v) = ∏ j : ι, T j v := fun S _ => by
    exact Finset.prod_sdiff (Finset.subset_univ S)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul]

/-! ### Part 2: Shift-Polynomial & Unique-Root Non-Vanishing -/

/-- Univariate polynomial `c ↦ ∑ S ∈ A.powersetCard k, (∏ j ∈ A \ S, T j v) * (∏ i ∈ S, T i (u + c • v))`
for any finite subset `A : Finset ι`. -/
private noncomputable def hasseShiftPolyOn {ι : Type*} [DecidableEq ι] {r : ℕ}
    (A : Finset ι) (k : ℕ) (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v u : Fin (r + 1) → F) :
    Polynomial F :=
  ∑ S ∈ A.powersetCard k,
    Polynomial.C (∏ j ∈ A \ S, T j v) *
      ∏ i ∈ S, (Polynomial.C (T i u) + Polynomial.C (T i v) * Polynomial.X)

private lemma eval_hasseShiftPolyOn {ι : Type*} [DecidableEq ι] {r : ℕ}
    (A : Finset ι) (k : ℕ) (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v u : Fin (r + 1) → F) (c : F) :
    Polynomial.eval c (hasseShiftPolyOn A k T v u) =
      ∑ S ∈ A.powersetCard k,
        (∏ j ∈ A \ S, T j v) * (∏ i ∈ S, T i (u + c • v)) := by
  unfold hasseShiftPolyOn
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    map_add, map_smul, smul_eq_mul, mul_comm]

private lemma prod_linear_coeff_gt_and_eq {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b : ι → F) :
    (∀ n, S.card < n →
      (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff n = 0) ∧
    (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff S.card =
      ∏ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun n hn => ?_, by simp⟩
    simp only [Finset.card_empty] at hn
    simp [Polynomial.coeff_one, Nat.ne_of_gt hn]
  | @insert x s hxs ih =>
    have hmul : ∏ i ∈ insert x s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) =
        (Polynomial.C (a x) + Polynomial.C (b x) * Polynomial.X) *
          ∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) :=
      Finset.prod_insert hxs
    let Q := ∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)
    have hcoeff_step : ∀ m,
        ((Polynomial.C (a x) + Polynomial.C (b x) * Polynomial.X) * Q).coeff (m + 1) =
          a x * Q.coeff (m + 1) + b x * Q.coeff m := fun m => by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    rw [hmul, Finset.card_insert_of_notMem hxs, Finset.prod_insert hxs]
    refine ⟨fun n hn => ?_, ?_⟩
    · cases n with
      | zero => omega
      | succ m =>
        rw [hcoeff_step m]
        have hm1 : s.card < m + 1 := by omega
        have hm0 : s.card < m := by omega
        rw [ih.1 (m + 1) hm1, ih.1 m hm0, mul_zero, mul_zero, add_zero]
    · rw [hcoeff_step s.card, ih.1 (s.card + 1) (Nat.lt_succ_self _), ih.2, mul_zero, zero_add]

private lemma hasseShiftPolyOn_natDegree_le {ι : Type*} [DecidableEq ι] {r : ℕ}
    (A : Finset ι) (k : ℕ) (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v u : Fin (r + 1) → F) :
    (hasseShiftPolyOn A k T v u).natDegree ≤ k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  unfold hasseShiftPolyOn
  rw [← Polynomial.lcoeff_apply (R := F), map_sum]
  simp only [Polynomial.lcoeff_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [Polynomial.coeff_C_mul]
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have h0 := (prod_linear_coeff_gt_and_eq S (fun i => T i u) (fun i => T i v)).1 n (by omega)
  rw [h0, mul_zero]

private lemma hasseShiftPolyOn_coeff_eq {ι : Type*} [DecidableEq ι] {r : ℕ}
    (A : Finset ι) (k : ℕ) (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (v u : Fin (r + 1) → F) :
    (hasseShiftPolyOn A k T v u).coeff k =
      (Nat.choose A.card k : F) * ∏ j ∈ A, T j v := by
  unfold hasseShiftPolyOn
  rw [← Polynomial.lcoeff_apply (R := F), map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ S ∈ A.powersetCard k,
      (Polynomial.C (∏ j ∈ A \ S, T j v) *
        ∏ i ∈ S, (Polynomial.C (T i u) + Polynomial.C (T i v) * Polynomial.X)).coeff k =
        ∏ j ∈ A, T j v := fun S hS => by
    have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [Polynomial.coeff_C_mul, ← hScard,
      (prod_linear_coeff_gt_and_eq S (fun i => T i u) (fun i => T i v)).2,
      Finset.prod_sdiff hSA]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- **Unique-Root Factorization for `hasseTangentDeriv`**:
If `T i₀ v = 0`, then for any `k ≥ 1`, every term in `hasseTangentDeriv k T v w` comes from a
`k`-subset containing `i₀`, factoring out `T i₀ w`. -/
theorem hasseTangentDeriv_of_root {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {k : ℕ} {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {v : Fin (r + 1) → F} {i₀ : ι}
    (hk : 1 ≤ k) (h0 : T i₀ v = 0) (w : Fin (r + 1) → F) :
    hasseTangentDeriv k T v w =
      T i₀ w * ∑ S' ∈ (Finset.univ.erase i₀).powersetCard (k - 1),
        (∏ j ∈ (Finset.univ.erase i₀) \ S', T j v) * (∏ i ∈ S', T i w) := by
  unfold hasseTangentDeriv
  -- Only subsets `S` containing `i₀` can have nonzero `∏ j ∈ univ \ S, T j v`
  have hfilt : ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
      (∏ j ∈ Finset.univ \ S, T j v) * (∏ i ∈ S, T i w) =
    ∑ S ∈ ((Finset.univ : Finset ι).powersetCard k).filter (fun S => i₀ ∈ S),
      (∏ j ∈ Finset.univ \ S, T j v) * (∏ i ∈ S, T i w) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i₀ ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hmem : i₀ ∈ (Finset.univ : Finset ι) \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi⟩
      rw [Finset.prod_eq_zero hmem h0, zero_mul]
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => S.erase i₀) (fun S' => insert i₀ S') ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hiS⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨_, hcard⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem hiS, hcard]
  · intro S' hS'
    rcases Finset.mem_powersetCard.mp hS' with ⟨hsub, hcard⟩
    have hiS' : i₀ ∉ S' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_insert_self i₀ S'⟩
    rw [Finset.card_insert_of_notMem hiS', hcard]
    omega
  · intro S hS
    exact Finset.insert_erase (Finset.mem_filter.mp hS).2
  · intro S' hS'
    have hsub := (Finset.mem_powersetCard.mp hS').1
    have hiS' : i₀ ∉ S' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    exact Finset.erase_insert hiS'
  · intro S hS
    have hiS : i₀ ∈ S := (Finset.mem_filter.mp hS).2
    have hsdiff : (Finset.univ : Finset ι) \ S = (Finset.univ.erase i₀) \ (S.erase i₀) := by
      ext x
      by_cases hxi : x = i₀
      · subst hxi; simp [hiS]
      · simp [Finset.mem_erase, hxi]
    rw [hsdiff, ← Finset.mul_prod_erase S (fun i => T i w) hiS]
    ring

/-- **Unique-Root Non-Vanishing for `hasseTangentDeriv`**:
If `v` lies on a unique tangent hyperplane `T i₀` (`T i₀ v = 0`, `∀ j ≠ i₀, T j v ≠ 0`,
`T i₀ ≠ 0`), `(Nat.choose (Fintype.card ι - 1) (k - 1) : F) ≠ 0`, `1 ≤ k`, and `F` has at
least `k` distinct elements (`∃ A : Finset F, A.card = k`), then `v` is NOT a `k`-th Hasse
critical point: `∃ w, hasseTangentDeriv k T v w ≠ 0`. -/
theorem exists_hasseTangentDeriv_ne_zero_of_unique_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r k : ℕ} {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {v : Fin (r + 1) → F} {i₀ : ι}
    (hk : 1 ≤ k)
    (h0 : T i₀ v = 0) (hne : ∀ j : ι, j ≠ i₀ → T j v ≠ 0) (hT0 : T i₀ ≠ 0)
    (hbin : (Nat.choose (Fintype.card ι - 1) (k - 1) : F) ≠ 0)
    (hFcard : ∃ A : Finset F, A.card = k) :
    ∃ w : Fin (r + 1) → F, hasseTangentDeriv k T v w ≠ 0 := by
  by_contra hall
  push Not at hall
  -- Pick `u` with `T i₀ u ≠ 0`
  have hu_ex : ∃ u : Fin (r + 1) → F, T i₀ u ≠ 0 := by
    by_contra hu
    apply hT0
    refine LinearMap.ext fun u => Classical.byContradiction fun h => hu ⟨u, h⟩
  obtain ⟨u, hu⟩ := hu_ex
  let B : Finset ι := Finset.univ.erase i₀
  let P : Polynomial F := hasseShiftPolyOn B (k - 1) T v u
  have hP_eval : ∀ c : F, Polynomial.eval c P = 0 := fun c => by
    have h1 := hall (u + c • v)
    rw [hasseTangentDeriv_of_root hk h0] at h1
    have hTi0 : T i₀ (u + c • v) = T i₀ u := by
      simp [map_add, map_smul, h0]
    rw [hTi0] at h1
    have hsum0 := (mul_eq_zero.mp h1).resolve_left hu
    rw [eval_hasseShiftPolyOn]
    exact hsum0
  have hBcard : B.card = Fintype.card ι - 1 := by
    simp [B]
  have hprod_ne : ∏ j ∈ B, T j v ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact hne j (Finset.mem_erase.mp hj).1
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff := hasseShiftPolyOn_coeff_eq B (k - 1) T v u
    rw [hBcard] at hcoeff
    have hcoeff0 : P.coeff (k - 1) = 0 := by rw [hP0]; simp
    exact mul_ne_zero hbin hprod_ne (hcoeff.symm.trans hcoeff0)
  obtain ⟨A, hAcard⟩ := hFcard
  have hsub : A.val ⊆ P.roots := by
    intro c _
    exact (Polynomial.mem_roots hP_ne).mpr (hP_eval c)
  have hle1 : A.card ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
  have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hle3 : P.natDegree ≤ k - 1 := hasseShiftPolyOn_natDegree_le B (k - 1) T v u
  omega

/-! ### Part 3: Exact Hasse–Schmidt Dichotomy & Cross-Verification with Stage 16/32 -/

/-- **Tangent-Free Property for `k`-th Hasse Critical Points**:
If `∀ i, T i ≠ 0`, distinct `T i, T j` intersect only in `U`, `v ∉ U`,
`(choose (|ι| - 1) (k - 1) : F) ≠ 0`, `1 ≤ k`, `∃ A : Finset F, A.card = k`,
and `v` is a `k`-th Hasse critical point (`∀ w, hasseTangentDeriv k T v w = 0`),
then `v` lies on **ZERO** tangent hyperplanes (`∀ i, T i v ≠ 0`). -/
theorem hasseCritical_tangent_nonzero {ι : Type*} [Fintype ι] [DecidableEq ι] {r k : ℕ}
    {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {U : Submodule F (Fin (r + 1) → F)}
    {v : Fin (r + 1) → F}
    (hk : 1 ≤ k)
    (hTne : ∀ i : ι, T i ≠ 0)
    (hinter : ∀ i j : ι, i ≠ j → T i v = 0 → T j v = 0 → v ∈ U)
    (hvU : v ∉ U)
    (hbin : (Nat.choose (Fintype.card ι - 1) (k - 1) : F) ≠ 0)
    (hFcard : ∃ A : Finset F, A.card = k)
    (hcrit : ∀ w : Fin (r + 1) → F, hasseTangentDeriv k T v w = 0) :
    ∀ i : ι, T i v ≠ 0 := by
  intro i₀ h0
  have hne : ∀ j : ι, j ≠ i₀ → T j v ≠ 0 := fun j hji hj0 =>
    hvU (hinter i₀ j hji.symm h0 hj0)
  obtain ⟨w, hw⟩ := exists_hasseTangentDeriv_ne_zero_of_unique_root hk h0 hne (hTne i₀) hbin hFcard
  exact hw (hcrit w)

/-- **Dichotomy Case 1 — Non-Existence of `k`-th Hasse Critical Points**:
When BOTH `(choose (|ι| - 1) (k - 1) : F) ≠ 0` AND `(choose |ι| k : F) ≠ 0` (and `1 ≤ k`,
`∃ A : Finset F, A.card = k`), **NO** `k`-th Hasse critical point can exist outside `U`!
(Combining tangent-freeness `tangentPoly T v ≠ 0` with the generalized Hasse–Euler identity
`0 = hasseTangentDeriv k T v v = (choose |ι| k : F) * tangentPoly T v`.) -/
theorem no_hasseCritical_of_choose_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {r k : ℕ}
    {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {U : Submodule F (Fin (r + 1) → F)}
    {v : Fin (r + 1) → F}
    (hk : 1 ≤ k)
    (hTne : ∀ i : ι, T i ≠ 0)
    (hinter : ∀ i j : ι, i ≠ j → T i v = 0 → T j v = 0 → v ∈ U)
    (hvU : v ∉ U)
    (hbin1 : (Nat.choose (Fintype.card ι - 1) (k - 1) : F) ≠ 0)
    (hbin0 : (Nat.choose (Fintype.card ι) k : F) ≠ 0)
    (hFcard : ∃ A : Finset F, A.card = k) :
    ∃ w : Fin (r + 1) → F, hasseTangentDeriv k T v w ≠ 0 := by
  by_contra hall
  push Not at hall
  have hnz : ∀ i : ι, T i v ≠ 0 :=
    hasseCritical_tangent_nonzero hk hTne hinter hvU hbin1 hFcard hall
  have hpoly_ne : tangentPoly T v ≠ 0 := by
    unfold tangentPoly
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact hnz i
  have heuler := hasseTangentDeriv_self k T v
  rw [hall v] at heuler
  exact mul_ne_zero hbin0 hpoly_ne heuler.symm

/-- **Dichotomy Case 2 — Non-Extension Obstruction from `k`-th Hasse Critical Points**:
If `E.card + 1 = r`, `T` covers all tangent hyperplanes through `E`, `(choose (|ι| - 1) (k - 1) : F) ≠ 0`,
`1 ≤ k`, `∃ A : Finset F, A.card = k`, then any `k`-th Hasse critical point `v ∉ span(E)`
CANNOT extend `p` (`¬ IsArcExtension p v`). -/
theorem not_isArcExtension_of_hasseCritical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r N k : ℕ} {p : Fin N → Fin (r + 1) → F} {E : Finset (Fin N)}
    {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {v : Fin (r + 1) → F}
    (hk : 1 ≤ k)
    (hEcard : E.card + 1 = r)
    (hTne : ∀ i : ι, T i ≠ 0)
    (hinter : ∀ i j : ι, i ≠ j → T i v = 0 → T j v = 0 →
      v ∈ Submodule.span F (Set.range (fun k : E => p k.1)))
    (hcover : ∀ φ : (Fin (r + 1) → F) →ₗ[F] F, φ ≠ 0 → (∀ k ∈ E, φ (p k) = 0) →
      (∃ j : Fin N, j ∉ E ∧ φ (p j) = 0) ∨ (∃ i : ι, ∀ w, φ w = 0 ↔ T i w = 0))
    (hvE : v ∉ Submodule.span F (Set.range (fun k : E => p k.1)))
    (hbin : (Nat.choose (Fintype.card ι - 1) (k - 1) : F) ≠ 0)
    (hFcard : ∃ A : Finset F, A.card = k)
    (hcrit : ∀ w : Fin (r + 1) → F, hasseTangentDeriv k T v w = 0) :
    ¬ IsArcExtension p v := by
  classical
  have hnz : ∀ i : ι, T i v ≠ 0 :=
    hasseCritical_tangent_nonzero hk hTne hinter hvE hbin hFcard hcrit
  intro hext
  -- Any nonzero hyperplane vanishing on `E` and `v` must be a secant hyperplane through some `j ∉ E`
  let Svec : Finset (Fin (r + 1) → F) := insert v (E.image p)
  have hSvec : Svec.card ≤ r := by
    calc Svec.card ≤ (E.image p).card + 1 := Finset.card_insert_le _ _
      _ ≤ E.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = r := hEcard
  -- Build a nonzero annihilating linear form `φ` on `Svec`
  let U : Submodule F (Fin (r + 1) → F) := Submodule.span F (Svec : Set (Fin (r + 1) → F))
  have hfin_lt : Module.finrank F U < Module.finrank F (Fin (r + 1) → F) := by
    have h1 : Module.finrank F U ≤ Svec.card := by
      simpa [U] using finrank_span_le_card (R := F) (Svec : Set (Fin (r + 1) → F))
    have h2 : Module.finrank F (Fin (r + 1) → F) = r + 1 := by simp
    omega
  have hU_ne_top : U ≠ ⊤ := by
    intro htop; rw [htop, finrank_top] at hfin_lt; exact lt_irrefl _ hfin_lt
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot; apply hU_ne_top
    rw [← top_le_iff, ← hUW.sup_eq_top, hbot, sup_bot_eq]
  obtain ⟨w0, hw0W, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let eSplit : (Fin (r + 1) → F) ≃ₗ[F] (U × W) := (Submodule.prodEquivOfIsCompl U W hUW).symm
  have hw0_sub_ne : (⟨w0, hw0W⟩ : W) ≠ 0 := fun h => hw0_ne (congr_arg Subtype.val h)
  let bW := Module.Basis.ofVectorSpace F W
  have hrepr_ne : bW.repr ⟨w0, hw0W⟩ ≠ 0 := fun h =>
    hw0_sub_ne (bW.repr.injective (by simp [h]))
  obtain ⟨idx, hidx⟩ : ∃ idx, bW.repr ⟨w0, hw0W⟩ idx ≠ 0 := by
    by_contra hall
    exact hrepr_ne (Finsupp.ext fun idx => Classical.byContradiction fun h => hall ⟨idx, h⟩)
  let φ : (Fin (r + 1) → F) →ₗ[F] F :=
    (bW.coord idx).comp ((LinearMap.snd F U W).comp eSplit.toLinearMap)
  have hφne : φ ≠ 0 := by
    intro hφ0
    have h1 : φ w0 = 0 := by rw [hφ0]; rfl
    have hsplit : eSplit w0 = (0, ⟨w0, hw0W⟩) := by
      apply (Submodule.prodEquivOfIsCompl U W hUW).injective
      simp only [eSplit, LinearEquiv.apply_symm_apply]
      change w0 = (0 : U).1 + w0; simp
    have h2 : φ w0 = bW.repr ⟨w0, hw0W⟩ idx := by
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsplit,
        LinearMap.snd_apply, Module.Basis.coord_apply]
    exact hidx (h2.symm.trans h1)
  have hφ0 : ∀ w ∈ Svec, φ w = 0 := fun w hw => by
    have hwU : w ∈ U := Submodule.subset_span hw
    have hsplit : eSplit w = (⟨w, hwU⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl U W hUW).injective
      simp only [eSplit, LinearEquiv.apply_symm_apply]
      change w = w + (0 : W).1; simp
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsplit,
      LinearMap.snd_apply, map_zero]
  have hφE : ∀ x ∈ E, φ (p x) = 0 := fun x hx =>
    hφ0 (p x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p hx))
  have hφv : φ v = 0 := hφ0 v (Finset.mem_insert_self v _)
  rcases hcover φ hφne hφE with ⟨j, hjE, hφj⟩ | ⟨i, hker⟩
  · let S : Finset (Fin N) := insert j E
    have hScard : S.card = r := by rw [Finset.card_insert_of_notMem hjE, hEcard]
    have hli := hext S hScard
    have hcard : Fintype.card (Option S) = Module.finrank F (Fin (r + 1) → F) := by simp [hScard]
    have hspan : Submodule.span F (Set.range (Option.elim' v (fun x : S => p x.1))) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank hcard
    apply hφne
    refine LinearMap.ext fun w => ?_
    have hw : w ∈ Submodule.span F (Set.range (Option.elim' v (fun x : S => p x.1))) := by
      rw [hspan]; trivial
    have hle : Submodule.span F (Set.range (Option.elim' v (fun x : S => p x.1))) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      cases x with
      | none => exact hφv
      | some x =>
        rcases Finset.mem_insert.mp x.2 with hxj | hxE
        · simp only [Option.elim'_some, SetLike.mem_coe, LinearMap.mem_ker, hxj]; exact hφj
        · exact hφE x.1 hxE
    exact hle hw
  · exact hnz i ((hker v).mp hφv)

/-- **Mutual Cross-Verification (Stage 16 + Stage 32 + Stage 34)**:
For any `(2r + 2)`-arc `p` carrying a nonzero `lam ∈ twistedVeroneseDep σ p` and any 1-step
MDS lift `z`, the Stage 16 dual target point `v = dualTargetPoint σ p lam z` CANNOT be a
`k`-th Hasse critical point of ANY Segre tangent polynomial `g_E` (with `v ∉ span(E)`,
`(choose (|ι| - 1) (k - 1) : F) ≠ 0`, `1 ≤ k`, `∃ A : Finset F, A.card = k`). -/
theorem dualTargetPoint_not_hasseCritical (σ : F ≃+* F) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r k : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin (2 * r + 2) → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hne : lam ≠ 0)
    {z : Fin (2 * r + 2) → F}
    (hlift : ∀ T : Finset (Fin (2 * r + 2)), T.card = r + 2 →
      LinearIndependent F (fun j : T => liftPoint p z j.1))
    {E : Finset (Fin (2 * r + 2))} {T : ι → (Fin (r + 1) → F) →ₗ[F] F}
    (hk : 1 ≤ k) (hEcard : E.card + 1 = r)
    (hTne : ∀ i : ι, T i ≠ 0)
    (hinter : ∀ i j : ι, i ≠ j →
      T i (dualTargetPoint σ p lam z) = 0 → T j (dualTargetPoint σ p lam z) = 0 →
      dualTargetPoint σ p lam z ∈ Submodule.span F (Set.range (fun k : E => p k.1)))
    (hcover : ∀ φ : (Fin (r + 1) → F) →ₗ[F] F, φ ≠ 0 → (∀ k ∈ E, φ (p k) = 0) →
      (∃ j : Fin (2 * r + 2), j ∉ E ∧ φ (p j) = 0) ∨ (∃ i : ι, ∀ w, φ w = 0 ↔ T i w = 0))
    (hvE : dualTargetPoint σ p lam z ∉ Submodule.span F (Set.range (fun k : E => p k.1)))
    (hbin : (Nat.choose (Fintype.card ι - 1) (k - 1) : F) ≠ 0)
    (hFcard : ∃ A : Finset F, A.card = k) :
    ∃ w : Fin (r + 1) → F, hasseTangentDeriv k T (dualTargetPoint σ p lam z) w ≠ 0 := by
  by_contra hcrit
  push Not at hcrit
  have hext : IsArcExtension p (dualTargetPoint σ p lam z) :=
    (liftPoint_arc_iff_isArcExtension_dualTargetPoint σ harc hlam hne z).mp hlift
  exact not_isArcExtension_of_hasseCritical hk hEcard hTne hinter hcover hvE hbin hFcard hcrit hext

/-! ### Part 4: Characteristic-`p` Multiples `t = m · p` via Lucas's Theorem & `𝔽₂₅` Midpoint -/

/-- **Lucas Binomial Identities for Multiples `t = m · p`**:
For any prime `p`, `CharP F p`, and `m ≥ 1`:
1. `(Nat.choose (m * p - 1) (p - 1) : F) = 1`, and
2. `(Nat.choose (m * p) p : F) = (m : F)`. -/
theorem char_p_choose_mul_identities {p : ℕ} [Fact p.Prime] [CharP F p] {m : ℕ} (hm : 1 ≤ m) :
    (Nat.choose (m * p - 1) (p - 1) : F) = 1 ∧ (Nat.choose (m * p) p : F) = (m : F) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  have hp_pos : 0 < p := hp.pos
  have hcast_eq : ∀ a b : ℕ, a ≡ b [MOD p] → (a : F) = (b : F) := fun a b hab => by
    have h1 : (a : ZMod p) = (b : ZMod p) := (ZMod.natCast_eq_natCast_iff a b p).mpr hab
    have h2 := congr_arg (ZMod.castHom (dvd_refl p) F) h1
    simpa only [map_natCast] using h2
  constructor
  · have h1 : m * p - 1 = (p - 1) + p * (m - 1) := by
      have hmul : p * (m - 1) + p = m * p := by
        rw [mul_comm, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left p hm)]
      omega
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m * p - 1) (k := p - 1)
      (p := p)
    have hmod1 : (m * p - 1) % p = p - 1 := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv1 : (m * p - 1) / p = m - 1 := by
      rw [h1, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod2 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
    have hdiv2 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hmod1, hdiv1, hmod2, hdiv2, Nat.choose_self, Nat.choose_zero_right, mul_one] at hluc
    simpa only [Nat.cast_one] using hcast_eq _ _ hluc
  · have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m * p) (k := p) (p := p)
    have hmod1 : (m * p) % p = 0 := Nat.mul_mod_left m p
    have hdiv1 : (m * p) / p = m := Nat.mul_div_cancel m hp_pos
    have hmod2 : p % p = 0 := Nat.mod_self p
    have hdiv2 : p / p = 1 := Nat.div_self hp_pos
    rw [hmod1, hdiv1, hmod2, hdiv2, Nat.choose_self, Nat.choose_one_right, one_mul] at hluc
    exact hcast_eq _ _ hluc

/-- **Characteristic-`p` Multiples `t = m · p` Non-Existence Theorem**:
In characteristic `p` (`p` prime), if `Fintype.card ι = m * p` with `1 ≤ m` and `(m : F) ≠ 0`,
and `∃ A : Finset F, A.card = p`, then **NO** `p`-th Hasse critical point exists outside `U`! -/
theorem char_p_no_pth_hasseCritical_of_not_dvd {p : ℕ} [Fact p.Prime] [CharP F p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r m : ℕ}
    {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {U : Submodule F (Fin (r + 1) → F)}
    {v : Fin (r + 1) → F}
    (hm : 1 ≤ m) (hm_ne : (m : F) ≠ 0) (hcard : Fintype.card ι = m * p)
    (hTne : ∀ i : ι, T i ≠ 0)
    (hinter : ∀ i j : ι, i ≠ j → T i v = 0 → T j v = 0 → v ∈ U)
    (hvU : v ∉ U)
    (hFcard : ∃ A : Finset F, A.card = p) :
    ∃ w : Fin (r + 1) → F, hasseTangentDeriv p T v w ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hbin1, hbin0⟩ := char_p_choose_mul_identities (F := F) (p := p) hm
  rw [← hcard] at hbin1 hbin0
  exact no_hasseCritical_of_choose_ne_zero hp.one_le hTne hinter hvU
    (by rw [hbin1]; exact one_ne_zero) (by rw [hbin0]; exact hm_ne) hFcard

/-- **Characteristic-`p` Multiples `t = m · p` First-Order Pencil Criterion**:
Extends Stage 33's `char_p_tangentGrad_eq_zero_iff_sum_roots_eq_zero` from `t = p` to
ALL multiples `t = m · p` (`Fintype.card ι = m * p`). -/
theorem char_p_mul_tangentGrad_eq_zero_iff_sum_roots_eq_zero {p : ℕ} [CharP F p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r m : ℕ}
    (hcard : Fintype.card ι = m * p)
    (H₁ H₂ : (Fin (r + 1) → F) →ₗ[F] F) (α : ι → F) (v : Fin (r + 1) → F)
    (hH1 : H₁ v = 1) (hH2 : H₂ v = 0) (hH2_ne : H₂ ≠ 0) :
    tangentGrad (fun i => H₁ + α i • H₂) v = 0 ↔ ∑ i : ι, α i = 0 := by
  have hval : ∀ i : ι, (H₁ + α i • H₂) v = 1 := fun i => by simp [hH1, hH2]
  have hgrad : tangentGrad (fun i => H₁ + α i • H₂) v = (∑ i : ι, α i) • H₂ := by
    unfold tangentGrad
    have hprod : ∀ i : ι, ∏ j ∈ Finset.univ.erase i, (H₁ + α j • H₂) v = 1 := fun i =>
      Finset.prod_eq_one fun j _ => hval j
    simp_rw [hprod, one_smul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, ← Finset.sum_smul]
    have hmp0 : (m * p) • H₁ = 0 := by
      rw [← Nat.cast_smul_eq_nsmul F (m * p) H₁, Nat.cast_mul, CharP.cast_eq_zero F p,
        mul_zero, zero_smul]
    rw [hmp0, zero_add]
  rw [hgrad, smul_eq_zero]
  exact ⟨fun h => h.resolve_right hH2_ne, Or.inl⟩

end HasseDirectionalDerivative

/-! ### Part 5: Concrete `𝔽₂₅` Midpoint Instantiation (`p = 5`, `t = 2 · 5 = 10`) -/

private instance : CharP F25 5 := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have hre : (n : ZMod 5) = 0 := by
      have := congr_arg F25.re h
      have hcast : ∀ k : ℕ, ((k : F25)).re = (k : ZMod 5) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => simp [ih]
      simpa [hcast] using this
    exact (ZMod.natCast_eq_zero_iff n 5).mp hre
  · intro hdvd
    have hre : (n : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff n 5).mpr hdvd
    have hcast : ∀ k : ℕ, (k : F25) = ⟨(k : ZMod 5), 0⟩ := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => ext <;> simp [ih]
    rw [hcast, hre]
    rfl

/-- **Concrete `𝔽₂₅` Self-Dual Midpoint (`r = 12, t = 2p = 10`) Non-Existence Theorem**:
Over `Stage31.F25` (`q = 25, p = 5`), for any family of `10 = 2 · 5` tangent hyperplanes
(the exact tangent count `t = r - 2 = 10` of a hypothetical `27`-arc at the self-dual midpoint
`r = 12` of `𝔽₂₅`), **NO** `5`-th Hasse critical point exists outside `U`. -/
theorem F25_t10_no_fifth_hasseCritical {r : ℕ}
    {T : Fin 10 → (Fin (r + 1) → F25) →ₗ[F25] F25} {U : Submodule F25 (Fin (r + 1) → F25)}
    {v : Fin (r + 1) → F25}
    (hTne : ∀ i : Fin 10, T i ≠ 0)
    (hinter : ∀ i j : Fin 10, i ≠ j → T i v = 0 → T j v = 0 → v ∈ U)
    (hvU : v ∉ U) :
    ∃ w : Fin (r + 1) → F25, hasseTangentDeriv 5 T v w ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2ne : ((2 : ℕ) : F25) ≠ 0 := by decide
  have hcard : Fintype.card (Fin 10) = 2 * 5 := by decide
  have hFcard : ∃ A : Finset F25, A.card = 5 := by
    refine ⟨(Finset.univ : Finset (ZMod 5)).image (fun x : ZMod 5 => (⟨x, 0⟩ : F25)), ?_⟩
    rw [Finset.card_image_of_injective _ (fun a b hab => congr_arg F25.re hab),
      Finset.card_univ, ZMod.card]
  exact char_p_no_pth_hasseCritical_of_not_dvd (p := 5) (m := 2) (by omega) h2ne hcard
    hTne hinter hvU hFcard

end FiniteFieldFermat.Stage34
