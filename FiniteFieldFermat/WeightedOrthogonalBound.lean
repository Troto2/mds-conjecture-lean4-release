/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds

/-!
# Finite-Field Weighted Fermat Bounds and Higher-Order Self-Orthogonal Codes

This module lifts the infinite-field weighted Fermat complete-intersection bound
`PermSlices.WeightedFermat.weighted_fermat_N_div_k` to **arbitrary** fields `K`
(including all finite fields `𝔽_q`) via scalar extension to the rational function field `RatFunc K`:

1. `weighted_fermat_N_div_k_general`: over **any** field `K` (of arbitrary characteristic,
   including characteristic `2`), if `w : ι → K` has no nonempty zero-weight subset and
   `U ≤ (ι → K)` satisfies the multilinear orthogonality `⟨U^i, U^j⟩_w = 0` for all
   `1 ≤ i, j` with `i + j ≤ k`, then `k * finrank K U ≤ Fintype.card ι + k - 2`.
2. `weighted_fermat_N_div_k_of_factorial_ne_zero`: over any field `K` with `(k! : K) ≠ 0`
   (i.e. `char = 0` or `k < p`), vanishing of power sums `∑ a, w a * (x a)^j = 0` for
   `2 ≤ j ≤ k` polarizes and yields `k * finrank K U ≤ Fintype.card ι + k - 2`.
3. `higher_order_self_orthogonal_code_bound`: explicit finite-field specialization for
   `k < ringChar K`.
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

section ScalarExtension

lemma infinite_ratFunc (K : Type*) [Field K] : Infinite (RatFunc K) := by
  refine Infinite.of_injective
    (fun n : ℕ => algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ n)) ?_
  intro m n h
  have hinj : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
    IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hpoly : (Polynomial.X : Polynomial K) ^ m = Polynomial.X ^ n := hinj h
  have hdeg := congr_arg Polynomial.natDegree hpoly
  simpa [Polynomial.natDegree_X_pow] using hdeg

lemma linearIndependent_map_field {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (b : Fin d → (ι → K))
    (hb : LinearIndependent K b) :
    LinearIndependent L (fun i a => φ (b i a)) := by
  classical
  let M : Matrix (Fin d) ι K := Matrix.of b
  have hrank : M.rank = d := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hb).trans (Fintype.card_fin d)
  have hcol_span : Submodule.span K (Set.range M.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range M.col)
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = d := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, hcol_span, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  choose col hcol using fun v : s => hs_sub v.2
  have hcol_inj : Function.Injective col :=
    fun v₁ v₂ heq => Subtype.ext (by rw [← hcol v₁, ← hcol v₂, heq])
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let cols : Fin d → ι := fun j => col (e j)
  let A : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => b i (cols j)
  have hA_li : LinearIndependent K A.col := by
    have hcomp : A.col = (fun v : s => (v : Fin d → K)) ∘ e := by
      ext j i
      simp [Matrix.col_apply, A, cols, ← hcol (e j), M]
    rw [hcomp]
    exact hs_li.comp e e.injective
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hlin : ∑ k : Fin d, v k • A.col k = 0 := by
      ext i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using congrFun hv i
    exact funext (Fintype.linearIndependent_iff.mp hA_li v hlin)
  have hA_surj : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hA_inj
  choose colB hcolB using fun j : Fin d => hA_surj (Pi.single j 1)
  let B : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => colB j i
  have hAB : A * B = 1 := by
    ext i j
    have hj := congrFun (hcolB j) i
    simpa [B, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hj
  let AL : Matrix (Fin d) (Fin d) L := A.map φ
  let BL : Matrix (Fin d) (Fin d) L := B.map φ
  have hAL_BL : AL * BL = 1 := by
    ext i j
    have hij := congr_arg φ (congr_fun (congr_fun hAB i) j)
    simpa [BL, AL, Matrix.mul_apply, Matrix.one_apply, apply_ite, map_sum, map_mul] using hij
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc_vec : Matrix.vecMul c AL = 0 := by
    ext j
    have hpt := congr_fun hc (cols j)
    simpa [AL, A, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using hpt
  have hci : (Matrix.vecMul (Matrix.vecMul c AL) BL) i = 0 := by simp [hc_vec]
  rw [Matrix.vecMul_vecMul, hAL_BL] at hci
  simpa [Matrix.vecMul_one] using hci

/-- Scalar extension of a submodule `U ≤ (ι → K)` along a field homomorphism `φ : K →+* L`. -/
def extendSubmodule {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {ι : Type*} (U : Submodule K (ι → K)) : Submodule L (ι → L) :=
  Submodule.span L ((fun x a => φ (x a)) '' (U : Set (ι → K)))

lemma finrank_extendSubmodule {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Submodule K (ι → K)) :
    Module.finrank L (extendSubmodule φ U) = Module.finrank K U := by
  let B := Module.finBasis K U
  let b : Fin (Module.finrank K U) → (ι → K) := fun i => (B i : ι → K)
  have hb_li : LinearIndependent K b := by
    change LinearIndependent K (U.subtype ∘ B)
    exact B.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  let bL : Fin (Module.finrank K U) → (ι → L) := fun i a => φ (b i a)
  have hbL_li : LinearIndependent L bL := linearIndependent_map_field φ b hb_li
  have hspan_eq : extendSubmodule φ U = Submodule.span L (Set.range bL) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_span : (⟨u, hu⟩ : U) = ∑ i, (B.repr ⟨u, hu⟩ i) • B i :=
        (B.sum_repr ⟨u, hu⟩).symm
      let coeffs := B.repr ⟨u, hu⟩
      have hu_eq : u = ∑ i, coeffs i • b i :=
        (congr_arg Subtype.val hu_span).trans (by simp only [coeffs, b, Submodule.coe_sum, SetLike.val_smul])
      have hmap : (fun x a => φ (x a)) u = ∑ i, φ (coeffs i) • bL i := by
        ext a
        dsimp only
        conv_lhs => rw [hu_eq]
        simp only [bL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      rw [hmap]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨b i, (B i).2, rfl⟩
  rw [hspan_eq, finrank_span_eq_card hbL_li, Fintype.card_fin]

private lemma noZeroWeightSubset_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {ι : Type*} {w : ι → K} (hw : NoZeroWeightSubset w) :
    NoZeroWeightSubset (fun i => φ (w i)) := by
  intro S hSne hsum
  apply hw S hSne
  apply φ.injective
  simpa [map_sum, φ.map_zero] using hsum

lemma hadamardPow_extendSubmodule_orth {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {ι : Type*} [Fintype ι] (w : ι → K) (U : Submodule K (ι → K)) (k : ℕ)
    (horth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow (extendSubmodule φ U) i,
      ∀ y ∈ hadamardPow (extendSubmodule φ U) j,
        wPair (fun a => φ (w a)) x y = 0 := by
  have hpow_span : ∀ r : ℕ, 1 ≤ r →
      hadamardPow (extendSubmodule φ U) r ≤
        Submodule.span L ((fun x a => φ (x a)) '' (hadamardPow U r : Set (ι → K))) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r' ih =>
      cases r' with
      | zero =>
        rw [hadamardPow_one, hadamardPow_one]
        exact le_rfl
      | succ r'' =>
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, y, hy, rfl⟩
        have hx' := ih (by omega) hx
        refine Submodule.span_induction (p := fun v _ => v * y ∈ _)
          (by
            rintro _ ⟨x₀, hx₀, rfl⟩
            refine Submodule.span_induction (p := fun z _ => (fun a => φ (x₀ a)) * z ∈ _)
              (by
                rintro _ ⟨y₀, hy₀, rfl⟩
                refine Submodule.subset_span ⟨x₀ * y₀, mul_mem_hadamardProd hx₀ hy₀, ?_⟩
                ext a; simp [map_mul])
              (by simp)
              (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
              (fun c _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha)
              hy)
          (by simp)
          (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
          (fun c _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha)
          hx'
  intro i j hi hj hij x hx y hy
  have hx' := hpow_span i hi hx
  have hy' := hpow_span j hj hy
  refine Submodule.span_induction (p := fun u _ => wPair (fun a => φ (w a)) u y = 0)
    (by
      rintro _ ⟨x₀, hx₀, rfl⟩
      refine Submodule.span_induction (p := fun v _ => wPair (fun a => φ (w a)) (fun a => φ (x₀ a)) v = 0)
        (by
          rintro _ ⟨y₀, hy₀, rfl⟩
          have h0 : wPair w x₀ y₀ = 0 := horth i j hi hj hij x₀ hx₀ y₀ hy₀
          have hmap : wPair (fun a => φ (w a)) (fun a => φ (x₀ a)) (fun a => φ (y₀ a)) =
              φ (wPair w x₀ y₀) := by
            simp [wPair, map_sum, map_mul]
          rw [hmap, h0, φ.map_zero])
        (by simp [wPair])
        (fun _ _ _ _ ha hb => by simp only [wPair, Pi.add_apply, mul_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb, add_zero])
        (fun c z _ ha => by
          have : wPair (fun a => φ (w a)) (fun a => φ (x₀ a)) (c • z) =
              c * wPair (fun a => φ (w a)) (fun a => φ (x₀ a)) z := by
            simp [wPair, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this, ha, mul_zero])
        hy')
    (by simp [wPair])
    (fun _ _ _ _ ha hb => by simp only [wPair, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb, add_zero])
    (fun c z _ ha => by
      have : wPair (fun a => φ (w a)) (c • z) y = c * wPair (fun a => φ (w a)) z y := by
        simp [wPair, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, ha, mul_zero])
    hx'

end ScalarExtension

section MainTheorems

/-- **Theorem 1A (Arbitrary-Field Multilinear Weighted Fermat Bound)**:
    Over **any** field `K` (including any finite field `𝔽_q` of arbitrary characteristic,
    even `p = 2`), if `w : ι → K` has no nonempty zero-weight subset and `U ≤ (ι → K)`
    satisfies `⟨U^i, U^j⟩_w = 0` for all `1 ≤ i, j` with `i + j ≤ k`, then
    `k * finrank K U ≤ Fintype.card ι + k - 2`. -/
theorem weighted_fermat_N_div_k_general [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    {k : ℕ} (hk : 2 ≤ k)
    (horth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    k * Module.finrank K U ≤ Fintype.card ι + k - 2 := by
  let : Infinite (RatFunc K) := infinite_ratFunc K
  let φ : K →+* RatFunc K := RatFunc.C
  have hwL : NoZeroWeightSubset (fun a => φ (w a)) := noZeroWeightSubset_map φ hw
  let UL := extendSubmodule φ U
  have horthL := hadamardPow_extendSubmodule_orth φ w U k horth
  have hbound := weighted_fermat_N_div_k hwL UL hk horthL
  rwa [finrank_extendSubmodule φ U] at hbound

private lemma polarize_prod_identity {R : Type*} [CommRing R] (r : ℕ) (x : Fin r → R) :
    ∑ S : Finset (Fin r), (-1 : R) ^ (r - S.card) * (∑ i ∈ S, x i) ^ r =
      (Nat.factorial r : R) * ∏ i : Fin r, x i := by
  have hexp : ∀ S : Finset (Fin r),
      (∑ i ∈ S, x i) ^ r =
        ∑ f : Fin r → Fin r, if Finset.univ.image f ⊆ S then ∏ t : Fin r, x (f t) else 0 := fun S => by
    rw [Finset.sum_pow', ← Finset.sum_filter]
    refine Finset.sum_congr (by ext f; simp [Finset.image_subset_iff]) (fun _ _ => rfl)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin r → Fin r,
      (∑ S : Finset (Fin r), (-1 : R) ^ (r - S.card) *
          if Finset.univ.image f ⊆ S then ∏ t : Fin r, x (f t) else 0) =
      if Function.Surjective f then ∏ t : Fin r, x (f t) else 0 := fun f => by
    let I : Finset (Fin r) := Finset.univ.image f
    let F := Finset.univ.filter (fun S : Finset (Fin r) => I ⊆ S)
    rw [show (∑ S : Finset (Fin r), (-1 : R) ^ (r - S.card) * if I ⊆ S then ∏ t, x (f t) else 0) =
        (∑ S ∈ F, (-1 : R) ^ (r - S.card)) * ∏ t, x (f t) by
      rw [Finset.sum_mul, Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring]
    by_cases hsurj : Function.Surjective f
    · have hI : I = Finset.univ := by ext a; simpa [I] using hsurj a
      have hF : F = {Finset.univ} := by ext S; simp [F, hI, Finset.univ_subset_iff]
      simp [hF, hsurj]
    · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin r, a₀ ∉ I := by
        by_contra hall; push Not at hall; exact hsurj fun a => by simpa [I] using hall a
      have hsum0 : ∑ S ∈ F, (-1 : R) ^ (r - S.card) = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not F (fun S => a₀ ∈ S)]
        have hbij : ∑ S ∈ F.filter (fun S => a₀ ∈ S), (-1 : R) ^ (r - S.card) =
            -(∑ S ∈ F.filter (fun S => a₀ ∉ S), (-1 : R) ^ (r - S.card)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun S _ => S.erase a₀)
            (fun S hS => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hS ⊢
              exact ⟨fun b hb => Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hb), hS.1 hb⟩, Finset.notMem_erase a₀ S⟩)
            (fun S₁ h₁ S₂ h₂ h => by rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, h])
            (fun T hT => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hT
              exact ⟨insert a₀ T, by simp [F, hT.1.trans (Finset.subset_insert a₀ T)], Finset.erase_insert hT.2⟩)
            (fun S hS => by
              have hmem := (Finset.mem_filter.mp hS).2
              have hle : S.card ≤ r := by simpa using Finset.card_le_univ S
              have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a₀, hmem⟩
              rw [show r - (S.erase a₀).card = (r - S.card) + 1 by rw [Finset.card_erase_of_mem hmem]; omega,
                pow_succ]; ring)
        rw [hbij, neg_add_cancel]
      simp [hsurj, hsum0]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hprod_eq : ∀ f ∈ Finset.univ.filter (fun f : Fin r → Fin r => Function.Surjective f),
      ∏ t : Fin r, x (f t) = ∏ i : Fin r, x i := fun f hf =>
    Fintype.prod_bijective f ⟨Finite.injective_iff_surjective.mpr (Finset.mem_filter.mp hf).2,
      (Finset.mem_filter.mp hf).2⟩ _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin r → Fin r => Function.Surjective f)).card =
      Fintype.card (Equiv.Perm (Fin r)) :=
    Finset.card_bij (fun f hf => Equiv.ofBijective f
        ⟨Finite.injective_iff_surjective.mpr (Finset.mem_filter.mp hf).2, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congr_arg (fun e : Equiv.Perm (Fin r) => (e : Fin r → Fin r)) h)
      (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.surjective⟩, by ext a; rfl⟩)
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

/-- Polarization over any field `K` satisfying `(Nat.factorial k : K) ≠ 0` (i.e. `char = 0` or `k < char`). -/
theorem polarize_fermat_k_of_factorial_ne_zero [Field K] [Fintype ι]
    (w : ι → K) (U : Submodule K (ι → K)) (k : ℕ)
    (hfact : (Nat.factorial k : K) ≠ 0)
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ j = 0) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0 := by
  have hfact_r : ∀ r : ℕ, r ≤ k → (Nat.factorial r : K) ≠ 0 := fun r hrk hzero => by
    apply hfact
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hrk
    rw [hm, Nat.cast_mul, hzero, zero_mul]
  have hmult : ∀ (r : ℕ), 2 ≤ r → r ≤ k → ∀ (u : Fin r → (ι → K)), (∀ t, u t ∈ U) →
      ∑ a : ι, w a * ∏ t : Fin r, u t a = 0 := fun r hr hrk u hu => by
    apply mul_left_cancel₀ (hfact_r r hrk)
    rw [mul_zero, Finset.mul_sum,
      show ∑ a : ι, (Nat.factorial r : K) * (w a * ∏ t, u t a) =
        ∑ a : ι, w a * ((Nat.factorial r : K) * ∏ t, u t a) from Finset.sum_congr rfl fun _ _ => by ring]
    simp_rw [← polarize_prod_identity r (fun t => u t _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [show ∑ a : ι, w a * ((-1 : K) ^ (r - S.card) * (∑ t ∈ S, u t a) ^ r) =
        (-1 : K) ^ (r - S.card) * ∑ a : ι, w a * ((∑ t ∈ S, u t) a) ^ r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_apply]; ring,
      hpow r hr hrk (∑ t ∈ S, u t) (U.sum_mem fun t _ => hu t), mul_zero]
  have hprod_span : ∀ (r : ℕ), 1 ≤ r → hadamardPow U r ≤ Submodule.span K
      {z : ι → K | ∃ u : Fin r → (ι → K), (∀ t, u t ∈ U) ∧ z = ∏ t : Fin r, u t} := by
    intro r hr; induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => rw [hadamardPow_one]; exact fun z hz => Submodule.subset_span ⟨fun _ => z, fun _ => hz, by simp⟩
      | succ r' =>
        refine Submodule.span_le.mpr fun _ ⟨x, hx, y, hy, h⟩ => h ▸ Submodule.span_induction
          (p := fun v _ => v * y ∈ _)
          (by rintro _ ⟨u, hu, rfl⟩
              refine Submodule.subset_span ⟨Fin.snoc u y,
                fun t => Fin.lastCases (by simp [hy]) (fun i => by simp [hu i]) t, ?_⟩
              symm; rw [Fin.prod_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc])
          (by simp) (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
          (fun _ _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) (ih (by omega) hx)
  have hpow_mul : ∀ i j : ℕ, ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, x * y ∈ hadamardPow U (i + j) := by
    intro i j; induction j with
    | zero =>
      intro x hx y hy; rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
      rw [show x * (α • (1 : ι → K)) = α • x by ext a; simp; ring, Nat.add_zero]
      exact (hadamardPow U i).smul_mem α hx
    | succ j ih =>
      intro x hx y hy
      refine Submodule.span_induction (p := fun v _ => x * v ∈ hadamardPow U (i + (j + 1)))
        (by rintro _ ⟨y₁, hy₁, u, hu, rfl⟩
            rw [show x * (y₁ * u) = (x * y₁) * u by ring, ← Nat.add_assoc]
            exact mul_mem_hadamardProd (ih x hx y₁ hy₁) hu)
        (by simp) (fun _ _ _ _ ha hb => by rw [mul_add]; exact (hadamardPow U _).add_mem ha hb)
        (fun _ _ _ ha => by rw [mul_smul_comm]; exact (hadamardPow U _).smul_mem _ ha) hy
  intro i j hi hj hij x hx y hy
  rw [show wPair w x y = ∑ a : ι, w a * (x * y) a from Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]]
  refine Submodule.span_induction (p := fun v _ => ∑ a : ι, w a * v a = 0)
    (by rintro _ ⟨u, hu, rfl⟩
        rw [show ∑ a : ι, w a * (∏ t, u t) a = ∑ a : ι, w a * ∏ t, u t a from
          Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_apply]]
        exact hmult (i + j) (by omega) hij u hu)
    (by simp)
    (fun _ _ _ _ ha hb => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero])
    (fun c a _ ha => by
      rw [show ∑ i : ι, w i * (c • a) i = c * ∑ i : ι, w i * a i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp; ring, ha, mul_zero])
    (hprod_span (i + j) (by omega) (hpow_mul i j x hx y hy))

/-- **Theorem 1B (Weighted $k$-th Power-Sum Self-Orthogonal Code Bound for `p = 0 ∨ k < p`)**: -/
theorem weighted_fermat_N_div_k_of_factorial_ne_zero [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    {k : ℕ} (hk : 2 ≤ k) (hfact : (Nat.factorial k : K) ≠ 0)
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ j = 0) :
    k * Module.finrank K U ≤ Fintype.card ι + k - 2 :=
  weighted_fermat_N_div_k_general hw U hk
    (polarize_fermat_k_of_factorial_ne_zero w U k hfact hpow)

/-- **Theorem 1C (Finite-Field Specialization for `k < ringChar K`)**:
    Over any finite field `K` of characteristic `p > k` (or characteristic `0`), any
    `w`-weighted `k`-power-sum self-orthogonal linear code `U ≤ (ι → K)` with no zero-sum
    weight subset satisfies `k * dim_K U ≤ |ι| + k - 2`. -/
theorem higher_order_self_orthogonal_code_bound [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    {k : ℕ} (hk : 2 ≤ k) (hp : ringChar K = 0 ∨ k < ringChar K)
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ j = 0) :
    k * Module.finrank K U ≤ Fintype.card ι + k - 2 := by
  have hfact : (Nat.factorial k : K) ≠ 0 := by
    intro hzero
    rw [ringChar.spec] at hzero
    rcases hp with h0 | hlt
    · rw [h0, zero_dvd_iff] at hzero
      exact Nat.factorial_ne_zero k hzero
    · have : NeZero (ringChar K) := ⟨by omega⟩
      have hprime : Nat.Prime (ringChar K) :=
        (CharP.char_is_prime_of_pos K (ringChar K)).out
      exact absurd ((Nat.Prime.dvd_factorial hprime).mp hzero) (by omega)
  exact weighted_fermat_N_div_k_of_factorial_ne_zero hw U hk hfact hpow

end MainTheorems

end FiniteFieldFermat
