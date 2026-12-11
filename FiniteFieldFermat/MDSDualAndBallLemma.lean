import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic
import FiniteFieldFermat.MDSProductSingleton
import FiniteFieldFermat.ShorteningGluing
import FiniteFieldFermat.SegreConicMDS

/-!
# `FiniteFieldFermat.MDSDualAndBallLemma`: MDS Duality, High-Dimension Odd-`q` MDS Conjecture, and Ball's Homogeneous Lagrange Zero-Sum Lemma

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Advances the MDS conjecture program in two steps:

1. **Part 1 — Arbitrary-Field MDS Duality (`dualCode`, `dualCode_finrank`, `dualCode_isMDS`)**:
   For any linear code `C ≤ (ι → K)` over any field `K`, defines the Euclidean dual code
   `dualCode C = {w | ∀ v ∈ C, ∑ a, w a * v a = 0}`. Proves that if `C` is `[n, k]` MDS, then
   `dualCode C` is `[n, n - k]` MDS.
   **Immediate corollaries**:
   - `no_mds_q_plus_2_dim_q_sub_1_odd_q`: for odd `q ≥ 3`, no `[q + 2, q - 1]_q` MDS code exists.
   - `no_mds_q_plus_2_dim_q_sub_2_odd_q`: for odd `q ≥ 5`, no `[q + 2, q - 2]_q` MDS code exists.

2. **Part 2 — Affine and Homogeneous `ℙ¹` Lagrange Zero-Sum Identities (Ball 2012 Foundation)**:
   - `lagrange_zero_sum_of_degree_lt`: over any field `K`, for any finite set `B` with `|B| ≥ 2`,
     injective `α : B → K`, and polynomial `f : Polynomial K` of degree `< |B| - 1`,
       `∑ x ∈ B, f.eval (α x) / ∏ y ∈ B.erase x, (α x - α y) = 0`.
   - `homogeneous_lagrange_zero_sum`: the projective `ℙ¹(K)` homogeneous version used in
     Ball (2012) for tangent hyperplane product functions `f_E`: for any `t`-homogeneous
     polynomial `P(u, v) = ∑_{j=0}^t c_j u^{t-j} v^j` and `|B| = t + 2` distinct projective
     points `(u x, v x)` (with `u x ≠ 0` on `B`),
       `∑ x ∈ B, (∑ j ∈ Finset.range (t + 1), c j * (u x)^(t - j) * (v x)^j) /
           ∏ y ∈ B.erase x, (u x * v y - v x * u y) = 0`.
-/

noncomputable section

namespace FiniteFieldFermat.MDSDualAndBallLemma

open PermSlices.WeightedFermatBounds
open FiniteFieldFermat
open FiniteFieldFermat.ShorteningGluing
open FiniteFieldFermat.SegreConicMDS

/-! ### Part 1: Arbitrary-Field MDS Duality & High-Dimension Odd-`q` MDS Conjecture -/

/-- The Euclidean dual code `C^⊥ = {w : ι → K | ∀ v ∈ C, ∑ a, w a * v a = 0}`. -/
def dualCode {K ι : Type*} [Field K] [Fintype ι] (C : Submodule K (ι → K)) :
    Submodule K (ι → K) where
  carrier := {w | ∀ v ∈ C, ∑ a : ι, w a * v a = 0}
  add_mem' {w₁ w₂} h₁ h₂ v hv := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁ v hv, h₂ v hv, add_zero]
  zero_mem' v _ := by simp
  smul_mem' c {w} hw v hv := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hw v hv, mul_zero]

@[simp]
lemma mem_dualCode_iff {K ι : Type*} [Field K] [Fintype ι] (C : Submodule K (ι → K)) (w : ι → K) :
    w ∈ dualCode C ↔ ∀ v ∈ C, ∑ a : ι, w a * v a = 0 := Iff.rfl

/-- For any `[n, k]` MDS code `C ≤ (ι → K)` with `k ≤ n`, `finrank K (dualCode C) = n - k`. -/
theorem dualCode_finrank_of_isMDS {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hmds : IsMDS C) :
    Module.finrank K (dualCode C) = Fintype.card ι - Module.finrank K C := by
  let k : ℕ := Module.finrank K C
  have hkN : k ≤ Fintype.card ι := by
    calc k ≤ Module.finrank K (ι → K) := Submodule.finrank_le C
      _ = Fintype.card ι := by simp
  -- Define the pairing map `Φ : (ι → K) →ₗ[K] (C →ₗ[K] K)` whose kernel is `dualCode C`
  let Φ : (ι → K) →ₗ[K] (C →ₗ[K] K) :=
    { toFun := fun w =>
        { toFun := fun v => ∑ a : ι, w a * v.1 a
          map_add' := fun u v => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring }
      map_add' := fun w₁ w₂ => by
        ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext v; simp [mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker Φ = dualCode C := by
    ext w
    simp only [LinearMap.mem_ker, mem_dualCode_iff, Φ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h v hv
      have := LinearMap.congr_fun h ⟨v, hv⟩
      simpa using this
    · intro h
      ext ⟨v, hv⟩
      simpa using h v hv
  -- Show `Φ` is surjective using any `k`-subset `P ⊆ ι` (on which `res_P : C → (P → K)` is bijective!)
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro φ
    obtain ⟨P, _, hP_card⟩ := Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset ι).card by
      rw [Finset.card_univ]; exact hkN)
    let resP : C →ₗ[K] (P → K) := (restrictLM (Subtype.val : P → ι)).domRestrict C
    have hres_inj : Function.Injective resP := isMDS_restrict_inj hmds (by omega)
    have hres_surj : Function.Surjective resP := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resP
      have hker0 : LinearMap.ker resP = ⊥ := LinearMap.ker_eq_bot.mpr hres_inj
      rw [hker0, finrank_bot, add_zero] at hrn
      have htop : LinearMap.range resP = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrn]; simp [hP_card, k])
      exact LinearMap.range_eq_top.mp htop
    let eP : C ≃ₗ[K] (P → K) := LinearEquiv.ofBijective resP ⟨hres_inj, hres_surj⟩
    -- Define `w : ι → K` supported on `P` by `w a = φ (eP.symm (Pi.single ⟨a, ha⟩ 1))`
    let w : ι → K := fun a =>
      if ha : a ∈ P then φ (eP.symm (Pi.single (⟨a, ha⟩ : P) (1 : K))) else 0
    refine ⟨w, ?_⟩
    ext ⟨v, hvC⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    -- Expand `⟨v, hvC⟩ = eP.symm (eP ⟨v, hvC⟩) = ∑ p : P, v p.1 • eP.symm (Pi.single p 1)`
    have hv_exp : (⟨v, hvC⟩ : C) = ∑ p : P, (v p.1) • eP.symm (Pi.single p (1 : K)) := by
      apply eP.injective
      rw [map_sum]
      ext q
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single q]
      · simp [eP, resP, restrictLM]
      · intro p _ hpq; simp [hpq.symm]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    conv_rhs => rw [hv_exp, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ P) (fun a _ haP => by simp [w, haP])]
    rw [← Finset.sum_coe_sort P (fun a => w a * v a)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [w, p.2, ↓reduceDIte, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hsurj, finrank_top, hker] at hrn
  have hdom : Module.finrank K (ι → K) = Fintype.card ι := by simp
  have hcod : Module.finrank K (C →ₗ[K] K) = k := by simp [k]
  rw [hdom, hcod] at hrn
  omega

/-- **Arbitrary-Field MDS Duality Theorem**:
    If `C ≤ (ι → K)` is an `[n, k]` MDS code over any field `K`, then `dualCode C` is an
    `[n, n - k]` MDS code. -/
theorem dualCode_isMDS {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hmds : IsMDS C) :
    IsMDS (dualCode C) := by
  intro w hw hwne
  rw [dualCode_finrank_of_isMDS C hmds]
  by_contra hgt
  push Not at hgt
  let Z : Finset ι := Finset.univ.filter (fun a : ι => w a = 0)
  let U : Finset ι := Finset.univ \ Z
  have hU_card : U.card ≤ Module.finrank K C := by
    have hZ_sub : Z ⊆ Finset.univ := Finset.subset_univ _
    have hU_eq : U.card = Fintype.card ι - Z.card := by
      rw [show U = Finset.univ \ Z from rfl, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hZ_sub, Finset.card_univ]
    change Fintype.card ι - Module.finrank K C - 1 < Z.card at hgt
    have hkN : Module.finrank K C ≤ Fintype.card ι := by
      calc Module.finrank K C ≤ Module.finrank K (ι → K) := Submodule.finrank_le C
        _ = Fintype.card ι := by simp
    omega
  -- Since `|U| ≤ dim C`, `res_U : C → (U → K)` is surjective!
  have hsurj_U : C.map (restrictLM (Subtype.val : U → ι)) = ⊤ :=
    isMDS_restrict_eq_top_of_card_le hmds hU_card
  apply hwne
  ext a
  by_cases haZ : a ∈ Z
  · exact (Finset.mem_filter.mp haZ).2
  · have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haZ⟩
    have hmem : (Pi.single (⟨a, haU⟩ : U) (1 : K)) ∈ C.map (restrictLM (Subtype.val : U → ι)) := by
      rw [hsurj_U]; exact Submodule.mem_top
    obtain ⟨v, hvC, hv_eq⟩ := Submodule.mem_map.mp hmem
    have hdot := hw v hvC
    have hsum_U : ∑ x : ι, w x * v x = ∑ x ∈ U, w x * v x := by
      refine (Finset.sum_subset (Finset.subset_univ U) fun x _ hxU => ?_).symm
      have hxZ : x ∈ Z := by
        by_contra hnot; exact hxU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
      rw [(Finset.mem_filter.mp hxZ).2, zero_mul]
    rw [hsum_U] at hdot
    rw [Finset.sum_eq_single a] at hdot
    · have hva : v a = 1 := by
        have h := congr_fun hv_eq ⟨a, haU⟩
        simpa [restrictLM] using h
      rw [hva, mul_one] at hdot
      exact hdot
    · intro b hbU hba
      have hvb : v b = 0 := by
        have h := congr_fun hv_eq ⟨b, hbU⟩
        have hne : (⟨b, hbU⟩ : U) ≠ ⟨a, haU⟩ := fun heq => hba (congr_arg Subtype.val heq)
        simpa [restrictLM, hne] using h
      rw [hvb, mul_zero]
    · intro hnot; exact absurd haU hnot

/-- **Odd-`q`, `k = q - 1` MDS Conjecture**:
    For any odd-order finite field `K` (`2 ≠ 0`), no `[q + 2, q - 1]_q` MDS code exists! -/
theorem no_mds_q_plus_2_dim_q_sub_1_odd_q {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = Fintype.card K - 1) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False := by
  have hq3 : 3 ≤ Fintype.card K := card_ge_three_of_two_ne_zero K h2
  have hdual_dim : Module.finrank K (dualCode C) = 3 := by
    rw [dualCode_finrank_of_isMDS C hmds, hC_dim, hN]; omega
  exact no_mds_q_plus_2_dim_3_odd_q h2 (dualCode C) hdual_dim (dualCode_isMDS C hmds) hN

/-- **Odd-`q`, `k = q - 2` MDS Conjecture (`q ≥ 5`)**:
    For any odd-order finite field `K` with `5 ≤ |K|`, no `[q + 2, q - 2]_q` MDS code exists! -/
theorem no_mds_q_plus_2_dim_q_sub_2_odd_q {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0) (hq5 : 5 ≤ Fintype.card K)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = Fintype.card K - 2) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False := by
  have hdual_dim : Module.finrank K (dualCode C) = 4 := by
    rw [dualCode_finrank_of_isMDS C hmds, hC_dim, hN]; omega
  exact no_mds_q_plus_2_dim_4_odd_q h2 hq5 (dualCode C) hdual_dim (dualCode_isMDS C hmds) hN

/-! ### Part 2: Affine & Homogeneous `ℙ¹` Lagrange Zero-Sum Identities (Ball 2012 Engine) -/

/-- **Affine Lagrange Zero-Sum Identity**:
    Over any field `K`, for any finite set `B` (`|B| ≥ 2`), injective `α : B → K`, and polynomial
    `f : Polynomial K` with `f = 0 ∨ f.natDegree < B.card - 1`,
      `∑ x ∈ B, f.eval (α x) / ∏ y ∈ B.erase x, (α x - α y) = 0`. -/
theorem lagrange_zero_sum_of_degree_lt {K ι : Type*} [Field K] [DecidableEq K] [DecidableEq ι]
    (B : Finset ι) (hB : 2 ≤ B.card) (α : ι → K) (hα : Set.InjOn α (B : Set ι))
    (f : Polynomial K) (hdeg : f = 0 ∨ f.natDegree < B.card - 1) :
    (∑ x ∈ B, f.eval (α x) / (∏ y ∈ B.erase x, (α x - α y))) = 0 := by
  -- Build the Lagrange interpolating polynomial `L` of degree `≤ B.card - 1`
  let denom : ι → K := fun x => ∏ y ∈ B.erase x, (α x - α y)
  have hdenom_ne : ∀ x ∈ B, denom x ≠ 0 := by
    intro x hx
    refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyB : y ∈ B := (Finset.mem_erase.mp hy).2
    exact sub_ne_zero.mpr fun h => hyx (hα hx hyB h).symm
  let basisPoly : ι → Polynomial K := fun x =>
    ∏ y ∈ B.erase x, (Polynomial.X - Polynomial.C (α y))
  have hbp_monic : ∀ x ∈ B, (basisPoly x).Monic := fun x _ =>
    Polynomial.monic_prod_of_monic _ _ fun y _ => Polynomial.monic_X_sub_C (α y)
  have hbp_deg : ∀ x ∈ B, (basisPoly x).natDegree = B.card - 1 := by
    intro x hx
    rw [show basisPoly x = ∏ y ∈ B.erase x, (Polynomial.X - Polynomial.C (α y)) from rfl,
      Polynomial.natDegree_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C (α y))]
    simp [Finset.card_erase_of_mem hx]
  let L : Polynomial K := ∑ x ∈ B, Polynomial.C (f.eval (α x) / denom x) * basisPoly x
  have hL_deg : L.natDegree ≤ B.card - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [hbp_deg x hx])
  -- `L` agrees with `f` at every `α x` (`x ∈ B`)
  have hL_eval : ∀ x ∈ B, L.eval (α x) = f.eval (α x) := by
    intro x hx
    rw [show L.eval (α x) = Polynomial.evalRingHom (α x) L from rfl, map_sum]
    rw [Finset.sum_eq_single x]
    · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      have hev_bp : (basisPoly x).eval (α x) = denom x := by
        simp only [basisPoly, denom, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
      rw [hev_bp, div_mul_cancel₀ _ (hdenom_ne x hx)]
    · intro z hz hzx
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      have hx_in : x ∈ B.erase z := Finset.mem_erase.mpr ⟨hzx.symm, hx⟩
      have hev0 : (basisPoly z).eval (α x) = 0 := by
        simp only [basisPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero hx_in (sub_self (α x))
      rw [hev0, mul_zero]
    · intro hx'; exact absurd hx hx'
  -- Hence `L - f = 0` (degree `< B.card`, vanishes on `α '' B`)!
  have hLf : L = f := by
    have hdiff_deg : (L - f).natDegree < B.card := by
      have hf_le : f.natDegree ≤ B.card - 1 := by
        rcases hdeg with rfl | hlt; simp; omega
      calc (L - f).natDegree ≤ max L.natDegree f.natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ B.card - 1 := max_le hL_deg hf_le
        _ < B.card := by omega
    exact sub_eq_zero.mp (poly_eq_zero_of_eval_zero_on_finset B α hα (L - f) hdiff_deg
      (fun x hx => by simp [hL_eval x hx]))
  -- Extract coefficient of `X^(B.card - 1)` from `L = f`:
  have hcoeff_f : f.coeff (B.card - 1) = 0 := by
    rcases hdeg with rfl | hlt
    · simp
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hcoeff_L : L.coeff (B.card - 1) = ∑ x ∈ B, f.eval (α x) / denom x := by
    have hsum_c : L.coeff (B.card - 1) = ∑ x ∈ B,
        (Polynomial.C (f.eval (α x) / denom x) * basisPoly x).coeff (B.card - 1) := by
      change (Polynomial.lcoeff K (B.card - 1)) L = _; rw [map_sum]; rfl
    rw [hsum_c]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Polynomial.coeff_C_mul]
    have hlc : (basisPoly x).coeff (B.card - 1) = 1 := by
      have h1 := (hbp_monic x hx).leadingCoeff
      rwa [Polynomial.leadingCoeff, hbp_deg x hx] at h1
    rw [hlc, mul_one]
  rw [← hcoeff_L, hLf, hcoeff_f]

/-- **Homogeneous `ℙ¹(K)` Lagrange Zero-Sum Identity (Ball 2012 Tangent Interpolation Engine)**:
    Over any field `K`, let `B` have cardinality `t + 2`, let `u, v : ι → K` satisfy `u x ≠ 0`
    on `B` and `u x * v y - v x * u y ≠ 0` for all distinct `x, y ∈ B` (i.e., `[u x : v x]` are
    distinct points of `ℙ¹(K)`). Then for **any** `t`-homogeneous polynomial
    `P(u, v) = ∑_{j=0}^t c_j * u^(t - j) * v^j`:
      `∑ x ∈ B, (∑ j ∈ Finset.range (t + 1), c j * (u x)^(t - j) * (v x)^j) /
          ∏ y ∈ B.erase x, (u x * v y - v x * u y) = 0`. -/
theorem homogeneous_lagrange_zero_sum {K ι : Type*} [Field K] [DecidableEq K] [DecidableEq ι]
    (B : Finset ι) (t : ℕ) (hB : B.card = t + 2)
    (u v : ι → K) (hu : ∀ x ∈ B, u x ≠ 0)
    (hdet : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → u x * v y - v x * u y ≠ 0)
    (c : ℕ → K) :
    (∑ x ∈ B, (∑ j ∈ Finset.range (t + 1), c j * (u x) ^ (t - j) * (v x) ^ j) /
        (∏ y ∈ B.erase x, (u x * v y - v x * u y))) = 0 := by
  let α : ι → K := fun x => v x / u x
  have hα_inj : Set.InjOn α (B : Set ι) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := (div_eq_div_iff (hu x hx) (hu y hy)).mp hxy
    exact hdet x hx y hy hne (by linear_combination -h1)
  let f : Polynomial K := ∑ j ∈ Finset.range (t + 1), Polynomial.C (c j) * Polynomial.X ^ j
  have hf_deg : f = 0 ∨ f.natDegree < B.card - 1 := by
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · right
      have hle : f.natDegree ≤ t := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hj_lt : j < t + 1 := Finset.mem_range.mp hj
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
      omega
  have haff := lagrange_zero_sum_of_degree_lt B (by omega) α hα_inj f hf_deg
  -- Relate each summand to the affine summand up to the global constant `((-1)^(t+1) * ∏ y ∈ B, u y)⁻¹`!
  let Uprod : K := ∏ y ∈ B, u y
  have hUprod_ne : Uprod ≠ 0 := Finset.prod_ne_zero_iff.mpr hu
  have hterm : ∀ x ∈ B,
      (∑ j ∈ Finset.range (t + 1), c j * (u x) ^ (t - j) * (v x) ^ j) /
        (∏ y ∈ B.erase x, (u x * v y - v x * u y)) =
      ((-1 : K) ^ (t + 1) * Uprod)⁻¹ * (f.eval (α x) / (∏ y ∈ B.erase x, (α x - α y))) := by
    intro x hx
    have hux : u x ≠ 0 := hu x hx
    have hnum : (∑ j ∈ Finset.range (t + 1), c j * (u x) ^ (t - j) * (v x) ^ j) =
        (u x) ^ t * f.eval (α x) := by
      have hfev : f.eval (α x) = ∑ j ∈ Finset.range (t + 1), c j * (v x / u x) ^ j := by
        rw [show f.eval (α x) = Polynomial.evalRingHom (α x) f from rfl, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [α]
      rw [hfev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : (t - j) + j = t := Nat.sub_add_cancel hj_le
      rw [div_pow]
      have hpow : (u x) ^ t = (u x) ^ (t - j) * (u x) ^ j := by rw [← pow_add, hexp]
      rw [hpow]
      field_simp [pow_ne_zero j hux]
    have hden_eq : (∏ y ∈ B.erase x, (u x * v y - v x * u y)) =
        (-1 : K) ^ (t + 1) * Uprod * (u x) ^ t * (∏ y ∈ B.erase x, (α x - α y)) := by
      have hcard_er : (B.erase x).card = t + 1 := by rw [Finset.card_erase_of_mem hx, hB]; omega
      have hfac : ∀ y ∈ B.erase x, u x * v y - v x * u y = (-1 : K) * (u x * u y) * (α x - α y) := by
        intro y hy
        have huy : u y ≠ 0 := hu y (Finset.mem_erase.mp hy).2
        simp only [α]
        field_simp [hux, huy]
        ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard_er]
      have hUsplit : u x * (∏ y ∈ B.erase x, u y) = Uprod := Finset.mul_prod_erase B u hx
      calc (-1 : K) ^ (t + 1) * ((u x) ^ (t + 1) * ∏ y ∈ B.erase x, u y) * ∏ y ∈ B.erase x, (α x - α y)
          = (-1 : K) ^ (t + 1) * (u x * ∏ y ∈ B.erase x, u y) * (u x) ^ t * ∏ y ∈ B.erase x, (α x - α y) := by
            rw [pow_succ]; ring
        _ = (-1 : K) ^ (t + 1) * Uprod * (u x) ^ t * ∏ y ∈ B.erase x, (α x - α y) := by rw [hUsplit]
    rw [hnum, hden_eq]
    have hux_t : (u x) ^ t ≠ 0 := pow_ne_zero t hux
    have hneg1 : (-1 : K) ^ (t + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hprod_ne : (∏ y ∈ B.erase x, (α x - α y)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hy).1 (hα_inj hx (Finset.mem_erase.mp hy).2 h).symm
    field_simp [hux_t, hneg1, hUprod_ne, hprod_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, haff, mul_zero]

end FiniteFieldFermat.MDSDualAndBallLemma
