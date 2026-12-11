/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds
import FiniteFieldFermat.GRSInverseTheorem
import FiniteFieldFermat.SingletonDefectBounds
import FiniteFieldFermat.GabidulinRigidity

/-!
# Near-MDS (Genus-1) Critical Square Codes: Degree-2 Covers and Quadratic Algebraic Curve Rigidity (Conjecture B2)

This module proves the **second half of Conjecture B** over **any** field `K`
(finite or infinite, arbitrary characteristic) for Near-MDS codes (`HasSingletonDefect C 1`,
i.e., every nonzero codeword vanishes on at most `d = dim C` coordinates) at the
critical square-code boundary `dim (C^2) ≤ 2 * d`:

1. `nearMDS_critical_two_to_one_shift_decomp` (**Theorem 11A: Degree-≤2 Cover & Codim-2 Shift**):
   For any Near-MDS code `C ≤ (ι → K)` of dimension `d ≥ 3` and length `|ι| ≥ 3 * d`
   with `dim (C^2) ≤ 2 * d`, there exist a punctured support `I' ⊆ ι` (`|I'| ≥ |ι| - d`)
   and a map `α : I' → K` whose fibres all have cardinality `≤ 2` (a degree-`≤ 2` cover
   of `ℙ¹`, generalizing the injective `ℙ¹` map of `g = 0`), such that
     `d - 2 ≤ dim (C|_{I'} ⊓ (α ⊙ C|_{I'}))`.
2. `nearMDS_shift_codim_two_bimodule` (**Theorem 11B: Elliptic/Hyperelliptic `K[α]`-Bimodule**):
   Whenever `dim C' = d ≥ 5` and `d - 2 ≤ dim (C' ⊓ (α ⊙ C'))` (with `α * w = 0 → w = 0` on `C'`),
   the descending shift chain `V_0 = C'`, `V_{j+1} = V_j ⊓ T_α⁻¹(V_j)` drops by at most `2`
   per step, producing `v₀ ∈ V_m \ {0}` and `w₀ ∈ V_{m-1} \ span{v₀, α * v₀}` (`m = (d - 1) / 2`)
   so that `C'` contains the two-generator `K[α]`-bimodule
     `span { v₀ * α^j | j ≤ m } ⊔ span { w₀ * α^j | j ≤ m - 1 }`.
3. `nearMDS_quadratic_curve_equation` (**Theorem 11C: Quadratic Plane Curve Equation**):
   Under `dim ((C')^2) ≤ 2 * d`, whenever the quadratic bimodule
   `M = span { v₀^2 * α^j | j ≤ 2m } ⊔ span { v₀ * w₀ * α^j | j ≤ 2m - 1 }` has
   dimension `≥ 2 * d - 1`, `w₀^2` and `α * w₀^2` are linearly dependent modulo `M`,
   yielding `(c₀, c₁) ≠ (0, 0)` and polynomials `A(X)` (deg `≤ 2m - 1`), `B(X)` (deg `≤ 2m`)
   such that every point `a ∈ I'` satisfies the quadratic algebraic curve equation
     `(c₀ + c₁ * α a) * (w₀ a)^2 = A(α a) * v₀ a * w₀ a + B(α a) * (v₀ a)^2`.
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

section NearMDSCover

/-- **Theorem 11A (Near-MDS Degree-≤2 Cover and Codimension-2 Shift Compactness)**:
    Over **any** field `K`, let `C ≤ (ι → K)` have dimension `d ≥ 3`, Singleton defect `≤ 1`
    (`HasSingletonDefect C 1`), length `3 * d ≤ |ι|`, and `dim (C^2) ≤ 2 * d`.
    Then there exist a punctured support `I' : Finset ι` (`|I'| ≥ |ι| - d`) and a map
    `α : I' → K` such that:
    1. every fibre `α⁻¹(λ)` has cardinality at most `2` (degree-`≤ 2` cover);
    2. `dim (C|_{I'}) = d` and `α * w = 0 → w = 0` on `C|_{I'}`;
    3. `d - 2 ≤ dim (C|_{I'} ⊓ (α ⊙ C|_{I'}))`. -/
theorem nearMDS_critical_two_to_one_shift_decomp {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hd : 3 ≤ Module.finrank K C)
    (hdef : HasSingletonDefect C 1)
    (hN : 3 * Module.finrank K C ≤ Fintype.card ι)
    (hsq : Module.finrank K (hadamardPow C 2) ≤ 2 * Module.finrank K C) :
    ∃ (I' : Finset ι) (α : I' → K),
      Fintype.card ι - Module.finrank K C ≤ I'.card ∧
      (∀ lam : K, (Finset.univ.filter (fun a : I' => α a = lam)).card ≤ 2) ∧
      Module.finrank K (C.map (restrictLM (Subtype.val : I' → ι))) = Module.finrank K C ∧
      (∀ w ∈ C.map (restrictLM (Subtype.val : I' → ι)), α * w = 0 → w = 0) ∧
      Module.finrank K C - 2 ≤
        Module.finrank K ↥(C.map (restrictLM (Subtype.val : I' → ι)) ⊓
          (C.map (restrictLM (Subtype.val : I' → ι))).map (LinearMap.mulLeft K α)) := by
  classical
  let d := Module.finrank K C
  -- 1. Pick a pivot set `P` of `C` of cardinality `d` (so `res_P : C → (P → K)` is bijective),
  --    and a subset `S ⊆ P` of cardinality `d - 2`.
  obtain ⟨P, hP_card, hP_inj⟩ := exists_pivot_set C
  let resP : C →ₗ[K] (P → K) := (restrictLM (K := K) (Subtype.val : P → ι)).domRestrict C
  have hP_surj : Function.Surjective resP := by
    have hdim : Module.finrank K C = Module.finrank K (P → K) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hP_card]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hP_inj
  obtain ⟨S, hSP, hS_card⟩ := Finset.exists_subset_card_eq (show d - 2 ≤ P.card by omega)
  let resS : C →ₗ[K] (S → K) := (restrictLM (K := K) (Subtype.val : S → ι)).domRestrict C
  have hresS_surj : Function.Surjective resS := by
    intro g
    let gP : P → K := fun a => if h : a.1 ∈ S then g ⟨a.1, h⟩ else 0
    obtain ⟨v, hv⟩ := hP_surj gP
    refine ⟨v, funext fun a => ?_⟩
    have haP : a.1 ∈ P := hSP a.2
    have hpt := congr_fun hv ⟨a.1, haP⟩
    simpa [resP, resS, restrictLM, gP, a.2] using hpt
  -- 2. Hence `resS_sq : C^2 → (S → K)` is also surjective, so `dim ker(resS_sq) ≤ d + 2`.
  obtain ⟨w₀, hw₀⟩ := hresS_surj (fun _ => (1 : K))
  let resSq : (hadamardPow C 2) →ₗ[K] (S → K) :=
    (restrictLM (K := K) (Subtype.val : S → ι)).domRestrict (hadamardPow C 2)
  have hresSq_surj : Function.Surjective resSq := by
    intro g
    obtain ⟨v, hv⟩ := hresS_surj g
    have hmem2 : w₀.1 * v.1 ∈ hadamardPow C 2 := by
      rw [show hadamardPow C 2 = hadamardProd C C by
        change hadamardProd (hadamardPow C 1) C = hadamardProd C C; rw [hadamardPow_one]]
      exact mul_mem_hadamardProd w₀.2 v.2
    refine ⟨⟨w₀.1 * v.1, hmem2⟩, funext fun a => ?_⟩
    have h1 := congr_fun hw₀ a
    have h2 := congr_fun hv a
    simp only [resSq, resS, LinearMap.domRestrict_apply, restrictLM, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.mul_apply] at h1 h2 ⊢
    rw [h1, h2, one_mul]
  have hkerSq_dim : Module.finrank K (LinearMap.ker resSq) ≤ d + 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker resSq
    rw [LinearMap.range_eq_top.mpr hresSq_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hS_card] at hrk
    omega
  -- 3. `ker resS` has dimension `2`; extract a linearly independent basis `(u, v)`.
  have hkerS_dim : Module.finrank K (LinearMap.ker resS) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker resS
    rw [LinearMap.range_eq_top.mpr hresS_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hS_card] at hrk
    omega
  let K_sub : Submodule K (ι → K) := (LinearMap.ker resS).map C.subtype
  have hK_dim : Module.finrank K K_sub = 2 := by
    rw [(Submodule.equivMapOfInjective C.subtype Subtype.val_injective (LinearMap.ker resS)).finrank_eq.symm]
    exact hkerS_dim
  let b := (Module.finBasis K K_sub).reindex (finCongr hK_dim)
  let u : ι → K := (b ⟨0, by omega⟩).1
  let v : ι → K := (b ⟨1, by omega⟩).1
  rcases (b ⟨0, by omega⟩).2 with ⟨⟨u', hu'C⟩, hu'ker, hu_eq⟩
  rcases (b ⟨1, by omega⟩).2 with ⟨⟨v', hv'C⟩, hv'ker, hv_eq⟩
  dsimp only [Submodule.coe_subtype] at hu_eq hv_eq
  have huC : u ∈ C := by simpa [u, ← hu_eq] using hu'C
  have hvC : v ∈ C := by simpa [v, ← hv_eq] using hv'C
  have huS : ∀ a ∈ S, u a = 0 := fun a ha => by
    rw [show u = u' from hu_eq.symm]
    exact congr_fun (LinearMap.mem_ker.mp hu'ker) ⟨a, ha⟩
  have hvS : ∀ a ∈ S, v a = 0 := fun a ha => by
    rw [show v = v' from hv_eq.symm]
    exact congr_fun (LinearMap.mem_ker.mp hv'ker) ⟨a, ha⟩
  have huv_li : ∀ c₁ c₂ : K, c₁ • u + c₂ • v = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hlin
    let coeffs : Fin 2 → K := ![c₁, c₂]
    have hsum : ∑ i : Fin 2, coeffs i • b i = 0 := by
      apply Subtype.ext; rw [Fin.sum_univ_two]; simpa [coeffs, u, v] using hlin
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent coeffs hsum
    exact ⟨by simpa [coeffs] using h0 ⟨0, by omega⟩, by simpa [coeffs] using h0 ⟨1, by omega⟩⟩
  have hu_ne : u ≠ 0 := fun h => one_ne_zero (huv_li 1 0 (by simp [h])).1
  have hv_ne : v ≠ 0 := fun h => one_ne_zero (huv_li 0 1 (by simp [h])).2
  -- 4. Set `I' := {a ∉ S | u a ≠ 0}` (`|I'| ≥ |ι| - d`) and `α a := v a / u a`.
  let I' : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S ∧ u a ≠ 0)
  let α : I' → K := fun a => v a.1 / u a.1
  have huI'_ne : ∀ a : I', u a.1 ≠ 0 := fun a => (Finset.mem_filter.mp a.2).2.2
  have hI'_card : Fintype.card ι - d ≤ I'.card := by
    have hI'_eq : I' = Finset.univ \ Finset.univ.filter (fun a : ι => u a = 0) := by
      ext a
      simp only [I', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun ⟨_, hu0⟩ => hu0, fun hu0 => ⟨fun haS => hu0 (huS a haS), hu0⟩⟩
    rw [hI'_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hm := hdef u huC hu_ne
    omega
  -- 5. Every fibre `α⁻¹(lam)` has cardinality at most `2`!
  have hfibre : ∀ lam : K, (Finset.univ.filter (fun a : I' => α a = lam)).card ≤ 2 := by
    intro lam
    let F_lam := Finset.univ.filter (fun a : I' => α a = lam)
    let w := v - lam • u
    have hwC : w ∈ C := C.sub_mem hvC (C.smul_mem lam huC)
    have hw_ne : w ≠ 0 := fun h => by
      have := huv_li (-lam) 1 (by
        ext i; have hi := congr_fun h i
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [neg_mul, one_mul, add_comm, ← sub_eq_add_neg]; exact hi)
      exact one_ne_zero this.2
    have hsub : S ∪ F_lam.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        Finset.univ.filter (fun a : ι => w a = 0) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with hxS | hxF
      · simp [w, hvS x hxS, huS x hxS]
      · rcases Finset.mem_map.mp hxF with ⟨a, haF, rfl⟩
        have ha_eq : v a.1 / u a.1 = lam := (Finset.mem_filter.mp haF).2
        simp [w, ← ha_eq, div_mul_cancel₀ _ (huI'_ne a)]
    have hdisj : Disjoint S (F_lam.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [Finset.disjoint_left]; intro x hxS hxF
      rcases Finset.mem_map.mp hxF with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp a.2).2.1 hxS
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hc
    have hm := hdef w hwC hw_ne
    show F_lam.card ≤ 2
    omega
  -- 6. `resI'` is injective on `C` (since `|I'| ≥ 2d ≥ d + 1`), so `dim C' = d`,
  --    and `α * w = 0 → w = 0` on `C'`.
  let resI' := restrictLM (K := K) (Subtype.val : I' → ι)
  let C' := C.map resI'
  have hresI'_inj : Function.Injective (resI'.domRestrict C) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨w, hwC⟩ hw0
    by_contra hwne
    have hwne' : w ≠ 0 := fun h => hwne (Subtype.ext h)
    have hsub : I' ⊆ Finset.univ.filter (fun a : ι => w a = 0) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_fun hw0 ⟨a, ha⟩⟩
    have hc := Finset.card_le_card hsub
    have hm := hdef w hwC hwne'
    omega
  have hC'_dim : Module.finrank K C' = d := by
    have hr := LinearMap.finrank_range_of_inj hresI'_inj
    rwa [show LinearMap.range (resI'.domRestrict C) = C' by ext z; simp [C', Submodule.mem_map]] at hr
  have hα_mul_inj : ∀ w ∈ C', α * w = 0 → w = 0 := by
    rintro _ ⟨w, hwC, rfl⟩ hmul
    by_contra hne
    have hwne : w ≠ 0 := fun h => hne (by subst h; rfl)
    have hv_zeros : (Finset.univ.filter (fun a : I' => v a.1 = 0)).card ≤ 2 := by
      have hsub : S ∪ (Finset.univ.filter (fun a : I' => v a.1 = 0)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          Finset.univ.filter (fun a : ι => v a = 0) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxS | hxF
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS x hxS⟩
        · rcases Finset.mem_map.mp hxF with ⟨a, ha, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      have hdisj : Disjoint S ((Finset.univ.filter (fun a : I' => v a.1 = 0)).map ⟨Subtype.val, Subtype.val_injective⟩) := by
        rw [Finset.disjoint_left]; intro x hxS hxF
        rcases Finset.mem_map.mp hxF with ⟨a, _, rfl⟩
        exact (Finset.mem_filter.mp a.2).2.1 hxS
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hc
      have hm := hdef v hvC hv_ne
      omega
    have hw_zeros : (Finset.univ.filter (fun a : I' => w a.1 = 0)).card ≤ d := by
      have hsub : (Finset.univ.filter (fun a : I' => w a.1 = 0)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          Finset.univ.filter (fun a : ι => w a = 0) := by
        intro x hx; rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map] at hc
      have hm := hdef w hwC hwne
      omega
    have hcov : (Finset.univ : Finset I') ⊆
        Finset.univ.filter (fun a : I' => v a.1 = 0) ∪ Finset.univ.filter (fun a : I' => w a.1 = 0) := by
      intro a _
      have hpt := congr_fun hmul a
      simp only [Pi.mul_apply, Pi.zero_apply, α, div_mul_eq_mul_div, div_eq_zero_iff] at hpt
      rcases hpt with hvw | hu0
      · rcases mul_eq_zero.mp hvw with hv0 | hw0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩)
      · exact absurd hu0 (huI'_ne a)
    have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    simp only [Finset.card_univ, Fintype.card_coe] at hc
    omega
  -- 7. Codimension-2 shift compactness: `dim(C' ⊔ α ⊙ C') ≤ d + 2`, so `dim(C' ⊓ α ⊙ C') ≥ d - 2`.
  have hshift : d - 2 ≤ Module.finrank K ↥(C' ⊓ C'.map (LinearMap.mulLeft K α)) := by
    let u' : I' → K := resI' u
    let Tu' : (I' → K) →ₗ[K] (I' → K) := LinearMap.mulLeft K u'
    have hTu'_inj : Function.Injective Tu' := by
      rw [injective_iff_map_eq_zero]; intro w hw; ext a
      have hpt := congr_fun hw a
      exact (mul_eq_zero.mp (by simpa [Tu', u', resI', restrictLM] using hpt)).resolve_left (huI'_ne a)
    have hC'_sub : C'.map Tu' ≤ (LinearMap.ker resSq).map (resI'.comp (hadamardPow C 2).subtype) := by
      rintro _ ⟨_, ⟨w, hwC, rfl⟩, rfl⟩
      have hmem2 : u * w ∈ hadamardPow C 2 := by
        rw [show hadamardPow C 2 = hadamardProd C C by
          change hadamardProd (hadamardPow C 1) C = hadamardProd C C; rw [hadamardPow_one]]
        exact mul_mem_hadamardProd huC hwC
      have hker : ⟨u * w, hmem2⟩ ∈ LinearMap.ker resSq := by
        rw [LinearMap.mem_ker]; ext a; simp [resSq, restrictLM, huS a.1 a.2]
      exact ⟨⟨u * w, hmem2⟩, hker, by ext a; rfl⟩
    have hαC'_sub : (C'.map (LinearMap.mulLeft K α)).map Tu' ≤
        (LinearMap.ker resSq).map (resI'.comp (hadamardPow C 2).subtype) := by
      rintro _ ⟨_, ⟨_, ⟨w, hwC, rfl⟩, rfl⟩, rfl⟩
      have hmem2 : v * w ∈ hadamardPow C 2 := by
        rw [show hadamardPow C 2 = hadamardProd C C by
          change hadamardProd (hadamardPow C 1) C = hadamardProd C C; rw [hadamardPow_one]]
        exact mul_mem_hadamardProd hvC hwC
      have hker : ⟨v * w, hmem2⟩ ∈ LinearMap.ker resSq := by
        rw [LinearMap.mem_ker]; ext a; simp [resSq, restrictLM, hvS a.1 a.2]
      refine ⟨⟨v * w, hmem2⟩, hker, ?_⟩
      ext a
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, resI', restrictLM,
        LinearMap.coe_mk, AddHom.coe_mk, Tu', LinearMap.mulLeft_apply, Pi.mul_apply, u', α]
      field_simp [huI'_ne a]
    have hsup_le : (C' ⊔ C'.map (LinearMap.mulLeft K α)).map Tu' ≤
        (LinearMap.ker resSq).map (resI'.comp (hadamardPow C 2).subtype) := by
      rw [Submodule.map_sup]; exact sup_le hC'_sub hαC'_sub
    have hsup_dim : Module.finrank K ↥(C' ⊔ C'.map (LinearMap.mulLeft K α)) ≤ d + 2 := by
      have h1 := (Submodule.equivMapOfInjective Tu' hTu'_inj (C' ⊔ C'.map (LinearMap.mulLeft K α))).finrank_eq
      have h2 := Submodule.finrank_mono hsup_le
      have h3 := Submodule.finrank_map_le (resI'.comp (hadamardPow C 2).subtype) (LinearMap.ker resSq)
      omega
    have hα_dim : Module.finrank K (C'.map (LinearMap.mulLeft K α)) = d := by
      have hinj : Function.Injective ((LinearMap.mulLeft K α).domRestrict C') := by
        intro x y hxy; apply Subtype.ext
        have h0 : α * (x.1 - y.1) = 0 := by
          simp only [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply] at hxy
          rw [mul_sub, sub_eq_zero]; exact hxy
        exact sub_eq_zero.mp (hα_mul_inj (x.1 - y.1) (C'.sub_mem x.2 y.2) h0)
      have hr := LinearMap.finrank_range_of_inj hinj
      rwa [show LinearMap.range ((LinearMap.mulLeft K α).domRestrict C') = C'.map (LinearMap.mulLeft K α) by
        ext z; simp [Submodule.mem_map], hC'_dim] at hr
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq C' (C'.map (LinearMap.mulLeft K α))
    omega
  exact ⟨I', α, hI'_card, hfibre, hC'_dim, hα_mul_inj, hshift⟩

end NearMDSCover

section EllipticBimoduleAndCurve

/-- **Theorem 11B (Codimension-2 Shift Chain to Elliptic/Hyperelliptic `K[α]`-Bimodule)**:
    Let `C' ≤ (I' → K)` have dimension `d ≥ 5`, `α : I' → K` satisfy `α * w = 0 → w = 0` on `C'`,
    and `d - 2 ≤ dim (C' ⊓ (α ⊙ C'))`. Letting `m := (d - 1) / 2` (`m ≥ 2`), there exist
    `v₀, w₀ ∈ C'` such that:
    1. `v₀ ≠ 0` and `v₀ * α^j ∈ C'` for all `j ≤ m`;
    2. `w₀ ∉ span_K {v₀, α * v₀}` and `w₀ * α^j ∈ C'` for all `j ≤ m - 1`. -/
theorem nearMDS_shift_codim_two_bimodule {K I' : Type*} [Field K] [Fintype I']
    (C' : Submodule K (I' → K)) (hd : 5 ≤ Module.finrank K C')
    (α : I' → K) (hα_inj : ∀ w ∈ C', α * w = 0 → w = 0)
    (hshift : Module.finrank K C' - 2 ≤ Module.finrank K ↥(C' ⊓ C'.map (LinearMap.mulLeft K α))) :
    let m := (Module.finrank K C' - 1) / 2
    ∃ v₀ ∈ C', ∃ w₀ ∈ C',
      v₀ ≠ 0 ∧
      (∀ j : ℕ, j ≤ m → (fun a => v₀ a * (α a) ^ j) ∈ C') ∧
      w₀ ∉ Submodule.span K ({v₀, α * v₀} : Set (I' → K)) ∧
      (∀ j : ℕ, j ≤ m - 1 → (fun a => w₀ a * (α a) ^ j) ∈ C') := by
  let d := Module.finrank K C'
  let m := (d - 1) / 2
  let T : (I' → K) →ₗ[K] (I' → K) := LinearMap.mulLeft K α
  -- Descending chain `V 0 = C'`, `V (j + 1) = V j ⊓ (V j).comap T`.
  let V : ℕ → Submodule K (I' → K) := fun j =>
    Nat.rec (motive := fun _ => Submodule K (I' → K)) C' (fun _ acc => acc ⊓ acc.comap T) j
  have hV_le_C' : ∀ j : ℕ, V j ≤ C' := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact le_trans inf_le_left ih
  have hT_inj_on : ∀ j : ℕ, Function.Injective (T.domRestrict (V j)) := by
    intro j x y hxy; apply Subtype.ext
    have h0 : α * (x.1 - y.1) = 0 := by
      simp only [LinearMap.domRestrict_apply, T, LinearMap.mulLeft_apply] at hxy
      rw [mul_sub, sub_eq_zero]; exact hxy
    exact sub_eq_zero.mp (hα_inj (x.1 - y.1) (C'.sub_mem (hV_le_C' j x.2) (hV_le_C' j y.2)) h0)
  have hV_step : ∀ j : ℕ, Module.finrank K ↥(V j) ≤ Module.finrank K ↥(V (j + 1)) + 2 := by
    intro j
    induction j with
    | zero =>
      -- `T` maps `V 1 = C' ⊓ C'.comap T` bijectively onto `C' ⊓ C'.map T`!
      have hmap : (V 1).map T = C' ⊓ C'.map T := by
        ext z
        simp only [V, Submodule.mem_map, Submodule.mem_inf]
        constructor
        · rintro ⟨x, ⟨hxC', hTxC'⟩, rfl⟩; exact ⟨hTxC', ⟨x, hxC', rfl⟩⟩
        · rintro ⟨hzC', ⟨x, hxC', rfl⟩⟩; exact ⟨x, ⟨hxC', hzC'⟩, rfl⟩
      have hdim1 : Module.finrank K ↥(V 1) = Module.finrank K ↥(C' ⊓ C'.map T) := by
        have hr := LinearMap.finrank_range_of_inj (hT_inj_on 1)
        rw [show LinearMap.range (T.domRestrict (V 1)) = (V 1).map T by ext z; simp [Submodule.mem_map],
          hmap] at hr
        exact hr.symm
      change Module.finrank K C' - 2 ≤ Module.finrank K ↥(C' ⊓ C'.map T) at hshift
      change Module.finrank K C' ≤ Module.finrank K ↥(V 1) + 2
      omega
    | succ j _ =>
      -- `T` maps `V (j + 1)` into `V j`, and `(V (j + 1)).map T ⊔ V (j + 1) ≤ V j`!
      have hsup_le : (V (j + 1)).map T ⊔ V (j + 1) ≤ V j := by
        refine sup_le ?_ inf_le_left
        rintro _ ⟨x, hx, rfl⟩; exact hx.2
      have h1 := Submodule.finrank_mono hsup_le
      have hmap_dim : Module.finrank K ↥((V (j + 1)).map T) = Module.finrank K ↥(V (j + 1)) := by
        have hr := LinearMap.finrank_range_of_inj (hT_inj_on (j + 1))
        rwa [show LinearMap.range (T.domRestrict (V (j + 1))) = (V (j + 1)).map T by
          ext z; simp [Submodule.mem_map]] at hr
      have hinf_eq : (V (j + 1)).map T ⊓ V (j + 1) = (V (j + 2)).map T := by
        ext z
        simp only [Submodule.mem_inf, Submodule.mem_map]
        constructor
        · rintro ⟨⟨x, hx1, rfl⟩, hTx1⟩
          exact ⟨x, ⟨hx1, hTx1⟩, rfl⟩
        · rintro ⟨x, ⟨hx1, hTx1⟩, rfl⟩
          exact ⟨⟨x, hx1, rfl⟩, hTx1⟩
      have hinf_dim : Module.finrank K ↥((V (j + 1)).map T ⊓ V (j + 1)) = Module.finrank K ↥(V (j + 2)) := by
        rw [hinf_eq]
        have hr := LinearMap.finrank_range_of_inj (hT_inj_on (j + 2))
        rwa [show LinearMap.range (T.domRestrict (V (j + 2))) = (V (j + 2)).map T by
          ext z; simp [Submodule.mem_map]] at hr
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq ((V (j + 1)).map T) (V (j + 1))
      change Module.finrank K ↥(V (j + 1)) ≤ Module.finrank K ↥(V (j + 2)) + 2
      omega
  have hV_dim : ∀ j : ℕ, d ≤ Module.finrank K ↥(V j) + 2 * j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => have := hV_step j; omega
  have hVm_pos : 1 ≤ Module.finrank K ↥(V m) := by
    have := hV_dim m; omega
  have hVm1_ge3 : 3 ≤ Module.finrank K ↥(V (m - 1)) := by
    have := hV_dim (m - 1); omega
  -- Pick `v₀ ∈ V m \ {0}`.
  have hVm_ne : V m ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hVm_pos; omega
  obtain ⟨v₀, hv₀Vm, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVm_ne
  -- Since `dim(V (m - 1)) ≥ 3 > 2 ≥ dim(span {v₀, α * v₀})`, there exists `w₀ ∈ V (m - 1) \ span {v₀, α * v₀}`!
  let L₂ : Submodule K (I' → K) := Submodule.span K ({v₀, α * v₀} : Set (I' → K))
  have hL₂_dim : Module.finrank K L₂ ≤ 2 := by
    let ψ : (Fin 2 → K) →ₗ[K] (I' → K) :=
      { toFun := fun c => c 0 • v₀ + c 1 • (α * v₀)
        map_add' := fun c c' => by simp [add_smul]; abel
        map_smul' := fun r c => by simp [smul_add, smul_smul] }
    have hle : L₂ ≤ LinearMap.range ψ := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact ⟨![1, 0], by simp [ψ]⟩
      · exact ⟨![0, 1], by simp [ψ]⟩
    calc Module.finrank K L₂
        ≤ Module.finrank K (LinearMap.range ψ) := Submodule.finrank_mono hle
      _ ≤ Module.finrank K (Fin 2 → K) := LinearMap.finrank_range_le ψ
      _ = 2 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hnot_le : ¬ V (m - 1) ≤ L₂ := fun hle => by
    have := Submodule.finrank_mono hle; omega
  obtain ⟨w₀, hw₀Vm1, hw₀_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  -- Helper: `x ∈ V k → ∀ j ≤ k, (fun a => x a * (α a) ^ j) ∈ C'`.
  have hpow_mem : ∀ (k : ℕ) (x : I' → K), x ∈ V k → ∀ j : ℕ, j ≤ k → (fun a => x a * (α a) ^ j) ∈ C' := by
    intro k
    induction k with
    | zero =>
      intro x hx j hj
      have hj0 : j = 0 := by omega
      subst hj0; simpa [V] using hx
    | succ k ihk =>
      intro x hx j hj
      cases j with
      | zero => simpa using hV_le_C' (k + 1) hx
      | succ j' =>
        have hTx : α * x ∈ V k := hx.2
        have hmem := ihk (α * x) hTx j' (by omega)
        have heq : (fun a => x a * (α a) ^ (j' + 1)) = (fun a => (α * x) a * (α a) ^ j') := by
          ext a; simp [pow_succ]; ring
        rwa [heq]
  exact ⟨v₀, hV_le_C' m hv₀Vm, w₀, hV_le_C' (m - 1) hw₀Vm1, hv₀_ne,
    hpow_mem m v₀ hv₀Vm, hw₀_not, hpow_mem (m - 1) w₀ hw₀Vm1⟩

/-- **Theorem 11C (Quadratic Plane Algebraic Curve Relation for Near-MDS Critical Square Codes)**:
    Under `dim ((C')^2) ≤ 2 * d`, let `v₀, w₀ ∈ C'` be the bimodule generators from Theorem 11B
    (`m ≥ 2`), and let
      `M := span_K { v₀^2 * α^j | j ≤ 2m } ⊔ span_K { v₀ * w₀ * α^j | j ≤ 2m - 1 }`.
    If `2 * d - 1 ≤ dim M`, then `w₀^2` and `α * w₀^2` are linearly dependent modulo `M`,
    yielding `(c₀, c₁) ≠ (0, 0)` and coefficients `A : Fin (2m) → K`, `B : Fin (2m + 1) → K`
    such that every `a ∈ I'` satisfies the quadratic plane algebraic curve equation:
      `(c₀ + c₁ * α a) * (w₀ a)^2 = (∑ j, A j * (α a)^j) * v₀ a * w₀ a + (∑ j, B j * (α a)^j) * (v₀ a)^2`. -/
theorem nearMDS_quadratic_curve_equation {K I' : Type*} [Field K] [Fintype I']
    (C' : Submodule K (I' → K)) {d m : ℕ} (hm : 2 ≤ m)
    (hsq : Module.finrank K (hadamardPow C' 2) ≤ 2 * d)
    (α v₀ w₀ : I' → K)
    (hv₀ : ∀ j : ℕ, j ≤ m → (fun a => v₀ a * (α a) ^ j) ∈ C')
    (hw₀ : ∀ j : ℕ, j ≤ m - 1 → (fun a => w₀ a * (α a) ^ j) ∈ C')
    (hM_dim : 2 * d - 1 ≤ Module.finrank K
      ↥(Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1) ⊔
        Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1))) :
    ∃ (c₀ c₁ : K) (A : Fin (2 * m) → K) (B : Fin (2 * m + 1) → K),
      (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      ∀ a : I', (c₀ + c₁ * α a) * (w₀ a * w₀ a) =
        (∑ j : Fin (2 * m), A j * (α a) ^ j.1) * (v₀ a * w₀ a) +
        (∑ j : Fin (2 * m + 1), B j * (α a) ^ j.1) * (v₀ a * v₀ a) := by
  let M₁ := Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1)
  let M₂ := Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1)
  let M := M₁ ⊔ M₂
  have h2_eq : hadamardPow C' 2 = hadamardProd C' C' := by
    change hadamardProd (hadamardPow C' 1) C' = hadamardProd C' C'
    rw [hadamardPow_one]
  -- Show `M ≤ hadamardPow C' 2`, `w₀^2 ∈ hadamardPow C' 2`, and `α * w₀^2 ∈ hadamardPow C' 2`.
  have hM_le : M ≤ hadamardPow C' 2 := by
    rw [h2_eq]
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      let j₁ := min j.1 m
      let j₂ := j.1 - j₁
      have hj₁ : j₁ ≤ m := min_le_right _ _
      have hj₂ : j₂ ≤ m := by omega
      have hsum : j₁ + j₂ = j.1 := by omega
      have heq : (fun a => v₀ a * v₀ a * (α a) ^ j.1) =
          (fun a => v₀ a * (α a) ^ j₁) * (fun a => v₀ a * (α a) ^ j₂) := by
        ext a; simp only [Pi.mul_apply, ← hsum, pow_add]; ring
      dsimp only; rw [heq]; exact mul_mem_hadamardProd (hv₀ j₁ hj₁) (hv₀ j₂ hj₂)
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      let j₁ := min j.1 m
      let j₂ := j.1 - j₁
      have hj₁ : j₁ ≤ m := min_le_right _ _
      have hj₂ : j₂ ≤ m - 1 := by omega
      have hsum : j₁ + j₂ = j.1 := by omega
      have heq : (fun a => v₀ a * w₀ a * (α a) ^ j.1) =
          (fun a => v₀ a * (α a) ^ j₁) * (fun a => w₀ a * (α a) ^ j₂) := by
        ext a; simp only [Pi.mul_apply, ← hsum, pow_add]; ring
      dsimp only; rw [heq]; exact mul_mem_hadamardProd (hv₀ j₁ hj₁) (hw₀ j₂ hj₂)
  have hw₀_sq : w₀ * w₀ ∈ hadamardPow C' 2 := by
    rw [h2_eq]
    have h0 : w₀ ∈ C' := by simpa using hw₀ 0 (Nat.zero_le _)
    exact mul_mem_hadamardProd h0 h0
  have hαw₀_sq : α * (w₀ * w₀) ∈ hadamardPow C' 2 := by
    rw [h2_eq]
    have h0 : w₀ ∈ C' := by simpa using hw₀ 0 (Nat.zero_le _)
    have h1 : (fun a => w₀ a * α a) ∈ C' := by simpa using hw₀ 1 (by omega)
    have heq : α * (w₀ * w₀) = w₀ * (fun a => w₀ a * α a) := by ext a; simp; ring
    rw [heq]; exact mul_mem_hadamardProd h0 h1
  -- Map `Fin 2 → K` into `(hadamardPow C' 2) ⧸ M` via `(c₀, c₁) ↦ [c₀ • w₀^2 + c₁ • (α * w₀^2)]`.
  let M_in : Submodule K (hadamardPow C' 2) := M.comap (hadamardPow C' 2).subtype
  have hM_in_dim : Module.finrank K M_in = Module.finrank K M := by
    have hmap : M_in.map (hadamardPow C' 2).subtype = M := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, M_in]
      exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hM_le hx⟩, hx, rfl⟩⟩
    conv_rhs => rw [← hmap]
    exact (Submodule.equivMapOfInjective (hadamardPow C' 2).subtype Subtype.val_injective M_in).finrank_eq
  have hquot_dim : Module.finrank K ((hadamardPow C' 2) ⧸ M_in) ≤ 1 := by
    have h := Submodule.finrank_quotient_add_finrank M_in
    change 2 * d - 1 ≤ Module.finrank K M at hM_dim
    omega
  let φ : (Fin 2 → K) →ₗ[K] ((hadamardPow C' 2) ⧸ M_in) :=
    { toFun := fun c => M_in.mkQ (c 0 • ⟨w₀ * w₀, hw₀_sq⟩ + c 1 • ⟨α * (w₀ * w₀), hαw₀_sq⟩)
      map_add' := fun c c' => by
        rw [← map_add]; congr 1; apply Subtype.ext
        simp [add_smul]; abel
      map_smul' := fun r c => by
        rw [← map_smul]; congr 1; apply Subtype.ext
        simp [smul_add, smul_smul] }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank K (LinearMap.range φ) ≤ 1 :=
      le_trans (Submodule.finrank_le _) hquot_dim
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_or : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hc_ne; ext i; fin_cases i
    · exact hall.1
    · exact hall.2
  have hmemM : c 0 • (w₀ * w₀) + c 1 • (α * (w₀ * w₀)) ∈ M := by
    have h0 : M_in.mkQ (c 0 • ⟨w₀ * w₀, hw₀_sq⟩ + c 1 • ⟨α * (w₀ * w₀), hαw₀_sq⟩) = 0 :=
      LinearMap.mem_ker.mp hc_ker
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  rcases Submodule.mem_sup.mp hmemM with ⟨b_vec, hb_mem, a_vec, ha_mem, hsum_eq⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb_mem ha_mem
  rcases hb_mem with ⟨B_f, hB⟩
  rcases ha_mem with ⟨A_f, hA⟩
  rw [Finsupp.sum_fintype B_f _ (fun _ => by simp)] at hB
  rw [Finsupp.sum_fintype A_f _ (fun _ => by simp)] at hA
  refine ⟨c 0, c 1, fun j => A_f j, fun j => B_f j, hc_or, fun a => ?_⟩
  have hpt := congr_fun hsum_eq a
  have hptB := congr_fun hB a
  have hptA := congr_fun hA a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Finset.sum_apply] at hpt hptB hptA
  have hlhs : (c 0 + c 1 * α a) * (w₀ a * w₀ a) = b_vec a + a_vec a := by
    rw [hpt]; ring
  have hsumA : (∑ j : Fin (2 * m), A_f j * (α a) ^ j.1) * (v₀ a * w₀ a) =
      ∑ j : Fin (2 * m), A_f j * (v₀ a * w₀ a * (α a) ^ j.1) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have hsumB : (∑ j : Fin (2 * m + 1), B_f j * (α a) ^ j.1) * (v₀ a * v₀ a) =
      ∑ j : Fin (2 * m + 1), B_f j * (v₀ a * v₀ a * (α a) ^ j.1) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  dsimp only
  rw [hlhs, ← hptB, ← hptA, hsumA, hsumB]
  ring


/-! ### Section 4: Bimodule Degree Reduction to Classical Weierstrass Form -/

/-- The extended `(4m + 3)`-element bimodule family
    `{ v₀^2 * α^j | 0 ≤ j ≤ 2m + 1 } ∪ { v₀ * w₀ * α^j | 0 ≤ j ≤ 2m }`. -/
def extendedBimoduleFamily {K I' : Type*} [Field K] (α v₀ w₀ : I' → K) (m : ℕ) :
    (Fin (2 * m + 2) ⊕ Fin (2 * m + 1)) → (I' → K)
  | Sum.inl j => fun a => v₀ a * v₀ a * (α a) ^ j.1
  | Sum.inr j => fun a => v₀ a * w₀ a * (α a) ^ j.1

/-- If `extendedBimoduleFamily α v₀ w₀ m` is `K`-linearly independent, then any linear
    combination `cB • (v₀^2 * α^(2m+1)) + cA • (v₀ * w₀ * α^(2m))` lying in
    `M = span{v₀^2 * α^j | j ≤ 2m} ⊔ span{v₀ * w₀ * α^j | j ≤ 2m - 1}` forces
    `cB = 0` and `cA = 0`. -/
lemma eq_zero_of_top_bimodule_mem {K I' : Type*} [Field K] [Fintype I']
    (α v₀ w₀ : I' → K) (m : ℕ)
    (hli : LinearIndependent K (extendedBimoduleFamily α v₀ w₀ m))
    (cB cA : K)
    (hmem :
      cB • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) +
      cA • (fun a => v₀ a * w₀ a * (α a) ^ (2 * m)) ∈
        Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1) ⊔
        Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1)) :
    cB = 0 ∧ cA = 0 := by
  rcases Submodule.mem_sup.mp hmem with ⟨b_vec, hb_mem, a_vec, ha_mem, hsum_eq⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb_mem ha_mem
  rcases hb_mem with ⟨B_f, hB⟩
  rcases ha_mem with ⟨A_f, hA⟩
  rw [Finsupp.sum_fintype B_f _ (fun _ => by simp)] at hB
  rw [Finsupp.sum_fintype A_f _ (fun _ => by simp)] at hA
  let g : (Fin (2 * m + 2) ⊕ Fin (2 * m + 1)) → K
    | Sum.inl j => if h : j.1 < 2 * m + 1 then B_f ⟨j.1, h⟩ else -cB
    | Sum.inr j => if h : j.1 < 2 * m then A_f ⟨j.1, h⟩ else -cA
  have hsum_zero : ∑ x : Fin (2 * m + 2) ⊕ Fin (2 * m + 1),
      g x • extendedBimoduleFamily α v₀ w₀ m x = 0 := by
    rw [Fintype.sum_sum_type,
      Fin.sum_univ_castSucc (f := fun j : Fin (2 * m + 2) =>
        g (Sum.inl j) • extendedBimoduleFamily α v₀ w₀ m (Sum.inl j)),
      Fin.sum_univ_castSucc (f := fun j : Fin (2 * m + 1) =>
        g (Sum.inr j) • extendedBimoduleFamily α v₀ w₀ m (Sum.inr j))]
    have hL1 : ∑ i : Fin (2 * m + 1),
        g (Sum.inl i.castSucc) • extendedBimoduleFamily α v₀ w₀ m (Sum.inl i.castSucc) = b_vec := by
      rw [← hB]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g, extendedBimoduleFamily, Fin.val_castSucc]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
    have hL2 : g (Sum.inl (Fin.last (2 * m + 1))) •
        extendedBimoduleFamily α v₀ w₀ m (Sum.inl (Fin.last (2 * m + 1))) =
        (-cB) • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) := by
      simp [g, extendedBimoduleFamily]
    have hR1 : ∑ i : Fin (2 * m),
        g (Sum.inr i.castSucc) • extendedBimoduleFamily α v₀ w₀ m (Sum.inr i.castSucc) = a_vec := by
      rw [← hA]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g, extendedBimoduleFamily, Fin.val_castSucc]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
    have hR2 : g (Sum.inr (Fin.last (2 * m))) •
        extendedBimoduleFamily α v₀ w₀ m (Sum.inr (Fin.last (2 * m))) =
        (-cA) • (fun a => v₀ a * w₀ a * (α a) ^ (2 * m)) := by
      simp [g, extendedBimoduleFamily]
    rw [hL1, hL2, hR1, hR2]
    ext a
    have hpt := congr_fun hsum_eq a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt ⊢
    linear_combination hpt
  have h0 := Fintype.linearIndependent_iff.mp hli g hsum_zero
  have hB0 : -cB = 0 := by simpa [g] using h0 (Sum.inl (Fin.last (2 * m + 1)))
  have hA0 : -cA = 0 := by simpa [g] using h0 (Sum.inr (Fin.last (2 * m)))
  exact ⟨neg_eq_zero.mp hB0, neg_eq_zero.mp hA0⟩

/-- **Theorem 11D (General Shift-Invariance Degree Reduction for Bimodule Relations)**:
    Let `M := span{v₀^2 * α^j | j ≤ 2m} ⊔ span{v₀ * w₀ * α^j | j ≤ 2m - 1}`.
    If `extendedBimoduleFamily α v₀ w₀ m` is `K`-linearly independent and a vector `z : I' → K`
    satisfies `α^r * z ∈ M` for all `0 ≤ r ≤ s` (`s ≤ 2m - 1`), then `z` admits a compressed
    bimodule representation with `deg A ≤ 2m - 1 - s` and `deg B ≤ 2m - s`:
      `z a = (∑ j : Fin (2m - s), A j * (α a)^j) * (v₀ a * w₀ a) +
             (∑ j : Fin (2m + 1 - s), B j * (α a)^j) * (v₀ a * v₀ a)`. -/
theorem bimodule_shift_degree_reduction {K I' : Type*} [Field K] [Fintype I']
    (α v₀ w₀ z : I' → K) (m s : ℕ) (hs : s ≤ 2 * m - 1)
    (hli : LinearIndependent K (extendedBimoduleFamily α v₀ w₀ m))
    (hshift : ∀ r : ℕ, r ≤ s →
      (fun a => (α a) ^ r * z a) ∈
        Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1) ⊔
        Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1)) :
    ∃ (A : Fin (2 * m - s) → K) (B : Fin (2 * m + 1 - s) → K),
      ∀ a : I', z a =
        (∑ j : Fin (2 * m - s), A j * (α a) ^ j.1) * (v₀ a * w₀ a) +
        (∑ j : Fin (2 * m + 1 - s), B j * (α a) ^ j.1) * (v₀ a * v₀ a) := by
  let M₁ := Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1)
  let M₂ := Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1)
  let M := M₁ ⊔ M₂
  induction s with
  | zero =>
    have hzM : z ∈ M := by
      have h0 := hshift 0 (le_refl 0)
      simpa using h0
    rcases Submodule.mem_sup.mp hzM with ⟨b_vec, hb_mem, a_vec, ha_mem, hsum_eq⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb_mem ha_mem
    rcases hb_mem with ⟨B_f, hB⟩
    rcases ha_mem with ⟨A_f, hA⟩
    rw [Finsupp.sum_fintype B_f _ (fun _ => by simp)] at hB
    rw [Finsupp.sum_fintype A_f _ (fun _ => by simp)] at hA
    refine ⟨fun j => A_f j, fun j => B_f j, fun a => ?_⟩
    have hpt := congr_fun hsum_eq a
    have hptB := congr_fun hB a
    have hptA := congr_fun hA a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hpt hptB hptA
    have hsumA : (∑ j : Fin (2 * m), A_f j * (α a) ^ j.1) * (v₀ a * w₀ a) =
        ∑ j : Fin (2 * m), A_f j * (v₀ a * w₀ a * (α a) ^ j.1) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hsumB : (∑ j : Fin (2 * m + 1), B_f j * (α a) ^ j.1) * (v₀ a * v₀ a) =
        ∑ j : Fin (2 * m + 1), B_f j * (v₀ a * v₀ a * (α a) ^ j.1) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    dsimp only
    simp only [Nat.sub_zero]
    rw [← hpt, ← hptB, ← hptA, hsumA, hsumB]; ring
  | succ s ih =>
    obtain ⟨A, B, hAB⟩ := ih (by omega) (fun r hr => hshift r (by omega))
    -- Indices for the top terms of `A` and `B`
    have hA_len : 2 * m - s = (2 * m - (s + 1)) + 1 := by omega
    have hB_len : 2 * m + 1 - s = (2 * m + 1 - (s + 1)) + 1 := by omega
    let jA_top : Fin (2 * m - s) := ⟨2 * m - (s + 1), by omega⟩
    let jB_top : Fin (2 * m + 1 - s) := ⟨2 * m + 1 - (s + 1), by omega⟩
    let cA : K := A jA_top
    let cB : K := B jB_top
    -- Decompose `α^(s+1) * z` into lower terms (in `M`) plus the two top terms
    let lowerA : I' → K := ∑ j : Fin (2 * m - (s + 1)),
      A ⟨j.1, by omega⟩ • (fun a => v₀ a * w₀ a * (α a) ^ (j.1 + (s + 1)))
    let lowerB : I' → K := ∑ j : Fin (2 * m + 1 - (s + 1)),
      B ⟨j.1, by omega⟩ • (fun a => v₀ a * v₀ a * (α a) ^ (j.1 + (s + 1)))
    have hlowerA_mem : lowerA ∈ M := by
      refine Submodule.sum_mem M fun j _ => Submodule.smul_mem M _ ?_
      refine Submodule.mem_sup_right (Submodule.subset_span ?_)
      exact ⟨⟨j.1 + (s + 1), by omega⟩, rfl⟩
    have hlowerB_mem : lowerB ∈ M := by
      refine Submodule.sum_mem M fun j _ => Submodule.smul_mem M _ ?_
      refine Submodule.mem_sup_left (Submodule.subset_span ?_)
      exact ⟨⟨j.1 + (s + 1), by omega⟩, rfl⟩
    have hdecomp : (fun a => (α a) ^ (s + 1) * z a) =
        lowerA + lowerB +
        (cB • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) +
         cA • (fun a => v₀ a * w₀ a * (α a) ^ (2 * m))) := by
      ext a
      have hz := hAB a
      have hsumA_split : ∑ j : Fin (2 * m - s), A j * (α a) ^ j.1 =
          (∑ j : Fin (2 * m - (s + 1)), A ⟨j.1, by omega⟩ * (α a) ^ j.1) +
          cA * (α a) ^ (2 * m - (s + 1)) := by
        let eA : Fin ((2 * m - (s + 1)) + 1) ≃ Fin (2 * m - s) := finCongr hA_len.symm
        rw [← Equiv.sum_comp eA, Fin.sum_univ_castSucc]
        congr 1
      have hsumB_split : ∑ j : Fin (2 * m + 1 - s), B j * (α a) ^ j.1 =
          (∑ j : Fin (2 * m + 1 - (s + 1)), B ⟨j.1, by omega⟩ * (α a) ^ j.1) +
          cB * (α a) ^ (2 * m + 1 - (s + 1)) := by
        let eB : Fin ((2 * m + 1 - (s + 1)) + 1) ≃ Fin (2 * m + 1 - s) := finCongr hB_len.symm
        rw [← Equiv.sum_comp eB, Fin.sum_univ_castSucc]
        congr 1
      have hLA_val : lowerA a =
          (α a) ^ (s + 1) * ((∑ j : Fin (2 * m - (s + 1)), A ⟨j.1, by omega⟩ * (α a) ^ j.1) * (v₀ a * w₀ a)) := by
        simp only [lowerA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      have hLB_val : lowerB a =
          (α a) ^ (s + 1) * ((∑ j : Fin (2 * m + 1 - (s + 1)), B ⟨j.1, by omega⟩ * (α a) ^ j.1) * (v₀ a * v₀ a)) := by
        simp only [lowerB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      have hexpA : (α a) ^ (s + 1) * (α a) ^ (2 * m - (s + 1)) = (α a) ^ (2 * m) := by
        rw [← pow_add]; congr 1; omega
      have hexpB : (α a) ^ (s + 1) * (α a) ^ (2 * m + 1 - (s + 1)) = (α a) ^ (2 * m + 1) := by
        rw [← pow_add]; congr 1; omega
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hz, hsumA_split, hsumB_split, hLA_val, hLB_val]
      linear_combination (cA * v₀ a * w₀ a) * hexpA + (cB * v₀ a * v₀ a) * hexpB
    have htop_mem :
        cB • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) +
        cA • (fun a => v₀ a * w₀ a * (α a) ^ (2 * m)) ∈ M := by
      have htot : (fun a => (α a) ^ (s + 1) * z a) ∈ M := hshift (s + 1) (le_refl _)
      have hsub := M.sub_mem htot (M.add_mem hlowerA_mem hlowerB_mem)
      rw [hdecomp, add_sub_cancel_left] at hsub
      exact hsub
    obtain ⟨hcB, hcA⟩ := eq_zero_of_top_bimodule_mem α v₀ w₀ m hli cB cA htop_mem
    refine ⟨fun j => A ⟨j.1, by omega⟩, fun j => B ⟨j.1, by omega⟩, fun a => ?_⟩
    have hz := hAB a
    have hsumA_split : ∑ j : Fin (2 * m - s), A j * (α a) ^ j.1 =
        (∑ j : Fin (2 * m - (s + 1)), A ⟨j.1, by omega⟩ * (α a) ^ j.1) +
        cA * (α a) ^ (2 * m - (s + 1)) := by
      let eA : Fin ((2 * m - (s + 1)) + 1) ≃ Fin (2 * m - s) := finCongr hA_len.symm
      rw [← Equiv.sum_comp eA, Fin.sum_univ_castSucc]
      congr 1
    have hsumB_split : ∑ j : Fin (2 * m + 1 - s), B j * (α a) ^ j.1 =
        (∑ j : Fin (2 * m + 1 - (s + 1)), B ⟨j.1, by omega⟩ * (α a) ^ j.1) +
        cB * (α a) ^ (2 * m + 1 - (s + 1)) := by
      let eB : Fin ((2 * m + 1 - (s + 1)) + 1) ≃ Fin (2 * m + 1 - s) := finCongr hB_len.symm
      rw [← Equiv.sum_comp eB, Fin.sum_univ_castSucc]
      congr 1
    rw [hz, hsumA_split, hsumB_split, hcA, hcB]; ring

/-- **Theorem 11E (Classical Weierstrass Cubic Form `deg A ≤ 1, deg B ≤ 3`)**:
    Under `m ≥ 2` and linear independence of `extendedBimoduleFamily α v₀ w₀ m`:
    1. If `α^r * w₀^2 ∈ M` for all `0 ≤ r ≤ 2m - 3` and the top shift `α^(2m - 2) * w₀^2`
       lies in `M + K · (α^(2m + 1) * v₀^2)` (the algebraic 1-point-at-infinity condition
       `∃ c, α^(2m - 2) * w₀^2 - c • (v₀^2 * α^(2m + 1)) ∈ M`), then there exist
       `a₀, a₁, b₀, b₁, b₂, b₃ ∈ K` such that EVERY `a ∈ I'` satisfies the homogeneous
       classical Weierstrass cubic equation (valid in ALL characteristics, including 2 and 3):
         `w₀(a)^2 = (a₀ + a₁ * α(a)) * v₀(a) * w₀(a)
                  + (b₀ + b₁ * α(a) + b₂ * α(a)^2 + b₃ * α(a)^3) * v₀(a)^2`.
    2. Moreover, `b₃ = c`; in particular, if `α^(2m - 2) * w₀^2 ∉ M`, then `b₃ ≠ 0`
       (the cubic is genuinely of degree 3). -/
theorem nearMDS_weierstrass_equation {K I' : Type*} [Field K] [Fintype I']
    (α v₀ w₀ : I' → K) (m : ℕ) (hm : 2 ≤ m)
    (hli : LinearIndependent K (extendedBimoduleFamily α v₀ w₀ m))
    (hshift : ∀ r : ℕ, r ≤ 2 * m - 3 →
      (fun a => (α a) ^ r * (w₀ a * w₀ a)) ∈
        Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1) ⊔
        Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1))
    (c : K)
    (htop : (fun a => (α a) ^ (2 * m - 2) * (w₀ a * w₀ a)) -
        c • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) ∈
        Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1) ⊔
        Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1)) :
    ∃ (a₀ a₁ b₀ b₁ b₂ : K),
      ∀ a : I', w₀ a * w₀ a =
        (a₀ + a₁ * α a) * (v₀ a * w₀ a) +
        (b₀ + b₁ * α a + b₂ * (α a) ^ 2 + c * (α a) ^ 3) * (v₀ a * v₀ a) := by
  let M₁ := Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1)
  let M₂ := Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1)
  let M := M₁ ⊔ M₂
  obtain ⟨A, B, hAB⟩ := bimodule_shift_degree_reduction α v₀ w₀ (fun a => w₀ a * w₀ a) m (2 * m - 3)
    (by omega) hli hshift
  -- Reindex `A : Fin (2m - (2m - 3)) → K` as `Fin 3 → K`, `B` as `Fin 4 → K`
  have hlenA : 2 * m - (2 * m - 3) = 3 := by omega
  have hlenB : 2 * m + 1 - (2 * m - 3) = 4 := by omega
  let a₀ : K := A (finCongr hlenA.symm 0)
  let a₁ : K := A (finCongr hlenA.symm 1)
  let a₂ : K := A (finCongr hlenA.symm 2)
  let b₀ : K := B (finCongr hlenB.symm 0)
  let b₁ : K := B (finCongr hlenB.symm 1)
  let b₂ : K := B (finCongr hlenB.symm 2)
  let b₃ : K := B (finCongr hlenB.symm 3)
  have hAB_exp : ∀ a : I', w₀ a * w₀ a =
      (a₀ + a₁ * α a + a₂ * (α a) ^ 2) * (v₀ a * w₀ a) +
      (b₀ + b₁ * α a + b₂ * (α a) ^ 2 + b₃ * (α a) ^ 3) * (v₀ a * v₀ a) := by
    intro a
    have h := hAB a
    have hsumA : ∑ j : Fin (2 * m - (2 * m - 3)), A j * (α a) ^ j.1 =
        a₀ + a₁ * α a + a₂ * (α a) ^ 2 := by
      rw [← Equiv.sum_comp (finCongr hlenA.symm), Fin.sum_univ_three]
      simp [a₀, a₁, a₂]
    have hsumB : ∑ j : Fin (2 * m + 1 - (2 * m - 3)), B j * (α a) ^ j.1 =
        b₀ + b₁ * α a + b₂ * (α a) ^ 2 + b₃ * (α a) ^ 3 := by
      rw [← Equiv.sum_comp (finCongr hlenB.symm), Fin.sum_univ_four]
      simp [b₀, b₁, b₂, b₃]
    rw [h, hsumA, hsumB]
  -- Multiply by `α^(2m - 2)` and subtract `c • (v₀^2 * α^(2m + 1))`
  let lowerM : I' → K :=
    a₀ • (fun a => v₀ a * w₀ a * (α a) ^ (2 * m - 2)) +
    a₁ • (fun a => v₀ a * w₀ a * (α a) ^ (2 * m - 1)) +
    b₀ • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m - 2)) +
    b₁ • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m - 1)) +
    b₂ • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m))
  have hlowerM_mem : lowerM ∈ M := by
    refine M.add_mem (M.add_mem (M.add_mem (M.add_mem ?_ ?_) ?_) ?_) ?_
    · exact M.smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨2 * m - 2, by omega⟩, rfl⟩))
    · exact M.smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨2 * m - 1, by omega⟩, rfl⟩))
    · exact M.smul_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨2 * m - 2, by omega⟩, rfl⟩))
    · exact M.smul_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨2 * m - 1, by omega⟩, rfl⟩))
    · exact M.smul_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨2 * m, by omega⟩, rfl⟩))
  have htop_eq :
      (fun a => (α a) ^ (2 * m - 2) * (w₀ a * w₀ a)) -
      c • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) =
      lowerM +
      ((b₃ - c) • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) +
       a₂ • (fun a => v₀ a * w₀ a * (α a) ^ (2 * m))) := by
    ext a
    have h := hAB_exp a
    have he1 : (α a) ^ (2 * m - 2) * α a = (α a) ^ (2 * m - 1) := by
      rw [← pow_succ]; congr 1; omega
    have he2 : (α a) ^ (2 * m - 2) * (α a) ^ 2 = (α a) ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have he3 : (α a) ^ (2 * m - 2) * (α a) ^ 3 = (α a) ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; omega
    simp only [lowerM, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h]
    linear_combination (a₁ * v₀ a * w₀ a + b₁ * v₀ a * v₀ a) * he1 +
      (a₂ * v₀ a * w₀ a + b₂ * v₀ a * v₀ a) * he2 +
      (b₃ * v₀ a * v₀ a) * he3
  have hrem_mem :
      (b₃ - c) • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) +
      a₂ • (fun a => v₀ a * w₀ a * (α a) ^ (2 * m)) ∈ M := by
    have hsub := M.sub_mem htop hlowerM_mem
    rw [htop_eq, add_sub_cancel_left] at hsub
    exact hsub
  obtain ⟨hb3c, ha2⟩ := eq_zero_of_top_bimodule_mem α v₀ w₀ m hli (b₃ - c) a₂ hrem_mem
  have hb3_eq : b₃ = c := sub_eq_zero.mp hb3c
  refine ⟨a₀, a₁, b₀, b₁, b₂, fun a => ?_⟩
  rw [hAB_exp a, ha2, hb3_eq]; ring

/-- **Corollary (Affine Weierstrass Cubic Equation)**:
    Under the hypotheses of `nearMDS_weierstrass_equation`, at every coordinate `a ∈ I'`
    with `v₀ a ≠ 0`, setting `x := α a` and `y := w₀ a / v₀ a` yields the classical affine
    Weierstrass cubic equation (valid in all characteristics):
      `y^2 + (-a₁) * x * y + (-a₀) * y = c * x^3 + b₂ * x^2 + b₁ * x + b₀`. -/
theorem nearMDS_weierstrass_affine_equation {K I' : Type*} [Field K] [Fintype I']
    (α v₀ w₀ : I' → K) (m : ℕ) (hm : 2 ≤ m)
    (hli : LinearIndependent K (extendedBimoduleFamily α v₀ w₀ m))
    (hshift : ∀ r : ℕ, r ≤ 2 * m - 3 →
      (fun a => (α a) ^ r * (w₀ a * w₀ a)) ∈
        Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1) ⊔
        Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1))
    (c : K)
    (htop : (fun a => (α a) ^ (2 * m - 2) * (w₀ a * w₀ a)) -
        c • (fun a => v₀ a * v₀ a * (α a) ^ (2 * m + 1)) ∈
        Submodule.span K (Set.range fun j : Fin (2 * m + 1) => fun a => v₀ a * v₀ a * (α a) ^ j.1) ⊔
        Submodule.span K (Set.range fun j : Fin (2 * m) => fun a => v₀ a * w₀ a * (α a) ^ j.1)) :
    ∃ (a₁ a₃ b₀ b₁ b₂ : K),
      ∀ a : I', v₀ a ≠ 0 →
        let x := α a
        let y := w₀ a / v₀ a
        y ^ 2 + a₁ * x * y + a₃ * y = c * x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀ := by
  obtain ⟨a₀, a₁, b₀, b₁, b₂, hW⟩ :=
    nearMDS_weierstrass_equation α v₀ w₀ m hm hli hshift c htop
  refine ⟨-a₁, -a₀, b₀, b₁, b₂, fun a hv0 => ?_⟩
  have h := hW a
  dsimp only
  field_simp [hv0]
  linear_combination h

end EllipticBimoduleAndCurve

end FiniteFieldFermat
