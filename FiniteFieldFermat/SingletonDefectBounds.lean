/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds
import FiniteFieldFermat.WeightedOrthogonalBound
import FiniteFieldFermat.AlternantSchurDefect
import FiniteFieldFermat.MDSProductSingleton

/-!
# Singleton-Defect Product Bounds and $k$-Orthogonality for Near-MDS / Genus-$g$ Codes

This module proves **Conjecture B(1)** in full generality over **any** field `K`
(finite or infinite, arbitrary characteristic), generalizing `MDSProductSingleton.lean`
from MDS codes (`g = 0`) to arbitrary Singleton defect `g : ℕ` (including Near-MDS /
elliptic-curve AG codes at `g = 1` and genus-`g` algebraic-geometry codes):

1. `HasSingletonDefect C g`: every nonzero `v ∈ C` vanishes on at most `dim C - 1 + g`
   coordinates (equivalently, `d_min(C) ≥ |ι| - dim C + 1 - g`). At `g = 0`, this is `IsMDS C`.
2. `hasSingletonDefect_restrict` (**Hereditary Property**):
   For **every** subset `U : Finset ι` (with no size restriction), `C|_U` satisfies
   `HasSingletonDefect (C|_U) g` with the **exact same** defect `g`.
3. `singleton_defect_card_sub_dim_le`:
   For every subset `U : Finset ι` with `dim(C|_U) < dim C`, `|U| - dim(C|_U) ≤ g`.
4. `hasSingletonDefect_extendSubmodule`:
   Scalar extension along any field embedding `φ : K →+* L` preserves `HasSingletonDefect`.
5. `singletonDefect_hadamardProd_lower_bound` (**Theorem 7A: Arbitrary-Field Singleton-Defect Product Bound**):
   Over **any** field `K`, if `C, B ≤ (ι → K)` have full support, `1 ≤ dim C`, and
   `HasSingletonDefect C g`, then
     `min (|ι| - g) (dim B + dim C - 1 - g) ≤ dim (C ⊙ B)`.
   (Note: `|ι| - g` is sharp—attained e.g. by the Near-MDS unital subalgebra
   `span{(1,1,0,0,0)} ⊕ K^3` at `N = 5, d = 4, g = 1`.)
6. `singletonDefect_hadamardPow_lower_bound` (**Corollary 7B**):
   For every `k ≥ 1` and `g + 1 ≤ dim C`,
     `min (|ι| - g) (dim C + (k - 1) * (dim C - 1 - g)) ≤ dim (C^k)`.
7. `singletonDefect_k_orthogonal_bound` (**Theorem 7C: Zero-Sum-Free $k$-Orthogonal Bound for Defect-`g` Codes**):
   Over **any** field `K` and **any** nowhere-zero weight `w : ι → K` (with **no**
   no-zero-sum hypothesis!), every full-support code `C` of dimension `d ≥ g + 1` and
   Singleton defect `≤ g` satisfying `⟨C^{k-1}, C⟩_w = 0` (`k ≥ 2`) obeys
     `k * dim C ≤ |ι| + (k - 2) * g + (k - 2)`.
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

/-- A linear code `C ≤ (ι → K)` has Singleton defect at most `g` if every nonzero
    codeword vanishes on at most `dim C - 1 + g` coordinates. At `g = 0`, this is `IsMDS C`. -/
def HasSingletonDefect {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    (C : Submodule K (ι → K)) (g : ℕ) : Prop :=
  ∀ v ∈ C, v ≠ 0 → (Finset.univ.filter (fun a : ι => v a = 0)).card ≤ Module.finrank K C - 1 + g

section DefectBasic

lemma hasSingletonDefect_zero_iff_isMDS {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    (C : Submodule K (ι → K)) :
    HasSingletonDefect C 0 ↔ IsMDS C := by
  simp [HasSingletonDefect, IsMDS]

/-- For any `U : Finset ι`, if `finrank K (C|_U) < finrank K C`, then `U.card - finrank K (C|_U) ≤ g`. -/
lemma singleton_defect_card_sub_dim_le {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {C : Submodule K (ι → K)} {g : ℕ} (hdef : HasSingletonDefect C g)
    (U : Finset ι) (hlt : Module.finrank K (C.map (restrictLM (Subtype.val : U → ι))) < Module.finrank K C) :
    U.card ≤ Module.finrank K (C.map (restrictLM (Subtype.val : U → ι))) + g := by
  let resU := (restrictLM (K := K) (Subtype.val : U → ι)).domRestrict C
  have hrange : LinearMap.range resU = C.map (restrictLM (Subtype.val : U → ι)) := by
    ext z; simp [resU, Submodule.mem_map]
  have hrk := LinearMap.finrank_range_add_finrank_ker resU
  rw [hrange] at hrk
  let kU := Module.finrank K (LinearMap.ker resU)
  have hkU_pos : 1 ≤ kU := by omega
  -- `ker resU` embeds injectively into `(Finset.univ \ U) → K`, so `kU ≤ (Finset.univ \ U).card`.
  have hkU_le_compl : kU ≤ (Finset.univ \ U).card := by
    let resComp : LinearMap.ker resU →ₗ[K] ((Finset.univ \ U : Finset ι) → K) :=
      { toFun := fun ⟨⟨v, _⟩, _⟩ a => v a.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective resComp := by
      rw [injective_iff_map_eq_zero]
      intro ⟨⟨v, hvC⟩, hvker⟩ hv0
      apply Subtype.ext; apply Subtype.ext; ext a
      by_cases ha : a ∈ U
      · exact congr_fun (LinearMap.mem_ker.mp hvker) ⟨a, ha⟩
      · exact congr_fun hv0 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using h1
  -- Pick `Y ⊆ Finset.univ \ U` of cardinality `kU - 1`.
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq (show kU - 1 ≤ (Finset.univ \ U).card by omega)
  -- Since `dim(ker resU) = kU > kU - 1 = |Y|`, there is a nonzero `v ∈ ker resU` vanishing on `Y`.
  let KU_sub : Submodule K (ι → K) := (LinearMap.ker resU).map C.subtype
  have hKU_dim : Module.finrank K KU_sub = kU :=
    (Submodule.equivMapOfInjective C.subtype Subtype.val_injective (LinearMap.ker resU)).finrank_eq.symm
  let resY := (restrictLM (K := K) (Subtype.val : Y → ι)).domRestrict KU_sub
  have hkerY_pos : 0 < Module.finrank K (LinearMap.ker resY) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker resY
    have h2 : Module.finrank K (LinearMap.range resY) ≤ Y.card := by
      have := Submodule.finrank_le (LinearMap.range resY)
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using this
    omega
  have hkerY_ne : LinearMap.ker resY ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hkerY_pos; omega
  obtain ⟨⟨v, hvKU⟩, hvkerY, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerY_ne
  rcases hvKU with ⟨⟨v', hvC⟩, hvkerU, hv_eq⟩
  dsimp only [Submodule.coe_subtype] at hv_eq
  subst hv_eq
  have hv_ne0 : v' ≠ 0 := fun h => hvne (Subtype.ext h)
  have hdisj : Disjoint U Y := by
    rw [Finset.disjoint_left]
    intro a haU haY
    exact (Finset.mem_sdiff.mp (hYsub haY)).2 haU
  have hzeros : U ∪ Y ⊆ Finset.univ.filter (fun a : ι => v' a = 0) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp ha with haU | haY
    · exact congr_fun (LinearMap.mem_ker.mp hvkerU) ⟨a, haU⟩
    · exact congr_fun (LinearMap.mem_ker.mp hvkerY) ⟨a, haY⟩
  have hc := Finset.card_le_card hzeros
  rw [Finset.card_union_of_disjoint hdisj, hYcard] at hc
  have hm := hdef v' hvC hv_ne0
  omega

/-- **Hereditary Property of Singleton Defect**:
    For **every** subset `U : Finset ι`, `HasSingletonDefect C g` implies
    `HasSingletonDefect (C|_U) g` with the exact same defect `g`. -/
theorem hasSingletonDefect_restrict {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {C : Submodule K (ι → K)} {g : ℕ} (hdef : HasSingletonDefect C g)
    (U : Finset ι) :
    HasSingletonDefect (C.map (restrictLM (Subtype.val : U → ι))) g := by
  let resU_full := restrictLM (K := K) (Subtype.val : U → ι)
  let resU := resU_full.domRestrict C
  have hrange : LinearMap.range resU = C.map resU_full := by
    ext z; simp [resU, Submodule.mem_map]
  have hrk := LinearMap.finrank_range_add_finrank_ker resU
  rw [hrange] at hrk
  let kU := Module.finrank K (LinearMap.ker resU)
  -- `kU ≤ (Finset.univ \ U).card`.
  have hkU_le_compl : kU ≤ (Finset.univ \ U).card := by
    let resComp : LinearMap.ker resU →ₗ[K] ((Finset.univ \ U : Finset ι) → K) :=
      { toFun := fun ⟨⟨v, _⟩, _⟩ a => v a.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective resComp := by
      rw [injective_iff_map_eq_zero]
      intro ⟨⟨v, hvC⟩, hvker⟩ hv0
      apply Subtype.ext; apply Subtype.ext; ext a
      by_cases ha : a ∈ U
      · exact congr_fun (LinearMap.mem_ker.mp hvker) ⟨a, ha⟩
      · exact congr_fun hv0 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using h1
  rintro _ ⟨w, hwC, rfl⟩ hwne
  let Z : Finset U := Finset.univ.filter (fun a : U => resU_full w a = 0)
  let Z_iota : Finset ι := Z.map ⟨Subtype.val, Subtype.val_injective⟩
  have hZ_sub_U : Z_iota ⊆ U := by
    intro a ha; rcases Finset.mem_map.mp ha with ⟨b, _, rfl⟩; exact b.2
  -- Define `W_Z = { u ∈ C | u|_{Z_iota} = 0 }`. It strictly contains `ker resU` (since `w ∈ W_Z \ ker resU`).
  let resZ := (restrictLM (K := K) (Subtype.val : Z_iota → ι)).domRestrict C
  let W_Z := LinearMap.ker resZ
  have hker_le_WZ : LinearMap.ker resU ≤ W_Z := by
    intro ⟨u, huC⟩ huU
    rw [LinearMap.mem_ker]; ext ⟨a, haZ⟩
    exact congr_fun (LinearMap.mem_ker.mp huU) ⟨a, hZ_sub_U haZ⟩
  have hw_in_WZ : (⟨w, hwC⟩ : C) ∈ W_Z := by
    rw [LinearMap.mem_ker]; ext ⟨a, haZ⟩
    rcases Finset.mem_map.mp haZ with ⟨b, hbZ, rfl⟩
    exact (Finset.mem_filter.mp hbZ).2
  have hw_not_kerU : (⟨w, hwC⟩ : C) ∉ LinearMap.ker resU := fun h =>
    hwne (LinearMap.mem_ker.mp h)
  have hstrict : LinearMap.ker resU < W_Z :=
    lt_of_le_of_ne hker_le_WZ (fun h => hw_not_kerU (h ▸ hw_in_WZ))
  have hWZ_dim : kU + 1 ≤ Module.finrank K W_Z := by
    have := Submodule.finrank_lt_finrank_of_lt hstrict
    omega
  -- Pick `Y ⊆ Finset.univ \ U` of cardinality `kU`.
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hkU_le_compl
  let WZ_sub : Submodule K (ι → K) := W_Z.map C.subtype
  have hWZ_sub_dim : Module.finrank K WZ_sub = Module.finrank K W_Z :=
    (Submodule.equivMapOfInjective C.subtype Subtype.val_injective W_Z).finrank_eq.symm
  let resY := (restrictLM (K := K) (Subtype.val : Y → ι)).domRestrict WZ_sub
  have hkerY_pos : 0 < Module.finrank K (LinearMap.ker resY) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker resY
    have h2 : Module.finrank K (LinearMap.range resY) ≤ Y.card := by
      have := Submodule.finrank_le (LinearMap.range resY)
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using this
    omega
  have hkerY_ne : LinearMap.ker resY ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hkerY_pos; omega
  obtain ⟨⟨u, huWZ_sub⟩, huY, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerY_ne
  rcases huWZ_sub with ⟨⟨u', huC⟩, huWZ, hu_eq⟩
  dsimp only [Submodule.coe_subtype] at hu_eq
  subst hu_eq
  have hu_ne0 : u' ≠ 0 := fun h => hune (Subtype.ext h)
  have hdisj : Disjoint Z_iota Y := by
    rw [Finset.disjoint_left]
    intro a haZ haY
    exact (Finset.mem_sdiff.mp (hYsub haY)).2 (hZ_sub_U haZ)
  have hzeros : Z_iota ∪ Y ⊆ Finset.univ.filter (fun a : ι => u' a = 0) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp ha with haZ | haY
    · exact congr_fun (LinearMap.mem_ker.mp huWZ) ⟨a, haZ⟩
    · exact congr_fun (LinearMap.mem_ker.mp huY) ⟨a, haY⟩
  have hc := Finset.card_le_card hzeros
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hYcard] at hc
  have hm := hdef u' huC hu_ne0
  have hdim_pos : 1 ≤ Module.finrank K (C.map resU_full) := by
    by_contra h0
    have h0' : Module.finrank K (C.map resU_full) = 0 := by omega
    have hbot := Submodule.finrank_eq_zero.mp h0'
    have hmem : resU_full w ∈ (⊥ : Submodule K (U → K)) := hbot ▸ ⟨w, hwC, rfl⟩
    exact hwne ((Submodule.mem_bot K).mp hmem)
  change Z.card ≤ Module.finrank K (C.map resU_full) - 1 + g
  dsimp only [kU] at hrk hYcard
  omega

/-- Scalar extension along any field embedding `φ : K →+* L` preserves `HasSingletonDefect`. -/
theorem hasSingletonDefect_extendSubmodule {K L ι : Type*} [Field K] [DecidableEq K]
    [Field L] [DecidableEq L] [Fintype ι] [DecidableEq ι] (φ : K →+* L)
    {C : Submodule K (ι → K)} {g : ℕ} (hdef : HasSingletonDefect C g) :
    HasSingletonDefect (extendSubmodule φ C) g := by
  let d := Module.finrank K C
  have hdim_ext : Module.finrank L (extendSubmodule φ C) = d := finrank_extendSubmodule φ C
  intro v hvL hvne
  rw [hdim_ext]
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (show d + g ≤ (Finset.univ.filter (fun a : ι => v a = 0)).card by omega)
  let b := Module.finBasis K C
  have hresT_inj : Function.Injective ((restrictLM (K := K) (Subtype.val : T → ι)).domRestrict C) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨u, huC⟩ hu0
    by_contra hune
    have hune' : u ≠ 0 := fun h => hune (Subtype.ext h)
    have hsub : T ⊆ Finset.univ.filter (fun a : ι => u a = 0) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_fun hu0 ⟨a, ha⟩⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := hdef u huC hune'
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hbot := Submodule.finrank_eq_zero.mp (show Module.finrank K C = 0 by omega)
      exact hune' ((Submodule.mem_bot K).mp (hbot ▸ huC))
    omega
  have hli_K : LinearIndependent K (fun i : Fin d => fun a : T => (b i : ι → K) a.1) :=
    b.linearIndependent.map' ((restrictLM (Subtype.val : T → ι)).domRestrict C)
      (LinearMap.ker_eq_bot.mpr hresT_inj)
  have hli_L : LinearIndependent L (fun i : Fin d => fun a : T => φ ((b i : ι → K) a.1)) :=
    linearIndependent_map_field φ _ hli_K
  have hspan_ext : extendSubmodule φ C =
      Submodule.span L (Set.range fun i : Fin d => fun a : ι => φ ((b i : ι → K) a)) := by
    apply le_antisymm
    · rw [extendSubmodule, Submodule.span_le]
      rintro _ ⟨w, hwC, rfl⟩
      change (fun a : ι => φ (w a)) ∈ Submodule.span L (Set.range fun i : Fin d => fun a : ι => φ ((b i : ι → K) a))
      have hrepr := (b.sum_repr ⟨w, hwC⟩).symm
      have heq : (fun a : ι => φ (w a)) = ∑ i : Fin d, φ (b.repr ⟨w, hwC⟩ i) • (fun a : ι => φ ((b i : ι → K) a)) := by
        ext a
        have ha : w a = ∑ i : Fin d, b.repr ⟨w, hwC⟩ i * (b i : ι → K) a := by
          have hval : w = ∑ i : Fin d, b.repr ⟨w, hwC⟩ i • (b i : ι → K) := by
            simpa only [Submodule.coe_sum, SetLike.val_smul] using congr_arg Subtype.val hrepr
          have hpt := congr_fun hval a
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpt
        rw [ha, map_sum]
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(b i : ι → K), (b i).2, rfl⟩
  rw [hspan_ext, Finsupp.mem_span_range_iff_exists_finsupp] at hvL
  rcases hvL with ⟨c, hc⟩
  rw [Finsupp.sum_fintype c (fun i a => a • fun x => φ ((b i : ι → K) x)) (fun _ => zero_smul _ _)] at hc
  have hzero_T : ∑ i : Fin d, c i • (fun a : T => φ ((b i : ι → K) a.1)) = 0 := by
    ext a
    have ha0 : v a.1 = 0 := (Finset.mem_filter.mp (hTsub a.2)).2
    have hpt := congr_fun hc a.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt ⊢
    rw [hpt, ha0]
  have hc0 : ∀ i : Fin d, c i = 0 := fun i => Fintype.linearIndependent_iff.mp hli_L c hzero_T i
  apply hvne
  rw [← hc]
  simp [hc0]

/-- Over an infinite field `L`, if `A, B ≤ (ι → L)` both have full support, then
    `max (finrank L A) (finrank L B) ≤ finrank L (hadamardProd A B)`. -/
lemma finrank_le_hadamardProd_of_fullSupport {L ι : Type*} [Field L] [Infinite L] [Fintype ι]
    {A B : Submodule L (ι → L)} (hA : HasFullSupport A) (hB : HasFullSupport B) :
    Module.finrank L A ≤ Module.finrank L (hadamardProd A B) ∧
    Module.finrank L B ≤ Module.finrank L (hadamardProd A B) := by
  constructor
  · obtain ⟨b₀, hb₀B, hb₀_nz⟩ := exists_nowhere_zero_of_fullSupport hB
    let f : A →ₗ[L] hadamardProd A B :=
      { toFun := fun a => ⟨a.1 * b₀, mul_mem_hadamardProd a.2 hb₀B⟩
        map_add' := fun x y => by apply Subtype.ext; exact add_mul x.1 y.1 b₀
        map_smul' := fun c x => by apply Subtype.ext; exact smul_mul_assoc c x.1 b₀ }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro a ha; apply Subtype.ext; ext i
      have hpt := congr_fun (congr_arg Subtype.val ha) i
      exact (mul_eq_zero.mp hpt).resolve_right (hb₀_nz i)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  · obtain ⟨a₀, ha₀A, ha₀_nz⟩ := exists_nowhere_zero_of_fullSupport hA
    let f : B →ₗ[L] hadamardProd A B :=
      { toFun := fun b => ⟨a₀ * b.1, mul_mem_hadamardProd ha₀A b.2⟩
        map_add' := fun x y => by apply Subtype.ext; exact mul_add a₀ x.1 y.1
        map_smul' := fun c x => by apply Subtype.ext; exact mul_smul_comm c a₀ x.1 }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro b hb; apply Subtype.ext; ext i
      have hpt := congr_fun (congr_arg Subtype.val hb) i
      exact (mul_eq_zero.mp hpt).resolve_left (ha₀_nz i)
    exact LinearMap.finrank_le_finrank_of_injective hinj

end DefectBasic

section SingletonDefectProduct

/-- **Arbitrary-Field Singleton-Defect Product Bound (Infinite-Field Core)**:
    Over an infinite field `L`, if `C, B ≤ (ι → L)` have full support, `1 ≤ dim C`,
    and `HasSingletonDefect C g`, then
      `min (|ι| - g) (dim B + dim C - 1 - g) ≤ dim (C ⊙ B)`. -/
theorem singletonDefect_hadamardProd_lower_bound_infinite {L : Type*} [Field L] [DecidableEq L]
    [Infinite L] (g : ℕ) :
    ∀ (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = N →
    ∀ (C B : Submodule L (ι → L)),
      1 ≤ Module.finrank L C → HasFullSupport C → HasSingletonDefect C g → HasFullSupport B →
      min (N - g) (Module.finrank L B + Module.finrank L C - 1 - g) ≤
        Module.finrank L (hadamardProd C B) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro ι _ _ hcard C B hd hfullC hdef hfullB
    by_contra hlt
    push Not at hlt
    have hlt_Ng : Module.finrank L (hadamardProd C B) < N - g := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_sum : Module.finrank L (hadamardProd C B) < Module.finrank L B + Module.finrank L C - 1 - g :=
      lt_of_lt_of_le hlt (min_le_right _ _)
    have hk := schur_kneser_full_support hfullC hfullB
    let H := schurStab (hadamardProd C B)
    have hH_ge : g + 2 ≤ Module.finrank L H := by dsimp only [H]; omega
    classical
    let Q := Quotient (subalgSetoid H)
    let proj : ι → Q := Quotient.mk (subalgSetoid H)
    let block : Q → Finset ι := fun c => Finset.univ.filter (fun a : ι => proj a = c)
    have hQ_ge : g + 2 ≤ Fintype.card Q := by
      let toQ : H.toSubmodule →ₗ[L] (Q → L) :=
        { toFun := fun a c => Quotient.lift (fun i => a.1 i)
            (fun _ _ (hij : (subalgSetoid H).r _ _) => hij a.1 a.2) c
          map_add' := fun _ _ => funext fun c => by obtain ⟨i, rfl⟩ := Quotient.exists_rep c; rfl
          map_smul' := fun _ _ => funext fun c => by obtain ⟨i, rfl⟩ := Quotient.exists_rep c; rfl }
      have hinj : Function.Injective toQ := fun _ _ h => Subtype.ext (funext fun i => congr_fun h (proj i))
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fintype_fun_eq_card] at h1
      change Module.finrank L H ≤ Fintype.card Q at h1
      omega
    have hblock_ne : ∀ c : Q, (block c).Nonempty := fun c => by
      obtain ⟨a, ha⟩ := Quotient.exists_rep c
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hblock_sum : ∑ c : Q, (block c).card = N := by
      rw [← hcard]
      have hcard_c : ∀ c : Q, (block c).card = Fintype.card {a : ι // proj a = c} :=
        fun c => (Fintype.card_subtype _).symm
      simp_rw [hcard_c]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        ⟨fun ⟨_, a⟩ => a.1, fun a => ⟨proj a, ⟨a, rfl⟩⟩,
         fun ⟨_, ⟨_, ha⟩⟩ => by subst ha; rfl, fun _ => rfl⟩
    let res : ∀ c : Q, (ι → L) →ₗ[L] (block c → L) :=
      fun c => restrictLM (Subtype.val : block c → ι)
    let Cc : ∀ c : Q, Submodule L (block c → L) := fun c => C.map (res c)
    let Bc : ∀ c : Q, Submodule L (block c → L) := fun c => B.map (res c)
    let Pc : ∀ c : Q, Submodule L (block c → L) := fun c => hadamardProd (Cc c) (Bc c)
    have hsum_Pc : ∑ c : Q, Module.finrank L (Pc c) ≤ Module.finrank L (hadamardProd C B) := by
      let extZero : ∀ c : Q, (block c → L) →ₗ[L] (ι → L) := fun c =>
        { toFun := fun f a => if h : a ∈ block c then f ⟨a, h⟩ else 0
          map_add' := fun f₁ f₂ => by ext a; by_cases h : a ∈ block c <;> simp [h]
          map_smul' := fun r f => by ext a; by_cases h : a ∈ block c <;> simp [h] }
      have hext_mem : ∀ c : Q, ∀ z ∈ Pc c, extZero c z ∈ hadamardProd C B := by
        intro c z hz
        refine Submodule.span_induction (p := fun w _ => extZero c w ∈ hadamardProd C B) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨_, ⟨x, hxC, rfl⟩, _, ⟨y, hyB, rfl⟩, rfl⟩
          have hmul : extZero c (res c x * res c y) = blockIndicator H c * (x * y) := by
            ext a
            by_cases ha : proj a = c
            · have ha' : a ∈ block c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              have ha_q : Quotient.mk (subalgSetoid H) a = c := ha
              simp [extZero, ha', blockIndicator, ha_q, res, restrictLM]
            · have ha' : a ∉ block c := by simp [block, ha]
              have ha_q : Quotient.mk (subalgSetoid H) a ≠ c := ha
              simp [extZero, ha', blockIndicator, ha_q]
          rw [hmul]
          exact blockIndicator_mem H c (x * y) (mul_mem_hadamardProd hxC hyB)
        · simp [map_zero]
        · intro w₁ w₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
        · intro r w _ hw; rw [map_smul]; exact Submodule.smul_mem _ r hw
      let Φ : (∀ c : Q, Pc c) →ₗ[L] hadamardProd C B :=
        { toFun := fun f => ⟨∑ c : Q, extZero c (f c).1,
            Submodule.sum_mem _ fun c _ => hext_mem c (f c).1 (f c).2⟩
          map_add' := fun f₁ f₂ => by apply Subtype.ext; simp [Finset.sum_add_distrib]
          map_smul' := fun r f => by apply Subtype.ext; simp [Finset.smul_sum] }
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro f hf; funext c; apply Subtype.ext; ext ⟨a, ha⟩
        have hpt := congr_fun (congr_arg Subtype.val hf) a
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] at hpt
        have hac : proj a = c := (Finset.mem_filter.mp ha).2
        rw [Finset.sum_eq_single c] at hpt
        · simpa [extZero, ha] using hpt
        · intro c' _ hc'ne
          have hnot : a ∉ block c' := by simp [block, hac, hc'ne.symm]
          simp [extZero, hnot]
        · intro hc_abs; exact absurd (Finset.mem_univ c) hc_abs
      have h1 := LinearMap.finrank_le_finrank_of_injective hΦ_inj
      rwa [Module.finrank_pi_fintype] at h1
    have hfullCc : ∀ c : Q, HasFullSupport (Cc c) := fun c a => by
      obtain ⟨x, hxC, hxa⟩ := hfullC a.1
      exact ⟨res c x, ⟨x, hxC, rfl⟩, hxa⟩
    have hfullBc : ∀ c : Q, HasFullSupport (Bc c) := fun c a => by
      obtain ⟨b, hbB, hba⟩ := hfullB a.1
      exact ⟨res c b, ⟨b, hbB, rfl⟩, hba⟩
    have hPc_ge : ∀ c : Q, Module.finrank L (Cc c) ≤ Module.finrank L (Pc c) ∧
        Module.finrank L (Bc c) ≤ Module.finrank L (Pc c) :=
      fun c => finrank_le_hadamardProd_of_fullSupport (hfullCc c) (hfullBc c)
    have hPc_le_card : ∀ c : Q, Module.finrank L (Pc c) ≤ (block c).card := fun c => by
      have := Submodule.finrank_le (Pc c)
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using this
    -- Helper: for ANY proper subset `S : Finset Q` (`S ≠ Finset.univ`) whose union `U = S.biUnion block`
    -- has `∑ c ∈ S, (block c).card > ∑ c ∈ S, finrank L (Pc c) + g`, we get a contradiction!
    have hproper_contra : ∀ (S : Finset Q), S ≠ Finset.univ →
        ∑ c ∈ S, Module.finrank L (Pc c) + g < ∑ c ∈ S, (block c).card → False := by
      intro S hSne hdefS
      let U : Finset ι := S.biUnion block
      have hdisj_S : (S : Set Q).PairwiseDisjoint block := fun c₁ _ c₂ _ hne => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      have hU_card : U.card = ∑ c ∈ S, (block c).card := Finset.card_biUnion hdisj_S
      have hU_lt_N : U.card < N := by
        have hex : ∃ c₀ : Q, c₀ ∉ S := by
          by_contra hall; push Not at hall
          exact hSne (Finset.eq_univ_iff_forall.mpr hall)
        rcases hex with ⟨c₀, hc₀⟩
        have hpos : 0 < (block c₀).card := (hblock_ne c₀).card_pos
        have hsub : insert c₀ S ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun c : Q => (block c).card) hsub
        rw [Finset.sum_insert hc₀] at hsum
        omega
      let resU := restrictLM (K := L) (Subtype.val : U → ι)
      let CU := C.map resU
      let BU := B.map resU
      let PU := hadamardProd CU BU
      -- `finrank L CU ≤ ∑ c ∈ S, finrank L (Cc c)` and `finrank L PU ≤ ∑ c ∈ S, finrank L (Pc c)`.
      have hCU_le : Module.finrank L CU ≤ ∑ c ∈ S, Module.finrank L (Cc c) := by
        let ΨC : CU →ₗ[L] (∀ c : S, Cc c.1) :=
          { toFun := fun x c => by
              refine ⟨fun a => x.1 ⟨a.1, Finset.mem_biUnion.mpr ⟨c.1, c.2, a.2⟩⟩, ?_⟩
              rcases x.2 with ⟨v, hvC, hxv⟩
              exact ⟨v, hvC, by ext a; exact congr_fun hxv ⟨a.1, Finset.mem_biUnion.mpr ⟨c.1, c.2, a.2⟩⟩⟩
            map_add' := fun _ _ => by funext c; apply Subtype.ext; ext a; rfl
            map_smul' := fun _ _ => by funext c; apply Subtype.ext; ext a; rfl }
        have hinj : Function.Injective ΨC := by
          rw [injective_iff_map_eq_zero]
          intro x hx; apply Subtype.ext; ext ⟨a, haU⟩
          rcases Finset.mem_biUnion.mp haU with ⟨c, hcS, hac⟩
          exact congr_fun (congr_arg Subtype.val (congr_fun hx ⟨c, hcS⟩)) ⟨a, hac⟩
        have h1 := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_pi_fintype, Finset.univ_eq_attach, Finset.sum_attach S (fun c => Module.finrank L (Cc c))] at h1
        exact h1
      have hPU_le : Module.finrank L PU ≤ ∑ c ∈ S, Module.finrank L (Pc c) := by
        let ΨP : PU →ₗ[L] (∀ c : S, Pc c.1) :=
          { toFun := fun x c => by
              refine ⟨fun a => x.1 ⟨a.1, Finset.mem_biUnion.mpr ⟨c.1, c.2, a.2⟩⟩, ?_⟩
              refine Submodule.span_induction
                (p := fun w _ => (fun a : block c.1 => w ⟨a.1, Finset.mem_biUnion.mpr ⟨c.1, c.2, a.2⟩⟩) ∈ Pc c.1)
                ?_ (by convert Submodule.zero_mem _)
                (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
                (fun r _ _ hw => Submodule.smul_mem _ r hw) x.2
              rintro _ ⟨_, ⟨u, huC, rfl⟩, _, ⟨v, hvB, rfl⟩, rfl⟩
              exact mul_mem_hadamardProd ⟨u, huC, rfl⟩ ⟨v, hvB, rfl⟩
            map_add' := fun _ _ => by funext c; apply Subtype.ext; ext a; rfl
            map_smul' := fun _ _ => by funext c; apply Subtype.ext; ext a; rfl }
        have hinj : Function.Injective ΨP := by
          rw [injective_iff_map_eq_zero]
          intro x hx; apply Subtype.ext; ext ⟨a, haU⟩
          rcases Finset.mem_biUnion.mp haU with ⟨c, hcS, hac⟩
          exact congr_fun (congr_arg Subtype.val (congr_fun hx ⟨c, hcS⟩)) ⟨a, hac⟩
        have h1 := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_pi_fintype, Finset.univ_eq_attach, Finset.sum_attach S (fun c => Module.finrank L (Pc c))] at h1
        exact h1
      -- Case split on `finrank L CU < finrank L C` vs `finrank L CU = finrank L C`.
      have hCU_le_C : Module.finrank L CU ≤ Module.finrank L C := Submodule.finrank_map_le resU C
      by_cases hlt_C : Module.finrank L CU < Module.finrank L C
      · have hcard_bd := singleton_defect_card_sub_dim_le hdef U hlt_C
        have hsum_Cc_le_Pc : ∑ c ∈ S, Module.finrank L (Cc c) ≤ ∑ c ∈ S, Module.finrank L (Pc c) :=
          Finset.sum_le_sum fun c _ => (hPc_ge c).1
        dsimp only [CU, resU] at hCU_le
        omega
      · have hCU_eq : Module.finrank L CU = Module.finrank L C := by omega
        have hfullCU : HasFullSupport CU := fun a => by
          obtain ⟨x, hxC, hxa⟩ := hfullC a.1; exact ⟨resU x, ⟨x, hxC, rfl⟩, hxa⟩
        have hfullBU : HasFullSupport BU := fun a => by
          obtain ⟨b, hbB, hba⟩ := hfullB a.1; exact ⟨resU b, ⟨b, hbB, rfl⟩, hba⟩
        have hih := ih U.card hU_lt_N (Fintype.card_coe U) CU BU
          (by omega) hfullCU (hasSingletonDefect_restrict hdef U) hfullBU
        rw [hCU_eq] at hih
        -- Also `finrank L B ≤ finrank L BU + ∑ c ∈ Finset.univ \ S, finrank L (Bc c)`.
        have hB_split : Module.finrank L B ≤ Module.finrank L BU + ∑ c ∈ Finset.univ \ S, Module.finrank L (Bc c) := by
          let ΨB : B →ₗ[L] (BU × (∀ c : (Finset.univ \ S : Finset Q), Bc c.1)) :=
            { toFun := fun b => (⟨resU b.1, ⟨b.1, b.2, rfl⟩⟩, fun c => ⟨res c.1 b.1, ⟨b.1, b.2, rfl⟩⟩)
              map_add' := fun _ _ => by ext <;> rfl
              map_smul' := fun _ _ => by ext <;> rfl }
          have hinj : Function.Injective ΨB := by
            rw [injective_iff_map_eq_zero]
            intro ⟨b, hb⟩ h0; apply Subtype.ext; ext a
            by_cases haU : a ∈ U
            · exact congr_fun (congr_arg Subtype.val (congr_arg Prod.fst h0)) ⟨a, haU⟩
            · have hnotinS : proj a ∉ S := fun hS => haU (Finset.mem_biUnion.mpr
                ⟨proj a, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
              have hc : proj a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotinS⟩
              exact congr_fun (congr_arg Subtype.val (congr_fun (congr_arg Prod.snd h0) ⟨proj a, hc⟩))
                ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have h1 := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.univ_eq_attach,
            Finset.sum_attach (Finset.univ \ S) (fun c => Module.finrank L (Bc c))] at h1
          exact h1
        have hrest_le : ∑ c ∈ Finset.univ \ S, Module.finrank L (Bc c) ≤
            ∑ c ∈ Finset.univ \ S, Module.finrank L (Pc c) :=
          Finset.sum_le_sum fun c _ => (hPc_ge c).2
        have hsum_all : ∑ c ∈ S, Module.finrank L (Pc c) + ∑ c ∈ Finset.univ \ S, Module.finrank L (Pc c) =
            ∑ c : Q, Module.finrank L (Pc c) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
        dsimp only [PU] at hPU_le
        omega
    -- Now pick `S_def = { c : Q | finrank L (Pc c) < (block c).card }`.
    let S_def : Finset Q := Finset.univ.filter (fun c : Q => Module.finrank L (Pc c) < (block c).card)
    by_cases hS_univ : S_def = Finset.univ
    · -- Every block is defective (`finrank L (Pc c) + 1 ≤ (block c).card`).
      -- Remove any single block `c₁`; the remaining `|Q| - 1 ≥ g + 1` blocks violate `hproper_contra`!
      have hQ_ne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨c₁⟩ := hQ_ne
      let S' : Finset Q := Finset.univ.erase c₁
      have hS'_ne : S' ≠ Finset.univ := fun h => by
        have : c₁ ∈ S' := h ▸ Finset.mem_univ c₁
        exact (Finset.mem_erase.mp this).1 rfl
      have hS'_card : S'.card = Fintype.card Q - 1 := Finset.card_erase_of_mem (Finset.mem_univ c₁)
      have hdefS' : ∑ c ∈ S', Module.finrank L (Pc c) + g < ∑ c ∈ S', (block c).card := by
        have hstep : ∑ c ∈ S', (Module.finrank L (Pc c) + 1) ≤ ∑ c ∈ S', (block c).card := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hc_mem : c ∈ S_def := hS_univ ▸ Finset.mem_univ c
          exact (Finset.mem_filter.mp hc_mem).2
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hstep
        omega
      exact hproper_contra S' hS'_ne hdefS'
    · -- `S_def ≠ Finset.univ`, and on `Finset.univ \ S_def`, `finrank L (Pc c) = (block c).card`.
      have hdef_Sdef : ∑ c ∈ S_def, Module.finrank L (Pc c) + g < ∑ c ∈ S_def, (block c).card := by
        have heq_sat : ∑ c ∈ Finset.univ \ S_def, Module.finrank L (Pc c) =
            ∑ c ∈ Finset.univ \ S_def, (block c).card := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hnot : c ∉ S_def := (Finset.mem_sdiff.mp hc).2
          have hge : (block c).card ≤ Module.finrank L (Pc c) := by
            by_contra hlt'; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          exact le_antisymm (hPc_le_card c) hge
        have hsum1 := Finset.sum_sdiff (f := fun c : Q => Module.finrank L (Pc c)) (Finset.subset_univ S_def)
        have hsum2 := Finset.sum_sdiff (f := fun c : Q => (block c).card) (Finset.subset_univ S_def)
        omega
      exact hproper_contra S_def hS_univ hdef_Sdef

private lemma singletonDefect_hadamardProd_lower_bound_of_embed {K L ι : Type*}
    [Field K] [DecidableEq K] [Field L] [DecidableEq L] [Infinite L] [Fintype ι] [DecidableEq ι]
    (φ : K →+* L) (C B : Submodule K (ι → K)) {g : ℕ}
    (hd : 1 ≤ Module.finrank K C) (hfullC : HasFullSupport C)
    (hdef : HasSingletonDefect C g) (hfullB : HasFullSupport B) :
    min (Fintype.card ι - g) (Module.finrank K B + Module.finrank K C - 1 - g) ≤
      Module.finrank K (hadamardProd C B) := by
  let CL := extendSubmodule φ C
  let BL := extendSubmodule φ B
  have hdefL : HasSingletonDefect CL g := hasSingletonDefect_extendSubmodule φ hdef
  have hfullCL : HasFullSupport CL := fun a => by
    obtain ⟨x, hxC, hxa⟩ := hfullC a
    refine ⟨fun i => φ (x i), Submodule.subset_span ⟨x, hxC, rfl⟩, ?_⟩
    exact fun h0 => hxa (φ.injective (h0.trans φ.map_zero.symm))
  have hfullBL : HasFullSupport BL := fun a => by
    obtain ⟨b, hbB, hba⟩ := hfullB a
    refine ⟨fun i => φ (b i), Submodule.subset_span ⟨b, hbB, rfl⟩, ?_⟩
    exact fun h0 => hba (φ.injective (h0.trans φ.map_zero.symm))
  have hprod_eq : hadamardProd CL BL = extendSubmodule φ (hadamardProd C B) := by
    apply le_antisymm
    · rw [hadamardProd, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      refine Submodule.span_induction (p := fun v _ => v * y ∈ extendSubmodule φ (hadamardProd C B))
        ?_ (by simp)
        (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
      rintro _ ⟨x₀, hx₀, rfl⟩
      refine Submodule.span_induction
        (p := fun w _ => (fun a => φ (x₀ a)) * w ∈ extendSubmodule φ (hadamardProd C B))
        ?_ (by simp)
        (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
      rintro _ ⟨y₀, hy₀, rfl⟩
      have heq : (fun a => φ (x₀ a)) * (fun a => φ (y₀ a)) = (fun a => φ ((x₀ * y₀) a)) := by
        ext a; simp [map_mul]
      rw [heq]
      exact Submodule.subset_span ⟨x₀ * y₀, mul_mem_hadamardProd hx₀ hy₀, rfl⟩
    · rw [extendSubmodule, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      refine Submodule.span_induction
        (p := fun v _ => (fun a => φ (v a)) ∈ hadamardProd CL BL)
        ?_ (by
          have h0 : (fun a : ι => φ ((0 : ι → K) a)) = 0 := by ext a; simp
          rw [h0]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by
          have heq : (fun i => φ ((a + b) i)) = (fun i => φ (a i)) + (fun i => φ (b i)) := by
            ext i; simp [map_add]
          rw [heq]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          have heq : (fun i => φ ((c • a) i)) = φ c • (fun i => φ (a i)) := by
            ext i; simp [map_mul]
          rw [heq]; exact Submodule.smul_mem _ (φ c) ha) hw
      rintro _ ⟨x₀, hx₀, y₀, hy₀, rfl⟩
      have heq : (fun a => φ ((x₀ * y₀) a)) = (fun a => φ (x₀ a)) * (fun a => φ (y₀ a)) := by
        ext a; simp [map_mul]
      rw [heq]
      exact mul_mem_hadamardProd (Submodule.subset_span ⟨x₀, hx₀, rfl⟩) (Submodule.subset_span ⟨y₀, hy₀, rfl⟩)
  have hbd := singletonDefect_hadamardProd_lower_bound_infinite g (Fintype.card ι) rfl CL BL
    (by rw [finrank_extendSubmodule]; exact hd) hfullCL hdefL hfullBL
  rw [hprod_eq, finrank_extendSubmodule, finrank_extendSubmodule, finrank_extendSubmodule] at hbd
  exact hbd

/-- **Theorem 7A (Arbitrary-Field Singleton-Defect Product Bound)**:
    Over **any** field `K` (finite or infinite), if `C, B ≤ (ι → K)` have full support,
    `1 ≤ dim C`, and `HasSingletonDefect C g`, then
      `min (|ι| - g) (dim B + dim C - 1 - g) ≤ dim (C ⊙ B)`. -/
theorem singletonDefect_hadamardProd_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C B : Submodule K (ι → K)) {g : ℕ}
    (hd : 1 ≤ Module.finrank K C) (hfullC : HasFullSupport C)
    (hdef : HasSingletonDefect C g) (hfullB : HasFullSupport B) :
    min (Fintype.card ι - g) (Module.finrank K B + Module.finrank K C - 1 - g) ≤
      Module.finrank K (hadamardProd C B) := by
  classical
  have : Infinite (RatFunc K) := infinite_ratFunc K
  exact singletonDefect_hadamardProd_lower_bound_of_embed (RatFunc.C : K →+* RatFunc K)
    C B hd hfullC hdef hfullB

/-- **Corollary 7B (Higher-Order Power Lower Bound for Singleton-Defect-`g` Codes)**:
    Over **any** field `K`, for every `k ≥ 1` and every full-support code `C ≤ (ι → K)`
    with `g + 1 ≤ dim C` and `HasSingletonDefect C g`:
      `min (|ι| - g) (dim C + (k - 1) * (dim C - 1 - g)) ≤ dim (C^k)`. -/
theorem singletonDefect_hadamardPow_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) {g : ℕ}
    (hd : g + 1 ≤ Module.finrank K C) (hfullC : HasFullSupport C)
    (hdef : HasSingletonDefect C g) :
    ∀ k : ℕ, 1 ≤ k →
      min (Fintype.card ι - g) (Module.finrank K C + (k - 1) * (Module.finrank K C - 1 - g)) ≤
        Module.finrank K (hadamardPow C k)
  | 0, hk => by omega
  | 1, _ => by
    rw [hadamardPow_one]
    simp only [Nat.sub_self, zero_mul, add_zero]
    exact min_le_right _ _
  | k + 2, _ => by
    have ih := singletonDefect_hadamardPow_lower_bound C hd hfullC hdef (k + 1) (by omega)
    have hfullPow := hasFullSupport_hadamardPow hfullC (k + 1) (by omega)
    have hstep := singletonDefect_hadamardProd_lower_bound C (hadamardPow C (k + 1))
      (by omega) hfullC hdef hfullPow
    have hcomm : hadamardProd C (hadamardPow C (k + 1)) = hadamardPow C (k + 2) := by
      change hadamardProd C (hadamardPow C (k + 1)) = hadamardProd (hadamardPow C (k + 1)) C
      rw [hadamardProd, hadamardProd]
      congr 1; ext z; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, by rw [mul_comm, h]⟩,
             fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, by rw [mul_comm, h]⟩⟩
    rw [hcomm] at hstep
    rw [show k + 1 - 1 = k by omega] at ih
    rw [show k + 2 - 1 = k + 1 by omega]
    have hmul : (k + 1) * (Module.finrank K C - 1 - g) =
        k * (Module.finrank K C - 1 - g) + (Module.finrank K C - 1 - g) := by ring
    omega

/-- **Theorem 7C (Zero-Sum-Free $k$-Orthogonal Bound for Singleton-Defect-`g` Codes)**:
    Over **any** field `K` and **any** nowhere-zero weight `w : ι → K` (including
    unweighted `w = 1` in arbitrary characteristic `p ≥ 2`, with **no** zero-sum
    hypothesis!), every full-support code `C ≤ (ι → K)` of dimension `d ≥ g + 1`
    and Singleton defect `≤ g` satisfying `⟨C^{k-1}, C⟩_w = 0` (`k ≥ 2`) obeys
      `k * dim C ≤ |ι| + (k - 2) * g + (k - 2)`.
    At `g = 0` (MDS), this recovers `k * dim C ≤ |ι| + k - 2`; at `g = 1` (Near-MDS),
    `k * dim C ≤ |ι| + 2 * (k - 2)`. -/
theorem singletonDefect_k_orthogonal_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (w : ι → K) (hw : ∀ a : ι, w a ≠ 0)
    (C : Submodule K (ι → K)) {g : ℕ}
    (hd : g + 1 ≤ Module.finrank K C) (hfullC : HasFullSupport C)
    (hdef : HasSingletonDefect C g)
    {k : ℕ} (hk : 2 ≤ k)
    (horth : ∀ x ∈ hadamardPow C (k - 1), ∀ y ∈ C, wPair w x y = 0) :
    k * Module.finrank K C ≤ Fintype.card ι + (k - 2) * g + (k - 2) := by
  have hsub : hadamardPow C (k - 1) ≤ wPerp w C := fun x hx y hy => horth x hx y hy
  have hdim_le : Module.finrank K (hadamardPow C (k - 1)) ≤ Module.finrank K (wPerp w C) :=
    Submodule.finrank_mono hsub
  have hperp : Module.finrank K C + Module.finrank K (wPerp w C) = Fintype.card ι :=
    finrank_add_finrank_wPerp hw C
  have hlow := singletonDefect_hadamardPow_lower_bound C hd hfullC hdef (k - 1) (by omega)
  rw [show k - 1 - 1 = k - 2 by omega] at hlow
  have hmul : Module.finrank K C + (k - 2) * (Module.finrank K C - 1 - g) + Module.finrank K C +
      (k - 2) * g + (k - 2) = k * Module.finrank K C := by
    have hsub_d : (Module.finrank K C - 1 - g) + g + 1 = Module.finrank K C := by omega
    have h1 : (k - 2) * (Module.finrank K C - 1 - g) + (k - 2) * g + (k - 2) =
        (k - 2) * ((Module.finrank K C - 1 - g) + g + 1) := by ring
    rw [show Module.finrank K C + (k - 2) * (Module.finrank K C - 1 - g) + Module.finrank K C +
        (k - 2) * g + (k - 2) =
        2 * Module.finrank K C + ((k - 2) * (Module.finrank K C - 1 - g) + (k - 2) * g + (k - 2)) by ring]
    rw [h1, hsub_d]
    have hk2 : 2 + (k - 2) = k := by omega
    calc 2 * Module.finrank K C + (k - 2) * Module.finrank K C
        = (2 + (k - 2)) * Module.finrank K C := by ring
      _ = k * Module.finrank K C := by rw [hk2]
  omega

end SingletonDefectProduct

end FiniteFieldFermat
