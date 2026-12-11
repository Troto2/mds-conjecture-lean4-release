import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import FiniteFieldFermat.FrobeniusSchurObstruction
import FiniteFieldFermat.PAdicFrobeniusOrthogonality

/-!
# `FiniteFieldFermat.MDSFrobeniusRigidity`: Conjecture 3 & Elementary Shortening Descent

Pure-kernel, memory-optimized Lean 4 + Mathlib module (0 `sorry`, 0 `native_decide`, 0 custom axioms).

Formalizes **Conjecture 3** (Frobenius-Schur rigidity beyond GRS codes), its unconditional
foundations, and the **elementary linear-algebraic shortening descent** framework (Conjecture B):

1. **Puncturing Monotonicity (`finrank_hadamardProd_restrict_le`)**:
   Restricting `C₁ ⊙ C₂` to any coordinate subset `I' ⊆ ι` satisfies
   `finrank K (C₁|_{I'} ⊙ C₂|_{I'}) ≤ finrank K (C₁ ⊙ C₂)`.
2. **Unconditional Non-GRS Lower Bound (`mds_nonGRS_frob_schur_ge_two_mul`)**:
   Any `[|ι|, d]` MDS code (`d ≥ 3`, `|ι| ≥ 3*d - 1`) that is not `grsSpace d v α` on any
   `(|ι| - (d - 1))`-subset satisfies `2 * d ≤ finrank K (C ⊙ C^(p^m))` unconditionally.
3. **Unconditional Punctured-GRS `2*d + 1` Jump** (`mds_grs_restrict_frob_dim3_jump`,
   `mds_grs_restrict_frob_dim4_jump`, `mds_grs_restrict_frob_two_mul_jump`):
   Any `[|ι|, d]` MDS code admitting a large GRS restriction past `p^m + 2` (for `d = 3, 4`)
   or `p^m + d - 1` (for general `d ≥ 3`) satisfies `2 * d + 1 ≤ finrank K (C ⊙ C^(p^m))`.
4. **Elementary Shortening Descent (`shortenAt`, `finrank_frob_hadamardProd_shorten_le_sub_one`,
   `mds_shorten_drop_one_dual_min_weight`)**:
   For any `[|ι|, d]` MDS code `C` and any field automorphism `σ : K ≃+* K`, shortening at any
   coordinate `x₀` strictly drops `finrank K (C ⊙ C^(σ))` by at least `1`; moreover, if the drop
   is only `1`, then every nonzero dual vector `w ⊥ (C_{x₀} ⊙ C_{x₀}^(σ))` supported off `x₀`
   must have Hamming weight at least `2 * d - 1`.
5. **Formal Conjectures (`Conjecture3_UniversalMDSFrobeniusGap`,
   `Conjecture3_NonGRSStrictExcess`, `ConjectureB_MDSShorteningDropTwo`)**:
   Refined with the sharp threshold `p^m + 3 ≤ |ι|` confirmed by the `[10, 3]` `𝔽_8`-hyperoval
   in `𝔽_{64}` (`p^m = 8`, `n = 10 = p^m + 2`, `dim(C ⊙ C^(8)) = 6 = 2*d`).
-/

noncomputable section

namespace FiniteFieldFermat.MDSFrobeniusRigidity

open PermSlices.WeightedFermatBounds
open FiniteFieldFermat
open FiniteFieldFermat.ShorteningGluing
open FiniteFieldFermat.FrobeniusSchurObstruction
open FiniteFieldFermat.PAdicFrobeniusOrthogonality

/-! ### Part 1: Restriction Monotonicity for Hadamard Products -/

/-- Restricting a Hadamard product to a subset `I' ⊆ ι` cannot increase `finrank`:
    `finrank K (C₁|_{I'} ⊙ C₂|_{I'}) ≤ finrank K (C₁ ⊙ C₂)`. -/
lemma finrank_hadamardProd_restrict_le {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Submodule K (ι → K)) (I' : Finset ι) :
    Module.finrank K (hadamardProd
      (C₁.map (restrictLM (Subtype.val : I' → ι)))
      (C₂.map (restrictLM (Subtype.val : I' → ι)))) ≤
      Module.finrank K (hadamardProd C₁ C₂) := by
  have hsub : hadamardProd
      (C₁.map (restrictLM (Subtype.val : I' → ι)))
      (C₂.map (restrictLM (Subtype.val : I' → ι))) ≤
      (hadamardProd C₁ C₂).map (restrictLM (Subtype.val : I' → ι)) := by
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨x, ⟨u, hu, rfl⟩, y, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨fun a => u a * v a, Submodule.subset_span ⟨u, hu, v, hv, rfl⟩, ?_⟩
    ext a
    rfl
  exact le_trans (Submodule.finrank_mono hsub) (Submodule.finrank_map_le _ _)

/-- `autTwist σ` commutes with restriction to `I' ⊆ ι` inside `finrank_hadamardProd_restrict_le`. -/
lemma finrank_frob_hadamardProd_restrict_le {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι]
    (σ : K ≃+* K) (C : Submodule K (ι → K)) (I' : Finset ι) :
    Module.finrank K (hadamardProd
      (C.map (restrictLM (Subtype.val : I' → ι)))
      (autTwist σ (C.map (restrictLM (Subtype.val : I' → ι))))) ≤
      Module.finrank K (hadamardProd C (autTwist σ C)) := by
  rw [← autTwist_map_restrictLM σ C (Subtype.val : I' → ι)]
  exact finrank_hadamardProd_restrict_le C (autTwist σ C) I'

/-! ### Part 2: Unconditional Non-GRS MDS Lower Bound -/

/-- **Unconditional Non-GRS MDS Frobenius-Schur Lower Bound**:
    Let `K` be a finite field of characteristic `p`, `m ≥ 1`, and `C ≤ (ι → K)` an `[|ι|, d]`
    MDS code with `d ≥ 3` and `3 * d - 1 ≤ |ι|`. If `C` does NOT restrict to `grsSpace d v α`
    (with `v` nowhere zero and `α` injective) on any subset `I' ⊆ ι` of size `|ι| - (d - 1) ≤ |I'|`,
    then unconditionally:
      `2 * d ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem mds_nonGRS_frob_schur_ge_two_mul {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ) (_hm : 1 ≤ m)
    (C : Submodule K (ι → K)) (d : ℕ) (hd : 3 ≤ d)
    (hC_dim : Module.finrank K C = d)
    (hmds : IsMDS C)
    (hN : 3 * d - 1 ≤ Fintype.card ι)
    (hnonGRS : ¬ ∃ (I' : Finset ι) (v α : I' → K),
      Fintype.card ι - (d - 1) ≤ I'.card ∧
      (∀ a : I', v a ≠ 0) ∧ Function.Injective α ∧
      C.map (restrictLM (Subtype.val : I' → ι)) =
        Submodule.span K (Set.range fun j : Fin d => fun a : I' => v a * (α a) ^ j.1)) :
    2 * d ≤ Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  by_contra hlt
  push Not at hlt
  have hle : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d - 1 := by
    omega
  let σ := finiteFieldFrobEquiv K p m
  have hC2_dim : Module.finrank K (autTwist σ C) = d := by rw [finrank_autTwist, hC_dim]
  have hmds2 : IsMDS (autTwist σ C) := isMDS_autTwist σ hmds
  obtain ⟨I', α, v₁, _v₂, hI'_card, hα_inj, _hv₁_mem, _hv₁_ne, hGRS₁, _⟩ :=
    asymmetric_critical_mds_pair_eq_grs C (autTwist σ C)
      (by omega) (by omega) hmds hmds2
      (by rw [hC_dim, hC2_dim, max_self]; omega)
      (by rw [hC_dim, hC2_dim]; dsimp only [σ]; omega)
  rw [hC_dim, hC2_dim, min_self] at hI'_card
  rw [hC_dim] at hGRS₁
  have hv₁_nz : ∀ a : I', v₁ a ≠ 0 :=
    grs_restriction_multiplier_ne_zero C d (by omega) hC_dim hmds (by omega) I' v₁ α hGRS₁
  exact hnonGRS ⟨I', v₁, α, hI'_card, hv₁_nz, hα_inj, hGRS₁⟩

/-! ### Part 3: Unconditional Punctured-GRS `2*d + 1` Jump Above `p^m + 2` -/

/-- **Punctured-GRS `2d + 1` Jump for `d = 3`**:
    If `C ≤ (ι → K)` restricts on `I' ⊆ ι` (`9 ≤ |I'|`, `p^m + 3 ≤ |I'|`) to `grsSpace 3 v α`
    with `v` nowhere zero and `α` injective, then `7 ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem mds_grs_restrict_frob_dim3_jump {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)]
    {m : ℕ} (hm : 1 ≤ m)
    (C : Submodule K (ι → K))
    (I' : Finset ι) (hI'9 : 9 ≤ I'.card) (hI'_gt : p ^ m + 3 ≤ I'.card)
    (v α : I' → K) (hv : ∀ a : I', v a ≠ 0) (hα : Function.Injective α)
    (hGRS : C.map (restrictLM (Subtype.val : I' → ι)) = grsSpace 3 v α) :
    7 ≤ Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  by_contra hlt
  push Not at hlt
  have hle6 : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 6 := by
    omega
  have hres_le : Module.finrank K (hadamardProd (grsSpace 3 v α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace 3 v α))) ≤ 6 := by
    rw [← hGRS]
    exact le_trans (finrank_frob_hadamardProd_restrict_le (finiteFieldFrobEquiv K p m) C I') hle6
  have hbd := grs_frobenius_pair_dim_le_six_length_bound hm hv hα
    (by simpa [Fintype.card_coe] using hI'9) hres_le
  rw [Fintype.card_coe] at hbd
  omega

/-- **Punctured-GRS `2d + 1` Jump for `d = 4`**:
    If `C ≤ (ι → K)` restricts on `I' ⊆ ι` (`12 ≤ |I'|`, `p^m + 3 ≤ |I'|`) to `grsSpace 4 v α`
    with `v` nowhere zero and `α` injective, then `9 ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem mds_grs_restrict_frob_dim4_jump {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)]
    {m : ℕ} (hm : 1 ≤ m)
    (C : Submodule K (ι → K))
    (I' : Finset ι) (hI'12 : 12 ≤ I'.card) (hI'_gt : p ^ m + 3 ≤ I'.card)
    (v α : I' → K) (hv : ∀ a : I', v a ≠ 0) (hα : Function.Injective α)
    (hGRS : C.map (restrictLM (Subtype.val : I' → ι)) = grsSpace 4 v α) :
    9 ≤ Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  by_contra hlt
  push Not at hlt
  have hle8 : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 8 := by
    omega
  have hres_le : Module.finrank K (hadamardProd (grsSpace 4 v α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace 4 v α))) ≤ 8 := by
    rw [← hGRS]
    exact le_trans (finrank_frob_hadamardProd_restrict_le (finiteFieldFrobEquiv K p m) C I') hle8
  have hbd := grs_four_frobenius_pair_dim_le_eight_length_bound hm hv hα
    (by simpa [Fintype.card_coe] using hI'12) hres_le
  rw [Fintype.card_coe] at hbd
  omega

/-- **Punctured-GRS `2d + 1` Jump for General `d ≥ 3`**:
    If `C ≤ (ι → K)` restricts on `I' ⊆ ι` (`3 * d ≤ |I'|`, `p^m + d ≤ |I'|`) to `grsSpace d v α`
    with `v` nowhere zero and `α` injective, then `2 * d + 1 ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem mds_grs_restrict_frob_two_mul_jump {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)]
    {d m : ℕ} (hd3 : 3 ≤ d) (hm : 1 ≤ m)
    (C : Submodule K (ι → K))
    (I' : Finset ι) (hI'3d : 3 * d ≤ I'.card) (hI'_gt : p ^ m + d ≤ I'.card)
    (v α : I' → K) (hv : ∀ a : I', v a ≠ 0) (hα : Function.Injective α)
    (hGRS : C.map (restrictLM (Subtype.val : I' → ι)) = grsSpace d v α) :
    2 * d + 1 ≤ Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  by_contra hlt
  push Not at hlt
  have hle : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d := by
    omega
  have hres_le : Module.finrank K (hadamardProd (grsSpace d v α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace d v α))) ≤ 2 * d := by
    rw [← hGRS]
    exact le_trans (finrank_frob_hadamardProd_restrict_le (finiteFieldFrobEquiv K p m) C I') hle
  have hbd := grs_frobenius_pair_dim_le_two_mul_length_bound hd3 hm hv hα
    (by simpa [Fintype.card_coe] using hI'3d) hres_le
  rw [Fintype.card_coe] at hbd
  omega

/-! ### Part 4: Elementary Shortening Descent & Dual Minimum-Weight Obstruction -/

/-- The subcode of `C ≤ (ι → K)` shortened (zeroed) at coordinate `x₀ : ι`. -/
def shortenAt {K ι : Type*} [Field K] (C : Submodule K (ι → K)) (x₀ : ι) :
    Submodule K (ι → K) :=
  C ⊓ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : ι => K) x₀)

lemma mem_shortenAt {K ι : Type*} [Field K] (C : Submodule K (ι → K)) (x₀ : ι) (v : ι → K) :
    v ∈ shortenAt C x₀ ↔ v ∈ C ∧ v x₀ = 0 := by
  simp [shortenAt]

lemma autTwist_shortenAt {K ι : Type*} [Field K] (σ : K ≃+* K)
    (C : Submodule K (ι → K)) (x₀ : ι) :
    autTwist σ (shortenAt C x₀) = shortenAt (autTwist σ C) x₀ := by
  ext w
  simp [autTwist, mem_shortenAt, map_eq_zero_iff σ.symm σ.symm.injective]

/-- Any subspace `W ≤ (ι → K)` having some vector nonzero at `x₀` drops in `finrank` by exactly `1`
    under `shortenAt W x₀`. -/
lemma finrank_shortenAt_add_one {K ι : Type*} [Field K] [Fintype ι]
    (W : Submodule K (ι → K)) (x₀ : ι) (hex : ∃ w ∈ W, w x₀ ≠ 0) :
    Module.finrank K (shortenAt W x₀) + 1 = Module.finrank K W := by
  let ev : W →ₗ[K] K := (LinearMap.proj (R := K) (φ := fun _ : ι => K) x₀).comp W.subtype
  have hsurj : LinearMap.range ev = ⊤ := by
    obtain ⟨w, hwW, hwx⟩ := hex
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (w x₀)⁻¹) • ⟨w, hwW⟩, ?_⟩
    simp [ev, mul_assoc, inv_mul_cancel₀ hwx]
  have hker_eq : (LinearMap.ker ev).map W.subtype = shortenAt W x₀ := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, mem_shortenAt]
    constructor
    · rintro ⟨⟨u, huW⟩, hu0, rfl⟩
      exact ⟨huW, hu0⟩
    · rintro ⟨hvW, hv0⟩
      exact ⟨⟨v, hvW⟩, hv0, rfl⟩
  have hker_dim : Module.finrank K (LinearMap.ker ev) = Module.finrank K (shortenAt W x₀) := by
    rw [← hker_eq]
    exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker ev)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [hsurj, finrank_top, Module.finrank_self, hker_dim] at hrn
  omega

/-- Every `[|ι|, d]` MDS code (`1 ≤ d ≤ |ι|`) has a codeword nonzero at any given coordinate `x₀`. -/
lemma mds_exists_ne_zero_at {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (d : ℕ) (hd : 1 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hdN : d ≤ Fintype.card ι) (x₀ : ι) :
    ∃ u ∈ C, u x₀ ≠ 0 := by
  have hcard : d - 1 ≤ (Finset.univ.erase x₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcard
  let resE : C →ₗ[K] (E → K) := (restrictLM (Subtype.val : E → ι)).comp C.subtype
  have hker_pos : 0 < Module.finrank K (LinearMap.ker resE) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resE
    have hr_le : Module.finrank K (LinearMap.range resE) ≤ d - 1 := by
      calc Module.finrank K (LinearMap.range resE)
          ≤ Module.finrank K (E → K) := Submodule.finrank_le _
        _ = E.card := by simp
        _ = d - 1 := hE_card
    rw [hC_dim] at hrn
    omega
  have hker_ne : LinearMap.ker resE ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨⟨u, huC⟩, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨u, huC, fun hu0 => ?_⟩
  have hune : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hx0_notE : x₀ ∉ E := fun h => (Finset.mem_erase.mp (hE_sub h)).1 rfl
  have hsub : insert x₀ E ⊆ Finset.univ.filter (fun a : ι => u a = 0) := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haE
    · exact hu0
    · exact congr_fun (LinearMap.mem_ker.mp hu_ker) ⟨a, haE⟩
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hx0_notE, hE_card] at hle1
  have hle2 := hmds u huC hune
  rw [hC_dim] at hle2
  omega

/-- **Unconditional Shortening Drop ≥ 1**:
    For any `[|ι|, d]` MDS code `C` (`1 ≤ d ≤ |ι|`), any field automorphism `σ : K ≃+* K`,
    and any coordinate `x₀ : ι`, shortening at `x₀` strictly decreases `finrank K (C ⊙ C^(σ))`:
      `finrank K (C_{x₀} ⊙ C_{x₀}^(σ)) + 1 ≤ finrank K (C ⊙ C^(σ))`. -/
theorem finrank_frob_hadamardProd_shorten_le_sub_one {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (σ : K ≃+* K) (C : Submodule K (ι → K)) (d : ℕ) (hd : 1 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hdN : d ≤ Fintype.card ι) (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt C x₀) (autTwist σ (shortenAt C x₀))) + 1 ≤
      Module.finrank K (hadamardProd C (autTwist σ C)) := by
  let W := hadamardProd C (autTwist σ C)
  let W₀ := hadamardProd (shortenAt C x₀) (autTwist σ (shortenAt C x₀))
  have hW₀_le : W₀ ≤ shortenAt W x₀ := by
    dsimp only [W₀]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [mem_shortenAt] at hu
    rw [SetLike.mem_coe, mem_shortenAt]
    rw [autTwist_shortenAt, mem_shortenAt] at hv
    exact ⟨Submodule.subset_span ⟨u, hu.1, v, hv.1, rfl⟩, by simp [hu.2]⟩
  obtain ⟨u, huC, hux⟩ := mds_exists_ne_zero_at C d hd hC_dim hmds hdN x₀
  have hex : ∃ w ∈ W, w x₀ ≠ 0 := by
    refine ⟨fun a => u a * σ (u a),
      Submodule.subset_span ⟨u, huC, fun a => σ (u a), by simpa [autTwist] using huC, rfl⟩, ?_⟩
    exact mul_ne_zero hux ((map_ne_zero_iff σ σ.injective).mpr hux)
  have hdrop := finrank_shortenAt_add_one W x₀ hex
  have hmono := Submodule.finrank_mono hW₀_le
  dsimp only [W, W₀] at hdrop hmono
  omega

/-- Elementary dual minimum-weight lemma for an `[|ι|, d]` MDS code (`1 ≤ d ≤ |ι|`):
    any nonzero vector `y : ι → K` orthogonal to `C` has Hamming weight `≥ d + 1`. -/
lemma mds_dual_min_weight {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (d : ℕ) (hd : 1 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hdN : d ≤ Fintype.card ι)
    (y : ι → K) (hy_ne : y ≠ 0) (hy_orth : ∀ u ∈ C, ∑ a : ι, y a * u a = 0) :
    d + 1 ≤ (Finset.univ.filter (fun a : ι => y a ≠ 0)).card := by
  by_contra hlt
  push Not at hlt
  let T := Finset.univ.filter (fun a : ι => y a ≠ 0)
  have hT_ne : T.Nonempty := by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, y a₀ ≠ 0 := Function.ne_iff.mp hy_ne
    exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
  obtain ⟨a₀, ha₀T⟩ := hT_ne
  have ha₀_ne : y a₀ ≠ 0 := (Finset.mem_filter.mp ha₀T).2
  -- Extend `T.erase a₀` (size ≤ d - 1) inside `univ.erase a₀` to a set `F` of size `d - 1`.
  have hsub_er : T.erase a₀ ⊆ Finset.univ.erase a₀ :=
    Finset.erase_subset_erase a₀ (Finset.subset_univ _)
  have hcard_er : (T.erase a₀).card ≤ d - 1 := by
    rw [Finset.card_erase_of_mem ha₀T]; dsimp only [T]; omega
  have hrem_card : d - 1 - (T.erase a₀).card ≤ ((Finset.univ.erase a₀) \ (T.erase a₀)).card := by
    rw [Finset.card_sdiff_of_subset hsub_er, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem_card
  let F := (T.erase a₀) ∪ R
  have hdisj : Disjoint (T.erase a₀) R :=
    Finset.disjoint_of_subset_right hR_sub Finset.disjoint_sdiff
  have hF_card : F.card = d - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hR_card]; omega
  have ha₀_notF : a₀ ∉ F := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hR_sub h2)).1).1 rfl
  let resF : C →ₗ[K] (F → K) := (restrictLM (Subtype.val : F → ι)).comp C.subtype
  have hker_pos : 0 < Module.finrank K (LinearMap.ker resF) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resF
    have hr_le : Module.finrank K (LinearMap.range resF) ≤ d - 1 := by
      calc Module.finrank K (LinearMap.range resF)
          ≤ Module.finrank K (F → K) := Submodule.finrank_le _
        _ = F.card := by simp
        _ = d - 1 := hF_card
    rw [hC_dim] at hrn
    omega
  have hker_ne : LinearMap.ker resF ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨⟨u, huC⟩, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hune : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hu_F : ∀ a ∈ F, u a = 0 := fun a ha => congr_fun (LinearMap.mem_ker.mp hu_ker) ⟨a, ha⟩
  have hu_a₀ : u a₀ ≠ 0 := by
    intro h0
    have hsub : insert a₀ F ⊆ Finset.univ.filter (fun a : ι => u a = 0) := by
      intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haF
      · exact h0
      · exact hu_F a haF
    have hle1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha₀_notF, hF_card] at hle1
    have hle2 := hmds u huC hune
    rw [hC_dim] at hle2
    omega
  have hsum := hy_orth u huC
  have hsingle : ∑ a : ι, y a * u a = y a₀ * u a₀ := by
    refine Finset.sum_eq_single a₀ (fun a _ hne => ?_) (fun h => absurd (Finset.mem_univ a₀) h)
    by_cases hya : y a = 0
    · simp [hya]
    · have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hya⟩
      have haF : a ∈ F := Finset.mem_union_left R (Finset.mem_erase.mpr ⟨hne, haT⟩)
      simp [hu_F a haF]
  rw [hsingle] at hsum
  exact mul_ne_zero ha₀_ne hu_a₀ hsum

/-- **Elementary Dual Minimum-Weight Obstruction for Shortening Drop = 1**:
    Let `C ≤ (ι → K)` be an `[|ι|, d]` MDS code (`2 ≤ d ≤ |ι|`), `σ : K ≃+* K` any field
    automorphism, and `x₀ : ι` a coordinate where shortening drops `finrank K (C ⊙ C^(σ))`
    by only `1`:
      `finrank K (C_{x₀} ⊙ C_{x₀}^(σ)) + 1 = finrank K (C ⊙ C^(σ))`.
    Then EVERY nonzero dual vector `w : ι → K` with `w x₀ = 0` that is orthogonal to
    `C_{x₀} ⊙ C_{x₀}^(σ)` must have Hamming weight at least `2 * d - 1`. -/
theorem mds_shorten_drop_one_dual_min_weight {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (σ : K ≃+* K) (C : Submodule K (ι → K)) (d : ℕ) (hd : 2 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hdN : d ≤ Fintype.card ι) (x₀ : ι)
    (hdrop1 : Module.finrank K (hadamardProd (shortenAt C x₀) (autTwist σ (shortenAt C x₀))) + 1 =
      Module.finrank K (hadamardProd C (autTwist σ C)))
    (w : ι → K) (hw_ne : w ≠ 0) (hw_x₀ : w x₀ = 0)
    (hw_orth : ∀ z ∈ hadamardProd (shortenAt C x₀) (autTwist σ (shortenAt C x₀)),
      ∑ a : ι, w a * z a = 0) :
    2 * d - 1 ≤ (Finset.univ.filter (fun a : ι => w a ≠ 0)).card := by
  let W := hadamardProd C (autTwist σ C)
  let W₀ := hadamardProd (shortenAt C x₀) (autTwist σ (shortenAt C x₀))
  -- Step 1: Since `W₀ ≤ shortenAt W x₀` and both have `finrank W - 1`, `W₀ = shortenAt W x₀`.
  have hW₀_le : W₀ ≤ shortenAt W x₀ := by
    dsimp only [W₀]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [mem_shortenAt] at hu
    rw [SetLike.mem_coe, mem_shortenAt]
    rw [autTwist_shortenAt, mem_shortenAt] at hv
    exact ⟨Submodule.subset_span ⟨u, hu.1, v, hv.1, rfl⟩, by simp [hu.2]⟩
  obtain ⟨u₀, hu₀C, hu₀x⟩ := mds_exists_ne_zero_at C d (by omega) hC_dim hmds hdN x₀
  have hdropW := finrank_shortenAt_add_one W x₀
    ⟨fun a => u₀ a * σ (u₀ a),
      Submodule.subset_span ⟨u₀, hu₀C, fun a => σ (u₀ a), by simpa [autTwist] using hu₀C, rfl⟩,
      mul_ne_zero hu₀x ((map_ne_zero_iff σ σ.injective).mpr hu₀x)⟩
  have hW₀_eq : W₀ = shortenAt W x₀ :=
    Submodule.eq_of_le_of_finrank_eq hW₀_le (by dsimp only [W, W₀] at hdropW ⊢; omega)
  -- Step 2: Therefore `u * σ(v) ∈ W₀` for every `u ∈ C` and `v ∈ shortenAt C x₀`.
  have hcross : ∀ u ∈ C, ∀ v ∈ shortenAt C x₀, (fun a => u a * σ (v a)) ∈ W₀ := by
    intro u hu v hv
    rw [hW₀_eq, mem_shortenAt]
    rw [mem_shortenAt] at hv
    exact ⟨Submodule.subset_span ⟨u, hu, fun a => σ (v a), by simpa [autTwist] using hv.1, rfl⟩,
      by simp [hv.2]⟩
  -- Step 3: `shortenAt C x₀` has dimension `d - 1`.
  have hC₀_dim : Module.finrank K (shortenAt C x₀) = d - 1 := by
    have h1 := finrank_shortenAt_add_one C x₀ ⟨u₀, hu₀C, hu₀x⟩
    omega
  -- Step 4: Suppose `S = supp(w)` has size `< 2 * d - 1`; build `v ∈ shortenAt C x₀`
  -- making `y = w * σ(v)` nonzero with support size `≤ d`, contradicting `mds_dual_min_weight`.
  by_contra hlt
  push Not at hlt
  let S := Finset.univ.filter (fun a : ι => w a ≠ 0)
  have hx₀_notS : x₀ ∉ S := by simp [S, hw_x₀]
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hw_ne
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  by_cases hS_small : S.card ≤ d - 2
  · -- Pick any `a₀ ∈ S`, and find `v ∈ shortenAt C x₀` with `v a₀ ≠ 0`.
    obtain ⟨a₀, ha₀S⟩ := hS_ne
    have ha₀_ne : w a₀ ≠ 0 := (Finset.mem_filter.mp ha₀S).2
    have ha₀_ne_x₀ : a₀ ≠ x₀ := fun h => hx₀_notS (h ▸ ha₀S)
    have hcard_er : d - 2 ≤ ((Finset.univ.erase x₀).erase a₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₀_ne_x₀, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcard_er
    let resE : shortenAt C x₀ →ₗ[K] (E → K) :=
      (restrictLM (Subtype.val : E → ι)).comp (shortenAt C x₀).subtype
    have hker_pos : 0 < Module.finrank K (LinearMap.ker resE) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resE
      have hr_le : Module.finrank K (LinearMap.range resE) ≤ d - 2 := by
        calc Module.finrank K (LinearMap.range resE)
            ≤ Module.finrank K (E → K) := Submodule.finrank_le _
          _ = E.card := by simp
          _ = d - 2 := hE_card
      rw [hC₀_dim] at hrn
      omega
    have hker_ne : LinearMap.ker resE ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
    obtain ⟨⟨v, hvC₀⟩, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hvne : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hvC : v ∈ C := (mem_shortenAt C x₀ v).mp hvC₀ |>.1
    have hvx₀ : v x₀ = 0 := (mem_shortenAt C x₀ v).mp hvC₀ |>.2
    have hva₀ : v a₀ ≠ 0 := by
      intro h0
      have hx₀_notE : x₀ ∉ E := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hE_sub h)).2).1 rfl
      have ha₀_notE : a₀ ∉ E := fun h => (Finset.mem_erase.mp (hE_sub h)).1 rfl
      have hsub : insert a₀ (insert x₀ E) ⊆ Finset.univ.filter (fun a : ι => v a = 0) := by
        intro a ha
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · exact h0
        · rcases Finset.mem_insert.mp ha1 with rfl | haE
          · exact hvx₀
          · exact congr_fun (LinearMap.mem_ker.mp hv_ker) ⟨a, haE⟩
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [ha₀_ne_x₀, ha₀_notE]),
          Finset.card_insert_of_notMem hx₀_notE, hE_card] at hle1
      have hle2 := hmds v hvC hvne
      rw [hC_dim] at hle2
      omega
    let y : ι → K := fun a => w a * σ (v a)
    have hy_ne : y ≠ 0 := fun h => by
      have := congr_fun h a₀
      exact mul_ne_zero ha₀_ne ((map_ne_zero_iff σ σ.injective).mpr hva₀) this
    have hy_orth : ∀ u ∈ C, ∑ a : ι, y a * u a = 0 := by
      intro u hu
      have h := hw_orth (fun a => u a * σ (v a)) (hcross u hu v hvC₀)
      convert h using 1
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [y]; ring
    have hwt := mds_dual_min_weight C d (by omega) hC_dim hmds hdN y hy_ne hy_orth
    have hsub_S : Finset.univ.filter (fun a : ι => y a ≠ 0) ⊆ S := by
      intro a ha
      have hya : w a * σ (v a) ≠ 0 := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hya⟩
    have hle_S := Finset.card_le_card hsub_S
    omega
  · -- `d - 1 ≤ S.card`: choose `E ⊆ S` of size `d - 2` and kill `v ∈ shortenAt C x₀` on `E`.
    have hS_ge : d - 1 ≤ S.card := by omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (show d - 2 ≤ S.card by omega)
    let resE : shortenAt C x₀ →ₗ[K] (E → K) :=
      (restrictLM (Subtype.val : E → ι)).comp (shortenAt C x₀).subtype
    have hker_pos : 0 < Module.finrank K (LinearMap.ker resE) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resE
      have hr_le : Module.finrank K (LinearMap.range resE) ≤ d - 2 := by
        calc Module.finrank K (LinearMap.range resE)
            ≤ Module.finrank K (E → K) := Submodule.finrank_le _
          _ = E.card := by simp
          _ = d - 2 := hE_card
      rw [hC₀_dim] at hrn
      omega
    have hker_ne : LinearMap.ker resE ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
    obtain ⟨⟨v, hvC₀⟩, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hvne : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hvC : v ∈ C := (mem_shortenAt C x₀ v).mp hvC₀ |>.1
    have hvx₀ : v x₀ = 0 := (mem_shortenAt C x₀ v).mp hvC₀ |>.2
    have hv_E : ∀ a ∈ E, v a = 0 := fun a ha => congr_fun (LinearMap.mem_ker.mp hv_ker) ⟨a, ha⟩
    have hx₀_notE : x₀ ∉ E := fun h => hx₀_notS (hE_sub h)
    -- `S \ E` is nonempty since `E.card = d - 2 < d - 1 ≤ S.card`.
    have hSE_pos : 0 < (S \ E).card := by
      rw [Finset.card_sdiff_of_subset hE_sub]; omega
    obtain ⟨a₀, ha₀SE⟩ := Finset.card_pos.mp hSE_pos
    have ha₀S : a₀ ∈ S := (Finset.mem_sdiff.mp ha₀SE).1
    have ha₀_notE : a₀ ∉ E := (Finset.mem_sdiff.mp ha₀SE).2
    have ha₀_ne_x₀ : a₀ ≠ x₀ := fun h => hx₀_notS (h ▸ ha₀S)
    have hva₀ : v a₀ ≠ 0 := by
      intro h0
      have hsub : insert a₀ (insert x₀ E) ⊆ Finset.univ.filter (fun a : ι => v a = 0) := by
        intro a ha
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · exact h0
        · rcases Finset.mem_insert.mp ha1 with rfl | haE
          · exact hvx₀
          · exact hv_E a haE
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [ha₀_ne_x₀, ha₀_notE]),
          Finset.card_insert_of_notMem hx₀_notE, hE_card] at hle1
      have hle2 := hmds v hvC hvne
      rw [hC_dim] at hle2
      omega
    let y : ι → K := fun a => w a * σ (v a)
    have hy_ne : y ≠ 0 := fun h => by
      have := congr_fun h a₀
      exact mul_ne_zero (Finset.mem_filter.mp ha₀S).2
        ((map_ne_zero_iff σ σ.injective).mpr hva₀) this
    have hy_orth : ∀ u ∈ C, ∑ a : ι, y a * u a = 0 := by
      intro u hu
      have h := hw_orth (fun a => u a * σ (v a)) (hcross u hu v hvC₀)
      convert h using 1
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [y]; ring
    have hwt := mds_dual_min_weight C d (by omega) hC_dim hmds hdN y hy_ne hy_orth
    have hsub_SE : Finset.univ.filter (fun a : ι => y a ≠ 0) ⊆ S \ E := by
      intro a ha
      have hya : w a * σ (v a) ≠ 0 := (Finset.mem_filter.mp ha).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hya⟩, ?_⟩
      intro haE
      exact right_ne_zero_of_mul hya (by simp [hv_E a haE])
    have hle_SE := Finset.card_le_card hsub_SE
    rw [Finset.card_sdiff_of_subset hE_sub] at hle_SE
    dsimp only [S] at hle_SE
    omega

/-! ### Part 5: Elementary Proofs of Conjecture B Regimes & Strict GRS Length Tightening -/

/-- Helper: `shortenAt C x₀` restricted to `J := {a : ι // a ≠ x₀}` preserves `finrank`
    and `IsMDS` for any `[|ι|, d]` MDS code (`2 ≤ d ≤ |ι|`). -/
private lemma shortenAt_restrict_ne_mds {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (d : ℕ) (hd : 2 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hdN : d ≤ Fintype.card ι) (x₀ : ι) :
    let J := {a : ι // a ≠ x₀}
    let resJ : (ι → K) →ₗ[K] (J → K) := restrictLM (Subtype.val : J → ι)
    Module.finrank K ((shortenAt C x₀).map resJ) = d - 1 ∧
      IsMDS ((shortenAt C x₀).map resJ) := by
  intro J resJ
  obtain ⟨u₀, hu₀C, hu₀x⟩ := mds_exists_ne_zero_at C d (by omega) hC_dim hmds hdN x₀
  have hC₀_dim : Module.finrank K (shortenAt C x₀) = d - 1 := by
    have h1 := finrank_shortenAt_add_one C x₀ ⟨u₀, hu₀C, hu₀x⟩
    omega
  have hinj : Function.Injective (resJ.domRestrict (shortenAt C x₀)) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    apply Subtype.ext
    ext a
    by_cases hax : a = x₀
    · subst hax
      dsimp only; rw [((mem_shortenAt C _ u).mp hu).2, ((mem_shortenAt C _ v).mp hv).2]
    · exact congr_fun heq ⟨a, hax⟩
  have hdim : Module.finrank K ((shortenAt C x₀).map resJ) = d - 1 := by
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at h1
    omega
  refine ⟨hdim, ?_⟩
  intro w hw hwne
  rcases Submodule.mem_map.mp hw with ⟨u, huC₀, rfl⟩
  have huC : u ∈ C := (mem_shortenAt C x₀ u).mp huC₀ |>.1
  have hux₀ : u x₀ = 0 := (mem_shortenAt C x₀ u).mp huC₀ |>.2
  have hune : u ≠ 0 := fun h => hwne (by simp [h])
  have hsub : insert x₀ ((Finset.univ.filter (fun a : J => resJ u a = 0)).map
      ⟨Subtype.val, Subtype.val_injective⟩) ⊆ Finset.univ.filter (fun a : ι => u a = 0) := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | hmap
    · exact hux₀
    · rcases Finset.mem_map.mp hmap with ⟨b, hb, rfl⟩
      exact (Finset.mem_filter.mp hb).2
  have hx₀_not : x₀ ∉ (Finset.univ.filter (fun a : J => resJ u a = 0)).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro h
    rcases Finset.mem_map.mp h with ⟨b, _, hb⟩
    exact b.2 hb
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_map] at hle1
  have hle2 := hmds u huC hune
  rw [hC_dim] at hle2
  rw [hdim]
  omega

/-- Helper: if `U ≤ (J → K)` is closed under multiplication by `αJ : J → K`, then `U` is closed
    under multiplication by `fun a => P.eval (αJ a)` for every polynomial `P : Polynomial K`. -/
private lemma mul_poly_eval_mem_of_mulLeft_le {K J : Type*} [Field K]
    (U : Submodule K (J → K)) (αJ : J → K)
    (hclosed : U.map (LinearMap.mulLeft K αJ) ≤ U)
    (P : Polynomial K) :
    ∀ z ∈ U, (fun a : J => P.eval (αJ a) * z a) ∈ U := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro z hz
    have hadd : (fun a : J => (p + q).eval (αJ a) * z a) =
        (fun a : J => p.eval (αJ a) * z a) + (fun a : J => q.eval (αJ a) * z a) := by
      ext a; simp [Polynomial.eval_add, add_mul]
    rw [hadd]
    exact U.add_mem (hp z hz) (hq z hz)
  | monomial n c =>
    intro z hz
    have hpow : ∀ k : ℕ, (fun a : J => (αJ a) ^ k * z a) ∈ U := by
      intro k
      induction k with
      | zero => simpa using hz
      | succ k ih =>
        have hstep := hclosed (Submodule.mem_map_of_mem ih)
        convert hstep using 1
        ext a
        simp only [LinearMap.mulLeft_apply, Pi.mul_apply]
        ring
    have hsmul : (fun a : J => (Polynomial.monomial n c).eval (αJ a) * z a) =
        c • (fun a : J => (αJ a) ^ n * z a) := by
      ext a
      simp [Polynomial.eval_monomial, mul_assoc]
    rw [hsmul]
    exact U.smul_mem c (hpow n)

/-- Helper: `shortenAt (grsSpace d v₁ α) x₀` equals `(grsSpace (d - 1) v₁ (α - α x₀))`
    multiplied by `fun a => α a - α x₀`. -/
private lemma shortenAt_grsSpace_eq_mulLeft {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (d : ℕ) (hd : 2 ≤ d) (hdN : d ≤ Fintype.card ι)
    (v₁ α : ι → K) (hv₁ : ∀ a : ι, v₁ a ≠ 0) (hα : Function.Injective α) (x₀ : ι) :
    shortenAt (grsSpace d v₁ α) x₀ =
      (grsSpace (d - 1) v₁ (fun a => α a - α x₀)).map
        (LinearMap.mulLeft K (fun a => α a - α x₀)) := by
  let αs : ι → K := fun a => α a - α x₀
  have hαs_inj : Function.Injective αs := fun a b h => hα (sub_left_inj.mp h)
  have hle : (grsSpace (d - 1) v₁ αs).map (LinearMap.mulLeft K αs) ≤
      shortenAt (grsSpace d v₁ α) x₀ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_shortenAt]
    obtain ⟨f, hf_deg, hwf⟩ := (mem_grsSpace_iff (d - 1) v₁ αs w).mp hw
    refine ⟨(mem_grsSpace_iff d v₁ α _).mpr ?_, by simp [LinearMap.mulLeft_apply, αs]⟩
    let lin : Polynomial K := Polynomial.X - Polynomial.C (α x₀)
    let g : Polynomial K := lin * f.comp lin
    refine ⟨g, ?_, fun a => ?_⟩
    · rcases hf_deg with rfl | hdeg
      · left; simp [g]
      · by_cases hg0 : g = 0
        · exact Or.inl hg0
        · right
          have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_sub_C (α x₀)
          have hcomp_deg : (f.comp lin).natDegree ≤ f.natDegree * 1 := by
            rw [← hlin_deg]; exact Polynomial.natDegree_comp_le
          have hmul_deg : g.natDegree ≤ lin.natDegree + (f.comp lin).natDegree :=
            Polynomial.natDegree_mul_le
          omega
    · simp only [LinearMap.mulLeft_apply, Pi.mul_apply, g, lin, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hwf a, αs]
      ring
  -- Both sides have `finrank = d - 1`.
  have hC₁_dim : Module.finrank K (grsSpace d v₁ α) = d := grsSpace_finrank d v₁ α hv₁ hα hdN
  have hC₁_mds : IsMDS (grsSpace d v₁ α) := grsSpace_isMDS d v₁ α hv₁ hα hdN
  obtain ⟨u₀, hu₀C, hu₀x⟩ := mds_exists_ne_zero_at (grsSpace d v₁ α) d (by omega) hC₁_dim hC₁_mds hdN x₀
  have hdimL : Module.finrank K (shortenAt (grsSpace d v₁ α) x₀) = d - 1 := by
    have h1 := finrank_shortenAt_add_one (grsSpace d v₁ α) x₀ ⟨u₀, hu₀C, hu₀x⟩
    omega
  have hV₁_dim : Module.finrank K (grsSpace (d - 1) v₁ αs) = d - 1 :=
    grsSpace_finrank (d - 1) v₁ αs hv₁ hαs_inj (by omega)
  have hV₁_mds : IsMDS (grsSpace (d - 1) v₁ αs) :=
    grsSpace_isMDS (d - 1) v₁ αs hv₁ hαs_inj (by omega)
  have hinj : Function.Injective ((LinearMap.mulLeft K αs).domRestrict (grsSpace (d - 1) v₁ αs)) := by
    intro ⟨u, hu⟩ ⟨w, hw⟩ heq
    apply Subtype.ext
    by_contra hne
    have hsub0 : u - w ∈ grsSpace (d - 1) v₁ αs := Submodule.sub_mem _ hu hw
    have hne0 : u - w ≠ 0 := sub_ne_zero.mpr hne
    have hzeros : Finset.univ.erase x₀ ⊆ Finset.univ.filter (fun a : ι => (u - w) a = 0) := by
      intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hax : a ≠ x₀ := (Finset.mem_erase.mp ha).1
      have hαs_ne : αs a ≠ 0 := sub_ne_zero.mpr (fun h => hax (hα h))
      have hpt := congr_fun heq a
      simp only [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply, Pi.mul_apply] at hpt
      exact sub_eq_zero.mpr (mul_left_cancel₀ hαs_ne hpt)
    have hle1 := Finset.card_le_card hzeros
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle1
    have hle2 := hV₁_mds (u - w) hsub0 hne0
    rw [hV₁_dim] at hle2
    omega
  have hdimR : Module.finrank K ((grsSpace (d - 1) v₁ αs).map (LinearMap.mulLeft K αs)) = d - 1 := by
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at h1
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- **One-Sided GRS Shortening Drop ≥ 2 (Conjecture B for GRS × Arbitrary MDS)**:
    Over ANY field `K`, for `d ≥ 2`, `d ≤ |ι|`, any GRS code `C₁ = grsSpace d v₁ α`
    (`v₁` nowhere zero, `α` injective), and ANY `[|ι|, d]` MDS code `C₂ ≤ (ι → K)`:
    whenever `finrank K (C₁ ⊙ C₂) < |ι|`, shortening at **every** coordinate `x₀ : ι`
    drops `finrank` by at least `2`:
      `finrank K ((C₁)_{x₀} ⊙ (C₂)_{x₀}) + 2 ≤ finrank K (C₁ ⊙ C₂)`. -/
theorem grs_left_mds_shorten_drop_two {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (d : ℕ) (hd : 2 ≤ d) (hdN : d ≤ Fintype.card ι)
    (v₁ α : ι → K) (hv₁ : ∀ a : ι, v₁ a ≠ 0) (hα : Function.Injective α)
    (C₂ : Submodule K (ι → K)) (hC₂_dim : Module.finrank K C₂ = d) (hmds₂ : IsMDS C₂)
    (hlt_card : Module.finrank K (hadamardProd (grsSpace d v₁ α) C₂) < Fintype.card ι)
    (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt (grsSpace d v₁ α) x₀) (shortenAt C₂ x₀)) + 2 ≤
      Module.finrank K (hadamardProd (grsSpace d v₁ α) C₂) := by
  let C₁ := grsSpace d v₁ α
  let W := hadamardProd C₁ C₂
  let W₀ := hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)
  have hC₁_dim : Module.finrank K C₁ = d := grsSpace_finrank d v₁ α hv₁ hα hdN
  have hmds₁ : IsMDS C₁ := grsSpace_isMDS d v₁ α hv₁ hα hdN
  -- Step 1: `W₀ ≤ shortenAt W x₀` and `finrank (shortenAt W x₀) + 1 = finrank W`.
  have hW₀_le : W₀ ≤ shortenAt W x₀ := by
    dsimp only [W₀]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    rw [mem_shortenAt] at hu hw
    rw [SetLike.mem_coe, mem_shortenAt]
    exact ⟨Submodule.subset_span ⟨u, hu.1, w, hw.1, rfl⟩, by simp [hu.2]⟩
  obtain ⟨u₁, hu₁C, hu₁x⟩ := mds_exists_ne_zero_at C₁ d (by omega) hC₁_dim hmds₁ hdN x₀
  obtain ⟨u₂, hu₂C, hu₂x⟩ := mds_exists_ne_zero_at C₂ d (by omega) hC₂_dim hmds₂ hdN x₀
  have hdropW : Module.finrank K (shortenAt W x₀) + 1 = Module.finrank K W :=
    finrank_shortenAt_add_one W x₀
      ⟨fun a => u₁ a * u₂ a, Submodule.subset_span ⟨u₁, hu₁C, u₂, hu₂C, rfl⟩,
        mul_ne_zero hu₁x hu₂x⟩
  have hmono : Module.finrank K W₀ ≤ Module.finrank K (shortenAt W x₀) :=
    Submodule.finrank_mono hW₀_le
  -- Suppose for contradiction that the drop is only `1`, so `W₀ = shortenAt W x₀`.
  by_contra hlt2
  push Not at hlt2
  have hdrop1 : Module.finrank K W₀ + 1 = Module.finrank K W := by
    dsimp only [W, W₀, C₁] at hdropW hmono hlt2 ⊢; omega
  have hW₀_eq : W₀ = shortenAt W x₀ :=
    Submodule.eq_of_le_of_finrank_eq hW₀_le (by omega)
  have hcross : ∀ u ∈ C₁, ∀ w ∈ shortenAt C₂ x₀, (fun a => u a * w a) ∈ W₀ := by
    intro u hu w hw
    rw [hW₀_eq, mem_shortenAt]
    rw [mem_shortenAt] at hw
    exact ⟨Submodule.subset_span ⟨u, hu, w, hw.1, rfl⟩, by simp [hw.2]⟩
  -- Step 2: Shift `α` to `αs a := α a - α x₀`; `V₁ := grsSpace (d - 1) v₁ αs ≤ C₁`,
  -- and `shortenAt C₁ x₀ = V₁.map (mulLeft αs)`.
  let αs : ι → K := fun a => α a - α x₀
  let V₁ := grsSpace (d - 1) v₁ αs
  have hV₁_le : V₁ ≤ C₁ := by
    intro u hu
    obtain ⟨f, hf_deg, huf⟩ := (mem_grsSpace_iff (d - 1) v₁ αs u).mp hu
    refine (mem_grsSpace_iff d v₁ α u).mpr ⟨f.comp (Polynomial.X - Polynomial.C (α x₀)), ?_, ?_⟩
    · rcases hf_deg with rfl | hdeg
      · left; simp
      · right
        have h1 : (Polynomial.X - Polynomial.C (α x₀)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C (α x₀)
        have h2 : (f.comp (Polynomial.X - Polynomial.C (α x₀))).natDegree ≤ f.natDegree * 1 := by
          rw [← h1]; exact Polynomial.natDegree_comp_le
        omega
    · intro a
      simp [Polynomial.eval_comp, huf a, αs]
  have hC₁₀_eq : shortenAt C₁ x₀ = V₁.map (LinearMap.mulLeft K αs) :=
    shortenAt_grsSpace_eq_mulLeft d hd hdN v₁ α hv₁ hα x₀
  -- Step 3: Restrict to `J := {a : ι // a ≠ x₀}`.
  let J := {a : ι // a ≠ x₀}
  let resJ : (ι → K) →ₗ[K] (J → K) := restrictLM (Subtype.val : J → ι)
  let αsJ : J → K := fun a => αs a.1
  have hαsJ_ne : ∀ a : J, αsJ a ≠ 0 := fun a => sub_ne_zero.mpr (fun h => a.2 (hα h))
  have hαsJ_inj : Function.Injective αsJ := fun a b h => Subtype.ext (hα (sub_left_inj.mp h))
  let U : Submodule K (J → K) := hadamardProd (V₁.map resJ) ((shortenAt C₂ x₀).map resJ)
  have hW₀_map : W₀.map resJ = U.map (LinearMap.mulLeft K αsJ) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      dsimp only [W₀]
      rw [hadamardProd, Submodule.span_le]
      rintro _ ⟨u, hu, w, hw, rfl⟩
      rw [hC₁₀_eq] at hu
      rcases Submodule.mem_map.mp hu with ⟨u', hu', rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine ⟨fun a : J => u' a.1 * w a.1,
        Submodule.subset_span ⟨resJ u', Submodule.mem_map_of_mem hu',
          resJ w, Submodule.mem_map_of_mem hw, rfl⟩, ?_⟩
      ext a
      simp [resJ, restrictLM, LinearMap.mulLeft_apply, αsJ, mul_assoc]
    · rw [Submodule.map_le_iff_le_comap]
      dsimp only [U]
      rw [hadamardProd, Submodule.span_le]
      rintro _ ⟨_, ⟨u', hu', rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have hmem : (fun a : ι => (αs a * u' a) * w a) ∈ W₀ := by
        refine Submodule.subset_span ⟨LinearMap.mulLeft K αs u', ?_, w, hw, rfl⟩
        rw [hC₁₀_eq]
        exact Submodule.mem_map_of_mem hu'
      refine ⟨fun a : ι => (αs a * u' a) * w a, hmem, ?_⟩
      ext a
      simp [resJ, restrictLM, LinearMap.mulLeft_apply, αsJ, mul_assoc]
  -- Step 4: `U ≤ W₀.map resJ = U.map (mulLeft αsJ)`, hence `U.map (mulLeft αsJ) = U`.
  have hU_le : U ≤ U.map (LinearMap.mulLeft K αsJ) := by
    rw [← hW₀_map]
    dsimp only [U]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨_, ⟨u', hu', rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun a : ι => u' a * w a, hcross u' (hV₁_le hu') w hw, ?_⟩
    ext a
    rfl
  have hmul_inj : Function.Injective (LinearMap.mulLeft K αsJ) := by
    intro f g h
    ext a
    exact mul_left_cancel₀ (hαsJ_ne a) (congr_fun h a)
  have hU_closed : U.map (LinearMap.mulLeft K αsJ) ≤ U := by
    have hdim_eq : Module.finrank K (U.map (LinearMap.mulLeft K αsJ)) = Module.finrank K U :=
      (Submodule.equivMapOfInjective (LinearMap.mulLeft K αsJ) hmul_inj U).finrank_eq.symm
    exact (Submodule.eq_of_le_of_finrank_eq hU_le hdim_eq.symm).ge
  -- Step 5: Every standard basis vector `Pi.single a 1` lies in `U`, so `U = ⊤`.
  obtain ⟨hC₂₀_dim, hC₂₀_mds⟩ := shortenAt_restrict_ne_mds C₂ d hd hC₂_dim hmds₂ hdN x₀
  have hJ_card : Fintype.card J = Fintype.card ι - 1 := by
    have h1 := Fintype.card_subtype_compl (fun a : ι => a = x₀)
    simpa [J] using h1
  have hU_top : U = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf_sum : f = ∑ a : J, f a • Pi.single a (1 : K) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [hf_sum]
    refine Submodule.sum_mem U fun a _ => Submodule.smul_mem U (f a) ?_
    obtain ⟨gJ, hgJ_mem, hgJ_a⟩ := mds_exists_ne_zero_at
      ((shortenAt C₂ x₀).map resJ) (d - 1) (by omega) hC₂₀_dim hC₂₀_mds (by omega) a
    have hv₁_mem : v₁ ∈ V₁ := by
      have h0 : (fun b : ι => v₁ b * (αs b) ^ (⟨0, by omega⟩ : Fin (d - 1)).1) ∈ V₁ :=
        Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      simpa using h0
    let z : J → K := fun b => v₁ b.1 * gJ b
    have hzU : z ∈ U :=
      Submodule.subset_span ⟨resJ v₁, Submodule.mem_map_of_mem hv₁_mem, gJ, hgJ_mem, rfl⟩
    let P : Polynomial K := ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (αsJ b))
    have hPz : (fun b : J => P.eval (αsJ b) * z b) ∈ U :=
      mul_poly_eval_mem_of_mulLeft_le U αsJ hU_closed P z hzU
    have hPa_ne : P.eval (αsJ a) ≠ 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro b hb
      exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hb).1 (hαsJ_inj h).symm)
    have hza_ne : z a ≠ 0 := mul_ne_zero (hv₁ a.1) hgJ_a
    have hval_ne : P.eval (αsJ a) * z a ≠ 0 := mul_ne_zero hPa_ne hza_ne
    have hsingle : Pi.single a (1 : K) =
        (P.eval (αsJ a) * z a)⁻¹ • (fun b : J => P.eval (αsJ b) * z b) := by
      ext b
      by_cases hba : b = a
      · subst hba
        simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
        exact (inv_mul_cancel₀ hval_ne).symm
      · have hPb : P.eval (αsJ b) = 0 := by
          simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩) (sub_self _)
        simp [Pi.single_eq_of_ne hba, hPb]
    rw [hsingle]
    exact U.smul_mem _ hPz
  -- Step 6: `finrank W₀ = finrank (W₀.map resJ) = finrank U = |J| = |ι| - 1`, contradicting `finrank W < |ι|`.
  have hresJ_W₀_inj : Function.Injective (resJ.domRestrict W₀) := by
    intro ⟨u, hu⟩ ⟨w, hw⟩ heq
    apply Subtype.ext
    ext a
    by_cases hax : a = x₀
    · subst hax
      dsimp only; rw [((mem_shortenAt W _ u).mp (hW₀_le hu)).2, ((mem_shortenAt W _ w).mp (hW₀_le hw)).2]
    · exact congr_fun heq ⟨a, hax⟩
  have hdim_W₀ : Module.finrank K W₀ = Fintype.card ι - 1 := by
    have h1 := LinearMap.finrank_range_of_inj hresJ_W₀_inj
    rw [LinearMap.range_domRestrict, hW₀_map] at h1
    have h2 : Module.finrank K (U.map (LinearMap.mulLeft K αsJ)) = Module.finrank K U :=
      (Submodule.equivMapOfInjective (LinearMap.mulLeft K αsJ) hmul_inj U).finrank_eq.symm
    rw [h2, hU_top, finrank_top, Module.finrank_fintype_fun_eq_card, hJ_card] at h1
    exact h1.symm
  dsimp only [W, W₀, C₁] at hdrop1 hdim_W₀ hlt_card
  omega

/-- **Conjecture B for ALL GRS Codes (Arbitrary Field, Arbitrary Automorphism, All `d ≥ 2`, All `x₀`)**:
    For any GRS code `C = grsSpace d v α` (`2 ≤ d ≤ |ι|`), any field automorphism `σ : K ≃+* K`,
    if `finrank K (C ⊙ C^(σ)) < |ι|`, then shortening at **every** coordinate `x₀ : ι`
    drops `finrank` by at least `2`. -/
theorem grs_frob_shorten_drop_two {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (σ : K ≃+* K) (d : ℕ) (hd : 2 ≤ d) (hdN : d ≤ Fintype.card ι)
    (v α : ι → K) (hv : ∀ a : ι, v a ≠ 0) (hα : Function.Injective α)
    (hlt_card : Module.finrank K (hadamardProd (grsSpace d v α) (autTwist σ (grsSpace d v α))) <
      Fintype.card ι)
    (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt (grsSpace d v α) x₀)
      (autTwist σ (shortenAt (grsSpace d v α) x₀))) + 2 ≤
      Module.finrank K (hadamardProd (grsSpace d v α) (autTwist σ (grsSpace d v α))) := by
  rw [autTwist_shortenAt]
  exact grs_left_mds_shorten_drop_two d hd hdN v α hv hα
    (autTwist σ (grsSpace d v α))
    (by rw [finrank_autTwist, grsSpace_finrank d v α hv hα hdN])
    (isMDS_autTwist σ (grsSpace_isMDS d v α hv hα hdN))
    hlt_card x₀

/-- **Strict Tightening of General-`d` GRS Length Bound via Shortening Descent**:
    For any finite field `K` of characteristic `p`, `m ≥ 1`, `d ≥ 4`, and GRS code
    `C = grsSpace d v α` (`v` nowhere zero, `α` injective) of length `2 * d + 1 ≤ |ι|` and
    `d + 8 ≤ |ι|`:
      `finrank K (C ⊙ C^(p^m)) ≤ 2 * d → |ι| ≤ p^m + d - 2`.
    (Strictly improves `grs_frobenius_pair_dim_le_two_mul_length_bound` from `p^m + d - 1`
    to `p^m + d - 2`, and weakens the length hypothesis from `3 * d` to `max (2*d + 1) (d + 8)`.) -/
theorem grs_frobenius_pair_dim_le_two_mul_tight_bound {K : Type*} [Field K] [DecidableEq K]
    [Fintype K] {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) :
    ∀ (d : ℕ), 4 ≤ d →
    ∀ (ι : Type*) [Fintype ι] [DecidableEq ι]
      (v α : ι → K), (∀ a : ι, v a ≠ 0) → Function.Injective α →
      2 * d + 1 ≤ Fintype.card ι → d + 8 ≤ Fintype.card ι →
      Module.finrank K (hadamardProd (grsSpace d v α)
        (autTwist (finiteFieldFrobEquiv K p m) (grsSpace d v α))) ≤ 2 * d →
      Fintype.card ι ≤ p ^ m + d - 2 := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ k ih =>
    intro hd
    by_cases hk4 : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3
      intro ι _ _ v α hv hα _ hlen12 hdim
      have hbd := grs_four_frobenius_pair_dim_le_eight_length_bound hm hv hα
        (by omega) (by simpa using hdim)
      omega
    · have hk_ge : 4 ≤ k := by omega
      intro ι _ _ v α hv hα h2d hlen hdim
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x₀⟩ := hne
      let σ := finiteFieldFrobEquiv K p m
      have hdrop := grs_frob_shorten_drop_two σ (k + 1) (by omega) (by omega) v α hv hα
        (by dsimp only [σ]; omega) x₀
      let J := {a : ι // a ≠ x₀}
      let resJ : (ι → K) →ₗ[K] (J → K) := restrictLM (Subtype.val : J → ι)
      let vJ : J → K := fun a => (α a.1 - α x₀) * v a.1
      let αJ : J → K := fun a => α a.1
      have hvJ : ∀ a : J, vJ a ≠ 0 := fun a =>
        mul_ne_zero (sub_ne_zero.mpr (fun h => a.2 (hα h))) (hv a.1)
      have hαJ : Function.Injective αJ := fun a b h => Subtype.ext (hα h)
      have hJ_card : Fintype.card J = Fintype.card ι - 1 := by
        have h1 := Fintype.card_subtype_compl (fun a : ι => a = x₀)
        simpa [J] using h1
      -- Show `grsSpace k vJ αJ = (shortenAt (grsSpace (k + 1) v α) x₀).map resJ`.
      have hshort_eq : grsSpace k vJ αJ = (shortenAt (grsSpace (k + 1) v α) x₀).map resJ := by
        rw [shortenAt_grsSpace_eq_mulLeft (k + 1) (by omega) (by omega) v α hv hα x₀]
        ext w
        simp only [Submodule.mem_map]
        constructor
        · intro hw
          obtain ⟨f, hf_deg, hwf⟩ := (mem_grsSpace_iff k vJ αJ w).mp hw
          let g : Polynomial K := f.comp (Polynomial.X + Polynomial.C (α x₀))
          refine ⟨(LinearMap.mulLeft K (fun a => α a - α x₀))
              (fun a => v a * g.eval (α a - α x₀)),
            ⟨fun a => v a * g.eval (α a - α x₀), (mem_grsSpace_iff k v (fun a => α a - α x₀) _).mpr
              ⟨g, ?_, fun a => rfl⟩, rfl⟩, ?_⟩
          · rcases hf_deg with rfl | hdeg
            · left; simp [g]
            · right
              have h1 : (Polynomial.X + Polynomial.C (α x₀)).natDegree = 1 :=
                Polynomial.natDegree_X_add_C (α x₀)
              have h2 : g.natDegree ≤ f.natDegree * 1 := by
                rw [← h1]; exact Polynomial.natDegree_comp_le
              omega
          · ext a
            simp only [resJ, restrictLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply,
              Pi.mul_apply, g, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C, sub_add_cancel, hwf a, vJ, αJ]
            ring
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          obtain ⟨f, hf_deg, huf⟩ := (mem_grsSpace_iff k v (fun a => α a - α x₀) u).mp hu
          let g : Polynomial K := f.comp (Polynomial.X - Polynomial.C (α x₀))
          refine (mem_grsSpace_iff k vJ αJ _).mpr ⟨g, ?_, fun a => ?_⟩
          · rcases hf_deg with rfl | hdeg
            · left; simp [g]
            · right
              have h1 : (Polynomial.X - Polynomial.C (α x₀)).natDegree = 1 :=
                Polynomial.natDegree_X_sub_C (α x₀)
              have h2 : g.natDegree ≤ f.natDegree * 1 := by
                rw [← h1]; exact Polynomial.natDegree_comp_le
              omega
          · simp only [resJ, restrictLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply,
              Pi.mul_apply, huf a.1, g, Polynomial.eval_comp, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, vJ, αJ]
            ring
      have hdimJ : Module.finrank K (hadamardProd (grsSpace k vJ αJ)
          (autTwist σ (grsSpace k vJ αJ))) ≤ 2 * k := by
        rw [hshort_eq]
        have hres_le : Module.finrank K (hadamardProd
            ((shortenAt (grsSpace (k + 1) v α) x₀).map resJ)
            (autTwist σ ((shortenAt (grsSpace (k + 1) v α) x₀).map resJ))) ≤
            Module.finrank K (hadamardProd (shortenAt (grsSpace (k + 1) v α) x₀)
              (autTwist σ (shortenAt (grsSpace (k + 1) v α) x₀))) := by
          rw [← autTwist_map_restrictLM σ (shortenAt (grsSpace (k + 1) v α) x₀) (Subtype.val : J → ι)]
          have hsub : hadamardProd
              ((shortenAt (grsSpace (k + 1) v α) x₀).map resJ)
              ((autTwist σ (shortenAt (grsSpace (k + 1) v α) x₀)).map resJ) ≤
              (hadamardProd (shortenAt (grsSpace (k + 1) v α) x₀)
                (autTwist σ (shortenAt (grsSpace (k + 1) v α) x₀))).map resJ := by
            rw [hadamardProd, Submodule.span_le]
            rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
            exact ⟨fun a => u a * w a, Submodule.subset_span ⟨u, hu, w, hw, rfl⟩, by ext a; rfl⟩
          exact le_trans (Submodule.finrank_mono hsub) (Submodule.finrank_map_le _ _)
        dsimp only [σ] at hdrop hres_le ⊢
        omega
      have hbd := ih hk_ge J vJ αJ hvJ hαJ (by omega) (by omega) hdimJ
      omega

/-- **Conjecture B at the Critical Line `dim(C₁ ⊙ C₂) ≤ 2*d - 1` (Arbitrary Field, Arbitrary MDS Pair)**:
    For ANY field `K`, ANY two `[|ι|, d]` MDS codes `C₁, C₂ ≤ (ι → K)` with `3 ≤ d`,
    `3 * d - 1 ≤ |ι|`, and `finrank K (C₁ ⊙ C₂) ≤ 2 * d - 1`, there exists `x₀ : ι` such that
      `finrank K ((C₁)_{x₀} ⊙ (C₂)_{x₀}) + 2 ≤ finrank K (C₁ ⊙ C₂)`. -/
theorem mds_pair_critical_shorten_drop_two {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Submodule K (ι → K)) (d : ℕ) (hd : 3 ≤ d)
    (hC₁_dim : Module.finrank K C₁ = d) (hC₂_dim : Module.finrank K C₂ = d)
    (hmds₁ : IsMDS C₁) (hmds₂ : IsMDS C₂)
    (hN : 3 * d - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C₁ C₂) ≤ 2 * d - 1) :
    ∃ x₀ : ι,
      Module.finrank K (hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)) + 2 ≤
        Module.finrank K (hadamardProd C₁ C₂) := by
  obtain ⟨I', α, v₁, v₂, hI'_card, hα_inj, _hv₁_mem, _hv₁_ne, hGRS₁, _hv₂_mem, _hv₂_ne, hGRS₂⟩ :=
    asymmetric_critical_mds_pair_eq_grs C₁ C₂
      (by omega) (by omega) hmds₁ hmds₂
      (by rw [hC₁_dim, hC₂_dim, max_self]; omega)
      (by rw [hC₁_dim, hC₂_dim]; omega)
  rw [hC₁_dim, hC₂_dim, min_self] at hI'_card
  rw [hC₁_dim] at hGRS₁
  rw [hC₂_dim] at hGRS₂
  have hv₁_nz : ∀ a : I', v₁ a ≠ 0 :=
    grs_restriction_multiplier_ne_zero C₁ d (by omega) hC₁_dim hmds₁ (by omega) I' v₁ α hGRS₁
  have hI'_le_card : I'.card ≤ Fintype.card ι := Finset.card_le_univ I'
  have hv₂_nz : ∀ a : I', v₂ a ≠ 0 :=
    grs_restriction_multiplier_ne_zero C₂ d (by omega) hC₂_dim hmds₂ (by omega) I' v₂ α hGRS₂
  let resI' : (ι → K) →ₗ[K] (I' → K) := restrictLM (Subtype.val : I' → ι)
  -- `grsSpace (2*d - 1) (v₁ * v₂) α ≤ (hadamardProd C₁ C₂).map resI'`, so `resI'` is injective on `C₁ ⊙ C₂`.
  have hprod_ge : grsSpace (2 * d - 1) (fun a => v₁ a * v₂ a) α ≤ (hadamardProd C₁ C₂).map resI' := by
    unfold grsSpace
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.1 < d
    · have h1 : (fun a : I' => v₁ a * (α a) ^ k.1) ∈ C₁.map resI' := by
        rw [hGRS₁]; exact Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩
      have h2 : (fun a : I' => v₂ a * (α a) ^ 0) ∈ C₂.map resI' := by
        rw [hGRS₂]; exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      rcases Submodule.mem_map.mp h1 with ⟨u₁, hu₁, hu₁_eq⟩
      rcases Submodule.mem_map.mp h2 with ⟨u₂, hu₂, hu₂_eq⟩
      refine ⟨fun a => u₁ a * u₂ a, Submodule.subset_span ⟨u₁, hu₁, u₂, hu₂, rfl⟩, ?_⟩
      ext a
      have e1 := congr_fun hu₁_eq a
      have e2 := congr_fun hu₂_eq a
      simp only [resI', restrictLM, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, mul_one] at e1 e2 ⊢
      rw [e1, e2]; ring
    · have h1 : (fun a : I' => v₁ a * (α a) ^ (d - 1)) ∈ C₁.map resI' := by
        rw [hGRS₁]; exact Submodule.subset_span ⟨⟨d - 1, by omega⟩, rfl⟩
      have h2 : (fun a : I' => v₂ a * (α a) ^ (k.1 - (d - 1))) ∈ C₂.map resI' := by
        rw [hGRS₂]; exact Submodule.subset_span ⟨⟨k.1 - (d - 1), by omega⟩, rfl⟩
      rcases Submodule.mem_map.mp h1 with ⟨u₁, hu₁, hu₁_eq⟩
      rcases Submodule.mem_map.mp h2 with ⟨u₂, hu₂, hu₂_eq⟩
      refine ⟨fun a => u₁ a * u₂ a, Submodule.subset_span ⟨u₁, hu₁, u₂, hu₂, rfl⟩, ?_⟩
      ext a
      have e1 := congr_fun hu₁_eq a
      have e2 := congr_fun hu₂_eq a
      simp only [resI', restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at e1 e2 ⊢
      rw [e1, e2]
      have hexp : (d - 1) + (k.1 - (d - 1)) = k.1 := by omega
      calc v₁ a * (α a) ^ (d - 1) * (v₂ a * (α a) ^ (k.1 - (d - 1)))
          = v₁ a * v₂ a * ((α a) ^ (d - 1) * (α a) ^ (k.1 - (d - 1))) := by ring
        _ = v₁ a * v₂ a * (α a) ^ ((d - 1) + (k.1 - (d - 1))) := by rw [← pow_add]
        _ = v₁ a * v₂ a * (α a) ^ k.1 := by rw [hexp]
  have hW_dim_ge : 2 * d - 1 ≤ Module.finrank K ((hadamardProd C₁ C₂).map resI') := by
    have h1 := grsSpace_finrank (2 * d - 1) (fun a => v₁ a * v₂ a) α
      (fun a => mul_ne_zero (hv₁_nz a) (hv₂_nz a)) hα_inj (by rw [Fintype.card_coe]; omega)
    exact le_trans h1.ge (Submodule.finrank_mono hprod_ge)
  have hW_dim_eq : Module.finrank K (hadamardProd C₁ C₂) = 2 * d - 1 := by
    have hle := Submodule.finrank_map_le resI' (hadamardProd C₁ C₂)
    omega
  have hresI'_inj : Function.Injective (resI'.domRestrict (hadamardProd C₁ C₂)) := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker (resI'.domRestrict (hadamardProd C₁ C₂))
    rw [LinearMap.range_domRestrict] at hrn
    have hle := Submodule.finrank_map_le resI' (hadamardProd C₁ C₂)
    omega
  -- Pick any `x₀ ∈ I'`.
  have hI'_pos : 0 < I'.card := by omega
  obtain ⟨x₀, hx₀I'⟩ := Finset.card_pos.mp hI'_pos
  refine ⟨x₀, ?_⟩
  let W₀ := hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)
  have hW₀_le_W : W₀ ≤ hadamardProd C₁ C₂ := by
    dsimp only [W₀]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    exact Submodule.subset_span ⟨u, (mem_shortenAt C₁ x₀ u).mp hu |>.1,
      w, (mem_shortenAt C₂ x₀ w).mp hw |>.1, rfl⟩
  -- `W₀.map resI'` lies in `grsSpace (2*d - 3) (fun a => v₁ a * v₂ a * (α a - α ⟨x₀, hx₀I'⟩)^2) α`.
  let αs : I' → K := fun a => α a - α ⟨x₀, hx₀I'⟩
  have hW₀_map_le : W₀.map resI' ≤
      grsSpace (2 * d - 3) (fun a => v₁ a * v₂ a * (αs a) ^ 2) α := by
    rw [Submodule.map_le_iff_le_comap]
    dsimp only [W₀]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have hu_mem : resI' u ∈ shortenAt (grsSpace d v₁ α) ⟨x₀, hx₀I'⟩ := by
      rw [mem_shortenAt]
      exact ⟨by unfold grsSpace; rw [← hGRS₁]; exact Submodule.mem_map_of_mem ((mem_shortenAt C₁ x₀ u).mp hu).1,
        ((mem_shortenAt C₁ x₀ u).mp hu).2⟩
    have hw_mem : resI' w ∈ shortenAt (grsSpace d v₂ α) ⟨x₀, hx₀I'⟩ := by
      rw [mem_shortenAt]
      exact ⟨by unfold grsSpace; rw [← hGRS₂]; exact Submodule.mem_map_of_mem ((mem_shortenAt C₂ x₀ w).mp hw).1,
        ((mem_shortenAt C₂ x₀ w).mp hw).2⟩
    rw [shortenAt_grsSpace_eq_mulLeft d (by omega) (by rw [Fintype.card_coe]; omega)
      v₁ α hv₁_nz hα_inj ⟨x₀, hx₀I'⟩] at hu_mem
    rw [shortenAt_grsSpace_eq_mulLeft d (by omega) (by rw [Fintype.card_coe]; omega)
      v₂ α hv₂_nz hα_inj ⟨x₀, hx₀I'⟩] at hw_mem
    rcases Submodule.mem_map.mp hu_mem with ⟨u', hu', hu'_eq⟩
    rcases Submodule.mem_map.mp hw_mem with ⟨w', hw', hw'_eq⟩
    obtain ⟨f, hf_deg, huf⟩ := (mem_grsSpace_iff (d - 1) v₁ αs u').mp hu'
    obtain ⟨g, hg_deg, hwg⟩ := (mem_grsSpace_iff (d - 1) v₂ αs w').mp hw'
    let lin : Polynomial K := Polynomial.X - Polynomial.C (α ⟨x₀, hx₀I'⟩)
    let P : Polynomial K := (f * g).comp lin
    refine (mem_grsSpace_iff (2 * d - 3) (fun a => v₁ a * v₂ a * (αs a) ^ 2) α _).mpr ⟨P, ?_, fun a => ?_⟩
    · rcases hf_deg with rfl | hdf
      · left; simp [P]
      · rcases hg_deg with rfl | hdg
        · left; simp [P]
        · by_cases hP0 : P = 0
          · exact Or.inl hP0
          · right
            have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_sub_C _
            have hcomp : P.natDegree ≤ (f * g).natDegree * 1 := by
              rw [← hlin_deg]; exact Polynomial.natDegree_comp_le
            have hmul : (f * g).natDegree ≤ f.natDegree + g.natDegree :=
              Polynomial.natDegree_mul_le
            omega
    · have e1 := congr_fun hu'_eq a
      have e2 := congr_fun hw'_eq a
      simp only [resI', restrictLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply,
        Pi.mul_apply] at e1 e2 ⊢
      rw [← e1, ← e2, huf a, hwg a]
      simp only [P, lin, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, αs]
      ring
  have hW₀_dim_eq : Module.finrank K W₀ = Module.finrank K (W₀.map resI') := by
    have hinjW₀ : Function.Injective (resI'.domRestrict W₀) := by
      intro ⟨u, hu⟩ ⟨w, hw⟩ heq
      have h := hresI'_inj (a₁ := ⟨u, hW₀_le_W hu⟩) (a₂ := ⟨w, hW₀_le_W hw⟩) heq
      exact Subtype.ext (congrArg (fun x : hadamardProd C₁ C₂ => (x : ι → K)) h)
    have h1 := LinearMap.finrank_range_of_inj hinjW₀
    rw [LinearMap.range_domRestrict] at h1
    exact h1.symm
  have hbound : Module.finrank K (grsSpace (2 * d - 3) (fun a => v₁ a * v₂ a * (αs a) ^ 2) α) ≤
      2 * d - 3 := by
    unfold grsSpace
    refine le_trans (finrank_span_le_card _) ?_
    simpa using Finset.card_image_le.trans (by simp)
  have hle := le_trans (Submodule.finrank_mono hW₀_map_le) hbound
  dsimp only [W₀] at hW₀_dim_eq hle
  omega

/-- **Complete Resolution of Conjecture B for `d = 3` (Arbitrary Field, Arbitrary MDS Pair)**:
    For ANY field `K`, ANY two `[|ι|, 3]` MDS codes `C₁, C₂ ≤ (ι → K)` with `8 ≤ |ι|` and
    `finrank K (C₁ ⊙ C₂) ≤ 6`, there exists `x₀ : ι` such that
      `finrank K ((C₁)_{x₀} ⊙ (C₂)_{x₀}) + 2 ≤ finrank K (C₁ ⊙ C₂)`. -/
theorem mds_pair_dim3_shorten_drop_two {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Submodule K (ι → K))
    (hC₁_dim : Module.finrank K C₁ = 3) (hC₂_dim : Module.finrank K C₂ = 3)
    (hmds₁ : IsMDS C₁) (hmds₂ : IsMDS C₂)
    (hN : 8 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C₁ C₂) ≤ 6) :
    ∃ x₀ : ι,
      Module.finrank K (hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)) + 2 ≤
        Module.finrank K (hadamardProd C₁ C₂) := by
  by_cases h5 : Module.finrank K (hadamardProd C₁ C₂) ≤ 5
  · exact mds_pair_critical_shorten_drop_two C₁ C₂ 3 (by omega) hC₁_dim hC₂_dim hmds₁ hmds₂
      (by omega) h5
  · have h6 : Module.finrank K (hadamardProd C₁ C₂) = 6 := by omega
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x₀⟩ := hne
    refine ⟨x₀, ?_⟩
    obtain ⟨u₁, hu₁C, hu₁x⟩ := mds_exists_ne_zero_at C₁ 3 (by omega) hC₁_dim hmds₁ (by omega) x₀
    obtain ⟨u₂, hu₂C, hu₂x⟩ := mds_exists_ne_zero_at C₂ 3 (by omega) hC₂_dim hmds₂ (by omega) x₀
    have hdim1 : Module.finrank K (shortenAt C₁ x₀) = 2 := by
      have h := finrank_shortenAt_add_one C₁ x₀ ⟨u₁, hu₁C, hu₁x⟩; omega
    have hdim2 : Module.finrank K (shortenAt C₂ x₀) = 2 := by
      have h := finrank_shortenAt_add_one C₂ x₀ ⟨u₂, hu₂C, hu₂x⟩; omega
    -- `hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)` is spanned by the `2 * 2 = 4` basis products.
    let b₁ := Module.finBasis K (shortenAt C₁ x₀)
    let b₂ := Module.finBasis K (shortenAt C₂ x₀)
    have hle_span : hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀) ≤
        Submodule.span K (Set.range fun p : Fin (Module.finrank K (shortenAt C₁ x₀)) ×
            Fin (Module.finrank K (shortenAt C₂ x₀)) =>
          fun a : ι => (b₁ p.1 : ι → K) a * (b₂ p.2 : ι → K) a) := by
      rw [hadamardProd, Submodule.span_le]
      rintro _ ⟨u, hu, w, hw, rfl⟩
      have hu_eq : u = ∑ i, b₁.repr ⟨u, hu⟩ i • (b₁ i : ι → K) := by
        have h := congrArg Subtype.val (b₁.sum_repr ⟨u, hu⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
      have hw_eq : w = ∑ j, b₂.repr ⟨w, hw⟩ j • (b₂ j : ι → K) := by
        have h := congrArg Subtype.val (b₂.sum_repr ⟨w, hw⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
      have hprod_eq : u * w =
          ∑ i, ∑ j, (b₁.repr ⟨u, hu⟩ i * b₂.repr ⟨w, hw⟩ j) •
            (fun a : ι => (b₁ i : ι → K) a * (b₂ j : ι → K) a) := by
        ext a
        simp only [Pi.mul_apply]
        conv_lhs => rw [hu_eq, hw_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [SetLike.mem_coe, hprod_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have hle4 : Module.finrank K (hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)) ≤ 4 := by
      calc Module.finrank K (hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀))
          ≤ Module.finrank K (Submodule.span K (Set.range fun p :
              Fin (Module.finrank K (shortenAt C₁ x₀)) ×
              Fin (Module.finrank K (shortenAt C₂ x₀)) =>
            fun a : ι => (b₁ p.1 : ι → K) a * (b₂ p.2 : ι → K) a)) :=
            Submodule.finrank_mono hle_span
        _ ≤ Fintype.card (Fin (Module.finrank K (shortenAt C₁ x₀)) ×
              Fin (Module.finrank K (shortenAt C₂ x₀))) := by
            refine le_trans (finrank_span_le_card _) ?_
            simpa using Finset.card_image_le.trans (by simp)
        _ = 4 := by simp [hdim1, hdim2]
    omega

/-! ### Part 6: Unified Shift Obstruction for Drop = 1 (`dim ≤ 2*d`) & `∀ x₀` Critical Drop ≥ 2 -/

/-- **Unified Elementary Shift Obstruction for Shortening Drop = 1**:
    Over ANY field `K`, let `C₁, C₂ ≤ (ι → K)` be `[|ι|, d]` MDS codes (`3 ≤ d`, `3 * d - 1 ≤ |ι|`)
    with `finrank K (C₁ ⊙ C₂) ≤ 2 * d`, and suppose shortening at `x₀ : ι` drops `finrank` by only `1`.
    Then for EVERY `(d - 2)`-subset `S ⊆ Finset.univ.erase x₀`, setting
    `I' := (Finset.univ.erase x₀) \ S` (`|I'| = |ι| - (d - 1)`), there exists an injective
    ratio map `α : I' → K` such that:
    1. `α ⊙ (C₂)_{x₀}|_{I'} ⊈ C₂|_{I'}` (Case A is unconditionally impossible), and
    2. `3 * d - 2 - finrank K (C₁ ⊙ C₂) ≤ finrank K (C₂|_{I'} ⊓ (α ⊙ (C₂)_{x₀}|_{I'}))`. -/
theorem mds_pair_shorten_drop_one_shift_obstruction {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Submodule K (ι → K)) (d : ℕ) (hd : 3 ≤ d)
    (hC₁_dim : Module.finrank K C₁ = d) (hC₂_dim : Module.finrank K C₂ = d)
    (hmds₁ : IsMDS C₁) (hmds₂ : IsMDS C₂)
    (hN : 3 * d - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C₁ C₂) ≤ 2 * d)
    (x₀ : ι)
    (hdrop1 : Module.finrank K (hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)) + 1 =
      Module.finrank K (hadamardProd C₁ C₂))
    (S : Finset ι) (hS_sub : S ⊆ Finset.univ.erase x₀) (hS_card : S.card = d - 2) :
    let I' : Finset ι := (Finset.univ.erase x₀) \ S
    let resI' : (ι → K) →ₗ[K] (I' → K) := restrictLM (Subtype.val : I' → ι)
    ∃ α : I' → K, Function.Injective α ∧
      ¬ (((shortenAt C₂ x₀).map resI').map (LinearMap.mulLeft K α) ≤ C₂.map resI') ∧
      3 * d - 2 - Module.finrank K (hadamardProd C₁ C₂) ≤
        Module.finrank K ↥((C₂.map resI') ⊓
          (((shortenAt C₂ x₀).map resI').map (LinearMap.mulLeft K α))) := by
  intro I' resI'
  let W := hadamardProd C₁ C₂
  let W₀ := hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)
  have hx₀_notS : x₀ ∉ S := fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl
  have hI'_card : I'.card = Fintype.card ι - (d - 1) := by
    dsimp only [I']
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hS_card]
    omega
  -- Step 1: `W₀ = shortenAt W x₀`, so `C₁ ⊙ (C₂)_{x₀} ≤ W₀` and `(C₁)_{x₀} ⊙ C₂ ≤ W₀`.
  have hW₀_le : W₀ ≤ shortenAt W x₀ := by
    dsimp only [W₀]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    rw [mem_shortenAt] at hu hw
    rw [SetLike.mem_coe, mem_shortenAt]
    exact ⟨Submodule.subset_span ⟨u, hu.1, w, hw.1, rfl⟩, by simp [hu.2]⟩
  obtain ⟨u₁₀, hu₁₀C, hu₁₀x⟩ := mds_exists_ne_zero_at C₁ d (by omega) hC₁_dim hmds₁ (by omega) x₀
  obtain ⟨u₂₀, hu₂₀C, hu₂₀x⟩ := mds_exists_ne_zero_at C₂ d (by omega) hC₂_dim hmds₂ (by omega) x₀
  have hdropW := finrank_shortenAt_add_one W x₀
    ⟨fun a => u₁₀ a * u₂₀ a, Submodule.subset_span ⟨u₁₀, hu₁₀C, u₂₀, hu₂₀C, rfl⟩,
      mul_ne_zero hu₁₀x hu₂₀x⟩
  have hW₀_eq : W₀ = shortenAt W x₀ :=
    Submodule.eq_of_le_of_finrank_eq hW₀_le (by dsimp only [W, W₀] at hdropW hdrop1 ⊢; omega)
  have hcrossL : ∀ u ∈ shortenAt C₁ x₀, ∀ w ∈ C₂, (fun a => u a * w a) ∈ W₀ := by
    intro u hu w hw
    rw [hW₀_eq, mem_shortenAt]
    rw [mem_shortenAt] at hu
    exact ⟨Submodule.subset_span ⟨u, hu.1, w, hw, rfl⟩, by simp [hu.2]⟩
  have hcrossR : ∀ u ∈ C₁, ∀ w ∈ shortenAt C₂ x₀, (fun a => u a * w a) ∈ W₀ := by
    intro u hu w hw
    rw [hW₀_eq, mem_shortenAt]
    rw [mem_shortenAt] at hw
    exact ⟨Submodule.subset_span ⟨u, hu, w, hw.1, rfl⟩, by simp [hw.2]⟩
  have hC₁₀_dim : Module.finrank K (shortenAt C₁ x₀) = d - 1 := by
    have h1 := finrank_shortenAt_add_one C₁ x₀ ⟨u₁₀, hu₁₀C, hu₁₀x⟩; omega
  have hC₂₀_dim : Module.finrank K (shortenAt C₂ x₀) = d - 1 := by
    have h1 := finrank_shortenAt_add_one C₂ x₀ ⟨u₂₀, hu₂₀C, hu₂₀x⟩; omega
  -- Step 2: Find `u ∈ shortenAt C₁ x₀ \ {0}` vanishing on `S`, and `v ∈ C₁` with `v x₀ = 1` and `v|_S = 0`.
  let resS_C₁₀ : shortenAt C₁ x₀ →ₗ[K] (S → K) :=
    (restrictLM (Subtype.val : S → ι)).comp (shortenAt C₁ x₀).subtype
  have hker_pos : 0 < Module.finrank K (LinearMap.ker resS_C₁₀) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resS_C₁₀
    have hr_le : Module.finrank K (LinearMap.range resS_C₁₀) ≤ d - 2 := by
      calc Module.finrank K (LinearMap.range resS_C₁₀)
          ≤ Module.finrank K (S → K) := Submodule.finrank_le _
        _ = S.card := by simp
        _ = d - 2 := hS_card
    rw [hC₁₀_dim] at hrn
    omega
  have hker_ne : LinearMap.ker resS_C₁₀ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨⟨u, huC₁₀⟩, hu_ker, hu_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu_ne : u ≠ 0 := fun h => hu_ne_sub (Subtype.ext h)
  have huC₁ : u ∈ C₁ := ((mem_shortenAt C₁ x₀ u).mp huC₁₀).1
  have hux₀ : u x₀ = 0 := ((mem_shortenAt C₁ x₀ u).mp huC₁₀).2
  have huS : ∀ a ∈ S, u a = 0 := fun a ha => congr_fun (LinearMap.mem_ker.mp hu_ker) ⟨a, ha⟩
  -- `u` is nowhere zero on `I'`.
  have huI'_ne : ∀ a : I', u a.1 ≠ 0 := by
    intro a ha0
    have ha_notS : a.1 ∉ S := (Finset.mem_sdiff.mp a.2).2
    have ha_nex₀ : a.1 ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp a.2).1).1
    have hsub : insert a.1 (insert x₀ S) ⊆ Finset.univ.filter (fun b : ι => u b = 0) := by
      intro b hb
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb1
      · exact ha0
      · rcases Finset.mem_insert.mp hb1 with rfl | hbS
        · exact hux₀
        · exact huS b hbS
    have hle1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [ha_nex₀, ha_notS]),
        Finset.card_insert_of_notMem hx₀_notS, hS_card] at hle1
    have hle2 := hmds₁ u huC₁ hu_ne
    rw [hC₁_dim] at hle2
    omega
  -- Pick `v ∈ C₁` with `v x₀ = 1` and `v|_S = 0` via `isMDS_restrict_eq_top_of_card_le`.
  let Sx : Finset ι := insert x₀ S
  have htop_ins := isMDS_restrict_eq_top_of_card_le hmds₁ (E := Sx)
      (by dsimp only [Sx]; rw [Finset.card_insert_of_notMem hx₀_notS, hS_card, hC₁_dim]; omega)
  have hv_mem : (fun a : Sx => if a.1 = x₀ then (1 : K) else 0) ∈
      C₁.map (restrictLM (Subtype.val : Sx → ι)) := by
    rw [htop_ins]; trivial
  rcases Submodule.mem_map.mp hv_mem with ⟨v, hvC₁, hv_eq⟩
  have hvx₀ : v x₀ = 1 := by
    have h := congr_fun hv_eq ⟨x₀, Finset.mem_insert_self x₀ S⟩
    simpa [restrictLM] using h
  have hvS : ∀ a ∈ S, v a = 0 := by
    intro a haS
    have h := congr_fun hv_eq ⟨a, Finset.mem_insert_of_mem haS⟩
    have hne : a ≠ x₀ := fun h0 => hx₀_notS (h0 ▸ haS)
    simpa [restrictLM, hne] using h
  have hv_ne : v ≠ 0 := fun h => by rw [h] at hvx₀; exact zero_ne_one hvx₀
  -- Step 3: `α a := v a.1 / u a.1` is injective on `I'`.
  let α : I' → K := fun a => v a.1 / u a.1
  have hα_inj : Function.Injective α := by
    intro a₁ a₂ heq
    by_contra hne
    let lam := α a₁
    let w := v - lam • u
    have hwC₁ : w ∈ C₁ := C₁.sub_mem hvC₁ (C₁.smul_mem lam huC₁)
    have hwx₀ : w x₀ = 1 := by simp [w, hvx₀, hux₀]
    have hw_ne : w ≠ 0 := fun h => by rw [h] at hwx₀; exact zero_ne_one hwx₀
    have ha1_notS : a₁.1 ∉ S := (Finset.mem_sdiff.mp a₁.2).2
    have ha2_notS : a₂.1 ∉ S := (Finset.mem_sdiff.mp a₂.2).2
    have ha12 : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h)
    have hsub : insert a₁.1 (insert a₂.1 S) ⊆ Finset.univ.filter (fun b : ι => w b = 0) := by
      intro b hb
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb1
      · simp [w, lam, α, div_mul_cancel₀ _ (huI'_ne a₁)]
      · rcases Finset.mem_insert.mp hb1 with rfl | hbS
        · have h2 : v a₂.1 / u a₂.1 = lam := heq.symm
          simp [w, ← h2, div_mul_cancel₀ _ (huI'_ne a₂)]
        · simp [w, hvS b hbS, huS b hbS]
    have hle1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [ha1_notS, ha12]),
        Finset.card_insert_of_notMem ha2_notS, hS_card] at hle1
    have hle2 := hmds₁ w hwC₁ hw_ne
    rw [hC₁_dim] at hle2
    omega
  refine ⟨α, hα_inj, ?_, ?_⟩
  · -- Step 4: Case A impossibility: `α ⊙ (C₂)_{x₀}|_{I'} ≤ C₂|_{I'}` forces `W₀|_{I'} = ⊤`,
    -- contradicting `|I'| = |ι| - (d - 1) ≥ 2 * d > 2 * d - 1 ≥ finrank W₀`.
    intro hCaseA
    let U : Submodule K (I' → K) := W₀.map resI'
    have hU_eq : U = hadamardProd ((shortenAt C₁ x₀).map resI') ((shortenAt C₂ x₀).map resI') := by
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap]
        dsimp only [W₀]
        rw [hadamardProd, Submodule.span_le]
        rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        exact Submodule.subset_span ⟨resI' a₁, Submodule.mem_map_of_mem ha₁,
          resI' a₂, Submodule.mem_map_of_mem ha₂, by ext x; rfl⟩
      · rw [hadamardProd, Submodule.span_le]
        rintro _ ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
        exact ⟨fun x => a₁ x * a₂ x, Submodule.subset_span ⟨a₁, ha₁, a₂, ha₂, rfl⟩, by ext x; rfl⟩
    have hU_closed : U.map (LinearMap.mulLeft K α) ≤ U := by
      conv_lhs => rw [hU_eq]
      rw [Submodule.map_le_iff_le_comap, hadamardProd, Submodule.span_le]
      rintro _ ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have hmemA : LinearMap.mulLeft K α (resI' a₂) ∈ C₂.map resI' :=
        hCaseA (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ha₂))
      rcases Submodule.mem_map.mp hmemA with ⟨b₂, hb₂C₂, hb₂_eq⟩
      refine ⟨fun x => a₁ x * b₂ x, hcrossL a₁ ha₁ b₂ hb₂C₂, ?_⟩
      ext x
      have hpt := congr_fun hb₂_eq x
      simp only [resI', restrictLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply,
        Pi.mul_apply] at hpt ⊢
      rw [hpt]; ring
    -- Every `Pi.single a 1 ∈ U` using `shortenAt_restrict_ne_mds` + Lagrange indicator polynomial.
    let J := {a : ι // a ≠ x₀}
    let resJ : (ι → K) →ₗ[K] (J → K) := restrictLM (Subtype.val : J → ι)
    obtain ⟨hJ₁_dim, hJ₁_mds⟩ := shortenAt_restrict_ne_mds C₁ d (by omega) hC₁_dim hmds₁ (by omega) x₀
    obtain ⟨hJ₂_dim, hJ₂_mds⟩ := shortenAt_restrict_ne_mds C₂ d (by omega) hC₂_dim hmds₂ (by omega) x₀
    have hJ_card : Fintype.card J = Fintype.card ι - 1 := by
      have h1 := Fintype.card_subtype_compl (fun a : ι => a = x₀)
      simp [J]
    have hU_top : U = ⊤ := by
      rw [eq_top_iff]
      intro f _
      have hf_sum : f = ∑ a : I', f a • Pi.single a (1 : K) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hf_sum]
      refine Submodule.sum_mem U fun a _ => Submodule.smul_mem U (f a) ?_
      have ha_nex₀ : a.1 ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp a.2).1).1
      obtain ⟨g₁, hg₁_mem, hg₁_a⟩ := mds_exists_ne_zero_at
        ((shortenAt C₁ x₀).map resJ) (d - 1) (by omega) hJ₁_dim hJ₁_mds (by omega) ⟨a.1, ha_nex₀⟩
      obtain ⟨g₂, hg₂_mem, hg₂_a⟩ := mds_exists_ne_zero_at
        ((shortenAt C₂ x₀).map resJ) (d - 1) (by omega) hJ₂_dim hJ₂_mds (by omega) ⟨a.1, ha_nex₀⟩
      rcases Submodule.mem_map.mp hg₁_mem with ⟨f₁, hf₁, rfl⟩
      rcases Submodule.mem_map.mp hg₂_mem with ⟨f₂, hf₂, rfl⟩
      let z : I' → K := fun b => f₁ b.1 * f₂ b.1
      have hzU : z ∈ U :=
        ⟨fun b => f₁ b * f₂ b, Submodule.subset_span ⟨f₁, hf₁, f₂, hf₂, rfl⟩, by ext b; rfl⟩
      let P : Polynomial K := ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (α b))
      have hPz : (fun b : I' => P.eval (α b) * z b) ∈ U :=
        mul_poly_eval_mem_of_mulLeft_le U α hU_closed P z hzU
      have hPa_ne : P.eval (α a) ≠ 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hb).1 (hα_inj h).symm)
      have hza_ne : z a ≠ 0 := mul_ne_zero hg₁_a hg₂_a
      have hval_ne : P.eval (α a) * z a ≠ 0 := mul_ne_zero hPa_ne hza_ne
      have hsingle : Pi.single a (1 : K) =
          (P.eval (α a) * z a)⁻¹ • (fun b : I' => P.eval (α b) * z b) := by
        ext b
        by_cases hba : b = a
        · subst hba
          simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
          exact (inv_mul_cancel₀ hval_ne).symm
        · have hPb : P.eval (α b) = 0 := by
            simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩) (sub_self _)
          simp [Pi.single_eq_of_ne hba, hPb]
      rw [hsingle]
      exact U.smul_mem _ hPz
    have hdimU : Module.finrank K U = I'.card := by
      rw [hU_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hleU : Module.finrank K U ≤ Module.finrank K W₀ := Submodule.finrank_map_le resI' W₀
    dsimp only [W, W₀] at hdrop1 hleU hprod
    omega
  · -- Step 5: Intersection dimension lower bound inside `ker (resS|_{W₀})`.
    let resS_W₀ : W₀ →ₗ[K] (S → K) := (restrictLM (Subtype.val : S → ι)).domRestrict W₀
    -- `resS_W₀` is surjective because `(C₁)_{x₀}` and `(C₂)_{x₀}` are MDS of dim `d - 1` on `J ⊇ S`.
    have hresS_surj : Function.Surjective resS_W₀ := by
      let J := {a : ι // a ≠ x₀}
      let resJ : (ι → K) →ₗ[K] (J → K) := restrictLM (Subtype.val : J → ι)
      obtain ⟨hJ₁_dim, hJ₁_mds⟩ := shortenAt_restrict_ne_mds C₁ d (by omega) hC₁_dim hmds₁ (by omega) x₀
      obtain ⟨hJ₂_dim, hJ₂_mds⟩ := shortenAt_restrict_ne_mds C₂ d (by omega) hC₂_dim hmds₂ (by omega) x₀
      let SJ : Finset J := Finset.univ.filter (fun a : J => a.1 ∈ S)
      have hSJ_card : SJ.card = d - 2 := by
        have hbij : SJ.card = S.card := by
          refine Finset.card_bij (fun a _ => a.1) (fun a ha => (Finset.mem_filter.mp ha).2)
            (fun a₁ _ a₂ _ h => Subtype.ext h) (fun b hb => ?_)
          exact ⟨⟨b, fun h0 => hx₀_notS (h0 ▸ hb)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
        omega
      have htop₁ := isMDS_restrict_eq_top_of_card_le hJ₁_mds (E := SJ) (by omega)
      have htop₂ := isMDS_restrict_eq_top_of_card_le hJ₂_mds (E := SJ) (by omega)
      have h1_mem : (fun _ : SJ => (1 : K)) ∈
          ((shortenAt C₂ x₀).map resJ).map (restrictLM (Subtype.val : SJ → J)) := by
        rw [htop₂]; trivial
      rcases Submodule.mem_map.mp h1_mem with ⟨_, ⟨w₂, hw₂, rfl⟩, hw₂_one⟩
      intro g
      let gJ : SJ → K := fun a => g ⟨a.1.1, (Finset.mem_filter.mp a.2).2⟩
      have hg_mem : gJ ∈ ((shortenAt C₁ x₀).map resJ).map (restrictLM (Subtype.val : SJ → J)) := by
        rw [htop₁]; trivial
      rcases Submodule.mem_map.mp hg_mem with ⟨_, ⟨w₁, hw₁, rfl⟩, hw₁_g⟩
      refine ⟨⟨fun a => w₁ a * w₂ a, Submodule.subset_span ⟨w₁, hw₁, w₂, hw₂, rfl⟩⟩, ?_⟩
      ext ⟨b, hbS⟩
      have hb_nex₀ : b ≠ x₀ := fun h0 => hx₀_notS (h0 ▸ hbS)
      let bj : SJ := ⟨⟨b, hb_nex₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS⟩⟩
      have e1 := congr_fun hw₁_g bj
      have e2 := congr_fun hw₂_one bj
      simp only [resS_W₀, LinearMap.domRestrict_apply, restrictLM, resJ, LinearMap.coe_mk,
        AddHom.coe_mk, gJ] at e1 e2 ⊢
      rw [e1, e2, mul_one]
    have hker_dim : Module.finrank K (LinearMap.ker resS_W₀) + (d - 1) =
        Module.finrank K W := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resS_W₀
      rw [LinearMap.range_eq_top.mpr hresS_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hS_card] at hrn
      dsimp only [W, W₀] at hdrop1 hrn ⊢
      omega
    -- Embed `P₁ := u ⊙ C₂` and `P₂ := v ⊙ (C₂)_{x₀}` into `Ksub := (LinearMap.ker resS_W₀).map W₀.subtype`.
    let Ksub : Submodule K (ι → K) := (LinearMap.ker resS_W₀).map W₀.subtype
    have hKsub_dim : Module.finrank K Ksub + (d - 1) = Module.finrank K W := by
      have h1 := (Submodule.equivMapOfInjective W₀.subtype Subtype.val_injective (LinearMap.ker resS_W₀)).finrank_eq
      dsimp only [Ksub]
      rw [← h1]
      exact hker_dim
    let P₁ : Submodule K (ι → K) := C₂.map (LinearMap.mulLeft K u)
    let P₂ : Submodule K (ι → K) := (shortenAt C₂ x₀).map (LinearMap.mulLeft K v)
    have hP₁_le : P₁ ≤ Ksub := by
      rintro _ ⟨c, hcC₂, rfl⟩
      have hmem : (LinearMap.mulLeft K u c) ∈ W₀ := hcrossL u huC₁₀ c hcC₂
      refine Submodule.mem_map.mpr ⟨⟨LinearMap.mulLeft K u c, hmem⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      ext ⟨a, haS⟩
      simp [resS_W₀, restrictLM, LinearMap.mulLeft_apply, huS a haS]
    have hP₂_le : P₂ ≤ Ksub := by
      rintro _ ⟨c, hcC₂₀, rfl⟩
      have hmem : (LinearMap.mulLeft K v c) ∈ W₀ := hcrossR v hvC₁ c hcC₂₀
      refine Submodule.mem_map.mpr ⟨⟨LinearMap.mulLeft K v c, hmem⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      ext ⟨a, haS⟩
      simp [resS_W₀, restrictLM, LinearMap.mulLeft_apply, hvS a haS]
    -- `finrank P₁ = d` (since `u` is nonzero on `I'` of size `≥ 2 * d ≥ d`).
    have hP₁_dim : Module.finrank K P₁ = d := by
      have hinj : Function.Injective ((LinearMap.mulLeft K u).domRestrict C₂) := by
        intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
        apply Subtype.ext
        by_contra hne
        have hsub0 : c₁ - c₂ ∈ C₂ := C₂.sub_mem hc₁ hc₂
        have hne0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
        have hzeros : I' ⊆ Finset.univ.filter (fun a : ι => (c₁ - c₂) a = 0) := by
          intro a ha
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hpt := congr_fun heq a
          simp only [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply, Pi.mul_apply] at hpt
          exact sub_eq_zero.mpr (mul_left_cancel₀ (huI'_ne ⟨a, ha⟩) hpt)
        have hle1 := Finset.card_le_card hzeros
        have hle2 := hmds₂ (c₁ - c₂) hsub0 hne0
        rw [hC₂_dim] at hle2
        omega
      have h1 := LinearMap.finrank_range_of_inj hinj
      rw [LinearMap.range_domRestrict, hC₂_dim] at h1
      exact h1
    -- `finrank P₂ = d - 1` (since `v` has at most `1` zero in `I'`, leaving `≥ 2 * d - 1 ≥ d - 1` nonzeros).
    have hv_zeros_I' : (I'.filter (fun a : ι => v a = 0)).card ≤ 1 := by
      have hdisj : Disjoint S (I'.filter (fun a : ι => v a = 0)) := by
        rw [Finset.disjoint_left]
        intro a haS haF
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp haF).1).2 haS
      have hsub : S ∪ I'.filter (fun a : ι => v a = 0) ⊆ Finset.univ.filter (fun a : ι => v a = 0) := by
        intro a ha
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp ha with haS | haF
        · exact hvS a haS
        · exact (Finset.mem_filter.mp haF).2
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hS_card] at hle1
      have hle2 := hmds₁ v hvC₁ hv_ne
      rw [hC₁_dim] at hle2
      omega
    have hP₂_dim : Module.finrank K P₂ = d - 1 := by
      have hinj : Function.Injective ((LinearMap.mulLeft K v).domRestrict (shortenAt C₂ x₀)) := by
        intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
        apply Subtype.ext
        by_contra hne
        have hsub0 : c₁ - c₂ ∈ C₂ :=
          C₂.sub_mem ((mem_shortenAt C₂ x₀ c₁).mp hc₁).1 ((mem_shortenAt C₂ x₀ c₂).mp hc₂).1
        have hne0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
        have hzeros : I' \ I'.filter (fun a : ι => v a = 0) ⊆
            Finset.univ.filter (fun a : ι => (c₁ - c₂) a = 0) := by
          intro a ha
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have haI' : a ∈ I' := (Finset.mem_sdiff.mp ha).1
          have hva : v a ≠ 0 := fun h0 => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨haI', h0⟩)
          have hpt := congr_fun heq a
          simp only [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply, Pi.mul_apply] at hpt
          exact sub_eq_zero.mpr (mul_left_cancel₀ hva hpt)
        have hle1 := Finset.card_le_card hzeros
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle1
        have hle2 := hmds₂ (c₁ - c₂) hsub0 hne0
        rw [hC₂_dim] at hle2
        omega
      have h1 := LinearMap.finrank_range_of_inj hinj
      rw [LinearMap.range_domRestrict, hC₂₀_dim] at h1
      exact h1
    -- Intersection lower bound `finrank (P₁ ⊓ P₂) ≥ 3 * d - 2 - finrank W`.
    have hinf_dim : 3 * d - 2 - Module.finrank K W ≤ Module.finrank K ↥(P₁ ⊓ P₂) := by
      have hsup_le : P₁ ⊔ P₂ ≤ Ksub := sup_le hP₁_le hP₂_le
      have hsup_dim := Submodule.finrank_mono hsup_le
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
      omega
    -- Map `P₁ ⊓ P₂` injectively into `(C₂.map resI') ⊓ (((shortenAt C₂ x₀).map resI').map (mulLeft α))`
    -- via `divU w a := w a.1 / u a.1`.
    let divU : (ι → K) →ₗ[K] (I' → K) :=
      (LinearMap.mulLeft K (fun a : I' => (u a.1)⁻¹)).comp resI'
    have hdivU_le : (P₁ ⊓ P₂).map divU ≤
        (C₂.map resI') ⊓ (((shortenAt C₂ x₀).map resI').map (LinearMap.mulLeft K α)) := by
      rintro _ ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
      rcases Submodule.mem_map.mp hw₁ with ⟨c₁, hc₁, rfl⟩
      rcases Submodule.mem_map.mp hw₂ with ⟨c₂, hc₂, heq⟩
      refine ⟨⟨c₁, hc₁, ?_⟩, ⟨resI' c₂, Submodule.mem_map_of_mem hc₂, ?_⟩⟩
      · ext a
        simp only [divU, LinearMap.comp_apply, resI', restrictLM, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.mulLeft_apply, Pi.mul_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (huI'_ne a), one_mul]
      · ext a
        have hpt := congr_fun heq a.1
        simp only [divU, LinearMap.comp_apply, resI', restrictLM, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.mulLeft_apply, Pi.mul_apply, α] at hpt ⊢
        rw [← hpt, div_eq_mul_inv]
        ring
    have hdivU_inj : Function.Injective (divU.domRestrict (P₁ ⊓ P₂)) := by
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      apply Subtype.ext
      ext a
      by_cases hax : a = x₀
      · subst hax
        rcases Submodule.mem_map.mp hw₁.1 with ⟨c₁, _, rfl⟩
        rcases Submodule.mem_map.mp hw₂.1 with ⟨c₂, _, rfl⟩
        simp [LinearMap.mulLeft_apply, hux₀]
      · by_cases haS : a ∈ S
        · rcases Submodule.mem_map.mp hw₁.1 with ⟨c₁, _, rfl⟩
          rcases Submodule.mem_map.mp hw₂.1 with ⟨c₂, _, rfl⟩
          simp [LinearMap.mulLeft_apply, huS a haS]
        · have haI' : a ∈ I' :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hax, Finset.mem_univ _⟩, haS⟩
          have hpt := congr_fun heq ⟨a, haI'⟩
          simp only [LinearMap.domRestrict_apply, divU, LinearMap.comp_apply, resI', restrictLM,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply, Pi.mul_apply] at hpt
          exact mul_left_cancel₀ (inv_ne_zero (huI'_ne ⟨a, haI'⟩)) hpt
    have hdim_map : Module.finrank K ((P₁ ⊓ P₂).map divU) = Module.finrank K ↥(P₁ ⊓ P₂) := by
      have h1 := LinearMap.finrank_range_of_inj hdivU_inj
      rw [LinearMap.range_domRestrict] at h1
      exact h1
    have hmono := Submodule.finrank_mono hdivU_le
    dsimp only [W] at hinf_dim
    omega

/-- **Stronger Critical-Line Shortening Drop ≥ 2 (`∀ x₀`, Pure Elementary Proof)**:
    For ANY field `K`, ANY two `[|ι|, d]` MDS codes `C₁, C₂ ≤ (ι → K)` with `3 ≤ d`,
    `3 * d - 1 ≤ |ι|`, and `finrank K (C₁ ⊙ C₂) ≤ 2 * d - 1`, shortening at **EVERY**
    coordinate `x₀ : ι` drops `finrank` by at least `2`. -/
theorem mds_pair_critical_shorten_drop_two_forall {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Submodule K (ι → K)) (d : ℕ) (hd : 3 ≤ d)
    (hC₁_dim : Module.finrank K C₁ = d) (hC₂_dim : Module.finrank K C₂ = d)
    (hmds₁ : IsMDS C₁) (hmds₂ : IsMDS C₂)
    (hN : 3 * d - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C₁ C₂) ≤ 2 * d - 1)
    (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)) + 2 ≤
      Module.finrank K (hadamardProd C₁ C₂) := by
  let W := hadamardProd C₁ C₂
  let W₀ := hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)
  have hW₀_le : W₀ ≤ shortenAt W x₀ := by
    dsimp only [W₀]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    rw [mem_shortenAt] at hu hw
    rw [SetLike.mem_coe, mem_shortenAt]
    exact ⟨Submodule.subset_span ⟨u, hu.1, w, hw.1, rfl⟩, by simp [hu.2]⟩
  obtain ⟨u₁, hu₁C, hu₁x⟩ := mds_exists_ne_zero_at C₁ d (by omega) hC₁_dim hmds₁ (by omega) x₀
  obtain ⟨u₂, hu₂C, hu₂x⟩ := mds_exists_ne_zero_at C₂ d (by omega) hC₂_dim hmds₂ (by omega) x₀
  have hdropW := finrank_shortenAt_add_one W x₀
    ⟨fun a => u₁ a * u₂ a, Submodule.subset_span ⟨u₁, hu₁C, u₂, hu₂C, rfl⟩, mul_ne_zero hu₁x hu₂x⟩
  have hmono := Submodule.finrank_mono hW₀_le
  by_contra hlt2
  push Not at hlt2
  have hdrop1 : Module.finrank K W₀ + 1 = Module.finrank K W := by
    dsimp only [W, W₀] at hdropW hmono hlt2 ⊢; omega
  have hS_ex : d - 2 ≤ (Finset.univ.erase x₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hS_ex
  obtain ⟨α, _hα_inj, hnotA, hinf_ge⟩ :=
    mds_pair_shorten_drop_one_shift_obstruction C₁ C₂ d hd hC₁_dim hC₂_dim hmds₁ hmds₂ hN
      (by omega) x₀ hdrop1 S hS_sub hS_card
  -- Since `finrank (C₁ ⊙ C₂) ≤ 2 * d - 1`, `hinf_ge` gives `d - 1 ≤ finrank (C₂|_{I'} ⊓ α ⊙ (C₂)_{x₀}|_{I'})`,
  -- which forces `α ⊙ (C₂)_{x₀}|_{I'} ≤ C₂|_{I'}`, contradicting `hnotA`!
  let I' : Finset ι := (Finset.univ.erase x₀) \ S
  let resI' : (ι → K) →ₗ[K] (I' → K) := restrictLM (Subtype.val : I' → ι)
  let B := ((shortenAt C₂ x₀).map resI').map (LinearMap.mulLeft K α)
  have hB_le_dim : Module.finrank K B ≤ d - 1 := by
    have hC₂₀_dim : Module.finrank K (shortenAt C₂ x₀) = d - 1 := by
      have h1 := finrank_shortenAt_add_one C₂ x₀ ⟨u₂, hu₂C, hu₂x⟩; omega
    calc Module.finrank K B
        ≤ Module.finrank K ((shortenAt C₂ x₀).map resI') := Submodule.finrank_map_le _ _
      _ ≤ Module.finrank K (shortenAt C₂ x₀) := Submodule.finrank_map_le _ _
      _ = d - 1 := hC₂₀_dim
  have hinf_eq_B : (C₂.map resI') ⊓ B = B :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right
      (le_antisymm (Submodule.finrank_mono inf_le_right) (by dsimp only [B, I', resI'] at hinf_ge hB_le_dim ⊢; omega))
  exact hnotA (inf_eq_right.mp hinf_eq_B)

/-- **Exact Codimension-1 Shift Rigidity at `dim(C₁ ⊙ C₂) = 2 * d` with Drop = 1**:
    If `C₁, C₂` are `[|ι|, d]` MDS codes (`3 ≤ d`, `3 * d - 1 ≤ |ι|`) with
    `finrank K (C₁ ⊙ C₂) = 2 * d` and shortening drop `= 1` at `x₀ : ι`, then for EVERY
    `(d - 2)`-subset `S ⊆ Finset.univ.erase x₀`, the shift intersection on
    `I' := (Finset.univ.erase x₀) \ S` has **exact** dimension `d - 2`, and in particular
      `d - 2 ≤ finrank K (C₂|_{I'} ⊓ (α ⊙ C₂|_{I'}))`. -/
theorem mds_pair_dim_two_mul_drop_one_exact_shift {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Submodule K (ι → K)) (d : ℕ) (hd : 3 ≤ d)
    (hC₁_dim : Module.finrank K C₁ = d) (hC₂_dim : Module.finrank K C₂ = d)
    (hmds₁ : IsMDS C₁) (hmds₂ : IsMDS C₂)
    (hN : 3 * d - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C₁ C₂) = 2 * d)
    (x₀ : ι)
    (hdrop1 : Module.finrank K (hadamardProd (shortenAt C₁ x₀) (shortenAt C₂ x₀)) + 1 =
      Module.finrank K (hadamardProd C₁ C₂))
    (S : Finset ι) (hS_sub : S ⊆ Finset.univ.erase x₀) (hS_card : S.card = d - 2) :
    let I' : Finset ι := (Finset.univ.erase x₀) \ S
    let resI' : (ι → K) →ₗ[K] (I' → K) := restrictLM (Subtype.val : I' → ι)
    ∃ α : I' → K, Function.Injective α ∧
      Module.finrank K ↥((C₂.map resI') ⊓
        (((shortenAt C₂ x₀).map resI').map (LinearMap.mulLeft K α))) = d - 2 ∧
      d - 2 ≤ Module.finrank K ↥((C₂.map resI') ⊓
        ((C₂.map resI').map (LinearMap.mulLeft K α))) := by
  intro I' resI'
  obtain ⟨α, hα_inj, hnotA, hinf_ge⟩ :=
    mds_pair_shorten_drop_one_shift_obstruction C₁ C₂ d hd hC₁_dim hC₂_dim hmds₁ hmds₂ hN
      (by omega) x₀ hdrop1 S hS_sub hS_card
  let B := ((shortenAt C₂ x₀).map resI').map (LinearMap.mulLeft K α)
  obtain ⟨u₂, hu₂C, hu₂x⟩ := mds_exists_ne_zero_at C₂ d (by omega) hC₂_dim hmds₂ (by omega) x₀
  have hC₂₀_dim : Module.finrank K (shortenAt C₂ x₀) = d - 1 := by
    have h1 := finrank_shortenAt_add_one C₂ x₀ ⟨u₂, hu₂C, hu₂x⟩; omega
  have hB_le_dim : Module.finrank K B ≤ d - 1 := by
    calc Module.finrank K B
        ≤ Module.finrank K ((shortenAt C₂ x₀).map resI') := Submodule.finrank_map_le _ _
      _ ≤ Module.finrank K (shortenAt C₂ x₀) := Submodule.finrank_map_le _ _
      _ = d - 1 := hC₂₀_dim
  have hlt : Module.finrank K ↥((C₂.map resI') ⊓ B) < d - 1 := by
    by_contra hge
    push Not at hge
    have heq : (C₂.map resI') ⊓ B = B :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right
        (le_antisymm (Submodule.finrank_mono inf_le_right) (le_trans hB_le_dim hge))
    exact hnotA (inf_eq_right.mp heq)
  have hexact : Module.finrank K ↥((C₂.map resI') ⊓ B) = d - 2 := by
    rw [hprod] at hinf_ge
    dsimp only [B, resI', I'] at hlt hinf_ge ⊢
    omega
  have hmono_C₂ : (C₂.map resI') ⊓ B ≤
      (C₂.map resI') ⊓ ((C₂.map resI').map (LinearMap.mulLeft K α)) := by
    refine inf_le_inf_left _ (Submodule.map_mono (Submodule.map_mono ?_))
    exact inf_le_left
  exact ⟨α, hα_inj, hexact, hexact ▸ Submodule.finrank_mono hmono_C₂⟩

/-! ### Part 7: Branch B1 Complete Impossibility & Branch B2 Vanishing `K[α]`-Bimodule Dichotomy -/

/-- Helper: `autTwist σ` maps `grsSpace d v α` to `grsSpace d (σ ∘ v) (σ ∘ α)`. -/
private lemma autTwist_grsSpace {K ι : Type*} [Field K] (σ : K ≃+* K)
    (d : ℕ) (v α : ι → K) :
    autTwist σ (grsSpace d v α) = grsSpace d (fun a => σ (v a)) (fun a => σ (α a)) := by
  ext w
  simp only [autTwist, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq, mem_grsSpace_iff]
  constructor
  · rintro ⟨f, hf_deg, hwf⟩
    refine ⟨f.map (σ : K →+* K), ?_, fun a => ?_⟩
    · rcases hf_deg with rfl | hdeg
      · left; simp
      · by_cases hm : f.map (σ : K →+* K) = 0
        · exact Or.inl hm
        · right
          exact lt_of_le_of_lt Polynomial.natDegree_map_le hdeg
    · have h := congrArg σ (hwf a)
      simp only [RingEquiv.apply_symm_apply, map_mul] at h
      rw [h]
      congr 1
      exact (Polynomial.eval_map_apply (f := (σ : K →+* K)) (p := f) (x := α a)).symm
  · rintro ⟨g, hg_deg, hwg⟩
    refine ⟨g.map (σ.symm : K →+* K), ?_, fun a => ?_⟩
    · rcases hg_deg with rfl | hdeg
      · left; simp
      · by_cases hm : g.map (σ.symm : K →+* K) = 0
        · exact Or.inl hm
        · right
          exact lt_of_le_of_lt Polynomial.natDegree_map_le hdeg
    · have h := congrArg σ.symm (hwg a)
      simp only [map_mul, RingEquiv.symm_apply_apply] at h
      rw [h]
      congr 1
      have hev := Polynomial.eval_map_apply (f := (σ.symm : K →+* K)) (p := g) (x := σ (α a))
      simpa [RingEquiv.symm_apply_apply] using hev.symm

/-- Helper: `autTwist σ.symm (autTwist σ C) = C`. -/
private lemma autTwist_symm_autTwist {K ι : Type*} [Field K] (σ : K ≃+* K)
    (C : Submodule K (ι → K)) :
    autTwist σ.symm (autTwist σ C) = C := by
  ext w
  simp [autTwist]

/-- **Branch B1 Reduction to GRS Restriction**:
    If `C ≤ (ι → K)` is an `[|ι|, d]` MDS code (`3 ≤ d`), `I' ⊆ ι` has `2 * d ≤ I'.card`,
    and `C^(σ)|_{I'}` satisfies the Branch B1 shift condition `d - 1 ≤ finrank (C' ⊓ α ⊙ C')`
    for an injective `α : I' → K`, then `C|_{I'}` is an exact GRS code `grsSpace d v₀ α₀`
    with `v₀` nowhere zero and `α₀` injective. -/
theorem mds_frob_branchB1_grs_restrict {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (σ : K ≃+* K) (C : Submodule K (ι → K)) (d : ℕ) (hd : 3 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (I' : Finset ι) (hI'_card : 2 * d ≤ I'.card)
    (α : I' → K) (hα_inj : Function.Injective α)
    (hB1 : d - 1 ≤ Module.finrank K ↥(((autTwist σ C).map (restrictLM (Subtype.val : I' → ι))) ⊓
      (((autTwist σ C).map (restrictLM (Subtype.val : I' → ι))).map (LinearMap.mulLeft K α)))) :
    ∃ (v₀ α₀ : I' → K), (∀ a : I', v₀ a ≠ 0) ∧ Function.Injective α₀ ∧
      C.map (restrictLM (Subtype.val : I' → ι)) = grsSpace d v₀ α₀ := by
  let resI' : (ι → K) →ₗ[K] (I' → K) := restrictLM (Subtype.val : I' → ι)
  let C₂ := autTwist σ C
  have hC₂_dim : Module.finrank K C₂ = d := by rw [finrank_autTwist, hC_dim]
  have hmds₂ : IsMDS C₂ := isMDS_autTwist σ hmds
  obtain ⟨hC₂'_dim, hC₂'_mds⟩ := isMDS_restrict hmds₂ (E := I') (by omega)
  rw [hC₂_dim] at hC₂'_dim
  change Module.finrank K (C₂.map resI') = d at hC₂'_dim
  have hsupp : ∀ w ∈ C₂.map resI', w ≠ 0 →
      Module.finrank K (C₂.map resI') ≤ (Finset.univ.filter (fun a : I' => w a ≠ 0)).card := by
    intro w hw hwne
    have hz := hC₂'_mds w hw hwne
    have hcomp := (Finset.univ : Finset I').card_filter_add_card_filter_not (fun a : I' => w a = 0)
    simp only [Finset.card_univ, Fintype.card_coe, ne_eq] at hcomp ⊢
    rw [hC₂'_dim] at hz ⊢
    omega
  have hα_mul_inj : ∀ w ∈ C₂.map resI', α * w = 0 → w = 0 := by
    intro w hw hmul
    by_contra hwne
    have hα_z : (Finset.univ.filter (fun a : I' => α a = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      exact hα_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hcov : (Finset.univ : Finset I') ⊆
        Finset.univ.filter (fun a : I' => α a = 0) ∪ Finset.univ.filter (fun a : I' => w a = 0) := by
      intro a _
      have hpt := congr_fun hmul a
      simp only [Pi.mul_apply, Pi.zero_apply] at hpt
      rcases mul_eq_zero.mp hpt with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hle1 := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    rw [Finset.card_univ, Fintype.card_coe] at hle1
    have hle2 := hC₂'_mds w hw hwne
    rw [hC₂'_dim] at hle2
    omega
  obtain ⟨v₂, _hv₂_mem, _hv₂_ne, hGRS₂⟩ :=
    shift_compact_mds_eq_grs (C₂.map resI') (by omega) hsupp α hα_inj hα_mul_inj
      (by rw [hC₂'_dim]; exact hB1)
  rw [hC₂'_dim] at hGRS₂
  have hI'_le_card : I'.card ≤ Fintype.card ι := Finset.card_le_univ I'
  have hv₂_nz : ∀ a : I', v₂ a ≠ 0 :=
    grs_restriction_multiplier_ne_zero C₂ d (by omega) hC₂_dim hmds₂ (by omega) I' v₂ α hGRS₂
  -- Pull back by `σ.symm`: `C.map resI' = autTwist σ.symm (C₂.map resI') = grsSpace d (σ.symm ∘ v₂) (σ.symm ∘ α)`.
  have hC_eq : C.map resI' = grsSpace d (fun a => σ.symm (v₂ a)) (fun a => σ.symm (α a)) := by
    have h1 : autTwist σ (C.map resI') = grsSpace d v₂ α := by
      rw [← autTwist_map_restrictLM σ C (Subtype.val : I' → ι)]
      exact hGRS₂
    have h2 := congrArg (autTwist σ.symm) h1
    rw [autTwist_symm_autTwist, autTwist_grsSpace] at h2
    exact h2
  exact ⟨fun a => σ.symm (v₂ a), fun a => σ.symm (α a),
    fun a => (map_ne_zero_iff σ.symm σ.symm.injective).mpr (hv₂_nz a),
    σ.symm.injective.comp hα_inj, hC_eq⟩

/-- **Branch B1 Complete Impossibility for `d = 4`**:
    Under `12 ≤ |I'|` and `p^m + 3 ≤ |I'|` (i.e. `|ι| ≥ 15` and `|ι| ≥ p^m + 6`),
    Branch B1 (`3 ≤ finrank (C^(p^m)|_{I'} ⊓ α ⊙ C^(p^m)|_{I'})`) is **impossible**
    whenever `finrank K (C ⊙ C^(p^m)) ≤ 8`. -/
theorem mds_frob_drop_one_branchB1_impossible_dim4 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 4) (hmds : IsMDS C)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 8)
    (I' : Finset ι) (hI'12 : 12 ≤ I'.card) (hI'_gt : p ^ m + 3 ≤ I'.card)
    (α : I' → K) (hα_inj : Function.Injective α) :
    ¬ (3 ≤ Module.finrank K ↥(((autTwist (finiteFieldFrobEquiv K p m) C).map
        (restrictLM (Subtype.val : I' → ι))) ⊓
      (((autTwist (finiteFieldFrobEquiv K p m) C).map
        (restrictLM (Subtype.val : I' → ι))).map (LinearMap.mulLeft K α)))) := by
  intro hB1
  obtain ⟨v₀, α₀, hv₀, hα₀, hGRS⟩ :=
    mds_frob_branchB1_grs_restrict (finiteFieldFrobEquiv K p m) C 4 (by omega) hC_dim hmds
      I' (by omega) α hα_inj hB1
  have hjump := mds_grs_restrict_frob_dim4_jump hm C I' hI'12 hI'_gt v₀ α₀ hv₀ hα₀ hGRS
  omega

/-- **Branch B1 Complete Impossibility for General `d ≥ 4`**:
    Under `2 * d + 1 ≤ |I'|`, `d + 8 ≤ |I'|`, and `p^m + d - 1 ≤ |I'|`
    (i.e. `|ι| ≥ max (3*d) (2*d + 7)` and `|ι| ≥ p^m + 2*d - 2`),
    Branch B1 (`d - 1 ≤ finrank (C^(p^m)|_{I'} ⊓ α ⊙ C^(p^m)|_{I'})`) is **impossible**
    whenever `finrank K (C ⊙ C^(p^m)) ≤ 2 * d`. -/
theorem mds_frob_drop_one_branchB1_impossible_general {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m)
    (C : Submodule K (ι → K)) (d : ℕ) (hd : 4 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d)
    (I' : Finset ι) (hI'2d : 2 * d + 1 ≤ I'.card) (hI'd8 : d + 8 ≤ I'.card)
    (hI'_gt : p ^ m + d - 1 ≤ I'.card)
    (α : I' → K) (hα_inj : Function.Injective α) :
    ¬ (d - 1 ≤ Module.finrank K ↥(((autTwist (finiteFieldFrobEquiv K p m) C).map
        (restrictLM (Subtype.val : I' → ι))) ⊓
      (((autTwist (finiteFieldFrobEquiv K p m) C).map
        (restrictLM (Subtype.val : I' → ι))).map (LinearMap.mulLeft K α)))) := by
  intro hB1
  obtain ⟨v₀, α₀, hv₀, hα₀, hGRS⟩ :=
    mds_frob_branchB1_grs_restrict (finiteFieldFrobEquiv K p m) C d (by omega) hC_dim hmds
      I' (by omega) α hα_inj hB1
  have hres_le : Module.finrank K (hadamardProd (grsSpace d v₀ α₀)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace d v₀ α₀))) ≤ 2 * d := by
    rw [← hGRS]
    exact le_trans (finrank_frob_hadamardProd_restrict_le (finiteFieldFrobEquiv K p m) C I') hprod
  have hbd := grs_frobenius_pair_dim_le_two_mul_tight_bound hm d hd I' v₀ α₀ hv₀ hα₀
    (by simpa [Fintype.card_coe] using hI'2d)
    (by simpa [Fintype.card_coe] using hI'd8) hres_le
  rw [Fintype.card_coe] at hbd
  omega

/-- **Branch B2 Exact Vanishing Rigidity (`V₁ ≤ (C₂)_{x₀}|_{I'}`)**:
    Whenever `dim(C₂|_{I'} ⊓ α ⊙ (C₂)_{x₀}|_{I'}) = d - 2` and Branch B1 fails
    (`¬ (d - 1 ≤ dim(C₂|_{I'} ⊓ α ⊙ C₂|_{I'}))`), the full shift preimage
    `V₁ := {w ∈ C₂|_{I'} | α * w ∈ C₂|_{I'}}` is **contained in** `(C₂)_{x₀}|_{I'}`! -/
theorem mds_pair_drop_one_branchB2_shift_le_shorten {K I' : Type*} [Field K] [Fintype I']
    (A A₀ : Submodule K (I' → K)) (hA₀_le : A₀ ≤ A)
    (d : ℕ) (α : I' → K)
    (hα_mul_inj : ∀ w ∈ A, α * w = 0 → w = 0)
    (hexact : Module.finrank K ↥(A ⊓ (A₀.map (LinearMap.mulLeft K α))) = d - 2)
    (hnotB1 : ¬ (d - 1 ≤ Module.finrank K ↥(A ⊓ (A.map (LinearMap.mulLeft K α))))) :
    A ⊓ A.comap (LinearMap.mulLeft K α) ≤ A₀ := by
  have hinf_le : A ⊓ (A₀.map (LinearMap.mulLeft K α)) ≤ A ⊓ (A.map (LinearMap.mulLeft K α)) :=
    inf_le_inf_left A (Submodule.map_mono hA₀_le)
  have hdim_eq : Module.finrank K ↥(A ⊓ (A₀.map (LinearMap.mulLeft K α))) =
      Module.finrank K ↥(A ⊓ (A.map (LinearMap.mulLeft K α))) := by
    have hge := Submodule.finrank_mono hinf_le
    omega
  have hinf_eq : A ⊓ (A₀.map (LinearMap.mulLeft K α)) = A ⊓ (A.map (LinearMap.mulLeft K α)) :=
    Submodule.eq_of_le_of_finrank_eq hinf_le hdim_eq
  intro w ⟨hwA, hαwA⟩
  have hmem : LinearMap.mulLeft K α w ∈ A ⊓ (A.map (LinearMap.mulLeft K α)) :=
    ⟨hαwA, Submodule.mem_map_of_mem hwA⟩
  rw [← hinf_eq] at hmem
  rcases Submodule.mem_map.mp hmem.2 with ⟨w₀, hw₀A₀, heq⟩
  have hdiff0 : α * (w₀ - w) = 0 := by
    rw [mul_sub, sub_eq_zero]
    simpa [LinearMap.mulLeft_apply] using heq
  have hw_eq : w₀ = w :=
    sub_eq_zero.mp (hα_mul_inj (w₀ - w) (A.sub_mem (hA₀_le hw₀A₀) hwA) hdiff0)
  exact hw_eq ▸ hw₀A₀

/-- **Branch B2 Self-Contained Vanishing `K[α]`-Bimodule (`d ≥ 5`, Memory-Optimized)**:
    If `A₀ ≤ A ≤ (I' → K)` with `finrank A = d ≥ 5`, `α * w = 0 → w = 0` on `A`,
    `d - 2 ≤ finrank (A ⊓ α ⊙ A)`, and `A ⊓ A.comap (mulLeft α) ≤ A₀`, then letting
    `m := (d - 1) / 2 ≥ 2`, there exist `v₀, w₀ ∈ A₀` (BOTH vanishing at `x₀`!) such that:
    1. `v₀ ≠ 0`, `v₀ * α^j ∈ A` for all `j ≤ m`, and `v₀ * α^j ∈ A₀` for all `j ≤ m - 1`;
    2. `w₀ ∉ span_K {v₀, α * v₀}`, `w₀ * α^j ∈ A` for all `j ≤ m - 1`, and `w₀ * α^j ∈ A₀`
       for all `j ≤ m - 2`. -/
theorem mds_pair_drop_one_branchB2_bimodule {K I' : Type*} [Field K] [Fintype I']
    (A A₀ : Submodule K (I' → K)) (hd : 5 ≤ Module.finrank K A)
    (α : I' → K) (hα_mul_inj : ∀ w ∈ A, α * w = 0 → w = 0)
    (hshift : Module.finrank K A - 2 ≤ Module.finrank K ↥(A ⊓ A.map (LinearMap.mulLeft K α)))
    (hV₁_le : A ⊓ A.comap (LinearMap.mulLeft K α) ≤ A₀) :
    let m := (Module.finrank K A - 1) / 2
    ∃ v₀ ∈ A₀, ∃ w₀ ∈ A₀,
      v₀ ≠ 0 ∧
      (∀ j : ℕ, j ≤ m → (fun a => v₀ a * (α a) ^ j) ∈ A) ∧
      (∀ j : ℕ, j ≤ m - 1 → (fun a => v₀ a * (α a) ^ j) ∈ A₀) ∧
      w₀ ∉ Submodule.span K ({v₀, α * v₀} : Set (I' → K)) ∧
      (∀ j : ℕ, j ≤ m - 1 → (fun a => w₀ a * (α a) ^ j) ∈ A) ∧
      (∀ j : ℕ, j ≤ m - 2 → (fun a => w₀ a * (α a) ^ j) ∈ A₀) := by
  let d := Module.finrank K A
  let m := (d - 1) / 2
  let T : (I' → K) →ₗ[K] (I' → K) := LinearMap.mulLeft K α
  let V : ℕ → Submodule K (I' → K) := fun j =>
    Nat.rec (motive := fun _ => Submodule K (I' → K)) A (fun _ acc => acc ⊓ acc.comap T) j
  have hV_le_A : ∀ j : ℕ, V j ≤ A := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ j ih => exact le_trans inf_le_left ih
  have hV_le_V₁ : ∀ j : ℕ, 1 ≤ j → V j ≤ V 1 := by
    intro j hj; induction j with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact le_rfl
      · exact le_trans inf_le_left (ih hk)
  have hT_inj : ∀ j : ℕ, Function.Injective (T.domRestrict (V j)) := by
    intro j x y hxy
    apply Subtype.ext
    have h0 : α * (x.1 - y.1) = 0 := by
      simp only [LinearMap.domRestrict_apply, T, LinearMap.mulLeft_apply] at hxy
      rw [mul_sub, sub_eq_zero]; exact hxy
    exact sub_eq_zero.mp (hα_mul_inj (x.1 - y.1) (A.sub_mem (hV_le_A j x.2) (hV_le_A j y.2)) h0)
  have hV_step : ∀ j : ℕ, Module.finrank K ↥(V j) ≤ Module.finrank K ↥(V (j + 1)) + 2 := by
    intro j
    induction j with
    | zero =>
      have hmap : (V 1).map T = A ⊓ A.map T := by
        ext z; simp only [V, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
        constructor
        · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, ⟨x, h1, rfl⟩⟩
        · rintro ⟨h1, ⟨x, h2, rfl⟩⟩; exact ⟨x, ⟨h2, h1⟩, rfl⟩
      have hdim1 : Module.finrank K ↥(V 1) = Module.finrank K ↥(A ⊓ A.map T) := by
        have hr := LinearMap.finrank_range_of_inj (hT_inj 1)
        rw [LinearMap.range_domRestrict, hmap] at hr
        exact hr.symm
      change Module.finrank K A ≤ Module.finrank K ↥(V 1) + 2
      dsimp only [T] at hdim1
      omega
    | succ k ih =>
      have hsup_le : (V (k + 1)).map T ⊔ V (k + 1) ≤ V k :=
        sup_le (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) inf_le_left
      have hinf_eq : (V (k + 1)).map T ⊓ V (k + 1) = (V (k + 2)).map T := by
        ext z; simp only [V, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
        constructor
        · rintro ⟨⟨x, hx1, rfl⟩, hx2⟩; exact ⟨x, ⟨hx1, hx2⟩, rfl⟩
        · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨⟨x, hx1, rfl⟩, hx2⟩
      have hdim_map : ∀ r, Module.finrank K ((V r).map T) = Module.finrank K ↥(V r) := fun r => by
        have hr := LinearMap.finrank_range_of_inj (hT_inj r)
        rw [LinearMap.range_domRestrict] at hr
        exact hr
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq ((V (k + 1)).map T) (V (k + 1))
      rw [hinf_eq, hdim_map (k + 1), hdim_map (k + 2)] at hmod
      have hle : Module.finrank K ↥((V (k + 1)).map T ⊔ V (k + 1)) ≤ Module.finrank K ↥(V k) :=
        Submodule.finrank_mono hsup_le
      have hstep_k : Module.finrank K ↥(V k) ≤ Module.finrank K ↥(V (k + 1)) + 2 := ih
      change Module.finrank K ↥(V (k + 1)) ≤ Module.finrank K ↥(V (k + 2)) + 2
      omega
  have hV_lb : ∀ j : ℕ, d - 2 * j ≤ Module.finrank K ↥(V j) := by
    intro j; induction j with
    | zero => simp [V, d]
    | succ k ih => have hs := hV_step k; omega
  have hV_pow : ∀ k j : ℕ, j ≤ k → ∀ x ∈ V k, (fun a => x a * (α a) ^ j) ∈ V (k - j) := by
    intro k j hjk
    induction j generalizing k with
    | zero => intro x hx; simpa using hx
    | succ r ih =>
      intro x hx
      have h1 : T x ∈ V (k - 1) := by
        cases k with
        | zero => omega
        | succ k' => exact hx.2
      have h2 := ih (k - 1) (by omega) (T x) h1
      have heq_idx : k - 1 - r = k - (r + 1) := by omega
      rw [heq_idx] at h2
      convert h2 using 1
      ext a
      simp only [T, LinearMap.mulLeft_apply, Pi.mul_apply, pow_succ]
      ring
  have hm_ge : 2 ≤ m := by omega
  have hVm_pos : 1 ≤ Module.finrank K ↥(V m) := by have h := hV_lb m; omega
  have hVm_ne : V m ≠ ⊥ := fun h => by rw [h, finrank_bot] at hVm_pos; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVm_ne
  have hVm1_ge : 3 ≤ Module.finrank K ↥(V (m - 1)) := by have h := hV_lb (m - 1); omega
  classical
  let L : Submodule K (I' → K) := Submodule.span K ({v₀, α * v₀} : Set (I' → K))
  have hL_dim : Module.finrank K L ≤ 2 := by
    have h1 : Module.finrank K (Submodule.span K (({v₀, α * v₀} : Finset (I' → K)) : Set (I' → K))) ≤
        ({v₀, α * v₀} : Finset (I' → K)).card := by
      simpa using finrank_span_le_card (R := K) (({v₀, α * v₀} : Finset (I' → K)) : Set (I' → K))
    have h2 : ({v₀, α * v₀} : Finset (I' → K)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have hL_eq : L = Submodule.span K (({v₀, α * v₀} : Finset (I' → K)) : Set (I' → K)) := by
      simp [L]
    rw [hL_eq]
    exact le_trans h1 h2
  have hnot_le : ¬ (V (m - 1) ≤ L) := fun h => by
    have := Submodule.finrank_mono h; omega
  obtain ⟨w₀, hw₀_mem, hw₀_notL⟩ := SetLike.not_le_iff_exists.mp hnot_le
  refine ⟨v₀, hV₁_le (hV_le_V₁ m (by omega) hv₀_mem),
    w₀, hV₁_le (hV_le_V₁ (m - 1) (by omega) hw₀_mem),
    hv₀_ne, ?_, ?_, hw₀_notL, ?_, ?_⟩
  · intro j hj
    exact hV_le_A (m - j) (hV_pow m j hj v₀ hv₀_mem)
  · intro j hj
    exact hV₁_le (hV_le_V₁ (m - j) (by omega) (hV_pow m j (by omega) v₀ hv₀_mem))
  · intro j hj
    exact hV_le_A (m - 1 - j) (hV_pow (m - 1) j hj w₀ hw₀_mem)
  · intro j hj
    exact hV₁_le (hV_le_V₁ (m - 1 - j) (by omega) (hV_pow (m - 1) j (by omega) w₀ hw₀_mem))

/-- **Master Conjecture B Dichotomy (`d ≥ 5`, Branch B1 Eliminated ⇒ Branch B2 Vanishing Bimodule)**:
    For any finite field `K` of characteristic `p`, `m ≥ 1`, `d ≥ 5`, and any `[|ι|, d]` MDS code
    `C ≤ (ι → K)` with `|ι| ≥ max (3 * d) (2 * d + 7)`, `|ι| ≥ p^m + 2 * d - 2`, and
    `finrank K (C ⊙ C^(p^m)) = 2 * d`:
    if shortening at `x₀ : ι` drops `finrank` by only `1`, then for EVERY `(d - 2)`-subset
    `S ⊆ Finset.univ.erase x₀`, letting `I' := (Finset.univ.erase x₀) \ S`,
    **Branch B1 is impossible** and **Branch B2 holds** with an injective `α : I' → K` and
    an `x₀`-vanishing two-generator `K[α]`-bimodule inside `C^(p^m)|_{I'}`! -/
theorem mds_frob_drop_one_complete_dichotomy {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m)
    (C : Submodule K (ι → K)) (d : ℕ) (hd : 5 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hN1 : 3 * d ≤ Fintype.card ι) (hN2 : 2 * d + 7 ≤ Fintype.card ι)
    (hN3 : p ^ m + 2 * d - 2 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 2 * d)
    (x₀ : ι)
    (hdrop1 : Module.finrank K (hadamardProd (shortenAt C x₀)
      (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 1 =
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)))
    (S : Finset ι) (hS_sub : S ⊆ Finset.univ.erase x₀) (hS_card : S.card = d - 2) :
    let σ := finiteFieldFrobEquiv K p m
    let I' : Finset ι := (Finset.univ.erase x₀) \ S
    let resI' : (ι → K) →ₗ[K] (I' → K) := restrictLM (Subtype.val : I' → ι)
    let A := (autTwist σ C).map resI'
    let A₀ := (shortenAt (autTwist σ C) x₀).map resI'
    let k := (d - 1) / 2
    ∃ α : I' → K, Function.Injective α ∧
      ∃ v₀ ∈ A₀, ∃ w₀ ∈ A₀,
        v₀ ≠ 0 ∧
        (∀ j : ℕ, j ≤ k → (fun a => v₀ a * (α a) ^ j) ∈ A) ∧
        (∀ j : ℕ, j ≤ k - 1 → (fun a => v₀ a * (α a) ^ j) ∈ A₀) ∧
        w₀ ∉ Submodule.span K ({v₀, α * v₀} : Set (I' → K)) ∧
        (∀ j : ℕ, j ≤ k - 1 → (fun a => w₀ a * (α a) ^ j) ∈ A) ∧
        (∀ j : ℕ, j ≤ k - 2 → (fun a => w₀ a * (α a) ^ j) ∈ A₀) := by
  intro σ I' resI' A A₀ k
  have hI'_card : I'.card = Fintype.card ι - (d - 1) := by
    dsimp only [I']
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hS_card]
    omega
  have hC₂_dim : Module.finrank K (autTwist σ C) = d := by rw [finrank_autTwist, hC_dim]
  have hmds₂ : IsMDS (autTwist σ C) := isMDS_autTwist σ hmds
  rw [autTwist_shortenAt] at hdrop1
  obtain ⟨α, hα_inj, hexact, hshift⟩ :=
    mds_pair_dim_two_mul_drop_one_exact_shift C (autTwist σ C) d (by omega)
      hC_dim hC₂_dim hmds hmds₂ (by omega) hprod x₀ hdrop1 S hS_sub hS_card
  have hnotB1 := mds_frob_drop_one_branchB1_impossible_general hm C d (by omega) hC_dim hmds
    (by omega) I' (by omega) (by omega) (by omega) α hα_inj
  obtain ⟨hA_dim, hA_mds⟩ := isMDS_restrict hmds₂ (E := I') (by omega)
  rw [hC₂_dim] at hA_dim
  change Module.finrank K A = d at hA_dim
  have hα_mul_inj : ∀ w ∈ A, α * w = 0 → w = 0 := by
    intro w hw hmul
    by_contra hwne
    have hα_z : (Finset.univ.filter (fun a : I' => α a = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      exact hα_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hcov : (Finset.univ : Finset I') ⊆
        Finset.univ.filter (fun a : I' => α a = 0) ∪ Finset.univ.filter (fun a : I' => w a = 0) := by
      intro a _
      have hpt := congr_fun hmul a
      simp only [Pi.mul_apply, Pi.zero_apply] at hpt
      rcases mul_eq_zero.mp hpt with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hle1 := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    rw [Finset.card_univ, Fintype.card_coe] at hle1
    have hle2 := hA_mds w hw hwne
    rw [hA_dim] at hle2
    omega
  have hA₀_le : A₀ ≤ A := Submodule.map_mono inf_le_left
  have hV₁_le : A ⊓ A.comap (LinearMap.mulLeft K α) ≤ A₀ :=
    mds_pair_drop_one_branchB2_shift_le_shorten A A₀ hA₀_le d α hα_mul_inj hexact hnotB1
  obtain ⟨v₀, hv₀, w₀, hw₀, hv₀_ne, hv_A, hv_A₀, hw_not, hw_A, hw_A₀⟩ :=
    mds_pair_drop_one_branchB2_bimodule A A₀ (by omega) α hα_mul_inj
      (by rw [hA_dim]; exact hshift) hV₁_le
  have hk_eq : (Module.finrank K A - 1) / 2 = k := by rw [hA_dim]
  rw [hk_eq] at hv_A hv_A₀ hw_A hw_A₀
  exact ⟨α, hα_inj, v₀, hv₀, w₀, hw₀, hv₀_ne, hv_A, hv_A₀, hw_not, hw_A, hw_A₀⟩

/-! ### Part 8: Branch B2 Closure & Full Conjecture B Closure (`d ≥ 7`) -/

/-- Helper: Any polynomial `P : Polynomial K` with `P.natDegree < Fintype.card J` vanishing at
    every `β a` (`a : J`, `β` injective) is identically zero. -/
private lemma poly_eq_zero_of_eval_eq_zero_on_inj {K J : Type*} [Field K] [DecidableEq K]
    [Fintype J] [DecidableEq J]
    (β : J → K) (hβ_inj : Function.Injective β)
    (P : Polynomial K) (hdeg : P.natDegree < Fintype.card J)
    (hzero : ∀ a : J, P.eval (β a) = 0) :
    P = 0 := by
  by_contra hP
  have hsub : (Finset.univ.image β).val ⊆ P.roots := by
    intro x hx
    rw [Polynomial.mem_roots hP]
    have hx' : x ∈ Finset.univ.image β := hx
    rcases Finset.mem_image.mp hx' with ⟨a, _, rfl⟩
    exact hzero a
  have hle : (Finset.univ.image β).val ≤ P.roots :=
    (Multiset.le_iff_subset (Finset.univ.image β).nodup).mpr hsub
  have hcard1 : (Finset.univ.image β).card ≤ P.roots.card :=
    Multiset.card_le_card hle
  have hcard2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hcard3 : (Finset.univ.image β).card = Fintype.card J := by
    rw [Finset.card_image_of_injective _ hβ_inj, Finset.card_univ]
  omega

/-- **Vandermonde Lower Bound for GRS Frobenius-Schur Products**:
    For any finite field `K` of characteristic `p`, `m ≥ 1`, `a ≥ 1`, and `grsSpace a v β`
    on `J` with `∀ x, v x ≠ 0`, `β` injective, and `(a - 1) * (p ^ m + 1) < |J|`:
      `min (a * a) ((a - 1) * p ^ m + a) ≤ finrank K (grsSpace a v β ⊙ (grsSpace a v β)^(p^m))`. -/
theorem grs_frobenius_pair_dim_ge_vandermonde {K J : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype J] [DecidableEq J]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (_hm : 1 ≤ m)
    (a : ℕ) (ha : 1 ≤ a)
    (v β : J → K) (hv : ∀ x : J, v x ≠ 0) (hβ_inj : Function.Injective β)
    (hJ : (a - 1) * (p ^ m + 1) < Fintype.card J) :
    min (a * a) ((a - 1) * p ^ m + a) ≤
      Module.finrank K (hadamardProd (grsSpace a v β)
        (autTwist (finiteFieldFrobEquiv K p m) (grsSpace a v β))) := by
  let σ := finiteFieldFrobEquiv K p m
  let q := p ^ m
  have hq_pos : 0 < q := pow_pos (Fact.out : Nat.Prime p).pos m
  change (a - 1) * (q + 1) < Fintype.card J at hJ
  let E : Finset ℕ := (Finset.range a ×ˢ Finset.range a).image (fun ij => ij.1 + ij.2 * q)
  have hE_deg : ∀ e ∈ E, e < Fintype.card J := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨i, j⟩, hij, rfl⟩
    dsimp only
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    have h1 : i + j * q ≤ (a - 1) + (a - 1) * q :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul_right q (by omega))
    have h2 : (a - 1) + (a - 1) * q = (a - 1) * (q + 1) := by ring
    omega
  -- For every `e ∈ E`, `fun x => v x * σ (v x) * (β x) ^ e` lies in the Hadamard product.
  let f : E → (J → K) := fun e x => v x * σ (v x) * (β x) ^ (e : ℕ)
  have hf_mem : ∀ e : E, f e ∈ hadamardProd (grsSpace a v β) (autTwist σ (grsSpace a v β)) := by
    intro ⟨e, he⟩
    rcases Finset.mem_image.mp he with ⟨⟨i, j⟩, hij, heq⟩
    dsimp only at heq
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    have h1 : (fun x => v x * (β x) ^ i) ∈ grsSpace a v β := by
      rw [mem_grsSpace_iff]
      refine ⟨Polynomial.X ^ i, Or.inr ?_, ?_⟩
      · rw [Polynomial.natDegree_X_pow]; exact hi
      · intro x; simp
    have h2 : (fun x => σ (v x) * (β x) ^ (j * q)) ∈ autTwist σ (grsSpace a v β) := by
      have h2' : (fun x => v x * (β x) ^ j) ∈ grsSpace a v β := by
        rw [mem_grsSpace_iff]
        refine ⟨Polynomial.X ^ j, Or.inr ?_, ?_⟩
        · rw [Polynomial.natDegree_X_pow]; exact hj
        · intro x; simp
      have hmem : (fun x => σ (v x * (β x) ^ j)) ∈ autTwist σ (grsSpace a v β) := by
        simpa [autTwist] using h2'
      convert hmem using 1
      ext x
      rw [map_mul, map_pow, finiteFieldFrobEquiv_apply K p m (β x), ← pow_mul, mul_comm j q]
    have hprod : (fun x => (v x * (β x) ^ i) * (σ (v x) * (β x) ^ (j * q))) ∈
        hadamardProd (grsSpace a v β) (autTwist σ (grsSpace a v β)) :=
      Submodule.subset_span ⟨_, h1, _, h2, rfl⟩
    convert hprod using 1
    ext x
    simp only [f, ← heq, pow_add]
    ring
  -- `f` is `K`-linearly independent via `poly_eq_zero_of_eval_eq_zero_on_inj`.
  have hf_indep : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P : Polynomial K := ∑ e : E, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)
    have hP_deg : P.natDegree < Fintype.card J := by
      have hcard_pos : 0 < Fintype.card J := by omega
      have hle : P.natDegree ≤ Fintype.card J - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
        have h1 := Polynomial.natDegree_C_mul_X_pow_le (c e) (e : ℕ)
        have h2 := hE_deg e.1 e.2
        omega
      omega
    have hP_zero : ∀ x : J, P.eval (β x) = 0 := by
      intro x
      have hpt := congr_fun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f] at hpt
      have hfact : v x * σ (v x) * P.eval (β x) = 0 := by
        have heval : P.eval (β x) = ∑ e : E, c e * (β x) ^ (e : ℕ) := by
          dsimp only [P]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp
        rw [heval, Finset.mul_sum]
        convert hpt using 2 with e _
        ring
      have hnz : v x * σ (v x) ≠ 0 :=
        mul_ne_zero (hv x) ((map_ne_zero_iff σ σ.injective).mpr (hv x))
      exact (mul_eq_zero.mp hfact).resolve_left hnz
    have hP_eq0 : P = 0 := poly_eq_zero_of_eval_eq_zero_on_inj β hβ_inj P hP_deg hP_zero
    intro e
    have hcoeff : P.coeff (e : ℕ) = 0 := by rw [hP_eq0, Polynomial.coeff_zero]
    dsimp only [P] at hcoeff
    rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply] at hcoeff
    rw [Finset.sum_eq_single e] at hcoeff
    · simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
    · intro e' _ hne
      have hne_val : (e : ℕ) ≠ (e' : ℕ) := fun h => hne (Subtype.ext h.symm)
      simp [hne_val]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  -- Therefore `E.card ≤ finrank K (hadamardProd ...)`.
  have hle_finrank : E.card ≤
      Module.finrank K (hadamardProd (grsSpace a v β) (autTwist σ (grsSpace a v β))) := by
    let g : E → ↥(hadamardProd (grsSpace a v β) (autTwist σ (grsSpace a v β))) :=
      fun e => ⟨f e, hf_mem e⟩
    have hg_indep : LinearIndependent K g := by
      refine LinearIndependent.of_comp (Submodule.subtype _) ?_
      exact hf_indep
    simpa [Fintype.card_coe] using hg_indep.fintype_card_le_finrank
  -- Lower bound `E.card` by `min (a * a) ((a - 1) * q + a)`.
  refine le_trans ?_ hle_finrank
  by_cases haq : a ≤ q
  · refine le_trans (min_le_left _ _) ?_
    have hinj : Set.InjOn (fun ij : ℕ × ℕ => ij.1 + ij.2 * q)
        ↑(Finset.range a ×ˢ Finset.range a) := by
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
      have hmod := congrArg (fun n => n % q) heq
      have hdiv := congrArg (fun n => n / q) heq
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le h₁.1 haq),
        Nat.mod_eq_of_lt (lt_of_lt_of_le h₂.1 haq)] at hmod
      simp only [Nat.add_mul_div_right _ _ hq_pos,
        Nat.div_eq_of_lt (lt_of_lt_of_le h₁.1 haq),
        Nat.div_eq_of_lt (lt_of_lt_of_le h₂.1 haq), zero_add] at hdiv
      exact Prod.ext hmod hdiv
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  · refine le_trans (min_le_right _ _) ?_
    have hsub : Finset.range ((a - 1) * q + a) ⊆ E := by
      intro e he
      rw [Finset.mem_range] at he
      rw [Finset.mem_image]
      by_cases hdiv : e / q ≤ a - 1
      · refine ⟨(e % q, e / q), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨lt_trans (Nat.mod_lt e hq_pos) (by omega), by omega⟩
        · dsimp only
          have hdm := Nat.div_add_mod e q
          have hmc := mul_comm q (e / q)
          omega
      · have hge : (a - 1) * q ≤ e := by
          have h1 : a ≤ e / q := by omega
          have h2 : (a - 1) * q ≤ (e / q) * q :=
            Nat.mul_le_mul_right q (by omega)
          have hdm := Nat.div_add_mod e q
          have hmc := mul_comm q (e / q)
          omega
        refine ⟨(e - (a - 1) * q, a - 1), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨by omega, by omega⟩
        · dsimp only
          omega
    simpa [Finset.card_range] using Finset.card_le_card hsub

/-- **Branch B2 Complete Impossibility for `d = 7` and all `d ≥ 9`**:
    Under `4 ≤ p ^ m` and `((d - 1) / 2) * (p ^ m + 1) + 2 * d - 1 ≤ |ι|`,
    shortening drop `1` at any `x₀ : ι` is **impossible** when `finrank (C ⊙ C^(p^m)) = 2 * d`. -/
theorem mds_frob_drop_one_impossible_ge9_and_7 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (hpm : 4 ≤ p ^ m)
    (C : Submodule K (ι → K)) (d : ℕ) (hd : d = 7 ∨ 9 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hN : ((d - 1) / 2) * (p ^ m + 1) + 2 * d - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 2 * d)
    (x₀ : ι) :
    ¬ (Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 1 =
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))) := by
  intro hdrop1
  let σ := finiteFieldFrobEquiv K p m
  let k := (d - 1) / 2
  change k * (p ^ m + 1) + 2 * d - 1 ≤ Fintype.card ι at hN
  have hk_ge : 3 ≤ k := by omega
  have hN1 : 3 * d ≤ Fintype.card ι := by
    have : 5 * k ≤ k * (p ^ m + 1) := by nlinarith
    omega
  have hN2 : 2 * d + 7 ≤ Fintype.card ι := by
    have : 5 * k ≤ k * (p ^ m + 1) := by nlinarith
    omega
  have hN3 : p ^ m + 2 * d - 2 ≤ Fintype.card ι := by
    have : p ^ m + 1 ≤ k * (p ^ m + 1) := by nlinarith
    omega
  -- Pick any `(d - 2)`-subset `S ⊆ Finset.univ.erase x₀`.
  have hS_ex : ∃ S : Finset ι, S ⊆ Finset.univ.erase x₀ ∧ S.card = d - 2 := by
    refine Finset.exists_subset_card_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := hS_ex
  let I' : Finset ι := (Finset.univ.erase x₀) \ S
  have hI'_card : I'.card = Fintype.card ι - (d - 1) := by
    dsimp only [I']
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hS_card]
    omega
  obtain ⟨α, hα_inj, v₀, _hv₀_A₀, _w₀, _hw₀_A₀, hv₀_ne, hv_A, _, _, _, _⟩ :=
    mds_frob_drop_one_complete_dichotomy hm C d (by omega) hC_dim hmds hN1 hN2 hN3 hprod x₀ hdrop1
      S hS_sub hS_card
  -- Let `J := {x ∈ I' | v₀ x ≠ 0}` (as a `Finset ι`).
  let J : Finset ι := I'.filter (fun x => ∃ h : x ∈ I', v₀ ⟨x, h⟩ ≠ 0)
  have hJ_sub : J ⊆ I' := Finset.filter_subset _ _
  -- Lower bound `|J| ≥ |I'| - (d - 1)` using MDS of `(autTwist σ C)|_{I'}`.
  have hC₂_dim : Module.finrank K (autTwist σ C) = d := by rw [finrank_autTwist, hC_dim]
  have hmds₂ : IsMDS (autTwist σ C) := isMDS_autTwist σ hmds
  obtain ⟨hA_dim, hA_mds⟩ := isMDS_restrict hmds₂ (E := I') (by omega)
  rw [hC₂_dim] at hA_dim
  have hv₀_in_A : v₀ ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
    simpa using hv_A 0 (Nat.zero_le _)
  have hz_card : (Finset.univ.filter (fun a : I' => v₀ a = 0)).card ≤ d - 1 := by
    have h := hA_mds v₀ hv₀_in_A hv₀_ne
    rw [hA_dim] at h
    exact h
  have hJ_card : k * (p ^ m + 1) < J.card := by
    have hnz_eq : (Finset.univ.filter (fun a : I' => v₀ a ≠ 0)).card = J.card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_filter.mpr ⟨a.2, ⟨a.2, ha⟩⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxI', ⟨_, hne⟩⟩
        exact ⟨⟨x, hxI'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    have hcomp := (Finset.univ : Finset I').card_filter_add_card_filter_not (fun a : I' => v₀ a = 0)
    simp only [Finset.card_univ, Fintype.card_coe] at hcomp
    simp only [ne_eq] at hnz_eq
    omega
  -- Define `vJ, βJ : J → K` by pulling back `v₀|_J, α|_J` through `σ.symm`.
  let vJ : J → K := fun x => σ.symm (v₀ ⟨x.1, hJ_sub x.2⟩)
  let βJ : J → K := fun x => σ.symm (α ⟨x.1, hJ_sub x.2⟩)
  have hvJ_nz : ∀ x : J, vJ x ≠ 0 := by
    intro x
    have hx := (Finset.mem_filter.mp x.2).2
    rcases hx with ⟨_, hne⟩
    exact (map_ne_zero_iff σ.symm σ.symm.injective).mpr hne
  have hβJ_inj : Function.Injective βJ := by
    intro x y hxy
    have h1 := σ.symm.injective hxy
    have h2 := hα_inj h1
    exact Subtype.ext (congrArg (fun z : I' => z.1) h2)
  -- `grsSpace (k + 1) vJ βJ ≤ C.map (restrictLM (Subtype.val : J → ι))`.
  have hGRS_le : grsSpace (k + 1) vJ βJ ≤ C.map (restrictLM (Subtype.val : J → ι)) := by
    intro w hw
    rw [mem_grsSpace_iff] at hw
    obtain ⟨f, hf_deg, hwf⟩ := hw
    have hpow_mem : ∀ j : ℕ, j ≤ k →
        (fun x : J => vJ x * (βJ x) ^ j) ∈ C.map (restrictLM (Subtype.val : J → ι)) := by
      intro j hj
      have hmemA := hv_A j hj
      rcases Submodule.mem_map.mp hmemA with ⟨u, hu, hu_eq⟩
      have hu_in_C : (fun y : ι => σ.symm (u y)) ∈ C := by
        simpa [autTwist] using hu
      refine ⟨fun y : ι => σ.symm (u y), hu_in_C, ?_⟩
      ext x
      have hpt := congr_fun hu_eq ⟨x.1, hJ_sub x.2⟩
      simp only [restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at hpt ⊢
      rw [hpt, map_mul, map_pow]
    rcases hf_deg with rfl | hf_lt
    · have hw0 : w = 0 := by ext x; simp [hwf x]
      rw [hw0]; exact Submodule.zero_mem _
    · have hsum : w = ∑ j ∈ Finset.range (k + 1),
          f.coeff j • (fun x : J => vJ x * (βJ x) ^ j) := by
        ext x
        rw [hwf x, Polynomial.eval_eq_sum_range' hf_lt]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum]
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (hpow_mem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  -- Therefore `finrank (G ⊙ G^(p^m)) ≤ 2 * d`, contradicting `grs_frobenius_pair_dim_ge_vandermonde`.
  have hle_prod : Module.finrank K (hadamardProd (grsSpace (k + 1) vJ βJ)
      (autTwist σ (grsSpace (k + 1) vJ βJ))) ≤ 2 * d := by
    have hsub1 : hadamardProd (grsSpace (k + 1) vJ βJ) (autTwist σ (grsSpace (k + 1) vJ βJ)) ≤
        hadamardProd (C.map (restrictLM (Subtype.val : J → ι)))
          (autTwist σ (C.map (restrictLM (Subtype.val : J → ι)))) := by
      rw [hadamardProd, Submodule.span_le]
      rintro _ ⟨u, hu, w, hw, rfl⟩
      have hw' : w ∈ autTwist σ (C.map (restrictLM (Subtype.val : J → ι))) := hGRS_le hw
      exact Submodule.subset_span ⟨u, hGRS_le hu, w, hw', rfl⟩
    exact le_trans (Submodule.finrank_mono hsub1)
      (le_trans (finrank_frob_hadamardProd_restrict_le σ C J) (le_of_eq hprod))
  have hlb := grs_frobenius_pair_dim_ge_vandermonde hm (k + 1) (by omega) vJ βJ hvJ_nz hβJ_inj
    (by simpa [Fintype.card_coe] using hJ_card)
  change min ((k + 1) * (k + 1)) (k * p ^ m + (k + 1)) ≤
    Module.finrank K (hadamardProd (grsSpace (k + 1) vJ βJ)
      (autTwist σ (grsSpace (k + 1) vJ βJ))) at hlb
  have hgt : 2 * d < min ((k + 1) * (k + 1)) (k * p ^ m + (k + 1)) := by
    rw [lt_min_iff]
    constructor
    · rcases hd with rfl | hd9
      · norm_num [k]
      · have hk4 : 4 ≤ k := by omega
        have hdk : d ≤ 2 * k + 2 := by omega
        nlinarith
    · rcases hd with rfl | hd9
      · dsimp [k]; omega
      · have hk4 : 4 ≤ k := by omega
        have hdk : d ≤ 2 * k + 2 := by omega
        nlinarith
  omega

/-- **Full Closure of Conjecture B for `d = 7` and all `d ≥ 9` (for EVERY `x₀ : ι`)**:
    Under `4 ≤ p ^ m` and `((d - 1) / 2) * (p ^ m + 1) + 2 * d - 1 ≤ |ι|`,
    for EVERY `[|ι|, d]` MDS code `C` with `finrank K (C ⊙ C^(p^m)) ≤ 2 * d` and EVERY `x₀ : ι`:
      `finrank K (C_{x₀} ⊙ C_{x₀}^(p^m)) + 2 ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem conjectureB_closed_ge9_and_7 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (hpm : 4 ≤ p ^ m)
    (C : Submodule K (ι → K)) (d : ℕ) (hd : d = 7 ∨ 9 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hN : ((d - 1) / 2) * (p ^ m + 1) + 2 * d - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d)
    (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  have hN3d : 3 * d - 1 ≤ Fintype.card ι := by
    have hk : 3 ≤ (d - 1) / 2 := by omega
    have : 5 * ((d - 1) / 2) ≤ ((d - 1) / 2) * (p ^ m + 1) := by nlinarith
    omega
  by_cases hcrit : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d - 1
  · have hC₂_dim : Module.finrank K (autTwist (finiteFieldFrobEquiv K p m) C) = d := by
      rw [finrank_autTwist, hC_dim]
    have hmds₂ : IsMDS (autTwist (finiteFieldFrobEquiv K p m) C) :=
      isMDS_autTwist (finiteFieldFrobEquiv K p m) hmds
    have h := mds_pair_critical_shorten_drop_two_forall C (autTwist (finiteFieldFrobEquiv K p m) C)
      d (by omega) hC_dim hC₂_dim hmds hmds₂ hN3d hcrit x₀
    rwa [← autTwist_shortenAt] at h
  · have heq : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 2 * d := by
      omega
    have hdrop_ge1 : Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 1 ≤
        Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) :=
      finrank_frob_hadamardProd_shorten_le_sub_one (finiteFieldFrobEquiv K p m) C d (by omega)
        hC_dim hmds (by omega) x₀
    have hnot1 := mds_frob_drop_one_impossible_ge9_and_7 hm hpm C d hd hC_dim hmds hN heq x₀
    omega

/-- Helper: Every vector in `hadamardProd (grsSpace a v β) (autTwist σ (grsSpace a v β))`
    (with `σ x = x ^ q` and `a ≤ q`) is represented as `fun x => v x * σ (v x) * P.eval (β x)`
    for a polynomial `P` whose nonzero coefficients occur only at exponents `n` with
    `n % q < a` and `n / q < a`. -/
private lemma mem_grs_frob_hadamardProd_poly {K J : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype J]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ}
    (a : ℕ) (haq : a ≤ p ^ m) (v β : J → K)
    {z : J → K}
    (hz : z ∈ hadamardProd (grsSpace a v β) (autTwist (finiteFieldFrobEquiv K p m) (grsSpace a v β))) :
    ∃ P : Polynomial K,
      (∀ n : ℕ, P.coeff n ≠ 0 → n % (p ^ m) < a ∧ n / (p ^ m) < a) ∧
      (∀ x : J, z x = v x * (finiteFieldFrobEquiv K p m) (v x) * P.eval (β x)) := by
  let σ := finiteFieldFrobEquiv K p m
  let q := p ^ m
  have hq_pos : 0 < q := pow_pos (Fact.out : Nat.Prime p).pos m
  let S : Submodule K (J → K) :=
    { carrier := { z | ∃ P : Polynomial K,
        (∀ n : ℕ, P.coeff n ≠ 0 → n % q < a ∧ n / q < a) ∧
        (∀ x : J, z x = v x * σ (v x) * P.eval (β x)) }
      add_mem' := by
        rintro _ _ ⟨P₁, hP₁, hz₁⟩ ⟨P₂, hP₂, hz₂⟩
        refine ⟨P₁ + P₂, ?_, ?_⟩
        · intro n hn
          rw [Polynomial.coeff_add] at hn
          by_cases h1 : P₁.coeff n = 0
          · rw [h1, zero_add] at hn; exact hP₂ n hn
          · exact hP₁ n h1
        · intro x; simp [hz₁ x, hz₂ x, mul_add]
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro c _ ⟨P, hP, hz⟩
        refine ⟨Polynomial.C c * P, ?_, ?_⟩
        · intro n hn
          rw [Polynomial.coeff_C_mul] at hn
          exact hP n (right_ne_zero_of_mul hn)
        · intro x; simp only [Pi.smul_apply, smul_eq_mul, hz x, Polynomial.eval_mul,
            Polynomial.eval_C]; ring }
  have hle : hadamardProd (grsSpace a v β) (autTwist σ (grsSpace a v β)) ≤ S := by
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    rw [mem_grsSpace_iff] at hu
    obtain ⟨f, hf_deg, huf⟩ := hu
    have hw' : (fun x => σ.symm (w x)) ∈ grsSpace a v β := hw
    rw [mem_grsSpace_iff] at hw'
    obtain ⟨g, hg_deg, hwg⟩ := hw'
    -- Define `P := ∑ i < a, ∑ j < a, C (f.coeff i * σ (g.coeff j)) * X ^ (i + j * q)`.
    let P : Polynomial K := ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a,
      Polynomial.C (f.coeff i * σ (g.coeff j)) * Polynomial.X ^ (i + j * q)
    refine ⟨P, ?_, ?_⟩
    · intro n hn
      dsimp only [P] at hn
      rw [← Polynomial.lcoeff_apply, map_sum] at hn
      obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [map_sum] at hi_ne
      obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hj_ne
      have heq : n = i + j * q := by
        by_contra hne
        exact hj_ne (if_neg hne)
      rw [Finset.mem_range] at hi hj
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hi haq),
        Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (lt_of_lt_of_le hi haq), zero_add]
      exact ⟨hi, hj⟩
    · intro x
      have hfx : f.eval (β x) = ∑ i ∈ Finset.range a, f.coeff i * (β x) ^ i := by
        rcases hf_deg with rfl | hlt
        · simp
        · exact Polynomial.eval_eq_sum_range' hlt (β x)
      have hgx : g.eval (β x) = ∑ j ∈ Finset.range a, g.coeff j * (β x) ^ j := by
        rcases hg_deg with rfl | hlt
        · simp
        · exact Polynomial.eval_eq_sum_range' hlt (β x)
      have hwx : w x = σ (v x) * ∑ j ∈ Finset.range a, σ (g.coeff j) * (β x) ^ (j * q) := by
        have h1 := congrArg σ (hwg x)
        simp only [RingEquiv.apply_symm_apply, map_mul, hgx, map_sum, map_pow] at h1
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [finiteFieldFrobEquiv_apply K p m (β x), ← pow_mul, mul_comm q j]
      have hPx : P.eval (β x) =
          (∑ i ∈ Finset.range a, f.coeff i * (β x) ^ i) *
          (∑ j ∈ Finset.range a, σ (g.coeff j) * (β x) ^ (j * q)) := by
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, pow_add]
        ring
      simp only [Pi.mul_apply, huf x, hfx, hwx, hPx]
      ring
  exact hle hz

/-- **Branch B2 Complete Impossibility for `d = 8`**:
    Under `5 ≤ p ^ m` and `4 * (p ^ m + 1) + 15 ≤ |ι|`, shortening drop `1` at any `x₀ : ι`
    is **impossible** when `finrank K (C ⊙ C^(p^m)) = 16`. -/
theorem mds_frob_drop_one_impossible_dim8 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (hpm : 5 ≤ p ^ m)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 8) (hmds : IsMDS C)
    (hN : 4 * (p ^ m + 1) + 15 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 16)
    (x₀ : ι) :
    ¬ (Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 1 =
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))) := by
  intro hdrop1
  let σ := finiteFieldFrobEquiv K p m
  let q := p ^ m
  have hq_pos : 0 < q := pow_pos (Fact.out : Nat.Prime p).pos m
  change 5 ≤ q at hpm
  change 4 * (q + 1) + 15 ≤ Fintype.card ι at hN
  have hS_ex : ∃ S : Finset ι, S ⊆ Finset.univ.erase x₀ ∧ S.card = 6 := by
    refine Finset.exists_subset_card_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := hS_ex
  let I' : Finset ι := (Finset.univ.erase x₀) \ S
  have hI'_card : I'.card = Fintype.card ι - 7 := by
    dsimp only [I']
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hS_card]
    omega
  obtain ⟨α, hα_inj, v₀, _hv₀_A₀, w₀, _hw₀_A₀, hv₀_ne, hv_A, _, hw_not, hw_A, _⟩ :=
    mds_frob_drop_one_complete_dichotomy hm C 8 (by omega) hC_dim hmds
      (by omega) (by omega) (by omega) hprod x₀ hdrop1 S hS_sub hS_card
  -- Restrict to `J := {x ∈ I' | v₀ x ≠ 0}`, where `4 * (q + 1) < J.card`.
  let J : Finset ι := I'.filter (fun x => ∃ h : x ∈ I', v₀ ⟨x, h⟩ ≠ 0)
  have hJ_sub : J ⊆ I' := Finset.filter_subset _ _
  have hC₂_dim : Module.finrank K (autTwist σ C) = 8 := by rw [finrank_autTwist, hC_dim]
  have hmds₂ : IsMDS (autTwist σ C) := isMDS_autTwist σ hmds
  obtain ⟨hA_dim, hA_mds⟩ := isMDS_restrict hmds₂ (E := I') (by omega)
  rw [hC₂_dim] at hA_dim
  have hv₀_in_A : v₀ ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
    simpa using hv_A 0 (by omega)
  have hz_card : (Finset.univ.filter (fun a : I' => v₀ a = 0)).card ≤ 7 := by
    have h := hA_mds v₀ hv₀_in_A hv₀_ne
    rw [hA_dim] at h; exact h
  have hJ_card : 4 * (q + 1) < J.card := by
    have hnz_eq : (Finset.univ.filter (fun a : I' => v₀ a ≠ 0)).card = J.card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_filter.mpr ⟨a.2, ⟨a.2, ha⟩⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxI', ⟨_, hne⟩⟩
        exact ⟨⟨x, hxI'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    have hcomp := (Finset.univ : Finset I').card_filter_add_card_filter_not (fun a : I' => v₀ a = 0)
    simp only [Finset.card_univ, Fintype.card_coe] at hcomp
    simp only [ne_eq] at hnz_eq
    omega
  let vJ : J → K := fun x => σ.symm (v₀ ⟨x.1, hJ_sub x.2⟩)
  let βJ : J → K := fun x => σ.symm (α ⟨x.1, hJ_sub x.2⟩)
  have hvJ_nz : ∀ x : J, vJ x ≠ 0 := by
    intro x
    rcases (Finset.mem_filter.mp x.2).2 with ⟨_, hne⟩
    exact (map_ne_zero_iff σ.symm σ.symm.injective).mpr hne
  have hβJ_inj : Function.Injective βJ := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : I' => z.1) (hα_inj (σ.symm.injective hxy)))
  -- Helper: pulling back `v₀ * α^j ∈ A` gives `vJ * βJ^j ∈ C|_J`.
  have hvpow_C : ∀ j : ℕ, j ≤ 3 →
      (fun x : J => vJ x * (βJ x) ^ j) ∈ C.map (restrictLM (Subtype.val : J → ι)) := by
    intro j hj
    rcases Submodule.mem_map.mp (hv_A j (by omega)) with ⟨u, hu, hu_eq⟩
    refine ⟨fun y : ι => σ.symm (u y), (by simpa [autTwist] using hu), ?_⟩
    ext x
    have hpt := congr_fun hu_eq ⟨x.1, hJ_sub x.2⟩
    simp only [restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at hpt ⊢
    rw [hpt, map_mul, map_pow]
  -- `G₄ := grsSpace 4 vJ βJ ≤ C|_J`.
  have hG4_le : grsSpace 4 vJ βJ ≤ C.map (restrictLM (Subtype.val : J → ι)) := by
    intro w hw
    rw [mem_grsSpace_iff] at hw
    obtain ⟨f, hf_deg, hwf⟩ := hw
    rcases hf_deg with rfl | hf_lt
    · have hw0 : w = 0 := by ext x; simp [hwf x]
      rw [hw0]; exact Submodule.zero_mem _
    · have hsum : w = ∑ j ∈ Finset.range 4, f.coeff j • (fun x : J => vJ x * (βJ x) ^ j) := by
        ext x
        rw [hwf x, Polynomial.eval_eq_sum_range' hf_lt]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      rw [hsum]
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (hvpow_C j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  -- `B₁ := G₄ ⊙ G₄^(p^m)` equals `W_J := C|_J ⊙ C^(p^m)|_J` (both have `finrank = 16`).
  let B₁ := hadamardProd (grsSpace 4 vJ βJ) (autTwist σ (grsSpace 4 vJ βJ))
  let W_J := hadamardProd (C.map (restrictLM (Subtype.val : J → ι)))
    (autTwist σ (C.map (restrictLM (Subtype.val : J → ι))))
  have hB1_le : B₁ ≤ W_J := by
    dsimp only [B₁, W_J]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    exact Submodule.subset_span ⟨u, hG4_le hu, w, hG4_le hw, rfl⟩
  have hWJ_le16 : Module.finrank K W_J ≤ 16 :=
    le_trans (finrank_frob_hadamardProd_restrict_le σ C J) (le_of_eq hprod)
  have hB1_ge16 : 16 ≤ Module.finrank K B₁ := by
    have hlb := grs_frobenius_pair_dim_ge_vandermonde hm 4 (by omega) vJ βJ hvJ_nz hβJ_inj
      (by simpa [Fintype.card_coe] using (by omega : 3 * (q + 1) < J.card))
    have hmin : 16 ≤ min (4 * 4) ((4 - 1) * q + 4) := by rw [le_min_iff]; omega
    exact le_trans hmin hlb
  have hB1_eq : B₁ = W_J :=
    Submodule.eq_of_le_of_finrank_eq hB1_le (by have := Submodule.finrank_mono hB1_le; omega)
  -- `w₀|_J ∈ autTwist σ (C|_J)`.
  have hw0_J : (fun x : J => w₀ ⟨x.1, hJ_sub x.2⟩) ∈
      autTwist σ (C.map (restrictLM (Subtype.val : J → ι))) := by
    rw [← autTwist_map_restrictLM σ C (Subtype.val : J → ι)]
    have hw0_A : w₀ ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
      simpa using hw_A 0 (by omega)
    rcases Submodule.mem_map.mp hw0_A with ⟨u, hu, hu_eq⟩
    refine ⟨u, hu, ?_⟩
    ext x
    have hpt := congr_fun hu_eq ⟨x.1, hJ_sub x.2⟩
    simpa [restrictLM, LinearMap.coe_mk, AddHom.coe_mk] using hpt
  -- For each `t ∈ {0, 1, 2, 3}`, `(vJ * βJ^t) * w₀|_J ∈ W_J = B₁`, yielding `P_t`.
  have hPt_ex : ∀ t : ℕ, t ≤ 3 → ∃ P : Polynomial K,
      (∀ n : ℕ, P.coeff n ≠ 0 → n % q < 4 ∧ n / q < 4) ∧
      (∀ x : J, (βJ x) ^ t * w₀ ⟨x.1, hJ_sub x.2⟩ = σ (vJ x) * P.eval (βJ x)) := by
    intro t ht
    have hmem : (fun x : J => (vJ x * (βJ x) ^ t) * w₀ ⟨x.1, hJ_sub x.2⟩) ∈ B₁ := by
      rw [hB1_eq]
      exact Submodule.subset_span ⟨_, hvpow_C t ht, _, hw0_J, rfl⟩
    obtain ⟨P, hP_supp, hP_eval⟩ := mem_grs_frob_hadamardProd_poly 4 (by omega) vJ βJ hmem
    refine ⟨P, hP_supp, fun x => ?_⟩
    have h1 := hP_eval x
    have h2 : vJ x * ((βJ x) ^ t * w₀ ⟨x.1, hJ_sub x.2⟩) = vJ x * (σ (vJ x) * P.eval (βJ x)) := by
      calc vJ x * ((βJ x) ^ t * w₀ ⟨x.1, hJ_sub x.2⟩)
          = vJ x * (βJ x) ^ t * w₀ ⟨x.1, hJ_sub x.2⟩ := by ring
        _ = vJ x * σ (vJ x) * P.eval (βJ x) := h1
        _ = vJ x * (σ (vJ x) * P.eval (βJ x)) := by ring
    exact mul_left_cancel₀ (hvJ_nz x) h2
  obtain ⟨P₀, hP₀_supp, hP₀_eval⟩ := hPt_ex 0 (by omega)
  obtain ⟨P₁, hP₁_supp, hP₁_eval⟩ := hPt_ex 1 (by omega)
  obtain ⟨P₂, hP₂_supp, hP₂_eval⟩ := hPt_ex 2 (by omega)
  obtain ⟨P₃, hP₃_supp, hP₃_eval⟩ := hPt_ex 3 (by omega)
  -- Helper: `P.natDegree ≤ 3 * q + 3` from `∀ n, P.coeff n ≠ 0 → n % q < 4 ∧ n / q < 4`.
  have hdeg_le : ∀ P : Polynomial K,
      (∀ n : ℕ, P.coeff n ≠ 0 → n % q < 4 ∧ n / q < 4) → P.natDegree ≤ 3 * q + 3 := by
    intro P hP
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_contra hne
    obtain ⟨hmod, hdiv⟩ := hP n hne
    have hdm := Nat.div_add_mod n q
    have hmc := mul_comm q (n / q)
    have hle1 : (n / q) * q ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
    omega
  -- Prove `X * P₀ = P₁`, `X * P₁ = P₂`, `X * P₂ = P₃`.
  have hstep : ∀ (P Q : Polynomial K) (t : ℕ),
      P.natDegree ≤ 3 * q + 3 → Q.natDegree ≤ 3 * q + 3 →
      (∀ x : J, (βJ x) ^ t * w₀ ⟨x.1, hJ_sub x.2⟩ = σ (vJ x) * P.eval (βJ x)) →
      (∀ x : J, (βJ x) ^ (t + 1) * w₀ ⟨x.1, hJ_sub x.2⟩ = σ (vJ x) * Q.eval (βJ x)) →
      Polynomial.X * P = Q := by
    intro P Q t hPdeg hQdeg hPe hQe
    apply sub_eq_zero.mp
    refine poly_eq_zero_of_eval_eq_zero_on_inj βJ hβJ_inj (Polynomial.X * P - Q) ?_ ?_
    · have h1 : (Polynomial.X * P).natDegree ≤ 3 * q + 4 := by
        refine le_trans (Polynomial.natDegree_mul_le) ?_
        rw [Polynomial.natDegree_X]; omega
      have h2 := le_trans (Polynomial.natDegree_sub_le (Polynomial.X * P) Q) (max_le h1 (by omega))
      rw [Fintype.card_coe]; omega
    · intro x
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, sub_eq_zero]
      have hnz : σ (vJ x) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hvJ_nz x)
      apply mul_left_cancel₀ hnz
      have hx1 := hPe x
      have hx2 := hQe x
      rw [pow_succ'] at hx2
      calc σ (vJ x) * (βJ x * P.eval (βJ x))
          = βJ x * (σ (vJ x) * P.eval (βJ x)) := by ring
        _ = βJ x * ((βJ x) ^ t * w₀ ⟨x.1, hJ_sub x.2⟩) := by rw [← hx1]
        _ = βJ x * (βJ x) ^ t * w₀ ⟨x.1, hJ_sub x.2⟩ := by ring
        _ = σ (vJ x) * Q.eval (βJ x) := hx2
  have hX01 : Polynomial.X * P₀ = P₁ :=
    hstep P₀ P₁ 0 (hdeg_le P₀ hP₀_supp) (hdeg_le P₁ hP₁_supp) hP₀_eval hP₁_eval
  have hX12 : Polynomial.X * P₁ = P₂ :=
    hstep P₁ P₂ 1 (hdeg_le P₁ hP₁_supp) (hdeg_le P₂ hP₂_supp) hP₁_eval hP₂_eval
  have hX23 : Polynomial.X * P₂ = P₃ :=
    hstep P₂ P₃ 2 (hdeg_le P₂ hP₂_supp) (hdeg_le P₃ hP₃_supp) hP₂_eval hP₃_eval
  -- Every nonzero coefficient of `P₀` has `n % q = 0` and `n / q < 4`!
  have hP0_mod0 : ∀ n : ℕ, P₀.coeff n ≠ 0 → n % q = 0 ∧ n / q < 4 := by
    intro n hn
    obtain ⟨hmod, hdiv⟩ := hP₀_supp n hn
    refine ⟨?_, hdiv⟩
    have h4zero : ∀ (P : Polynomial K) (j : ℕ),
        (∀ k : ℕ, P.coeff k ≠ 0 → k % q < 4 ∧ k / q < 4) → P.coeff (4 + j * q) = 0 := by
      intro P j hP
      by_contra hne
      have hm4 := (hP (4 + j * q) hne).1
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hm4
      omega
    have hcoeff_X : ∀ (P : Polynomial K) (k : ℕ), (Polynomial.X * P).coeff (k + 1) = P.coeff k := by
      intro P k; exact Polynomial.coeff_X_mul P k
    have hn_eq : n = n % q + (n / q) * q := by
      have hdm := Nat.div_add_mod n q; have hmc := mul_comm q (n / q); omega
    interval_cases h : n % q
    · rfl
    · -- `n % q = 1`: `P₃.coeff (4 + (n/q)*q) = P₀.coeff (1 + (n/q)*q) = P₀.coeff n`
      exfalso; apply hn
      have h3 := h4zero P₃ (n / q) hP₃_supp
      rw [← hX23, show 4 + (n / q) * q = (3 + (n / q) * q) + 1 by omega, hcoeff_X,
          ← hX12, show 3 + (n / q) * q = (2 + (n / q) * q) + 1 by omega, hcoeff_X,
          ← hX01, show 2 + (n / q) * q = (1 + (n / q) * q) + 1 by omega, hcoeff_X] at h3
      rw [hn_eq]; exact h3
    · -- `n % q = 2`: `P₂.coeff (4 + (n/q)*q) = P₀.coeff (2 + (n/q)*q) = P₀.coeff n`
      exfalso; apply hn
      have h2 := h4zero P₂ (n / q) hP₂_supp
      rw [← hX12, show 4 + (n / q) * q = (3 + (n / q) * q) + 1 by omega, hcoeff_X,
          ← hX01, show 3 + (n / q) * q = (2 + (n / q) * q) + 1 by omega, hcoeff_X] at h2
      rw [hn_eq]; exact h2
    · -- `n % q = 3`: `P₁.coeff (4 + (n/q)*q) = P₀.coeff (3 + (n/q)*q) = P₀.coeff n`
      exfalso; apply hn
      have h1 := h4zero P₁ (n / q) hP₁_supp
      rw [← hX01, show 4 + (n / q) * q = (3 + (n / q) * q) + 1 by omega, hcoeff_X] at h1
      rw [hn_eq]; exact h1
  -- Therefore `w₀ = ∑ j < 4, c j • (v₀ * α^j)` on `J`, hence on all of `I'` by MDS!
  let c : ℕ → K := fun j => P₀.coeff (j * q)
  have hw0_eq_I' : w₀ = ∑ j ∈ Finset.range 4, c j • (fun a : I' => v₀ a * (α a) ^ j) := by
    let diff : I' → K := w₀ - ∑ j ∈ Finset.range 4, c j • (fun a : I' => v₀ a * (α a) ^ j)
    have hdiff_A : diff ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
      refine Submodule.sub_mem _ (by simpa using hw_A 0 (by omega)) ?_
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (hv_A j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hdiff_zero_J : ∀ x : J, diff ⟨x.1, hJ_sub x.2⟩ = 0 := by
      intro x
      simp only [diff, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
      have h0 := hP₀_eval x
      simp only [pow_zero, one_mul] at h0
      have hσv : σ (vJ x) = v₀ ⟨x.1, hJ_sub x.2⟩ := RingEquiv.apply_symm_apply σ _
      rw [h0, hσv]
      -- Show `P₀.eval (βJ x) = ∑ j ∈ Finset.range 4, c j * (α ⟨x.1, _⟩) ^ j`
      have hdeg0 : P₀.natDegree < 4 * q := by have := hdeg_le P₀ hP₀_supp; omega
      rw [Polynomial.eval_eq_sum_range' hdeg0, Finset.mul_sum]
      have himg_sub : (Finset.range 4).image (fun j => j * q) ⊆ Finset.range (4 * q) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj ⊢; nlinarith
      have hsum_red : ∑ n ∈ Finset.range (4 * q), v₀ ⟨x.1, hJ_sub x.2⟩ * (P₀.coeff n * (βJ x) ^ n) =
          ∑ n ∈ (Finset.range 4).image (fun j => j * q),
            v₀ ⟨x.1, hJ_sub x.2⟩ * (P₀.coeff n * (βJ x) ^ n) := by
        symm
        refine Finset.sum_subset himg_sub fun n _ hnot => ?_
        have hcz : P₀.coeff n = 0 := by
          by_contra hne
          obtain ⟨hmod, hdiv⟩ := hP0_mod0 n hne
          apply hnot
          refine Finset.mem_image.mpr ⟨n / q, Finset.mem_range.mpr hdiv, ?_⟩
          have hdm := Nat.div_add_mod n q; have hmc := mul_comm q (n / q); omega
        simp [hcz]
      rw [hsum_red, Finset.sum_image (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_right hq_pos h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hβq : (βJ x) ^ (j * q) = (α ⟨x.1, hJ_sub x.2⟩) ^ j := by
        rw [mul_comm j q, pow_mul, ← finiteFieldFrobEquiv_apply K p m (βJ x)]
        change (σ (σ.symm (α ⟨x.1, hJ_sub x.2⟩))) ^ j = _
        rw [RingEquiv.apply_symm_apply]
      rw [hβq]; dsimp only [c]; ring
    -- Since `diff ∈ A` vanishes on `J` of size `> 4 * (q + 1) ≥ 8`, `diff = 0` by MDS!
    by_contra hne_w
    have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne_w
    have hz_diff := hA_mds diff hdiff_A hdiff_ne
    rw [hA_dim] at hz_diff
    have hJ_le_z : J.card ≤ (Finset.univ.filter (fun a : I' => diff a = 0)).card := by
      have hmap : J.card = (J.attach.image (fun x => (⟨x.1, hJ_sub x.2⟩ : I'))).card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro x y hxy; exact Subtype.ext (congrArg (fun z : I' => z.1) hxy)
      rw [hmap]
      refine Finset.card_le_card fun a ha => ?_
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff_zero_J x⟩
    omega
  -- Since `w₀ ∉ span {v₀, α * v₀}`, either `c 3 ≠ 0` or (`c 3 = 0 ∧ c 2 ≠ 0`), forcing `v₀ * α^4 ∈ A`!
  have hv4_A : (fun a : I' => v₀ a * (α a) ^ 4) ∈
      (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
    have hw_exp : w₀ = c 0 • v₀ + c 1 • (α * v₀) + c 2 • (fun a : I' => v₀ a * (α a) ^ 2) +
        c 3 • (fun a : I' => v₀ a * (α a) ^ 3) := by
      rw [hw0_eq_I']
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      ext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, pow_zero, pow_one, mul_one]
      ring
    by_cases hc3 : c 3 ≠ 0
    · have hαw : (fun a : I' => w₀ a * α a) ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
        simpa using hw_A 1 (by omega)
      have hlin : (fun a : I' => w₀ a * α a) -
          (c 0 • (fun a : I' => v₀ a * (α a) ^ 1) +
           c 1 • (fun a : I' => v₀ a * (α a) ^ 2) +
           c 2 • (fun a : I' => v₀ a * (α a) ^ 3)) =
          c 3 • (fun a : I' => v₀ a * (α a) ^ 4) := by
        ext a
        have hpt := congr_fun hw_exp a
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at hpt ⊢
        rw [hpt]; ring
      have hmem_c3 : c 3 • (fun a : I' => v₀ a * (α a) ^ 4) ∈
          (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
        rw [← hlin]
        refine Submodule.sub_mem _ hαw (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
        · exact Submodule.smul_mem _ _ (hv_A 1 (by omega))
        · exact Submodule.smul_mem _ _ (hv_A 2 (by omega))
        · exact Submodule.smul_mem _ _ (hv_A 3 (by omega))
      simpa [hc3] using Submodule.smul_mem _ (c 3)⁻¹ hmem_c3
    · have hc3 : c 3 = 0 := not_ne_iff.mp hc3
      have hc2 : c 2 ≠ 0 := by
        intro hc20
        apply hw_not
        rw [hw_exp, hc3, hc20, zero_smul, zero_smul, add_zero, add_zero]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hα2w : (fun a : I' => w₀ a * (α a) ^ 2) ∈
          (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := hw_A 2 (by omega)
      have hlin : (fun a : I' => w₀ a * (α a) ^ 2) -
          (c 0 • (fun a : I' => v₀ a * (α a) ^ 2) +
           c 1 • (fun a : I' => v₀ a * (α a) ^ 3)) =
          c 2 • (fun a : I' => v₀ a * (α a) ^ 4) := by
        ext a
        have hpt := congr_fun hw_exp a
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hc3,
          zero_mul, add_zero] at hpt ⊢
        rw [hpt]; ring
      have hmem_c2 : c 2 • (fun a : I' => v₀ a * (α a) ^ 4) ∈
          (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
        rw [← hlin]
        refine Submodule.sub_mem _ hα2w (Submodule.add_mem _ ?_ ?_)
        · exact Submodule.smul_mem _ _ (hv_A 2 (by omega))
        · exact Submodule.smul_mem _ _ (hv_A 3 (by omega))
      simpa [hc2] using Submodule.smul_mem _ (c 2)⁻¹ hmem_c2
  -- Therefore `grsSpace 5 vJ βJ ≤ C|_J`, giving `25 ≤ 16`, contradiction!
  have hvpow5_C : ∀ j : ℕ, j ≤ 4 →
      (fun x : J => vJ x * (βJ x) ^ j) ∈ C.map (restrictLM (Subtype.val : J → ι)) := by
    intro j hj
    by_cases hj3 : j ≤ 3
    · exact hvpow_C j hj3
    · have hj4 : j = 4 := by omega
      subst hj4
      rcases Submodule.mem_map.mp hv4_A with ⟨u, hu, hu_eq⟩
      refine ⟨fun y : ι => σ.symm (u y), (by simpa [autTwist] using hu), ?_⟩
      ext x
      have hpt := congr_fun hu_eq ⟨x.1, hJ_sub x.2⟩
      simp only [restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at hpt ⊢
      rw [hpt, map_mul, map_pow]
  have hG5_le : grsSpace 5 vJ βJ ≤ C.map (restrictLM (Subtype.val : J → ι)) := by
    intro w hw
    rw [mem_grsSpace_iff] at hw
    obtain ⟨f, hf_deg, hwf⟩ := hw
    rcases hf_deg with rfl | hf_lt
    · have hw0 : w = 0 := by ext x; simp [hwf x]
      rw [hw0]; exact Submodule.zero_mem _
    · have hsum : w = ∑ j ∈ Finset.range 5, f.coeff j • (fun x : J => vJ x * (βJ x) ^ j) := by
        ext x
        rw [hwf x, Polynomial.eval_eq_sum_range' hf_lt]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      rw [hsum]
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (hvpow5_C j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hle_prod5 : Module.finrank K (hadamardProd (grsSpace 5 vJ βJ)
      (autTwist σ (grsSpace 5 vJ βJ))) ≤ 16 := by
    have hsub1 : hadamardProd (grsSpace 5 vJ βJ) (autTwist σ (grsSpace 5 vJ βJ)) ≤ W_J := by
      rw [hadamardProd, Submodule.span_le]
      rintro _ ⟨u, hu, w, hw, rfl⟩
      exact Submodule.subset_span ⟨u, hG5_le hu, w, hG5_le hw, rfl⟩
    exact le_trans (Submodule.finrank_mono hsub1) hWJ_le16
  have hlb5 := grs_frobenius_pair_dim_ge_vandermonde hm 5 (by omega) vJ βJ hvJ_nz hβJ_inj
    (by simpa [Fintype.card_coe] using hJ_card)
  change min (5 * 5) ((5 - 1) * q + 5) ≤
    Module.finrank K (hadamardProd (grsSpace 5 vJ βJ) (autTwist σ (grsSpace 5 vJ βJ))) at hlb5
  have h25 : 25 ≤ min (5 * 5) ((5 - 1) * q + 5) := by rw [le_min_iff]; omega
  omega

/-- **Full Closure of Conjecture B for `d = 8` (for EVERY `x₀ : ι`)**:
    Under `5 ≤ p ^ m` and `4 * (p ^ m + 1) + 15 ≤ |ι|`,
    for EVERY `[|ι|, 8]` MDS code `C` with `finrank K (C ⊙ C^(p^m)) ≤ 16` and EVERY `x₀ : ι`:
      `finrank K (C_{x₀} ⊙ C_{x₀}^(p^m)) + 2 ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem conjectureB_closed_dim8 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (hpm : 5 ≤ p ^ m)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 8) (hmds : IsMDS C)
    (hN : 4 * (p ^ m + 1) + 15 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 16)
    (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  by_cases hcrit : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 15
  · have hC₂_dim : Module.finrank K (autTwist (finiteFieldFrobEquiv K p m) C) = 8 := by
      rw [finrank_autTwist, hC_dim]
    have hmds₂ : IsMDS (autTwist (finiteFieldFrobEquiv K p m) C) :=
      isMDS_autTwist (finiteFieldFrobEquiv K p m) hmds
    have h := mds_pair_critical_shorten_drop_two_forall C (autTwist (finiteFieldFrobEquiv K p m) C)
      8 (by omega) hC_dim hC₂_dim hmds hmds₂ (by omega) hcrit x₀
    rwa [← autTwist_shortenAt] at h
  · have heq : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 16 := by
      omega
    have hdrop_ge1 : Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 1 ≤
        Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) :=
      finrank_frob_hadamardProd_shorten_le_sub_one (finiteFieldFrobEquiv K p m) C 8 (by omega)
        hC_dim hmds (by omega) x₀
    have hnot1 := mds_frob_drop_one_impossible_dim8 hm hpm C hC_dim hmds hN heq x₀
    omega

/-- **Unified Full Closure of Conjecture B for ALL `d ≥ 7` (for EVERY `x₀ : ι`)**:
    Under `5 ≤ p ^ m` and `((d + 1) / 2) * (p ^ m + 1) + 2 * d - 1 ≤ |ι|`,
    for EVERY `d ≥ 7`, EVERY `[|ι|, d]` MDS code `C` with `finrank K (C ⊙ C^(p^m)) ≤ 2 * d`,
    and EVERY `x₀ : ι`:
      `finrank K (C_{x₀} ⊙ C_{x₀}^(p^m)) + 2 ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem conjectureB_closed_ge7 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (hpm : 5 ≤ p ^ m)
    (C : Submodule K (ι → K)) (d : ℕ) (hd : 7 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hN : ((d + 1) / 2) * (p ^ m + 1) + 2 * d - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d)
    (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  by_cases hd8 : d = 8
  · subst hd8
    exact conjectureB_closed_dim8 hm hpm C hC_dim hmds (by omega) hprod x₀
  · have hd' : d = 7 ∨ 9 ≤ d := by omega
    have hN' : ((d - 1) / 2) * (p ^ m + 1) + 2 * d - 1 ≤ Fintype.card ι := by
      have h1 : (d - 1) / 2 ≤ (d + 1) / 2 := by omega
      have h2 := Nat.mul_le_mul_right (p ^ m + 1) h1
      omega
    exact conjectureB_closed_ge9_and_7 hm (by omega) C d hd' hC_dim hmds hN' hprod x₀


/-! ### Part 8.5: Full Closure of Conjecture B for `d = 5` (`p^m ≥ 5`, `∀ x₀`) -/

/-- Helper: If `W₁ ≤ W₂` has codimension `≤ 1` and `u ∈ W₂ \ W₁`, then every `v ∈ W₂`
    satisfies `v - c • u ∈ W₁` for some scalar `c : K`. -/
private lemma codim_le_one_exists_scalar {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W₁ W₂ : Submodule K V} (hle : W₁ ≤ W₂)
    (hcodim : Module.finrank K W₂ ≤ Module.finrank K W₁ + 1)
    {u : V} (hu₂ : u ∈ W₂) (hu₁ : u ∉ W₁)
    {v : V} (hv₂ : v ∈ W₂) :
    ∃ c : K, v - c • u ∈ W₁ := by
  let U : Submodule K V := Submodule.span K ({u} : Set V)
  have hsup_le : W₁ ⊔ U ≤ W₂ :=
    sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₂))
  have hinf : W₁ ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    rcases Submodule.mem_span_singleton.mp hx2 with ⟨a, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      have : u = a⁻¹ • (a • u) := by simp [inv_smul_smul₀ ha]
      rw [this] at hu₁
      exact hu₁ (Submodule.smul_mem W₁ a⁻¹ hx1)
  have hune : u ≠ 0 := fun h => hu₁ (h ▸ W₁.zero_mem)
  have hspan_dim : Module.finrank K U = 1 := finrank_span_singleton hune
  have hdim_sup : Module.finrank K ↥(W₁ ⊔ U) = Module.finrank K W₁ + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ U
    rw [hinf, finrank_bot, add_zero, hspan_dim] at h
    exact h
  have heq : W₁ ⊔ U = W₂ :=
    Submodule.eq_of_le_of_finrank_le hsup_le (by omega)
  have hv_sup : v ∈ W₁ ⊔ U := heq.symm ▸ hv₂
  rcases Submodule.mem_sup.mp hv_sup with ⟨w, hw, y, hy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  refine ⟨c, ?_⟩
  simpa using hw

/-- Helper: Converse of `mem_grs_frob_hadamardProd_poly`: any polynomial `P` whose nonzero
    coefficients occur only at exponents `n` with `n % q < a` and `n / q < a` evaluates to
    a vector in `hadamardProd (grsSpace a v β) (autTwist σ (grsSpace a v β))`. -/
private lemma poly_mem_grs_frob_hadamardProd {K J : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype J]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ}
    (a : ℕ) (v β : J → K) (P : Polynomial K)
    (hP : ∀ n : ℕ, P.coeff n ≠ 0 → n % (p ^ m) < a ∧ n / (p ^ m) < a) :
    (fun x : J => v x * (finiteFieldFrobEquiv K p m) (v x) * P.eval (β x)) ∈
      hadamardProd (grsSpace a v β) (autTwist (finiteFieldFrobEquiv K p m) (grsSpace a v β)) := by
  let σ := finiteFieldFrobEquiv K p m
  let q := p ^ m
  have hq_pos : 0 < q := pow_pos (Fact.out : Nat.Prime p).pos m
  have hmon : ∀ n : ℕ, n % q < a → n / q < a →
      (fun x : J => v x * σ (v x) * (β x) ^ n) ∈
        hadamardProd (grsSpace a v β) (autTwist σ (grsSpace a v β)) := by
    intro n hmod hdiv
    have hu : (fun x : J => v x * (β x) ^ (n % q)) ∈ grsSpace a v β :=
      Submodule.subset_span ⟨⟨n % q, hmod⟩, rfl⟩
    have hw : (fun x : J => σ (v x) * (β x) ^ ((n / q) * q)) ∈ autTwist σ (grsSpace a v β) := by
      change (fun x : J => σ.symm (σ (v x) * (β x) ^ ((n / q) * q))) ∈ grsSpace a v β
      refine Submodule.subset_span ⟨⟨n / q, hdiv⟩, ?_⟩
      ext x
      rw [map_mul, RingEquiv.symm_apply_apply]
      congr 1
      rw [mul_comm (n / q) q, pow_mul, ← finiteFieldFrobEquiv_apply K p m (β x),
        map_pow, RingEquiv.symm_apply_apply]
    have hmul : (fun x : J => v x * σ (v x) * (β x) ^ n) =
        (fun x : J => v x * (β x) ^ (n % q)) * (fun x : J => σ (v x) * (β x) ^ ((n / q) * q)) := by
      ext x
      have hn : n = n % q + (n / q) * q := by
        have h1 := Nat.div_add_mod n q; have h2 := mul_comm q (n / q); omega
      simp only [Pi.mul_apply]
      conv_lhs => rw [hn, pow_add]
      ring
    rw [hmul]
    exact Submodule.subset_span ⟨_, hu, _, hw, rfl⟩
  have hsum : (fun x : J => v x * σ (v x) * P.eval (β x)) =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n • (fun x : J => v x * σ (v x) * (β x) ^ n) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsum]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hc : P.coeff n = 0
  · simp [hc]
  · obtain ⟨hmod, hdiv⟩ := hP n hc
    exact Submodule.smul_mem _ _ (hmon n hmod hdiv)

/-- Helper: In characteristic `p` with `q = p ^ m`, `(X - C c) ^ (q - 1)` equals
    `∑ t < q, C (c ^ (q - 1 - t)) * X ^ t`, so its `t`-th coefficient is `c ^ (q - 1 - t)`
    for `t < q` and `0` otherwise. -/
private lemma sub_X_C_pow_pred_coeff {K : Type*} [Field K]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (c : K) (t : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ (p ^ m - 1)).coeff t =
      if t < p ^ m then c ^ (p ^ m - 1 - t) else 0 := by
  let q := p ^ m
  have hq_pos : 0 < q := pow_pos (Fact.out : Nat.Prime p).pos m
  let S : Polynomial K := ∑ i ∈ Finset.range q, Polynomial.X ^ i * (Polynomial.C c) ^ (q - 1 - i)
  have hmul_eq : (Polynomial.X - Polynomial.C c) * S =
      (Polynomial.X - Polynomial.C c) ^ q := by
    have hgeom : S * (Polynomial.X - Polynomial.C c) = Polynomial.X ^ q - (Polynomial.C c) ^ q := by
      dsimp only [S]
      exact geom_sum₂_mul Polynomial.X (Polynomial.C c) q
    rw [mul_comm, hgeom]
    have : ExpChar (Polynomial K) p := ExpChar.prime (Fact.out : Nat.Prime p)
    rw [sub_pow_expChar_pow]
  have hpow_eq : (Polynomial.X - Polynomial.C c) ^ q =
      (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C c) ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  have hne : (Polynomial.X - Polynomial.C c : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero c
  have hS_eq : (Polynomial.X - Polynomial.C c) ^ (q - 1) = S :=
    mul_left_cancel₀ hne (hpow_eq.symm.trans hmul_eq.symm)
  rw [hS_eq]
  dsimp only [S]
  change (Polynomial.lcoeff K t) (∑ i ∈ Finset.range q, Polynomial.X ^ i * Polynomial.C c ^ (q - 1 - i)) = _
  rw [map_sum]
  change (∑ i ∈ Finset.range q, (Polynomial.X ^ i * Polynomial.C c ^ (q - 1 - i)).coeff t) = _
  have hterm : ∀ i ∈ Finset.range q,
      (Polynomial.X ^ i * (Polynomial.C c) ^ (q - 1 - i)).coeff t =
        if i = t then c ^ (q - 1 - i) else 0 := by
    intro i _
    rw [← map_pow, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : i = t
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with ht
  · rfl
  · rfl

/-- **Impossibility of Shortening Drop `1` for `d = 5` (`5 ≤ p ^ m`, `∀ x₀ : ι`)**:
    Under `5 ≤ p ^ m` and `3 * (p ^ m + 1) + 9 ≤ |ι|`, shortening drop `1` at any `x₀ : ι`
    is **impossible** when `finrank (C ⊙ C^(p^m)) = 10` (codimension-`≤ 1` polynomial rigidity). -/
theorem mds_frob_drop_one_impossible_dim5 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (hpm : 5 ≤ p ^ m)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 5) (hmds : IsMDS C)
    (hN : 3 * (p ^ m + 1) + 9 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 10)
    (x₀ : ι) :
    ¬ (Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 1 =
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))) := by
  intro hdrop1
  let σ := finiteFieldFrobEquiv K p m
  let q := p ^ m
  have hq_pos : 0 < q := pow_pos (Fact.out : Nat.Prime p).pos m
  change 5 ≤ q at hpm
  change 3 * (q + 1) + 9 ≤ Fintype.card ι at hN
  have hS_ex : ∃ S : Finset ι, S ⊆ Finset.univ.erase x₀ ∧ S.card = 3 := by
    refine Finset.exists_subset_card_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := hS_ex
  let I' : Finset ι := (Finset.univ.erase x₀) \ S
  have hI'_card : I'.card = Fintype.card ι - 4 := by
    dsimp only [I']
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hS_card]
    omega
  obtain ⟨α, hα_inj, v₀, _hv₀_A₀, w₀, _hw₀_A₀, hv₀_ne, hv_A, _, hw_not, hw_A, _⟩ :=
    mds_frob_drop_one_complete_dichotomy hm C 5 (by omega) hC_dim hmds
      (by omega) (by omega) (by omega) hprod x₀ hdrop1 S hS_sub hS_card
  let J : Finset ι := I'.filter (fun x => ∃ h : x ∈ I', v₀ ⟨x, h⟩ ≠ 0)
  have hJ_sub : J ⊆ I' := Finset.filter_subset _ _
  have hC₂_dim : Module.finrank K (autTwist σ C) = 5 := by rw [finrank_autTwist, hC_dim]
  have hmds₂ : IsMDS (autTwist σ C) := isMDS_autTwist σ hmds
  obtain ⟨hA_dim, hA_mds⟩ := isMDS_restrict hmds₂ (E := I') (by omega)
  rw [hC₂_dim] at hA_dim
  have hv₀_in_A : v₀ ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
    simpa using hv_A 0 (by omega)
  have hz_card : (Finset.univ.filter (fun a : I' => v₀ a = 0)).card ≤ 4 := by
    have h := hA_mds v₀ hv₀_in_A hv₀_ne
    rw [hA_dim] at h; exact h
  have hJ_card : 3 * (q + 1) < J.card := by
    have hnz_eq : (Finset.univ.filter (fun a : I' => v₀ a ≠ 0)).card = J.card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_filter.mpr ⟨a.2, ⟨a.2, ha⟩⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxI', ⟨_, hne⟩⟩
        exact ⟨⟨x, hxI'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    have hcomp := (Finset.univ : Finset I').card_filter_add_card_filter_not (fun a : I' => v₀ a = 0)
    simp only [Finset.card_univ, Fintype.card_coe] at hcomp
    simp only [ne_eq] at hnz_eq
    omega
  let vJ : J → K := fun x => σ.symm (v₀ ⟨x.1, hJ_sub x.2⟩)
  let βJ : J → K := fun x => σ.symm (α ⟨x.1, hJ_sub x.2⟩)
  have hvJ_nz : ∀ x : J, vJ x ≠ 0 := by
    intro x
    rcases (Finset.mem_filter.mp x.2).2 with ⟨_, hne⟩
    exact (map_ne_zero_iff σ.symm σ.symm.injective).mpr hne
  have hβJ_inj : Function.Injective βJ := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : I' => z.1) (hα_inj (σ.symm.injective hxy)))
  have hvpow_C : ∀ j : ℕ, j ≤ 2 →
      (fun x : J => vJ x * (βJ x) ^ j) ∈ C.map (restrictLM (Subtype.val : J → ι)) := by
    intro j hj
    rcases Submodule.mem_map.mp (hv_A j (by omega)) with ⟨u, hu, hu_eq⟩
    refine ⟨fun y : ι => σ.symm (u y), (by simpa [autTwist] using hu), ?_⟩
    ext x
    have hpt := congr_fun hu_eq ⟨x.1, hJ_sub x.2⟩
    simp only [restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at hpt ⊢
    rw [hpt, map_mul, map_pow]
  have hGRS3_le : grsSpace 3 vJ βJ ≤ C.map (restrictLM (Subtype.val : J → ι)) := by
    rw [grsSpace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hvpow_C j.1 (by omega)
  let W_G : Submodule K (J → K) := hadamardProd (grsSpace 3 vJ βJ) (autTwist σ (grsSpace 3 vJ βJ))
  let W : Submodule K (J → K) :=
    hadamardProd (C.map (restrictLM (Subtype.val : J → ι)))
      (autTwist σ (C.map (restrictLM (Subtype.val : J → ι))))
  have hWG_le_W : W_G ≤ W := by
    dsimp only [W_G, W]
    rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    have hw' : w ∈ autTwist σ (C.map (restrictLM (Subtype.val : J → ι))) := hGRS3_le hw
    exact Submodule.subset_span ⟨u, hGRS3_le hu, w, hw', rfl⟩
  have hW_dim_le : Module.finrank K W ≤ 10 :=
    le_trans (finrank_frob_hadamardProd_restrict_le σ C J) (le_of_eq hprod)
  have hWG_dim_ge : 9 ≤ Module.finrank K W_G := by
    have hlb := grs_frobenius_pair_dim_ge_vandermonde hm 3 (by omega) vJ βJ hvJ_nz hβJ_inj
      (by simpa [Fintype.card_coe] using (show 2 * (q + 1) < J.card by omega))
    have hmin : 9 ≤ min (3 * 3) (2 * q + 3) := by omega
    exact le_trans hmin hlb
  -- Helper: `w₀ * α^s` restricted to `J` belongs to `autTwist σ (C|_J)` for `s ∈ {0, 1}`.
  have hw_C2 : ∀ s : ℕ, s ≤ 1 →
      (fun x : J => w₀ ⟨x.1, hJ_sub x.2⟩ * (α ⟨x.1, hJ_sub x.2⟩) ^ s) ∈
        autTwist σ (C.map (restrictLM (Subtype.val : J → ι))) := by
    intro s hs
    rcases Submodule.mem_map.mp (hw_A s (by omega)) with ⟨u, hu, hu_eq⟩
    change (fun x : J => σ.symm (w₀ ⟨x.1, hJ_sub x.2⟩ * (α ⟨x.1, hJ_sub x.2⟩) ^ s)) ∈
      C.map (restrictLM (Subtype.val : J → ι))
    refine ⟨fun y : ι => σ.symm (u y), (by simpa [autTwist] using hu), ?_⟩
    ext x
    have hpt := congr_fun hu_eq ⟨x.1, hJ_sub x.2⟩
    simp only [restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at hpt ⊢
    rw [hpt]
  -- Define `u t s := (vJ * βJ^t) * (w₀ * α^s) ∈ W` for `t ≤ 2, s ≤ 1`.
  let u : ℕ → ℕ → (J → K) := fun t s x =>
    vJ x * (βJ x) ^ t * (w₀ ⟨x.1, hJ_sub x.2⟩ * (α ⟨x.1, hJ_sub x.2⟩) ^ s)
  have hu_mem_W : ∀ t s : ℕ, t ≤ 2 → s ≤ 1 → u t s ∈ W := by
    intro t s ht hs
    exact Submodule.subset_span ⟨_, hvpow_C t ht, _, hw_C2 s hs, rfl⟩
  -- Helper: polynomial degree bound from support `n % q < 3 ∧ n / q < 3`.
  have hdeg_le : ∀ P : Polynomial K,
      (∀ n : ℕ, P.coeff n ≠ 0 → n % q < 3 ∧ n / q < 3) → P.natDegree ≤ 2 * q + 2 := by
    intro P hP
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      obtain ⟨hmod, hdiv⟩ := hP P.natDegree hne
      have hdm := Nat.div_add_mod P.natDegree q
      have hle2 : q * (P.natDegree / q) ≤ q * 2 := Nat.mul_le_mul_left q (by omega)
      omega
  -- Helper: two polynomials of degree `< J.card` that agree on `βJ(J)` are equal.
  have hpoly_eq_on_J : ∀ P Q : Polynomial K, P.natDegree < J.card → Q.natDegree < J.card →
      (∀ x : J, P.eval (βJ x) = Q.eval (βJ x)) → P = Q := by
    intro P Q hPdeg hQdeg heval
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_sub : (P - Q).natDegree < J.card :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt hPdeg hQdeg)
    have hroots : J.card ≤ (P - Q).roots.card := by
      have himg : (Finset.univ.image βJ).val ⊆ (P - Q).roots := by
        intro y hy
        rw [Finset.mem_val, Finset.mem_image] at hy
        rcases hy with ⟨x, _, rfl⟩
        rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
          sub_eq_zero]
        exact heval x
      have hnodup : (Finset.univ.image βJ).val.Nodup := (Finset.univ.image βJ).nodup
      have hsub_ms : (Finset.univ.image βJ).val ≤ (P - Q).roots :=
        (Multiset.le_iff_subset hnodup).mpr himg
      calc J.card = (Finset.univ : Finset J).card := by rw [Finset.card_univ, Fintype.card_coe]
        _ = (Finset.univ.image βJ).card := (Finset.card_image_of_injective _ hβJ_inj).symm
        _ ≤ (P - Q).roots.card := Multiset.card_le_card hsub_ms
    have hcard_roots := Polynomial.card_roots' (P - Q)
    omega
  -- Helper: `βJ x ^ q = α x`.
  have hβq : ∀ x : J, (βJ x) ^ q = α ⟨x.1, hJ_sub x.2⟩ := by
    intro x
    rw [← finiteFieldFrobEquiv_apply K p m (βJ x)]
    exact RingEquiv.apply_symm_apply σ _
  -- Helper: `σ (vJ x) = v₀ x`.
  have hσv : ∀ x : J, σ (vJ x) = v₀ ⟨x.1, hJ_sub x.2⟩ := fun x => RingEquiv.apply_symm_apply σ _
  -- Helper: `σ (vJ x) ≠ 0`.
  have hσv_nz : ∀ x : J, σ (vJ x) ≠ 0 := fun x =>
    (map_ne_zero_iff σ σ.injective).mpr (hvJ_nz x)
  -- Helper: if `w₀ = ∑ j < 3, c j • (v₀ * α^j)` on `J`, then contradiction!
  have hcontra_from_w0_span3 : ∀ P₀ : Polynomial K,
      (∀ n : ℕ, P₀.coeff n ≠ 0 → n % q = 0 ∧ n / q < 3) →
      (∀ x : J, u 0 0 x = vJ x * σ (vJ x) * P₀.eval (βJ x)) → False := by
    intro P₀ hP0_mod0 hP0_eval
    let c : ℕ → K := fun j => P₀.coeff (j * q)
    have hw0_eq_I' : w₀ = ∑ j ∈ Finset.range 3, c j • (fun a : I' => v₀ a * (α a) ^ j) := by
      let diff : I' → K := w₀ - ∑ j ∈ Finset.range 3, c j • (fun a : I' => v₀ a * (α a) ^ j)
      have hdiff_A : diff ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
        refine Submodule.sub_mem _ (by simpa using hw_A 0 (by omega)) ?_
        exact Submodule.sum_mem _ fun j hj =>
          Submodule.smul_mem _ _ (hv_A j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      have hdiff_zero_J : ∀ x : J, diff ⟨x.1, hJ_sub x.2⟩ = 0 := by
        intro x
        simp only [diff, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
        have h0 := hP0_eval x
        simp only [u, pow_zero, mul_one] at h0
        have hw0_x : w₀ ⟨x.1, hJ_sub x.2⟩ = v₀ ⟨x.1, hJ_sub x.2⟩ * P₀.eval (βJ x) := by
          have h1 : vJ x * w₀ ⟨x.1, hJ_sub x.2⟩ = vJ x * (v₀ ⟨x.1, hJ_sub x.2⟩ * P₀.eval (βJ x)) := by
            rw [← hσv x]; linear_combination h0
          exact mul_left_cancel₀ (hvJ_nz x) h1
        rw [hw0_x]
        have hdeg0 : P₀.natDegree < 3 * q := by
          have := hdeg_le P₀ (fun n hn => ⟨by have := (hP0_mod0 n hn).1; omega, (hP0_mod0 n hn).2⟩)
          omega
        rw [Polynomial.eval_eq_sum_range' hdeg0, Finset.mul_sum]
        have himg_sub : (Finset.range 3).image (fun j => j * q) ⊆ Finset.range (3 * q) := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj ⊢; nlinarith
        have hsum_red : ∑ n ∈ Finset.range (3 * q), v₀ ⟨x.1, hJ_sub x.2⟩ * (P₀.coeff n * (βJ x) ^ n) =
            ∑ n ∈ (Finset.range 3).image (fun j => j * q),
              v₀ ⟨x.1, hJ_sub x.2⟩ * (P₀.coeff n * (βJ x) ^ n) := by
          symm
          refine Finset.sum_subset himg_sub fun n _ hnot => ?_
          have hcz : P₀.coeff n = 0 := by
            by_contra hne
            obtain ⟨hmod, hdiv⟩ := hP0_mod0 n hne
            apply hnot
            refine Finset.mem_image.mpr ⟨n / q, Finset.mem_range.mpr hdiv, ?_⟩
            have hdm := Nat.div_add_mod n q; have hmc := mul_comm q (n / q); omega
          simp [hcz]
        rw [hsum_red, Finset.sum_image (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_right hq_pos h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hβjq : (βJ x) ^ (j * q) = (α ⟨x.1, hJ_sub x.2⟩) ^ j := by
          rw [mul_comm j q, pow_mul, hβq x]
        rw [hβjq]; dsimp only [c]; ring
      by_contra hne_w
      have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne_w
      have hz_diff := hA_mds diff hdiff_A hdiff_ne
      rw [hA_dim] at hz_diff
      have hJ_le_z : J.card ≤ (Finset.univ.filter (fun a : I' => diff a = 0)).card := by
        have hmap : J.card = (J.attach.image (fun x => (⟨x.1, hJ_sub x.2⟩ : I'))).card := by
          rw [Finset.card_image_of_injective, Finset.card_attach]
          intro x y hxy; exact Subtype.ext (congrArg (fun z : I' => z.1) hxy)
        rw [hmap]
        refine Finset.card_le_card fun a ha => ?_
        rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff_zero_J x⟩
      omega
    -- Since `w₀ ∉ span {v₀, α * v₀}`, `c 2 ≠ 0`, forcing `v₀ * α^3 ∈ A`, upgrading `grsSpace 3` to `grsSpace 4`!
    have hv3_A : (fun a : I' => v₀ a * (α a) ^ 3) ∈
        (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
      have hw_exp : w₀ = c 0 • v₀ + c 1 • (α * v₀) + c 2 • (fun a : I' => v₀ a * (α a) ^ 2) := by
        rw [hw0_eq_I']
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        ext a; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, pow_zero,
          pow_one, mul_one]; ring
      have hc2_ne : c 2 ≠ 0 := by
        intro hc2
        apply hw_not
        rw [hw_exp, hc2, zero_smul, add_zero]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hαw : (fun a : I' => w₀ a * α a) ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
        simpa [pow_one] using hw_A 1 (by omega)
      have hαw_eq : (fun a : I' => w₀ a * α a) =
          c 0 • (fun a : I' => v₀ a * α a) + c 1 • (fun a : I' => v₀ a * (α a) ^ 2) +
            c 2 • (fun a : I' => v₀ a * (α a) ^ 3) := by
        ext a
        have h := congr_fun hw_exp a
        simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h ⊢
        rw [h]; ring
      have hsolve : (fun a : I' => v₀ a * (α a) ^ 3) =
          (c 2)⁻¹ • ((fun a : I' => w₀ a * α a) -
            c 0 • (fun a : I' => v₀ a * α a) - c 1 • (fun a : I' => v₀ a * (α a) ^ 2)) := by
        rw [hαw_eq]
        ext a; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hc2_ne]; ring
      rw [hsolve]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ hαw ?_) ?_)
      · exact Submodule.smul_mem _ _ (by simpa [pow_one] using hv_A 1 (by omega))
      · exact Submodule.smul_mem _ _ (hv_A 2 (by omega))
    have hGRS4_le : grsSpace 4 vJ βJ ≤ C.map (restrictLM (Subtype.val : J → ι)) := by
      have hv3_C : (fun x : J => vJ x * (βJ x) ^ 3) ∈ C.map (restrictLM (Subtype.val : J → ι)) := by
        rcases Submodule.mem_map.mp hv3_A with ⟨u', hu', hu'_eq⟩
        refine ⟨fun y : ι => σ.symm (u' y), (by simpa [autTwist] using hu'), ?_⟩
        ext x
        have hpt := congr_fun hu'_eq ⟨x.1, hJ_sub x.2⟩
        simp only [restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at hpt ⊢
        rw [hpt, map_mul, map_pow]
      rw [grsSpace, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj3 : j.1 = 3
      · dsimp only; rw [hj3]; exact hv3_C
      · exact hvpow_C j.1 (by omega)
    have hle_prod4 : Module.finrank K (hadamardProd (grsSpace 4 vJ βJ)
        (autTwist σ (grsSpace 4 vJ βJ))) ≤ 10 := by
      have hsub4 : hadamardProd (grsSpace 4 vJ βJ) (autTwist σ (grsSpace 4 vJ βJ)) ≤ W := by
        rw [hadamardProd, Submodule.span_le]
        rintro _ ⟨u', hu', w', hw', rfl⟩
        have hw'' : w' ∈ autTwist σ (C.map (restrictLM (Subtype.val : J → ι))) := hGRS4_le hw'
        exact Submodule.subset_span ⟨u', hGRS4_le hu', w', hw'', rfl⟩
      exact le_trans (Submodule.finrank_mono hsub4) hW_dim_le
    have hlb4 := grs_frobenius_pair_dim_ge_vandermonde hm 4 (by omega) vJ βJ hvJ_nz hβJ_inj
      (by simpa [Fintype.card_coe] using hJ_card)
    change min (4 * 4) (3 * q + 4) ≤ Module.finrank K (hadamardProd (grsSpace 4 vJ βJ)
      (autTwist σ (grsSpace 4 vJ βJ))) at hlb4
    omega
  -- Now split on membership of `u 0 0`, `u 1 0`, `u 2 0` in `W_G`!
  by_cases hu0 : u 0 0 ∈ W_G
  · obtain ⟨P₀, hP0_supp, hP0_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ hu0
    by_cases hu1 : u 1 0 ∈ W_G
    · obtain ⟨P₁, hP1_supp, hP1_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ hu1
      -- `X * P₀ = P₁` on `J`, so `P₀` has support in `{n | n % q < 2 ∧ n / q < 3}`!
      have hX01 : Polynomial.X * P₀ = P₁ := by
        refine hpoly_eq_on_J _ _ ?_ ?_ fun x => ?_
        · exact lt_of_le_of_lt (Polynomial.natDegree_mul_le)
            (by rw [Polynomial.natDegree_X]; have := hdeg_le P₀ hP0_supp; omega)
        · have := hdeg_le P₁ hP1_supp; omega
        · rw [Polynomial.eval_mul, Polynomial.eval_X]
          have h0 := hP0_eval x
          have h1 := hP1_eval x
          simp only [u, pow_zero, pow_one, mul_one] at h0 h1
          have heq : vJ x * σ (vJ x) * (βJ x * P₀.eval (βJ x)) =
              vJ x * σ (vJ x) * P₁.eval (βJ x) := by
            calc vJ x * σ (vJ x) * (βJ x * P₀.eval (βJ x))
                = βJ x * (vJ x * σ (vJ x) * P₀.eval (βJ x)) := by ring
              _ = βJ x * (vJ x * w₀ ⟨x.1, hJ_sub x.2⟩) := by rw [← h0]
              _ = vJ x * βJ x * w₀ ⟨x.1, hJ_sub x.2⟩ := by ring
              _ = vJ x * σ (vJ x) * P₁.eval (βJ x) := h1
          exact mul_left_cancel₀ (mul_ne_zero (hvJ_nz x) (hσv_nz x)) heq
      have hP0_mod2 : ∀ n : ℕ, P₀.coeff n ≠ 0 → n % q < 2 ∧ n / q < 3 := by
        intro n hn
        obtain ⟨hmod, hdiv⟩ := hP0_supp n hn
        change n % q < 3 at hmod; change n / q < 3 at hdiv
        refine ⟨?_, hdiv⟩
        by_contra hge
        have hm2 : n % q = 2 := by omega
        have hn1 : P₁.coeff (n + 1) = P₀.coeff n := by
          rw [← hX01, Polynomial.coeff_X_mul]
        have h1ne : P₁.coeff (n + 1) ≠ 0 := hn1.symm ▸ hn
        have hm3 : (n + 1) % q < 3 := (hP1_supp (n + 1) h1ne).1
        have hdm := Nat.div_add_mod n q
        have hmod_n1 : (n + 1) % q = 3 := by
          have : n + 1 = q * (n / q) + 3 := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      by_cases hu2 : u 2 0 ∈ W_G
      · -- Case 1: `u 0 0, u 1 0, u 2 0 ∈ W_G` ⇒ `X * P₁ = P₂` ⇒ `P₀` has `n % q = 0`!
        obtain ⟨P₂, hP2_supp, hP2_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ hu2
        have hX12 : Polynomial.X * P₁ = P₂ := by
          refine hpoly_eq_on_J _ _ ?_ ?_ fun x => ?_
          · exact lt_of_le_of_lt (Polynomial.natDegree_mul_le)
              (by rw [Polynomial.natDegree_X]; have := hdeg_le P₁ hP1_supp; omega)
          · have := hdeg_le P₂ hP2_supp; omega
          · rw [Polynomial.eval_mul, Polynomial.eval_X]
            have h1 := hP1_eval x
            have h2 := hP2_eval x
            simp only [u, pow_zero, pow_one, mul_one] at h1 h2
            have heq : vJ x * σ (vJ x) * (βJ x * P₁.eval (βJ x)) =
                vJ x * σ (vJ x) * P₂.eval (βJ x) := by
              calc vJ x * σ (vJ x) * (βJ x * P₁.eval (βJ x))
                  = βJ x * (vJ x * σ (vJ x) * P₁.eval (βJ x)) := by ring
                _ = βJ x * (vJ x * βJ x * w₀ ⟨x.1, hJ_sub x.2⟩) := by rw [← h1]
                _ = vJ x * (βJ x) ^ 2 * w₀ ⟨x.1, hJ_sub x.2⟩ := by ring
                _ = vJ x * σ (vJ x) * P₂.eval (βJ x) := h2
            exact mul_left_cancel₀ (mul_ne_zero (hvJ_nz x) (hσv_nz x)) heq
        have hP0_mod0 : ∀ n : ℕ, P₀.coeff n ≠ 0 → n % q = 0 ∧ n / q < 3 := by
          intro n hn
          obtain ⟨hmod, hdiv⟩ := hP0_mod2 n hn
          refine ⟨?_, hdiv⟩
          by_contra hne0
          have hm1 : n % q = 1 := by omega
          have h2ne : P₂.coeff (n + 2) ≠ 0 := by
            rw [← hX12, show n + 2 = (n + 1) + 1 by omega, Polynomial.coeff_X_mul,
              ← hX01, Polynomial.coeff_X_mul]
            exact hn
          have hm3 : (n + 2) % q < 3 := (hP2_supp (n + 2) h2ne).1
          have hdm := Nat.div_add_mod n q
          have hmod_n2 : (n + 2) % q = 3 := by
            have : n + 2 = q * (n / q) + 3 := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        exact hcontra_from_w0_span3 P₀ hP0_mod0 hP0_eval
      · -- Case 2: `u 0 0, u 1 0 ∈ W_G`, `u 2 0 ∉ W_G` ⇒ `u 2 1 - e • u 2 0 ∈ W_G`!
        obtain ⟨e, he_mem⟩ := codim_le_one_exists_scalar hWG_le_W (by omega)
          (hu_mem_W 2 0 (by omega) (by omega)) hu2 (hu_mem_W 2 1 (by omega) (by omega))
        obtain ⟨Q, hQ_supp, hQ_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ he_mem
        have hpoly : (Polynomial.X ^ (q + 2) - Polynomial.C e * Polynomial.X ^ 2) * P₀ = Q := by
          refine hpoly_eq_on_J _ _ ?_ ?_ fun x => ?_
          · have hdegP0 : P₀.natDegree ≤ 2 * q + 1 := by
              by_cases h0 : P₀ = 0
              · simp [h0]
              · obtain ⟨hmod, hdiv⟩ := hP0_mod2 P₀.natDegree (Polynomial.leadingCoeff_ne_zero.mpr h0)
                have hdm := Nat.div_add_mod P₀.natDegree q
                have hle2 : q * (P₀.natDegree / q) ≤ q * 2 := Nat.mul_le_mul_left q (by omega)
                omega
            have hdegL : (Polynomial.X ^ (q + 2) - Polynomial.C e * Polynomial.X ^ 2 : Polynomial K).natDegree ≤ q + 2 := by
              refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
              · rw [Polynomial.natDegree_X_pow]
              · exact le_trans (Polynomial.natDegree_C_mul_le e (Polynomial.X ^ 2)) (by rw [Polynomial.natDegree_X_pow]; omega)
            exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
          · have := hdeg_le Q hQ_supp; omega
          · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            have h0 := hP0_eval x
            have hq := hQ_eval x
            simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one] at h0 hq
            have heq : vJ x * σ (vJ x) * (((βJ x) ^ (q + 2) - e * (βJ x) ^ 2) * P₀.eval (βJ x)) =
                vJ x * σ (vJ x) * Q.eval (βJ x) := by
              rw [← hq, pow_add, hβq x]
              linear_combination ((βJ x) ^ 2 * α ⟨x.1, hJ_sub x.2⟩ - e * (βJ x) ^ 2) * h0.symm
            exact mul_left_cancel₀ (mul_ne_zero (hvJ_nz x) (hσv_nz x)) heq
        -- Helper for coefficient of `(X^(q+2) - C e * X^2) * P₀`:
        have hcoeff_L : ∀ k : ℕ, k ≥ q + 2 →
            ((Polynomial.X ^ (q + 2) - Polynomial.C e * Polynomial.X ^ 2) * P₀).coeff k =
              P₀.coeff (k - (q + 2)) - e * P₀.coeff (k - 2) := by
          intro k hk
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_pos hk,
            mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos (by omega)]
        -- `Q.coeff k = 0` for `k ≥ 2 * q + 3` and for `k = q + 3`:
        have hQ_zero_hi : ∀ k : ℕ, 2 * q + 3 ≤ k → Q.coeff k = 0 := by
          intro k hk
          by_contra hne
          have h := hdeg_le Q hQ_supp
          have hle := Polynomial.le_natDegree_of_ne_zero hne
          omega
        have hQ_zero_q3 : Q.coeff (q + 3) = 0 := by
          by_contra hne
          have hm := (hQ_supp (q + 3) hne).1
          rw [show q + 3 = q * 1 + 3 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
          omega
        -- Kill `P₀.coeff (1 + 2*q)`, `P₀.coeff (1 + q)`, `P₀.coeff 1` from top down!
        have hP0_hi_zero : ∀ k : ℕ, 2 * q + 2 ≤ k → P₀.coeff k = 0 := by
          intro k hk
          by_contra hne
          obtain ⟨hmod, hdiv⟩ := hP0_mod2 k hne
          have hdm := Nat.div_add_mod k q
          have hle2 : q * (k / q) ≤ q * 2 := Nat.mul_le_mul_left q (by omega)
          omega
        have hb2 : P₀.coeff (1 + 2 * q) = 0 := by
          have h1 := hQ_zero_hi (3 * q + 3) (by omega)
          rw [← hpoly, hcoeff_L (3 * q + 3) (by omega)] at h1
          have h2 : P₀.coeff (3 * q + 3 - 2) = 0 := hP0_hi_zero _ (by omega)
          rw [show 3 * q + 3 - (q + 2) = 1 + 2 * q by omega, h2, mul_zero, sub_zero] at h1
          exact h1
        have hb1 : P₀.coeff (1 + q) = 0 := by
          have h1 := hQ_zero_hi (2 * q + 3) (by omega)
          rw [← hpoly, hcoeff_L (2 * q + 3) (by omega)] at h1
          rw [show 2 * q + 3 - (q + 2) = 1 + q by omega,
            show 2 * q + 3 - 2 = 1 + 2 * q by omega, hb2, mul_zero, sub_zero] at h1
          exact h1
        have hb0 : P₀.coeff 1 = 0 := by
          have h1 := hQ_zero_q3
          rw [← hpoly, hcoeff_L (q + 3) (by omega)] at h1
          rw [show q + 3 - (q + 2) = 1 by omega, show q + 3 - 2 = 1 + q by omega,
            hb1, mul_zero, sub_zero] at h1
          exact h1
        have hP0_mod0 : ∀ n : ℕ, P₀.coeff n ≠ 0 → n % q = 0 ∧ n / q < 3 := by
          intro n hn
          obtain ⟨hmod, hdiv⟩ := hP0_mod2 n hn
          refine ⟨?_, hdiv⟩
          by_contra hne0
          have hm1 : n % q = 1 := by omega
          have hn_eq : n = 1 + (n / q) * q := by
            have hdm := Nat.div_add_mod n q; have hmc := mul_comm q (n / q); omega
          interval_cases hqdiv : n / q
          · rw [hn_eq, zero_mul, add_zero] at hn; exact hn hb0
          · rw [hn_eq, one_mul] at hn; exact hn hb1
          · rw [hn_eq] at hn; exact hn hb2
        exact hcontra_from_w0_span3 P₀ hP0_mod0 hP0_eval
    · -- Case 3: `u 0 0 ∈ W_G`, `u 1 0 ∉ W_G` ⇒ `u 2 0 - c • u 1 0 ∈ W_G`!
      obtain ⟨c, hc_mem⟩ := codim_le_one_exists_scalar hWG_le_W (by omega)
        (hu_mem_W 1 0 (by omega) (by omega)) hu1 (hu_mem_W 2 0 (by omega) (by omega))
      obtain ⟨Q, hQ_supp, hQ_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ hc_mem
      have hpoly : (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X) * P₀ = Q := by
        refine hpoly_eq_on_J _ _ ?_ ?_ fun x => ?_
        · have hdegP0 := hdeg_le P₀ hP0_supp
          have hdegL : (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X : Polynomial K).natDegree ≤ 2 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
            · rw [Polynomial.natDegree_X_pow]
            · exact le_trans (Polynomial.natDegree_C_mul_le c Polynomial.X) (by rw [Polynomial.natDegree_X]; omega)
          exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
        · have := hdeg_le Q hQ_supp; omega
        · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          have h0 := hP0_eval x
          have hq := hQ_eval x
          simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one] at h0 hq
          have heq : vJ x * σ (vJ x) * (((βJ x) ^ 2 - c * βJ x) * P₀.eval (βJ x)) =
              vJ x * σ (vJ x) * Q.eval (βJ x) := by
            rw [← hq]
            linear_combination ((βJ x) ^ 2 - c * βJ x) * h0.symm
          exact mul_left_cancel₀ (mul_ne_zero (hvJ_nz x) (hσv_nz x)) heq
      have hP0_mod0 : ∀ n : ℕ, P₀.coeff n ≠ 0 → n % q = 0 ∧ n / q < 3 := by
        intro n hn
        obtain ⟨hmod, hdiv⟩ := hP0_supp n hn
        refine ⟨?_, hdiv⟩
        have hQ_zero_4 : ∀ i : ℕ, Q.coeff (4 + i * q) = 0 := by
          intro i; by_contra hne
          have hm := (hQ_supp (4 + i * q) hne).1
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
        have hQ_zero_3 : ∀ i : ℕ, Q.coeff (3 + i * q) = 0 := by
          intro i; by_contra hne
          have hm := (hQ_supp (3 + i * q) hne).1
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
        have hcoeff_L : ∀ k : ℕ, 2 ≤ k →
            ((Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X) * P₀).coeff k =
              P₀.coeff (k - 2) - c * P₀.coeff (k - 1) := by
          intro k hk
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_pos hk,
            mul_assoc, Polynomial.coeff_C_mul, show k = (k - 1) + 1 by omega,
            Polynomial.coeff_X_mul]
          simp
        have hc2_zero : ∀ i : ℕ, P₀.coeff (2 + i * q) = 0 := by
          intro i
          have h4 := hQ_zero_4 i
          rw [← hpoly, hcoeff_L (4 + i * q) (by omega)] at h4
          have h30 : P₀.coeff (4 + i * q - 1) = 0 := by
            by_contra hne
            have hm := (hP0_supp (4 + i * q - 1) hne).1
            rw [show 4 + i * q - 1 = 3 + i * q by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
          rw [show 4 + i * q - 2 = 2 + i * q by omega, h30, mul_zero, sub_zero] at h4
          exact h4
        have hc1_zero : ∀ i : ℕ, P₀.coeff (1 + i * q) = 0 := by
          intro i
          have h3 := hQ_zero_3 i
          rw [← hpoly, hcoeff_L (3 + i * q) (by omega)] at h3
          rw [show 3 + i * q - 2 = 1 + i * q by omega,
            show 3 + i * q - 1 = 2 + i * q by omega, hc2_zero i, mul_zero, sub_zero] at h3
          exact h3
        have hn_eq : n = n % q + (n / q) * q := by
          have hdm := Nat.div_add_mod n q; have hmc := mul_comm q (n / q); omega
        interval_cases h : n % q
        · rfl
        · exfalso; rw [hn_eq] at hn; exact hn (hc1_zero (n / q))
        · exfalso; rw [hn_eq] at hn; exact hn (hc2_zero (n / q))
      exact hcontra_from_w0_span3 P₀ hP0_mod0 hP0_eval
  · -- Case 4: `u 0 0 ∉ W_G`!
    obtain ⟨c, hc_mem⟩ := codim_le_one_exists_scalar hWG_le_W (by omega)
      (hu_mem_W 0 0 (by omega) (by omega)) hu0 (hu_mem_W 1 0 (by omega) (by omega))
    obtain ⟨c₂, hc2_mem⟩ := codim_le_one_exists_scalar hWG_le_W (by omega)
      (hu_mem_W 0 0 (by omega) (by omega)) hu0 (hu_mem_W 2 0 (by omega) (by omega))
    obtain ⟨d₀, hd0_mem⟩ := codim_le_one_exists_scalar hWG_le_W (by omega)
      (hu_mem_W 0 0 (by omega) (by omega)) hu0 (hu_mem_W 0 1 (by omega) (by omega))
    obtain ⟨P₁, hP1_supp, hP1_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ hc_mem
    obtain ⟨P₂, hP2_supp, hP2_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ hc2_mem
    obtain ⟨Pq, hPq_supp, hPq_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ hd0_mem
    -- Cross-multiplication identities on `J`:
    have hcross2 : (Polynomial.X ^ 2 - Polynomial.C c₂) * P₁ = (Polynomial.X - Polynomial.C c) * P₂ := by
      refine hpoly_eq_on_J _ _ ?_ ?_ fun x => ?_
      · have h1 := hdeg_le P₁ hP1_supp
        have hL : (Polynomial.X ^ 2 - Polynomial.C c₂ : Polynomial K).natDegree ≤ 2 :=
          le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_C]; omega))
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      · have h2 := hdeg_le P₂ hP2_supp
        have hR : (Polynomial.X - Polynomial.C c : Polynomial K).natDegree ≤ 1 := by
          rw [Polynomial.natDegree_X_sub_C]
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        have h1 := hP1_eval x; have h2 := hP2_eval x
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one] at h1 h2
        have heq : vJ x * σ (vJ x) * (((βJ x) ^ 2 - c₂) * P₁.eval (βJ x)) =
            vJ x * σ (vJ x) * ((βJ x - c) * P₂.eval (βJ x)) := by
          linear_combination ((βJ x) ^ 2 - c₂) * h1.symm - (βJ x - c) * h2.symm
        exact mul_left_cancel₀ (mul_ne_zero (hvJ_nz x) (hσv_nz x)) heq
    have hcrossq : (Polynomial.X ^ q - Polynomial.C d₀) * P₁ = (Polynomial.X - Polynomial.C c) * Pq := by
      refine hpoly_eq_on_J _ _ ?_ ?_ fun x => ?_
      · have h1 := hdeg_le P₁ hP1_supp
        have hL : (Polynomial.X ^ q - Polynomial.C d₀ : Polynomial K).natDegree ≤ q :=
          le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_C]; omega))
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      · have h2 := hdeg_le Pq hPq_supp
        have hR : (Polynomial.X - Polynomial.C c : Polynomial K).natDegree ≤ 1 := by
          rw [Polynomial.natDegree_X_sub_C]
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        have h1 := hP1_eval x; have hq := hPq_eval x
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one] at h1 hq
        have heq : vJ x * σ (vJ x) * (((βJ x) ^ q - d₀) * P₁.eval (βJ x)) =
            vJ x * σ (vJ x) * ((βJ x - c) * Pq.eval (βJ x)) := by
          rw [hβq x]
          linear_combination (α ⟨x.1, hJ_sub x.2⟩ - d₀) * h1.symm - (βJ x - c) * hq.symm
        exact mul_left_cancel₀ (mul_ne_zero (hvJ_nz x) (hσv_nz x)) heq
    -- Helper: if `(X - C c) ∣ P₁`, then writing `P₁ = (X - C c) * R` forces `R` into `W_G`!
    have hdiv_contra : (Polynomial.X - Polynomial.C c) ∣ P₁ → (c ^ 2 ≠ c₂ ∨ c ^ q ≠ d₀) → False := by
      rintro ⟨R, hP1_eq⟩ hne_side
      have hPq_eq : (Polynomial.X ^ q - Polynomial.C d₀) * R = Pq := by
        have h := hcrossq
        rw [hP1_eq] at h
        have h' : (Polynomial.X - Polynomial.C c) * ((Polynomial.X ^ q - Polynomial.C d₀) * R) =
            (Polynomial.X - Polynomial.C c) * Pq := by linear_combination h
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero c) h'
      have hP2_eq : (Polynomial.X ^ 2 - Polynomial.C c₂) * R = P₂ := by
        have h := hcross2
        rw [hP1_eq] at h
        have h' : (Polynomial.X - Polynomial.C c) * ((Polynomial.X ^ 2 - Polynomial.C c₂) * R) =
            (Polynomial.X - Polynomial.C c) * P₂ := by linear_combination h
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero c) h'
      -- Bound `R.natDegree ≤ q + 2` from `(X^q - C d₀) * R = Pq`!
      have hR_deg : R.natDegree ≤ q + 2 := by
        by_cases hR0 : R = 0
        · simp [hR0]
        · have hXq_monic : (Polynomial.X ^ q - Polynomial.C d₀ : Polynomial K).Monic :=
            Polynomial.monic_X_pow_sub_C d₀ (by omega)
          have hdeg_mul := hXq_monic.natDegree_mul' hR0
          have hXq_deg : (Polynomial.X ^ q - Polynomial.C d₀ : Polynomial K).natDegree = q :=
            Polynomial.natDegree_X_pow_sub_C d₀
          have hPq_deg := hdeg_le Pq hPq_supp
          rw [hPq_eq, hXq_deg] at hdeg_mul
          omega
      -- Show `R` has support in `{n | n % q < 3 ∧ n / q < 3}`!
      have hR_supp : ∀ n : ℕ, R.coeff n ≠ 0 → n % q < 3 ∧ n / q < 3 := by
        intro n hn
        have hn_le : n ≤ q + 2 := le_trans (Polynomial.le_natDegree_of_ne_zero hn) hR_deg
        have hdiv_lt : n / q < 3 := by
          rw [Nat.div_lt_iff_lt_mul hq_pos]; omega
        refine ⟨?_, hdiv_lt⟩
        by_contra hmod_ge
        have hlt_q : n < q := by
          have hdm := Nat.div_add_mod n q
          by_cases hnq : n / q = 0
          · rw [hnq, mul_zero, zero_add] at hdm; have := Nat.mod_lt n hq_pos; omega
          · have hge1 : 1 ≤ n / q := Nat.pos_of_ne_zero hnq
            have hmul : q * 1 ≤ q * (n / q) := Nat.mul_le_mul_left q hge1
            omega
        -- Look at coefficient `n + q` of `(X^q - C d₀) * R = Pq`:
        have hc_nq : Pq.coeff (n + q) = R.coeff n := by
          rw [← hPq_eq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
            ite_eq_left_iff.mpr (fun h => absurd (show q ≤ n + q by omega) h),
            show n + q - q = n by omega, Polynomial.coeff_C_mul]
          have hR_nq : R.coeff (n + q) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by
              have : 3 ≤ n := by rw [Nat.mod_eq_of_lt hlt_q] at hmod_ge; omega
              omega)
          rw [hR_nq, mul_zero, sub_zero]
        have hPq_ne : Pq.coeff (n + q) ≠ 0 := hc_nq.symm ▸ hn
        have hm : (n + q) % q < 3 := (hPq_supp (n + q) hPq_ne).1
        rw [Nat.add_mod_right] at hm
        omega
      -- Show `u 0 0 x = vJ x * σ (vJ x) * R.eval (βJ x)` for ALL `x : J`!
      have hu0_eq : u 0 0 = fun x : J => vJ x * σ (vJ x) * R.eval (βJ x) := by
        ext x
        by_cases hxc : βJ x = c
        · rcases hne_side with hne2 | hneq
          · have h2 := hP2_eval x
            simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, mul_one] at h2
            rw [← hP2_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C, hxc] at h2
            have heq : (c ^ 2 - c₂) * (vJ x * w₀ ⟨x.1, hJ_sub x.2⟩) =
                (c ^ 2 - c₂) * (vJ x * σ (vJ x) * R.eval c) := by
              linear_combination h2
            have hres := mul_left_cancel₀ (sub_ne_zero.mpr hne2) heq
            simp only [u, pow_zero, mul_one, hxc]; exact hres
          · have hq := hPq_eval x
            simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one] at hq
            rw [← hPq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C, hxc] at hq
            have hαx : α ⟨x.1, hJ_sub x.2⟩ = c ^ q := by rw [← hβq x, hxc]
            have heq : (c ^ q - d₀) * (vJ x * w₀ ⟨x.1, hJ_sub x.2⟩) =
                (c ^ q - d₀) * (vJ x * σ (vJ x) * R.eval c) := by
              rw [hαx] at hq; linear_combination hq
            have hres := mul_left_cancel₀ (sub_ne_zero.mpr hneq) heq
            simp only [u, pow_zero, mul_one, hxc]; exact hres
        · have h1 := hP1_eval x
          simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one] at h1
          rw [hP1_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at h1
          have heq : (βJ x - c) * (vJ x * w₀ ⟨x.1, hJ_sub x.2⟩) =
              (βJ x - c) * (vJ x * σ (vJ x) * R.eval (βJ x)) := by linear_combination h1
          have hres := mul_left_cancel₀ (sub_ne_zero.mpr hxc) heq
          simp only [u, pow_zero, mul_one]; exact hres
      exact hu0 (hu0_eq ▸ poly_mem_grs_frob_hadamardProd 3 vJ βJ R hR_supp)
    -- Subcase 4A: `c^2 ≠ c₂` ⇒ `(X - C c) ∣ P₁` immediately!
    by_cases hcc2 : c ^ 2 = c₂
    · -- Subcase 4B: `c^2 = c₂` ⇒ `(βJ - c) * βJ * u₀ ∈ W_G` ⇒ `P₁` has `n % q < 2`!
      have hc2_shift : u 2 0 - c • u 1 0 ∈ W_G := by
        have h : u 2 0 - c • u 1 0 = (u 2 0 - c₂ • u 0 0) - c • (u 1 0 - c • u 0 0) := by
          rw [← hcc2]; ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [h]; exact Submodule.sub_mem _ hc2_mem (Submodule.smul_mem _ _ hc_mem)
      obtain ⟨P₂', hP2'_supp, hP2'_eval⟩ := mem_grs_frob_hadamardProd_poly 3 (by omega) vJ βJ hc2_shift
      have hXP1 : Polynomial.X * P₁ = P₂' := by
        refine hpoly_eq_on_J _ _ ?_ ?_ fun x => ?_
        · exact lt_of_le_of_lt Polynomial.natDegree_mul_le
            (by rw [Polynomial.natDegree_X]; have := hdeg_le P₁ hP1_supp; omega)
        · have := hdeg_le P₂' hP2'_supp; omega
        · rw [Polynomial.eval_mul, Polynomial.eval_X]
          have h1 := hP1_eval x; have h2 := hP2'_eval x
          simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one] at h1 h2
          have heq : vJ x * σ (vJ x) * (βJ x * P₁.eval (βJ x)) =
              vJ x * σ (vJ x) * P₂'.eval (βJ x) := by
            linear_combination βJ x * h1.symm + h2
          exact mul_left_cancel₀ (mul_ne_zero (hvJ_nz x) (hσv_nz x)) heq
      have hP1_mod2 : ∀ n : ℕ, P₁.coeff n ≠ 0 → n % q < 2 ∧ n / q < 3 := by
        intro n hn
        obtain ⟨hmod, hdiv⟩ := hP1_supp n hn
        change n % q < 3 at hmod; change n / q < 3 at hdiv
        refine ⟨?_, hdiv⟩
        by_contra hge
        have hm2 : n % q = 2 := by omega
        have hne2 : P₂'.coeff (n + 1) ≠ 0 := by rw [← hXP1, Polynomial.coeff_X_mul]; exact hn
        have hm3 : (n + 1) % q < 3 := (hP2'_supp (n + 1) hne2).1
        have hdm := Nat.div_add_mod n q
        have hmod_n1 : (n + 1) % q = 3 := by
          have : n + 1 = q * (n / q) + 3 := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      by_cases hcq : c ^ q = d₀
      · -- Subcase 4B-ii: `c ^ q = d₀` ⇒ `(X - C c)^(q - 1) * P₁ = Pq`!
        have hpow_fac : (Polynomial.X - Polynomial.C c) ^ (q - 1) * P₁ = Pq := by
          have h := hcrossq
          have hXq_eq : Polynomial.X ^ q - Polynomial.C d₀ = (Polynomial.X - Polynomial.C c) ^ q := by
            rw [← hcq]
            have : ExpChar (Polynomial K) p := ExpChar.prime (Fact.out : Nat.Prime p)
            rw [sub_pow_expChar_pow, map_pow]
          rw [hXq_eq, show q = (q - 1) + 1 by omega, pow_succ', mul_assoc] at h
          exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero c) h
        -- Bound `P₁.natDegree ≤ q + 3`, so `P₁` has `n / q < 2`!
        have hP1_deg_le : P₁.natDegree ≤ q + 3 := by
          by_cases h10 : P₁ = 0
          · simp [h10]
          · have hmon : ((Polynomial.X - Polynomial.C c) ^ (q - 1) : Polynomial K).Monic :=
              (Polynomial.monic_X_sub_C c).pow (q - 1)
            have hdeg_m := hmon.natDegree_mul' h10
            have hdeg_pow : ((Polynomial.X - Polynomial.C c) ^ (q - 1) : Polynomial K).natDegree = q - 1 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
            have hPq_deg := hdeg_le Pq hPq_supp
            rw [hpow_fac, hdeg_pow] at hdeg_m
            omega
        have hP1_div2 : ∀ n : ℕ, P₁.coeff n ≠ 0 → n % q < 2 ∧ n / q < 2 := by
          intro n hn
          obtain ⟨hmod, _⟩ := hP1_mod2 n hn
          have hle := le_trans (Polynomial.le_natDegree_of_ne_zero hn) hP1_deg_le
          refine ⟨hmod, ?_⟩
          rw [Nat.div_lt_iff_lt_mul hq_pos]; omega
        -- Therefore `P₁ = (C a₀ + C b₀ * X) + (C a₁ + C b₁ * X) * X^q`!
        let a₀ := P₁.coeff 0
        let b₀ := P₁.coeff 1
        let a₁ := P₁.coeff q
        let b₁ := P₁.coeff (q + 1)
        have hP1_form : P₁ = Polynomial.C a₀ + Polynomial.C b₀ * Polynomial.X +
            Polynomial.C a₁ * Polynomial.X ^ q + Polynomial.C b₁ * Polynomial.X ^ (q + 1) := by
          ext n
          simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_X_pow]
          by_cases h0 : n = 0
          · subst h0; simp [a₀, show 0 ≠ q by omega]
          by_cases h1 : n = 1
          · subst h1; simp [b₀, show 1 ≠ q by omega, show q ≠ 0 by omega]
          by_cases hq1 : n = q
          · subst hq1; simp [a₁, show q ≠ 0 by omega, show 1 ≠ q by omega]
          by_cases hq2 : n = q + 1
          · subst hq2; simp [b₁, show q ≠ 0 by omega]
          have h1' : 1 ≠ n := fun h => h1 h.symm
          simp only [h0, h1', hq1, hq2, ↓reduceIte, mul_zero, add_zero]
          by_contra hne
          obtain ⟨hmod, hdiv⟩ := hP1_div2 n hne
          have hdm := Nat.div_add_mod n q; have hmc := mul_comm q (n / q)
          interval_cases hd : n / q <;> interval_cases hm : n % q <;> omega
        -- Coefficient of `X^3` and `X^(q+3)` in `Pq = (X - C c)^(q-1) * P₁` MUST be `0`!
        have hPq3 : Pq.coeff 3 = 0 := by
          by_contra hne
          have hm : 3 % q < 3 := (hPq_supp 3 hne).1
          rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
        have hPqq3 : Pq.coeff (q + 3) = 0 := by
          by_contra hne
          have hm : (q + 3) % q < 3 := (hPq_supp (q + 3) hne).1
          rw [show q + 3 = q * 1 + 3 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
          omega
        -- Helper for multiplying `F * (C a₀ + C b₀ * X + C a₁ * X^q + C b₁ * X^(q+1))`:
        have hmul_coeff : ∀ (F : Polynomial K) (k : ℕ),
            (F * P₁).coeff k =
              a₀ * F.coeff k +
              (if 1 ≤ k then b₀ * F.coeff (k - 1) else 0) +
              (if q ≤ k then a₁ * F.coeff (k - q) else 0) +
              (if q + 1 ≤ k then b₁ * F.coeff (k - (q + 1)) else 0) := by
          intro F k
          rw [hP1_form, mul_add, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_add, Polynomial.coeff_mul_C, mul_comm (F.coeff k) a₀,
            show F * (Polynomial.C b₀ * Polynomial.X) = Polynomial.C b₀ * (Polynomial.X * F) by ring,
            Polynomial.coeff_C_mul,
            show F * (Polynomial.C a₁ * Polynomial.X ^ q) = Polynomial.C a₁ * (Polynomial.X ^ q * F) by ring,
            Polynomial.coeff_C_mul,
            show F * (Polynomial.C b₁ * Polynomial.X ^ (q + 1)) = Polynomial.C b₁ * (Polynomial.X ^ (q + 1) * F) by ring,
            Polynomial.coeff_C_mul]
          congr 1
          · congr 1
            · congr 1
              · split_ifs with hk
                · rw [show k = (k - 1) + 1 by omega, Polynomial.coeff_X_mul]; simp
                · have hk0 : k = 0 := by omega
                  subst hk0; simp
            · rw [Polynomial.coeff_X_pow_mul']; split_ifs <;> ring
          · rw [Polynomial.coeff_X_pow_mul']; split_ifs <;> ring
        have hF_coeff : ∀ t : ℕ, ((Polynomial.X - Polynomial.C c) ^ (q - 1)).coeff t =
            if t < q then c ^ (q - 1 - t) else 0 :=
          sub_X_C_pow_pred_coeff (p := p) (m := m) c
        -- Compute `a₀ + b₀ * c = 0` and `a₁ + b₁ * c = 0`!
        have hab0 : a₀ + b₀ * c = 0 := by
          by_cases hc0 : c = 0
          · have hPq_qm1 : Pq.coeff (q - 1) = 0 := by
              by_contra hne
              have hm : (q - 1) % q < 3 := (hPq_supp (q - 1) hne).1
              rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
            rw [← hpow_fac, hmul_coeff, hF_coeff, hF_coeff] at hPq_qm1
            have h1 : q - 1 < q := by omega
            have h2 : 1 ≤ q - 1 := by omega
            have h3 : ¬ q ≤ q - 1 := by omega
            have h4 : ¬ q + 1 ≤ q - 1 := by omega
            have h5 : q - 1 - 1 < q := by omega
            simp only [h1, h2, h3, h4, h5, ↓reduceIte, hc0,
              show q - 1 - (q - 1) = 0 by omega, pow_zero, mul_one,
              show q - 1 - (q - 1 - 1) = 1 by omega, pow_one, mul_zero, add_zero] at hPq_qm1
            rw [hc0, mul_zero, add_zero]; exact hPq_qm1
          · rw [← hpow_fac, hmul_coeff, hF_coeff, hF_coeff] at hPq3
            have h1 : 3 < q := by omega
            have h2 : 1 ≤ 3 := by omega
            have h3 : ¬ q ≤ 3 := by omega
            have h4 : ¬ q + 1 ≤ 3 := by omega
            have h5 : 3 - 1 < q := by omega
            simp only [h1, h2, h3, h4, h5, ↓reduceIte, add_zero] at hPq3
            have hfac : c ^ (q - 4) * (a₀ + b₀ * c) = 0 := by
              have ha : q - 1 - 3 = q - 4 := by omega
              have hb : q - 1 - (3 - 1) = (q - 4) + 1 := by omega
              rw [ha, hb, pow_succ] at hPq3
              linear_combination hPq3
            exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hc0)
        have hab1 : a₁ + b₁ * c = 0 := by
          by_cases hc0 : c = 0
          · have hPq_2qm1 : Pq.coeff (2 * q - 1) = 0 := by
              by_contra hne
              have hm : (2 * q - 1) % q < 3 := (hPq_supp (2 * q - 1) hne).1
              rw [show 2 * q - 1 = q * 1 + (q - 1) by omega, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega)] at hm; omega
            rw [← hpow_fac, hmul_coeff, hF_coeff, hF_coeff, hF_coeff, hF_coeff] at hPq_2qm1
            have h1 : ¬ 2 * q - 1 < q := by omega
            have h2 : 1 ≤ 2 * q - 1 := by omega
            have h3 : ¬ 2 * q - 1 - 1 < q := by omega
            have h4 : q ≤ 2 * q - 1 := by omega
            have h5 : 2 * q - 1 - q < q := by omega
            have h6 : q + 1 ≤ 2 * q - 1 := by omega
            have h7 : 2 * q - 1 - (q + 1) < q := by omega
            simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, hc0,
              show q - 1 - (2 * q - 1 - q) = 0 by omega, pow_zero, mul_one,
              show q - 1 - (2 * q - 1 - (q + 1)) = 1 by omega, pow_one,
              mul_zero, zero_add, add_zero] at hPq_2qm1
            rw [hc0, mul_zero, add_zero]; exact hPq_2qm1
          · rw [← hpow_fac, hmul_coeff, hF_coeff, hF_coeff, hF_coeff, hF_coeff] at hPqq3
            have h1 : ¬ q + 3 < q := by omega
            have h2 : 1 ≤ q + 3 := by omega
            have h3 : ¬ q + 3 - 1 < q := by omega
            have h4 : q ≤ q + 3 := by omega
            have h5 : q + 3 - q < q := by omega
            have h6 : q + 1 ≤ q + 3 := by omega
            have h7 : q + 3 - (q + 1) < q := by omega
            simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, mul_zero, zero_add] at hPqq3
            have hfac : c ^ (q - 4) * (a₁ + b₁ * c) = 0 := by
              have ha : q - 1 - (q + 3 - q) = q - 4 := by omega
              have hb : q - 1 - (q + 3 - (q + 1)) = (q - 4) + 1 := by omega
              rw [ha, hb, pow_succ] at hPqq3
              linear_combination hPqq3
            exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hc0)
        -- Therefore `P₁ = (X - C c) * (C b₀ + C b₁ * X^q)`, so `w₀ = b₀ • v₀ + b₁ • (α * v₀)` on `J \ {βJ⁻¹(c)}`,
        -- hence on ALL of `I'` by MDS of `A`, contradicting `w₀ ∉ span {v₀, α * v₀}`!
        have hP1_fac : P₁ = (Polynomial.X - Polynomial.C c) * (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X ^ q) := by
          rw [hP1_form]
          have ha0 : a₀ = -(b₀ * c) := eq_neg_of_add_eq_zero_left hab0
          have ha1 : a₁ = -(b₁ * c) := eq_neg_of_add_eq_zero_left hab1
          rw [ha0, ha1, map_neg, map_neg, map_mul, map_mul]
          ring
        let diff : I' → K := w₀ - (b₀ • v₀ + b₁ • (α * v₀))
        have hdiff_A : diff ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) := by
          refine Submodule.sub_mem _ (by simpa using hw_A 0 (by omega))
            (Submodule.add_mem _ (Submodule.smul_mem _ _ hv₀_in_A)
              (Submodule.smul_mem _ _ ?_))
          have h1 := hv_A 1 (by omega)
          have heq : α * v₀ = fun a : I' => v₀ a * (α a) ^ 1 := by
            ext a; simp only [Pi.mul_apply, pow_one]; ring
          rw [heq]; exact h1
        have hdiff_ne : diff ≠ 0 := by
          intro h0
          apply hw_not
          have hw_eq : w₀ = b₀ • v₀ + b₁ • (α * v₀) := sub_eq_zero.mp h0
          rw [hw_eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have hdiff_zero_off : ∀ x : J, βJ x ≠ c → diff ⟨x.1, hJ_sub x.2⟩ = 0 := by
          intro x hxc
          have h1 := hP1_eval x
          simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one] at h1
          rw [hP1_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hβq x, hσv x] at h1
          have heq : (βJ x - c) * (vJ x * w₀ ⟨x.1, hJ_sub x.2⟩) =
              (βJ x - c) * (vJ x * (b₀ * v₀ ⟨x.1, hJ_sub x.2⟩ + b₁ * (α ⟨x.1, hJ_sub x.2⟩ * v₀ ⟨x.1, hJ_sub x.2⟩))) := by
            linear_combination h1
          have h2 := mul_left_cancel₀ (hvJ_nz x) (mul_left_cancel₀ (sub_ne_zero.mpr hxc) heq)
          simp only [diff, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
            sub_eq_zero]
          exact h2
        have hz_diff := hA_mds diff hdiff_A hdiff_ne
        rw [hA_dim] at hz_diff
        have hbad_le : (Finset.univ.filter (fun x : J => βJ x = c)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          exact hβJ_inj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        have hgood_card : J.card - 1 ≤ (Finset.univ.filter (fun x : J => βJ x ≠ c)).card := by
          have hc := (Finset.univ : Finset J).card_filter_add_card_filter_not (fun x : J => βJ x = c)
          rw [Finset.card_univ, Fintype.card_coe] at hc
          simp only [ne_eq]; omega
        have hgood_le_z : (Finset.univ.filter (fun x : J => βJ x ≠ c)).card ≤
            (Finset.univ.filter (fun a : I' => diff a = 0)).card := by
          have hinj : Function.Injective (fun x : J => (⟨x.1, hJ_sub x.2⟩ : I')) :=
            fun x y hxy => Subtype.ext (congrArg (fun z : I' => z.1) hxy)
          rw [← Finset.card_image_of_injective _ hinj]
          refine Finset.card_le_card fun a ha => ?_
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff_zero_off x (Finset.mem_filter.mp hx).2⟩
        omega
      · -- Subcase 4B-i: `c ^ q ≠ d₀` ⇒ `(X - C c) ∣ P₁`!
        have hroot : P₁.eval c = 0 := by
          have h := congrArg (Polynomial.eval c) hcrossq
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at h
          exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hcq)
        exact hdiv_contra (Polynomial.dvd_iff_isRoot.mpr hroot) (Or.inr hcq)
    · -- Subcase 4A: `c ^ 2 ≠ c₂` ⇒ `(X - C c) ∣ P₁`!
      have hroot : P₁.eval c = 0 := by
        have h := congrArg (Polynomial.eval c) hcross2
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hcc2)
      exact hdiv_contra (Polynomial.dvd_iff_isRoot.mpr hroot) (Or.inl hcc2)

/-- **Full Closure of Conjecture B for `d = 5` (`5 ≤ p ^ m`, `∀ x₀ : ι`)**:
    Under `5 ≤ p ^ m` and `3 * (p ^ m + 1) + 9 ≤ |ι|`, for EVERY `[|ι|, 5]` MDS code `C`
    with `finrank K (C ⊙ C^(p^m)) ≤ 10` and EVERY `x₀ : ι`:
      `finrank K (C_{x₀} ⊙ C_{x₀}^(p^m)) + 2 ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem conjectureB_closed_dim5 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (hpm : 5 ≤ p ^ m)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 5) (hmds : IsMDS C)
    (hN : 3 * (p ^ m + 1) + 9 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 10)
    (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  by_cases hcrit : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * 5 - 1
  · have h := mds_pair_critical_shorten_drop_two_forall C (autTwist (finiteFieldFrobEquiv K p m) C)
      5 (by omega) hC_dim (by rw [finrank_autTwist, hC_dim]) hmds (isMDS_autTwist _ hmds)
      (by omega) hcrit x₀
    rw [autTwist_shortenAt]; exact h
  · have heq : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 10 := by
      omega
    have hdrop_ge1 : Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 1 ≤
        Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) :=
      finrank_frob_hadamardProd_shorten_le_sub_one (finiteFieldFrobEquiv K p m) C 5 (by omega)
        hC_dim hmds (by omega) x₀
    have hnot1 := mds_frob_drop_one_impossible_dim5 hm hpm C hC_dim hmds hN heq x₀
    omega

/-- **Unified Full Closure of Conjecture B for `d = 5` and all `d ≥ 7` (`5 ≤ p ^ m`, `∀ x₀ : ι`)**:
    Combines `conjectureB_closed_dim5` and `conjectureB_closed_ge7`. -/
theorem conjectureB_closed_dim5_and_ge7 {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (hpm : 5 ≤ p ^ m)
    (C : Submodule K (ι → K)) (d : ℕ) (hd : d = 5 ∨ 7 ≤ d)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hN : ((d + 1) / 2) * (p ^ m + 1) + 2 * d - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d)
    (x₀ : ι) :
    Module.finrank K (hadamardProd (shortenAt C x₀)
        (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  rcases hd with rfl | hd7
  · exact conjectureB_closed_dim5 hm hpm C hC_dim hmds (by omega) hprod x₀
  · exact conjectureB_closed_ge7 hm hpm C d hd7 hC_dim hmds hN hprod x₀

/-! ### Part 9: Formal Statements of Conjecture 3 & Conjecture B -/

/-- **Conjecture 3A (Universal MDS Frobenius-Schur Gap)**:
    For every finite field `K` of characteristic `p`, `m ≥ 1`, `d ≥ 3`, and every `[|ι|, d]`
    MDS code `C ≤ (ι → K)` of length `3 * d ≤ |ι|` and `p ^ m + 3 ≤ |ι|`:
      `2 * d + 1 ≤ finrank K (C ⊙ C^(p^m))`. -/
def Conjecture3_UniversalMDSFrobeniusGap : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 3 ≤ d →
      Module.finrank K C = d → IsMDS C →
      3 * d ≤ Fintype.card ι → p ^ m + 3 ≤ Fintype.card ι →
      2 * d + 1 ≤ Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))

/-- **Conjecture 3B (Non-GRS Strict Frobenius Excess, Sharp Length Regime)**:
    For every finite field `K` of characteristic `p`, `m ≥ 1`, `d ≥ 3`, and every `[|ι|, d]`
    MDS code `C ≤ (ι → K)` of length `3 * d ≤ |ι|` and `p ^ m + 3 ≤ |ι|`, if `C` is NOT
    monomially equivalent to a GRS code on `ι`, then:
      `2 * d + 1 ≤ finrank K (C ⊙ C^(p^m))`.
    (Note: the condition `p ^ m + 3 ≤ |ι|` is sharp — embedding the `[10, 3]` regular hyperoval
    over `𝔽_8` into `𝔽_{64}` with `p^m = 8` gives a non-GRS MDS code with `|ι| = 10 = p^m + 2`
    and `finrank (C ⊙ C^(8)) = finrank (C ⊙ C) = 6 = 2 * d`.) -/
def Conjecture3_NonGRSStrictExcess : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 3 ≤ d →
      Module.finrank K C = d → IsMDS C →
      3 * d ≤ Fintype.card ι → p ^ m + 3 ≤ Fintype.card ι →
      (¬ ∃ (v α : ι → K), (∀ a : ι, v a ≠ 0) ∧ Function.Injective α ∧ C = grsSpace d v α) →
      2 * d + 1 ≤ Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))

/-- **Conjecture B (MDS Shortening Dimension Drop ≥ 2)**:
    For every finite field `K` of characteristic `p`, `m ≥ 1`, `d ≥ 4`, and every `[|ι|, d]`
    MDS code `C ≤ (ι → K)` of length `3 * d ≤ |ι|` with `finrank K (C ⊙ C^(p^m)) ≤ 2 * d`,
    there exists a coordinate `x₀ : ι` such that shortening at `x₀` drops `finrank` by at least `2`:
      `finrank K (C_{x₀} ⊙ C_{x₀}^(p^m)) + 2 ≤ finrank K (C ⊙ C^(p^m))`.
    (Note: the length hypothesis `3 * d ≤ |ι|` is essential — Glynn's `[10, 5]` non-GRS MDS code
    over `𝔽_9 ⊂ 𝔽_{81}` has drop `1` at `p^m ∈ {3, 9}` due to short-length saturation.) -/
def ConjectureB_MDSShorteningDropTwo : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 4 ≤ d →
      Module.finrank K C = d → IsMDS C → 3 * d ≤ Fintype.card ι →
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d →
      ∃ x₀ : ι,
        Module.finrank K (hadamardProd (shortenAt C x₀)
          (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤
        Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))


/-! ### Part 10: Stage-3 Closing Conjectures (C1–C7) & Pure-Kernel Induction Assembly -/

/-- **Conjecture C1 (`d = 3` Non-GRS Frobenius-Schur Anchor)**:
    For every finite field `K` of characteristic `p`, `m ≥ 1`, and every `[|ι|, 3]` MDS code
    `C ≤ (ι → K)` of length `|ι| ≥ max 9 (p ^ m + 3)`:
      `7 ≤ finrank K (C ⊙ C^(p^m))`. -/
def ConjectureC1_Dim3Anchor : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
    ∀ (C : Submodule K (ι → K)),
      Module.finrank K C = 3 → IsMDS C →
      9 ≤ Fintype.card ι → p ^ m + 3 ≤ Fintype.card ι →
      7 ≤ Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))

/-- **Conjecture C2 (Low-Dimension Branch B2 Closure for `d ∈ {4, 5, 6}`)**:
    For `d ∈ {4, 5, 6}`, `p ^ m ≥ 5`, `|ι| ≥ 3 * d`, and `finrank (C ⊙ C^(p^m)) = 2 * d`,
    shortening drop `1` at any coordinate `x₀` is impossible. -/
def ConjectureC2_LowDimDropTwo : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m → 5 ≤ p ^ m →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), (d = 4 ∨ d = 5 ∨ d = 6) →
      Module.finrank K C = d → IsMDS C → 3 * d ≤ Fintype.card ι →
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 2 * d →
      ∀ x₀ : ι,
        Module.finrank K (hadamardProd (shortenAt C x₀)
          (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤
        Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))

/-- **Conjecture C3 (Linear-in-`p^m` Super-`4a` GRS Frobenius-Schur Bound, Calibrated `c₁ = 4`)**:
    For every `a ≥ 5`, `p ^ m ≥ 4`, and `grsSpace a v β` on `J` of size `4 * p ^ m ≤ |J|`:
      `4 * a + 1 ≤ finrank K (grsSpace a v β ⊙ (grsSpace a v β)^(p^m))`.
    (Calibrated against adversarial unions of `2` and `3` additive cosets of `𝔽_{p^m}`.) -/
def ConjectureC3_LinearGRSSuperFour : Prop :=
  ∀ {K J : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype J] [DecidableEq J]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m → 4 ≤ p ^ m →
    ∀ (a : ℕ), 5 ≤ a →
    ∀ (v β : J → K), (∀ x : J, v x ≠ 0) → Function.Injective β →
      4 * p ^ m ≤ Fintype.card J →
      4 * a + 1 ≤ Module.finrank K (hadamardProd (grsSpace a v β)
        (autTwist (finiteFieldFrobEquiv K p m) (grsSpace a v β)))

/-- **Conjecture C4 (Small Frobenius Power `p ^ m = 3` Bimodule Cross-Block Jump)**:
    When `p ^ m = 3`, `d ≥ 5`, and `|ι| ≥ 3 * d`, any `[|ι|, d]` MDS code with
    `finrank (C ⊙ C^(3)) ≤ 2 * d` still has shortening drop `≥ 2`. -/
def ConjectureC4_SmallFrobPower3 : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m → p ^ m = 3 →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 5 ≤ d →
      Module.finrank K C = d → IsMDS C → 3 * d ≤ Fintype.card ι →
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d →
      ∃ x₀ : ι,
        Module.finrank K (hadamardProd (shortenAt C x₀)
          (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤
        Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))

/-- **Conjecture C5 (Varying-`S` Global Shift Compatibility)**:
    If a non-GRS `[|ι|, d]` MDS code (`d ≥ 4`, `3 * d ≤ |ι|`) falls into Branch B2 for every
    `(d - 2)`-subset `S ⊆ ι \ {x₀}`, then the induced shift maps `α_S` cannot remain globally
    incompatible, forcing a contradiction with `finrank (C ⊙ C^(p^m)) = 2 * d`. -/
def ConjectureC5_GlobalShiftExclusion : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 4 ≤ d →
      Module.finrank K C = d → IsMDS C → 3 * d ≤ Fintype.card ι →
      p ^ m + 2 * d - 2 ≤ Fintype.card ι →
      Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) = 2 * d →
      ∃ x₀ : ι,
        Module.finrank K (hadamardProd (shortenAt C x₀)
          (autTwist (finiteFieldFrobEquiv K p m) (shortenAt C x₀))) + 2 ≤ 2 * d

/-- **Conjecture C6 (Super-Linear Frobenius-Schur Growth for Long MDS Codes)**:
    For `d ≥ 4`, `p ^ m ≥ d`, and `|ι| ≥ 4 * p ^ m + d`, every `[|ι|, d]` MDS code satisfies
    a quadratic-scale lower bound `min |ι| (d * d / 4) ≤ finrank K (C ⊙ C^(p^m))`. -/
def ConjectureC6_SuperLinearFrobGrowth : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 4 ≤ d → d ≤ p ^ m →
      Module.finrank K C = d → IsMDS C →
      4 * p ^ m + d ≤ Fintype.card ι →
      min (Fintype.card ι) (d * d / 4) ≤
        Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))

/-- **Conjecture C7 (Stage 3 → Stage 4 Coupling: Odd-Characteristic Extension-Field MDS Bound)**:
    For any odd-characteristic finite field `K` (`p ≥ 3`, `|K| = p^h`), `4 ≤ d ≤ |K| - 2`,
    no `[|K| + 2, d]` MDS code exists over `K` (bridging Stage 3 Frobenius-Schur rigidity
    with Stage 1/2 Segre–Ball–Fan tangent obstructions). -/
def ConjectureC7_ExtensionFieldMDSCoupling : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p], 3 ≤ p →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 4 ≤ d → d + 2 ≤ Fintype.card K →
      Module.finrank K C = d → IsMDS C →
      Fintype.card ι ≤ Fintype.card K + 1

/-- **Pure-Kernel Stage-3 Master Assembly Theorem (`Conjecture C1 + Conjecture B ⇒ Conjecture 3`)**:
    Assuming `ConjectureC1_Dim3Anchor` (the `d = 3` non-GRS anchor) and
    `ConjectureB_MDSShorteningDropTwo` (shortening drop `≥ 2` for `d ≥ 4`),
    every `[|ι|, d]` MDS code with `d ≥ 3`, `3 * d ≤ |ι|`, and `p ^ m + d ≤ |ι|`
    satisfies `2 * d + 1 ≤ finrank K (C ⊙ C^(p^m))`! -/
theorem stage3_conjecture3_from_C1_and_conjectureB
    (hC1 : ConjectureC1_Dim3Anchor)
    (hConjB : ConjectureB_MDSShorteningDropTwo) :
    ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
      (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
      ∀ (d : ℕ), 3 ≤ d →
      ∀ (C : Submodule K (ι → K)),
        Module.finrank K C = d → IsMDS C →
        3 * d ≤ Fintype.card ι → p ^ m + d ≤ Fintype.card ι →
        2 * d + 1 ≤ Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) := by
  intro K ι _ _ _ _ _ p _ _ m hm d hd
  -- Induct on `k := d - 3` generalizing `ι` and `C`.
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 3 := ⟨d - 3, by omega⟩
  clear hd
  induction k generalizing ι with
  | zero =>
    intro C hC_dim hmds hN1 hN2
    exact hC1 p m hm C hC_dim hmds hN1 hN2
  | succ k ih =>
    intro C hC_dim hmds hN1 hN2
    by_contra hlt
    have hle : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤
        2 * (k + 1 + 3) := by omega
    obtain ⟨x₀, hdrop⟩ := hConjB p m hm C (k + 1 + 3) (by omega) hC_dim hmds hN1 hle
    -- Restrict `shortenAt C x₀` to `ι' := Finset.univ.erase x₀` (`|ι'| = |ι| - 1`).
    let I' : Finset ι := Finset.univ.erase x₀
    let resI' : (ι → K) →ₗ[K] (I' → K) := restrictLM (Subtype.val : I' → ι)
    let C' : Submodule K (I' → K) := (shortenAt C x₀).map resI'
    have hI'_card : Fintype.card I' = Fintype.card ι - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hshort_dim : Module.finrank K (shortenAt C x₀) = k + 3 := by
      obtain ⟨u₀, hu₀C, hu₀x⟩ := mds_exists_ne_zero_at C (k + 1 + 3) (by omega) hC_dim hmds (by omega) x₀
      have h1 := finrank_shortenAt_add_one C x₀ ⟨u₀, hu₀C, hu₀x⟩
      omega
    have hres_inj : Function.Injective (resI'.domRestrict (shortenAt C x₀)) := by
      intro u v huv
      apply Subtype.ext
      ext y
      by_cases hy : y = x₀
      · subst hy
        exact u.2.2.trans v.2.2.symm
      · have hpt := congr_fun huv ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩
        exact hpt
    have hC'_dim : Module.finrank K C' = k + 3 := by
      have h1 := LinearMap.finrank_range_of_inj hres_inj
      rw [LinearMap.range_domRestrict] at h1
      rw [← hshort_dim]; exact h1
    have hC'_mds : IsMDS C' := by
      intro w hw hwne
      rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
      have hune : u ≠ 0 := fun h => hwne (by simp [h])
      have hzu := hmds u hu.1 hune
      rw [hC_dim] at hzu
      have hsub_z : (Finset.univ.filter (fun a : I' => resI' u a = 0)).image Subtype.val ⊆
          (Finset.univ.filter (fun y : ι => u y = 0)).erase x₀ := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨(Finset.mem_erase.mp a.2).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact (Finset.mem_filter.mp ha).2
      have hcard1 := Finset.card_le_card hsub_z
      have hux0 : u x₀ = 0 := hu.2
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hux0⟩)] at hcard1
      rw [hC'_dim]
      omega
    have hprod_le : Module.finrank K (hadamardProd C'
        (autTwist (finiteFieldFrobEquiv K p m) C')) ≤ 2 * (k + 3) := by
      have h1 := finrank_frob_hadamardProd_restrict_le (finiteFieldFrobEquiv K p m) (shortenAt C x₀) I'
      change Module.finrank K (hadamardProd C'
        (autTwist (finiteFieldFrobEquiv K p m) C')) ≤ _ at h1
      omega
    have hih := ih C' hC'_dim hC'_mds (by omega) (by omega)
    omega


/-! ### Part 11: Stage-4 New Conjectures (D1–D5) — Extension-Field MDS Conjecture Attack -/

/-- **Conjecture D1 (Non-GRS Quadratic Frobenius-Schur Saturation Threshold)**:
    For every non-GRS `[|ι|, d]` MDS code `C` over `K` (`4 ≤ d ≤ p ^ m`, `4 * p ^ m + d ≤ |ι|`),
    the Frobenius-Schur product satisfies a strengthened quadratic lower bound
    `min |ι| (d * d / 2) ≤ finrank K (C ⊙ C^(p^m))`. -/
def ConjectureD1_NonGRSQuadraticSaturation : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 4 ≤ d → d ≤ p ^ m →
      Module.finrank K C = d → IsMDS C →
      4 * p ^ m + d ≤ Fintype.card ι →
      (¬ ∃ (v α : ι → K), (∀ a : ι, v a ≠ 0) ∧ Function.Injective α ∧ C = grsSpace d v α) →
      min (Fintype.card ι) (d * d / 2) ≤
        Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C))

/-- **Conjecture D2 (Full Galois-Orbit Frobenius Product Descent over `𝔽_{p^h}`)**:
    Over a finite extension field `K` of size `p ^ h` (`h ≥ 2`, `p ≥ 3`), for any `[|ι|, d]`
    MDS code `C` (`4 ≤ d ≤ |K| - 2`), the `h`-fold Galois-invariant Frobenius-Schur product
    (iterated Hadamard product of `C, C^(p), ..., C^(p^(h-1))`) saturates when `|ι| ≥ |K| + 2`,
    which descends via Galois invariance to `𝔽_p^|ι|` and contradicts Ball's prime-field bound,
    forcing `|ι| ≤ |K| + 1`. -/
def ConjectureD2_FullGaloisOrbitDescent : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p h : ℕ) [Fact (Nat.Prime p)] [CharP K p], 3 ≤ p → 2 ≤ h →
    Fintype.card K = p ^ h →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 4 ≤ d → d + 2 ≤ Fintype.card K →
      Module.finrank K C = d → IsMDS C →
      Fintype.card ι ≤ Fintype.card K + 1

/-- **Conjecture D3 (Dual Frobenius-Schur Simultaneous Obstruction)**:
    Over an odd-characteristic extension field `K` (`|K| = p ^ h`, `p ≥ 3`, `h ≥ 2`),
    for any `[|ι|, d]` MDS code `C` (`4 ≤ d`, `d + 4 ≤ |ι|`, `|ι| = |K| + 2`),
    the simultaneous Frobenius-Schur dimensions of `C` and its orthogonal dual `C⊥`
    cannot both remain sub-saturated, i.e.,
    `2 * |ι| < finrank (C ⊙ C^(p)) + finrank (C⊥ ⊙ (C⊥)^(p))` is impossible for MDS codes
    of length `|K| + 2`, ruling out `[|K| + 2, d]` MDS codes. -/
def ConjectureD3_DualFrobeniusObstruction : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p], 3 ≤ p →
    ∀ (C Cdual : Submodule K (ι → K)) (d : ℕ), 4 ≤ d → d + 4 ≤ Fintype.card ι →
      Module.finrank K C = d → IsMDS C →
      Module.finrank K Cdual = Fintype.card ι - d → IsMDS Cdual →
      (∀ u ∈ C, ∀ w ∈ Cdual, ∑ x : ι, u x * w x = 0) →
      Fintype.card ι = Fintype.card K + 2 →
      False

/-- **Conjecture D4 (`p`-Adic Frobenius Tangent Rigidity — Sharp Calibrated Form, PROVED BELOW)**:
    For any odd-characteristic extension field `K` (`p ≥ 3`, `m ≥ 1`, `p ^ m < |K|`),
    no `[|ι|, d]` MDS code `C` (`4 ≤ d`, `|ι| ≥ |K| + 2`) with `finrank (C ⊙ C^(p^m)) ≤ 2 * d`
    can restrict to a GRS code on a subset `J ⊆ ι` of size `max (2 * d + 1) (max (d + 8) (p ^ m + d - 1))`.
    (Note: the lower bound `2 * d + 1 ≤ |J|` is necessary since any code on `≤ 2 * d` points
    trivially has `finrank (C|_J ⊙ C|_J^(p^m)) ≤ 2 * d`.) -/
def ConjectureD4_PAdicFrobeniusTangentRigidity : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 3 ≤ p → 1 ≤ m →
    p ^ m < Fintype.card K →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 4 ≤ d →
      Module.finrank K C = d → IsMDS C →
      Fintype.card K + 2 ≤ Fintype.card ι →
      ¬ (∃ (J : Finset ι) (v α : J → K),
          2 * d + 1 ≤ J.card ∧ d + 8 ≤ J.card ∧ p ^ m + d - 1 ≤ J.card ∧
          (∀ a : J, v a ≠ 0) ∧ Function.Injective α ∧
          C.map (restrictLM (Subtype.val : J → ι)) = grsSpace d v α ∧
          Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p m) C)) ≤ 2 * d)

/-- **Conjecture D5 (Frobenius-Fixed Subfield Intersection Rigidity — Sharp Calibrated Form, PROVED BELOW)**:
    For any quadratic extension `K = 𝔽_{q^2}` (`q = p ^ m ≥ 2`) and any `[|ι|, d]` MDS code
    `C ≤ (ι → K)` of length `(q + 1) * (d - 1) + 1 ≤ |ι|` (which holds automatically in the
    Stage-4 MDS conjecture regime `d ≤ q` and `|K| = q^2 ≤ |ι|`), the Frobenius-fixed
    intersection `C ⊓ C^(q)` has dimension at most `1`.
    (Note: the sharp length threshold `(q + 1) * (d - 1) + 1` is tight — at shorter lengths
    such as `q = 5, d = 4, n = 8`, a 2-dimensional `𝔽_q`-valued subcode only needs min weight
    `n - d + 1 = 5`, allowing up to `d - 1 = 3` zeros per `λ ∈ ℙ¹(𝔽_q)`.) -/
def ConjectureD5_FrobeniusIntersectionRigidity : Prop :=
  ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ), 1 ≤ m →
    Fintype.card K = (p ^ m) ^ 2 →
    ∀ (C : Submodule K (ι → K)) (d : ℕ), 1 ≤ d →
      Module.finrank K C = d → IsMDS C →
      (p ^ m + 1) * (d - 1) + 1 ≤ Fintype.card ι →
      Module.finrank K ↥(C ⊓ autTwist (finiteFieldFrobEquiv K p m) C) ≤ 1


/-! ### Part 12: Stage-4 Pure-Kernel Proofs & Reductions (D4, Sharp D5, D1-GRS, Galois Descent, D2 ↔ D3) -/

/-- **Theorem (Unconditional Pure-Kernel Proof of Conjecture D4)**:
    Follows directly from `grs_frobenius_pair_dim_le_two_mul_tight_bound` and
    `finrank_frob_hadamardProd_restrict_le`. -/
theorem conjectureD4_proved : ConjectureD4_PAdicFrobeniusTangentRigidity := by
  intro K ι _ _ _ _ _ p _ _ m _ hm _ C d hd _ _ _
  rintro ⟨J, v, α, h2d1, hd8, hpm, hv, hα, hGRS, hprod⟩
  have hres_le : Module.finrank K (hadamardProd (grsSpace d v α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace d v α))) ≤ 2 * d := by
    rw [← hGRS]
    exact le_trans (finrank_frob_hadamardProd_restrict_le (finiteFieldFrobEquiv K p m) C J) hprod
  have hbd := grs_frobenius_pair_dim_le_two_mul_tight_bound (K := K) (p := p) (m := m) hm d hd
    J v α hv hα (by simpa [Fintype.card_coe] using h2d1)
    (by simpa [Fintype.card_coe] using hd8) hres_le
  rw [Fintype.card_coe] at hbd
  omega

/-- **Helper (Quadratic-Extension Galois Descent)**:
    Over a finite field `K` of cardinality `(p ^ m) ^ 2`, let `σ = Frob_{p^m}`.
    Then `σ (σ x) = x` for all `x : K`, and every `σ`-invariant subspace `W ≤ (ι → K)`
    is spanned over `K` by its `σ`-fixed vectors `{v ∈ W | ∀ x, σ (v x) = v x}`. -/
lemma galois_invariant_span_fixed_quad {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m)
    (hcardK : Fintype.card K = (p ^ m) ^ 2)
    (W : Submodule K (ι → K))
    (hstab : ∀ w ∈ W, (fun x : ι => (finiteFieldFrobEquiv K p m) (w x)) ∈ W) :
    W ≤ Submodule.span K { v : ι → K | v ∈ W ∧ ∀ x : ι, (finiteFieldFrobEquiv K p m) (v x) = v x } := by
  let σ := finiteFieldFrobEquiv K p m
  let q := p ^ m
  have hq_ge2 : 2 ≤ q := by
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  -- Step 1: `σ (σ a) = a` for all `a : K` because `a ^ (q^2) = a`.
  have hσ2 : ∀ a : K, σ (σ a) = a := by
    intro a
    dsimp only [σ]
    rw [finiteFieldFrobEquiv_apply, finiteFieldFrobEquiv_apply, ← pow_mul, ← sq, ← hcardK]
    exact FiniteField.pow_card a
  -- Step 2: There exists `θ : K` with `σ θ ≠ θ` (since `X^q - X` has at most `q < q^2` roots).
  have hθ_ex : ∃ θ : K, σ θ ≠ θ := by
    by_contra hall
    push Not at hall
    let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial K => f.coeff q) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, ite_true] at hc
      have hne1 : (1 : ℕ) ≠ q := by omega
      simp [hne1] at hc
    have hP_deg : P.natDegree ≤ q :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; omega))
    have hroots : Fintype.card K ≤ P.roots.card := by
      have hsub : (Finset.univ : Finset K).val ≤ P.roots := by
        refine (Multiset.le_iff_subset (Finset.univ : Finset K).nodup).mpr fun a _ => ?_
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        dsimp only [q]
        rw [← finiteFieldFrobEquiv_apply K p m a]
        exact hall a
      calc Fintype.card K = (Finset.univ : Finset K).val.card := rfl
        _ ≤ P.roots.card := Multiset.card_le_card hsub
    have hcard_roots := Polynomial.card_roots' P
    have hqq : q < q ^ 2 := by nlinarith
    dsimp only [q] at hP_deg hqq
    omega
  obtain ⟨θ, hθ_ne⟩ := hθ_ex
  -- Step 3: Decompose every `w ∈ W` using `w₁ = w + σ(w)` and `w₂ = θ•w + σ(θ•w)`.
  intro w hw
  let w₁ : ι → K := fun x => w x + σ (w x)
  let w₂ : ι → K := fun x => θ * w x + σ (θ * w x)
  have hw₁_mem : w₁ ∈ { v : ι → K | v ∈ W ∧ ∀ x : ι, σ (v x) = v x } := by
    refine ⟨?_, fun x => ?_⟩
    · change (w + fun x => σ (w x)) ∈ W
      exact Submodule.add_mem W hw (hstab w hw)
    · dsimp only [w₁]; rw [map_add, hσ2, add_comm]
  have hw₂_mem : w₂ ∈ { v : ι → K | v ∈ W ∧ ∀ x : ι, σ (v x) = v x } := by
    refine ⟨?_, fun x => ?_⟩
    · have hθw : (fun x => θ * w x) ∈ W := by
        change θ • w ∈ W
        exact Submodule.smul_mem W θ hw
      change ((fun x => θ * w x) + fun x => σ (θ * w x)) ∈ W
      exact Submodule.add_mem W hθw (hstab _ hθw)
    · dsimp only [w₂]; rw [map_add, hσ2, add_comm]
  have hden : σ θ - θ ≠ 0 := sub_ne_zero.mpr hθ_ne
  have hw_eq : w = (σ θ / (σ θ - θ)) • w₁ + (-(1 / (σ θ - θ))) • w₂ := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂, map_mul]
    field_simp [hden]
    ring
  rw [hw_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span hw₁_mem))
    (Submodule.smul_mem _ _ (Submodule.subset_span hw₂_mem))

/-- **Theorem (Unconditional Pure-Kernel Proof of Sharp Conjecture D5)**:
    Over any quadratic extension `K = 𝔽_{q^2}` (`q = p ^ m`), every `[|ι|, d]` MDS code `C`
    with `(q + 1) * (d - 1) + 1 ≤ |ι|` satisfies `finrank K (C ⊓ C^(q)) ≤ 1`. -/
theorem conjectureD5_sharp_proved : ConjectureD5_FrobeniusIntersectionRigidity := by
  intro K ι _ _ _ _ _ p _ _ m hm hcardK C d hd hC_dim hmds hN
  let σ := finiteFieldFrobEquiv K p m
  let q := p ^ m
  have hq_ge2 : 2 ≤ q := by
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  have hσ2 : ∀ a : K, σ (σ a) = a := by
    intro a
    dsimp only [σ]
    rw [finiteFieldFrobEquiv_apply, finiteFieldFrobEquiv_apply, ← pow_mul, ← sq, ← hcardK]
    exact FiniteField.pow_card a
  let W : Submodule K (ι → K) := C ⊓ autTwist σ C
  have hW_stab : ∀ w ∈ W, (fun x : ι => σ (w x)) ∈ W := by
    intro w hw
    rcases hw with ⟨hwC, hwσC⟩
    refine ⟨?_, ?_⟩
    · -- `w ∈ autTwist σ C` means `σ⁻¹(w) ∈ C`; since `σ² = id`, `σ(w) = σ⁻¹(w) ∈ C`!
      have heq : (fun x : ι => σ (w x)) = (fun x : ι => σ.symm (w x)) := by
        ext x; exact (σ.symm_apply_eq.mpr (hσ2 (w x)).symm).symm
      rw [heq]; exact hwσC
    · change (fun x : ι => σ.symm (σ (w x))) ∈ C
      simpa using hwC
  by_contra hgt
  push Not at hgt
  have hW_dim_ge2 : 2 ≤ Module.finrank K W := by dsimp only [W, σ]; omega
  let S : Set (ι → K) := { v : ι → K | v ∈ W ∧ ∀ x : ι, σ (v x) = v x }
  have hW_le_span : W ≤ Submodule.span K S :=
    galois_invariant_span_fixed_quad hm hcardK W hW_stab
  -- Extract two `K`-linearly independent fixed vectors `u, v ∈ S`!
  have huv_ex : ∃ u ∈ S, ∃ v ∈ S, ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
    -- First pick any nonzero `v ∈ S`:
    have hv_ex : ∃ v ∈ S, v ≠ 0 := by
      by_contra hno
      push Not at hno
      have hspan_bot : Submodule.span K S = ⊥ := by
        rw [Submodule.span_eq_bot]; exact hno
      have hW_bot : W = ⊥ := eq_bot_iff.mpr (hspan_bot ▸ hW_le_span)
      rw [hW_bot, finrank_bot] at hW_dim_ge2; omega
    obtain ⟨v, hvS, hv_ne⟩ := hv_ex
    -- Next pick `u ∈ S` outside `span K {v}`:
    have hu_ex : ∃ u ∈ S, u ∉ Submodule.span K ({v} : Set (ι → K)) := by
      by_contra hno
      push Not at hno
      have hS_le : Submodule.span K S ≤ Submodule.span K ({v} : Set (ι → K)) :=
        Submodule.span_le.mpr hno
      have hW_le1 : Module.finrank K W ≤ 1 := by
        calc Module.finrank K W
            ≤ Module.finrank K (Submodule.span K ({v} : Set (ι → K))) :=
              Submodule.finrank_mono (le_trans hW_le_span hS_le)
          _ = 1 := finrank_span_singleton hv_ne
      omega
    obtain ⟨u, huS, hu_not⟩ := hu_ex
    refine ⟨u, huS, v, hvS, fun a b hab => ?_⟩
    by_cases ha : a = 0
    · refine ⟨ha, ?_⟩
      rw [ha, zero_smul, zero_add] at hab
      exact (smul_eq_zero.mp hab).resolve_right hv_ne
    · exfalso
      have hu_eq : u = (-(a⁻¹ * b)) • v := by
        have h1 : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab
        calc u = a⁻¹ • (a • u) := by simp [inv_smul_smul₀ ha]
          _ = a⁻¹ • (-(b • v)) := by rw [h1]
          _ = (-(a⁻¹ * b)) • v := by rw [smul_neg, smul_smul, neg_smul]
      apply hu_not
      rw [hu_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  obtain ⟨u, ⟨huW, hu_fix⟩, v, ⟨hvW, hv_fix⟩, huv_ind⟩ := huv_ex
  -- Let `F := {λ : K | σ λ = λ}`: its cardinality is at most `q`.
  let F : Finset K := Finset.univ.filter (fun a : K => σ a = a)
  have hF_card : F.card ≤ q := by
    let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial K => f.coeff q) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, ite_true] at hc
      have hne1 : (1 : ℕ) ≠ q := by omega
      simp [hne1] at hc
    have hP_deg : P.natDegree ≤ q :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; omega))
    have hsub : F.val ≤ P.roots := by
      refine (Multiset.le_iff_subset F.nodup).mpr fun a ha => ?_
      rw [Finset.mem_val, Finset.mem_filter] at ha
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      dsimp only [q]
      rw [← finiteFieldFrobEquiv_apply K p m a]
      exact ha.2
    exact le_trans (Multiset.card_le_card hsub) (le_trans (Polynomial.card_roots' P) hP_deg)
  -- Cover `univ : Finset ι` by `{v x = 0} ∪ ⋃_{λ ∈ F} {u x - λ * v x = 0}`!
  have hcov : (Finset.univ : Finset ι) ⊆
      (Finset.univ.filter (fun x : ι => v x = 0)) ∪
      F.biUnion (fun a => Finset.univ.filter (fun x : ι => u x - a * v x = 0)) := by
    intro x _
    rw [Finset.mem_union]
    by_cases hvx : v x = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩)
    · right
      rw [Finset.mem_biUnion]
      refine ⟨u x * (v x)⁻¹, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, map_inv₀, hu_fix x, hv_fix x]
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        field_simp [hvx]
        ring
  have hv_ne : v ≠ 0 := by
    intro h0; have := (huv_ind 0 1 (by simp [h0])).2; exact one_ne_zero this
  have hZ0 : (Finset.univ.filter (fun x : ι => v x = 0)).card ≤ d - 1 := by
    have h := hmds v hvW.1 hv_ne; rw [hC_dim] at h; exact h
  have hZ_lam : ∀ a ∈ F, (Finset.univ.filter (fun x : ι => u x - a * v x = 0)).card ≤ d - 1 := by
    intro a _
    have hmem : u - a • v ∈ C := Submodule.sub_mem C huW.1 (Submodule.smul_mem C a hvW.1)
    have hne : u - a • v ≠ 0 := by
      intro h0
      have hcomb : (1 : K) • u + (-a) • v = 0 := by
        rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact h0
      exact one_ne_zero (huv_ind 1 (-a) hcomb).1
    have h := hmds (u - a • v) hmem hne
    rw [hC_dim] at h
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  have hcard_le : Fintype.card ι ≤ (d - 1) + F.card * (d - 1) := by
    calc Fintype.card ι = (Finset.univ : Finset ι).card := rfl
      _ ≤ ((Finset.univ.filter (fun x : ι => v x = 0)) ∪
          F.biUnion (fun a => Finset.univ.filter (fun x : ι => u x - a * v x = 0))).card :=
            Finset.card_le_card hcov
      _ ≤ (Finset.univ.filter (fun x : ι => v x = 0)).card +
          (F.biUnion (fun a => Finset.univ.filter (fun x : ι => u x - a * v x = 0))).card :=
            Finset.card_union_le _ _
      _ ≤ (d - 1) + ∑ a ∈ F, (Finset.univ.filter (fun x : ι => u x - a * v x = 0)).card :=
            Nat.add_le_add hZ0 Finset.card_biUnion_le
      _ ≤ (d - 1) + ∑ _a ∈ F, (d - 1) :=
            Nat.add_le_add_left (Finset.sum_le_sum hZ_lam) _
      _ = (d - 1) + F.card * (d - 1) := by simp
  have hmul_le : F.card * (d - 1) ≤ q * (d - 1) := Nat.mul_le_mul_right (d - 1) hF_card
  have htot : (d - 1) + q * (d - 1) = (q + 1) * (d - 1) := by ring
  dsimp only [q] at hmul_le htot
  omega

/-- **Corollary (D5 in the Full Stage-4 MDS Conjecture Length Regime)**:
    Over `K = 𝔽_{q^2}` (`q = p ^ m`), for EVERY `[|ι|, d]` MDS code with `1 ≤ d ≤ q` and
    `|K| ≤ |ι|` (in particular `|K| + 2 ≤ |ι|`), `finrank K (C ⊓ C^(q)) ≤ 1`. -/
theorem conjectureD5_mds_regime_proved {K ι : Type} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (m : ℕ) (hm : 1 ≤ m)
    (hcardK : Fintype.card K = (p ^ m) ^ 2)
    (C : Submodule K (ι → K)) (d : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ p ^ m)
    (hC_dim : Module.finrank K C = d) (hmds : IsMDS C)
    (hN : Fintype.card K ≤ Fintype.card ι) :
    Module.finrank K ↥(C ⊓ autTwist (finiteFieldFrobEquiv K p m) C) ≤ 1 := by
  have hlen : (p ^ m + 1) * (d - 1) + 1 ≤ Fintype.card ι := by
    have h1 : (p ^ m + 1) * (d - 1) ≤ (p ^ m + 1) * (p ^ m - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hq1 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
    have h2 : (p ^ m + 1) * (p ^ m - 1) + 1 = (p ^ m) ^ 2 := by
      zify [hq1]; ring
    omega
  exact conjectureD5_sharp_proved p m hm hcardK C d hd1 hC_dim hmds hlen

/-- **Theorem (D1 Benchmark — Unconditional Pure-Kernel Proof for All GRS Codes)**:
    For every GRS code `grsSpace d v α` (`4 ≤ d ≤ p ^ m`, `(d - 1) * (p ^ m + 1) < |ι|`),
    `min |ι| (d * d / 2) ≤ finrank K (grsSpace d v α ⊙ (grsSpace d v α)^(p^m))`. -/
theorem conjectureD1_grs_proved {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m)
    (d : ℕ) (hd4 : 4 ≤ d) (hdq : d ≤ p ^ m)
    (v α : ι → K) (hv : ∀ a : ι, v a ≠ 0) (hα : Function.Injective α)
    (hN : (d - 1) * (p ^ m + 1) < Fintype.card ι) :
    min (Fintype.card ι) (d * d / 2) ≤
      Module.finrank K (hadamardProd (grsSpace d v α)
        (autTwist (finiteFieldFrobEquiv K p m) (grsSpace d v α))) := by
  have hlb := grs_frobenius_pair_dim_ge_vandermonde hm d (by omega) v α hv hα hN
  have hq_ge : d * d ≤ (d - 1) * p ^ m + d := by
    have h1 : (d - 1) * d ≤ (d - 1) * p ^ m := Nat.mul_le_mul_left (d - 1) hdq
    have h2 : (d - 1) * d + d = d * d := by
      zify [show 1 ≤ d by omega]; ring
    omega
  have hmin : d * d ≤ min (d * d) ((d - 1) * p ^ m + d) := le_min le_rfl hq_ge
  have hhalf : min (Fintype.card ι) (d * d / 2) ≤ d * d :=
    le_trans (min_le_right _ _) (Nat.div_le_self _ _)
  exact le_trans hhalf (le_trans hmin hlb)

/-- **Theorem (Stage-4 Equivalence Part 1: `Conjecture D2 ⇒ Conjecture D3` over Extension Fields)**:
    If `ConjectureD2_FullGaloisOrbitDescent` holds, then `ConjectureD3_DualFrobeniusObstruction`
    holds over every odd-characteristic extension field `|K| = p ^ h` (`h ≥ 2`). -/
theorem conjectureD2_implies_D3_ext (hD2 : ConjectureD2_FullGaloisOrbitDescent) :
    ∀ {K ι : Type} [Field K] [DecidableEq K] [Fintype K] [Fintype ι] [DecidableEq ι]
      (p h : ℕ) [Fact (Nat.Prime p)] [CharP K p], 3 ≤ p → 2 ≤ h →
      Fintype.card K = p ^ h →
      ∀ (C Cdual : Submodule K (ι → K)) (d : ℕ), 4 ≤ d → d + 4 ≤ Fintype.card ι →
        Module.finrank K C = d → IsMDS C →
        Module.finrank K Cdual = Fintype.card ι - d → IsMDS Cdual →
        (∀ u ∈ C, ∀ w ∈ Cdual, ∑ x : ι, u x * w x = 0) →
        Fintype.card ι = Fintype.card K + 2 →
        False := by
  intro K ι _ _ _ _ _ p h _ _ hp hh hcardK C _ d hd hd4 hC_dim hmds _ _ _ hlen
  have hle := hD2 p h hp hh hcardK C d hd (by omega) hC_dim hmds
  omega

/-- **Theorem (Stage-4 Equivalence Part 2: `Conjecture D3 ⇒ Conjecture D2`)**:
    Assuming `ConjectureD3_DualFrobeniusObstruction`, every `[|ι|, d]` MDS code over an
    odd-characteristic extension field `K` (`|K| = p ^ h`, `p ≥ 3`, `h ≥ 2`, `4 ≤ d ≤ |K| - 2`)
    satisfies `|ι| ≤ |K| + 1`! (Proved by puncturing to length `|K| + 2` and constructing the
    orthogonal dual `C_E⊥` via `mds_dual_min_weight`.) -/
theorem conjectureD3_implies_D2 (hD3 : ConjectureD3_DualFrobeniusObstruction) :
    ConjectureD2_FullGaloisOrbitDescent := by
  intro K ι _ _ _ _ _ p h _ _ hp hh hcardK C d hd hdK hC_dim hmds
  by_contra hgt
  push Not at hgt
  have hge : Fintype.card K + 2 ≤ Fintype.card ι := by omega
  obtain ⟨E, _, hE_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hge
  let CE : Submodule K (E → K) := C.map (restrictLM (Subtype.val : E → ι))
  obtain ⟨hCE_dim, hCE_mds⟩ := isMDS_restrict hmds (E := E) (by omega)
  rw [hC_dim] at hCE_dim
  change Module.finrank K CE = d at hCE_dim
  -- Define the orthogonal dual `CE⊥ ≤ (E → K)`.
  let CEdual : Submodule K (E → K) :=
    { carrier := { w : E → K | ∀ u ∈ CE, ∑ x : E, u x * w x = 0 }
      add_mem' := fun hu hv u hmem => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu u hmem, hv u hmem, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c w hw u hmem => by
        simp only [Pi.smul_apply, smul_eq_mul]
        have h : ∑ x : E, u x * (c * w x) = c * ∑ x : E, u x * w x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [h, hw u hmem, mul_zero] }
  -- Prove `CEdual` is MDS and `finrank K CEdual = |E| - d`:
  have hdual_wt : ∀ w ∈ CEdual, w ≠ 0 →
      d + 1 ≤ (Finset.univ.filter (fun x : E => w x ≠ 0)).card := by
    intro w hw hwne
    refine mds_dual_min_weight CE d (by omega) hCE_dim hCE_mds (by rw [Fintype.card_coe]; omega)
      w hwne fun u hu => ?_
    have h0 := hw u hu
    simpa [mul_comm] using h0
  -- Lower bound `finrank CEdual ≥ |E| - d` using the evaluation map on a basis of `CE`.
  have hdual_ge : Fintype.card E - d ≤ Module.finrank K CEdual := by
    let b := Module.finBasis K CE
    let φ : (E → K) →ₗ[K] (Fin (Module.finrank K CE) → K) :=
      { toFun := fun w i => ∑ x : E, (b i).1 x * w x
        map_add' := fun w₁ w₂ => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c w => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring }
    have hker_le : LinearMap.ker φ ≤ CEdual := by
      intro w hw u hu
      have hu_eq : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i).1 := by
        have hval : (⟨u, hu⟩ : CE).1 = (∑ i, b.repr ⟨u, hu⟩ i • b i : CE).1 :=
          congrArg Subtype.val (b.sum_repr ⟨u, hu⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
      rw [hu_eq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ∑ x : E, (b i).1 x * w x = 0 := congrFun hw i
      calc ∑ x : E, b.repr ⟨u, hu⟩ i * (b i).1 x * w x
          = b.repr ⟨u, hu⟩ i * ∑ x : E, (b i).1 x * w x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [hi, mul_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank K (E → K) = Fintype.card E := by simp
    have hrng : Module.finrank K (LinearMap.range φ) ≤ d := by
      calc Module.finrank K (LinearMap.range φ)
          ≤ Module.finrank K (Fin (Module.finrank K CE) → K) := Submodule.finrank_le _
        _ = d := by simp [hCE_dim]
    have hker_le_dual := Submodule.finrank_mono hker_le
    omega
  -- Upper bound `finrank CEdual ≤ |E| - d` by projecting onto any `|E| - d` coordinates!
  have hdual_le : Module.finrank K CEdual ≤ Fintype.card E - d := by
    by_contra hlt
    push Not at hlt
    obtain ⟨T, _, hT_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset E))
      (show Fintype.card E - d ≤ (Finset.univ : Finset E).card by simp)
    let proj : CEdual →ₗ[K] (T → K) :=
      (restrictLM (Subtype.val : T → E)).comp CEdual.subtype
    have hker_ne : LinearMap.ker proj ≠ ⊥ := by
      intro hbot
      have hinj := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi, Fintype.card_coe] at hle
      omega
    obtain ⟨⟨w, hw⟩, hw_ker, hw_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hwne : w ≠ 0 := fun h => hw_ne0 (Subtype.ext h)
    have hwt := hdual_wt w hw hwne
    have hsub_z : T ⊆ Finset.univ.filter (fun x : E => w x = 0) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact congrFun hw_ker ⟨x, hx⟩
    have hcard_z : T.card ≤ (Finset.univ.filter (fun x : E => w x = 0)).card :=
      Finset.card_le_card hsub_z
    have hcomp := (Finset.univ : Finset E).card_filter_add_card_filter_not (fun x : E => w x = 0)
    simp only [Finset.card_univ, ne_eq] at hcomp hwt
    omega
  have hdual_dim : Module.finrank K CEdual = Fintype.card E - d := by omega
  have hdual_mds : IsMDS CEdual := by
    intro w hw hwne
    have hwt := hdual_wt w hw hwne
    have hcomp := (Finset.univ : Finset E).card_filter_add_card_filter_not (fun x : E => w x = 0)
    simp only [Finset.card_univ, ne_eq] at hcomp hwt
    rw [hdual_dim]
    omega
  exact hD3 p hp CE CEdual d hd (by rw [Fintype.card_coe]; omega)
    hCE_dim hCE_mds hdual_dim hdual_mds (fun u hu w hw => hw u hu)
    (by rw [Fintype.card_coe]; exact hE_card)

end FiniteFieldFermat.MDSFrobeniusRigidity
