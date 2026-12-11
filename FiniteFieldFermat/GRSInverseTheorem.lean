/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds
import FiniteFieldFermat.WeightedOrthogonalBound

/-!
# Schur-Product Inverse Theorems: Subcritical Stabilizer Decomposition and Shift-Compactness to GRS

This module establishes the first two machine-checked pillars toward Conjecture 3:

1. `kneser_square_stabilizer_bound` & `kneser_subcritical_nontrivial_stabilizer`:
   Over **any** field `K` (including any finite field `𝔽_q`), every full-support linear code
   `C ≤ (ι → K)` satisfies
     `2 * finrank K C ≤ finrank K (hadamardPow C 2) + finrank (RatFunc K) (schurStab (C_L^2))`.
   Hence `finrank K (hadamardPow C 2) < 2 * finrank K C - 1` forces `schurStab (C_L^2)` to be
   nontrivial (`finrank ≥ 2`).
2. `shift_compact_mds_eq_grs`:
   Over **any** field `K`, if `C ≤ (ι → K)` has dimension `d ≥ 1`, every nonzero codeword `v ∈ C`
   has support size `|{a | v a ≠ 0}| ≥ d` (automatic for MDS codes with `|ι| ≥ 2d - 1`),
   and there exists an injective evaluation vector `α : ι → K` (with `α * v = 0 → v = 0` on `C`)
   such that the shift intersection `C ⊓ (α ⊙ C)` has dimension `≥ d - 1` (equivalently
   `finrank K (C ⊔ (α ⊙ C)) ≤ d + 1`), then there exists `v₀ ∈ C \ {0}` such that
     `C = span_K { fun a => v₀ a * (α a)^j | 0 ≤ j < d } = GRS_d(α, v₀)`.
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

section StabilizerInverse

/-- **Theorem 5A (Arbitrary-Field Kneser Square Inequality)**:
    For any field embedding `φ : K →+* L` into an infinite field `L` (e.g. `L = RatFunc K`),
    every full-support linear code `C ≤ (ι → K)` satisfies
      `2 * finrank K C ≤ finrank K (hadamardPow C 2) + finrank L (schurStab (hadamardPow (extendSubmodule φ C) 2))`. -/
theorem kneser_square_stabilizer_bound {K L ι : Type*} [Field K] [Field L] [Infinite L]
    (φ : K →+* L) [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hfull : HasFullSupport C) :
    2 * Module.finrank K C ≤
      Module.finrank K (hadamardPow C 2) +
        Module.finrank L (schurStab (hadamardPow (extendSubmodule φ C) 2)) := by
  let CL := extendSubmodule φ C
  have hfullL : HasFullSupport CL := fun a => by
    obtain ⟨u, huC, hua⟩ := hfull a
    refine ⟨fun i => φ (u i), Submodule.subset_span ⟨u, huC, rfl⟩, ?_⟩
    exact fun h0 => hua (φ.injective (h0.trans φ.map_zero.symm))
  have hk := schur_kneser_full_support hfullL hfullL
  have hCL2 : hadamardPow CL 2 = hadamardProd CL CL := by
    change hadamardProd (hadamardPow CL 1) CL = hadamardProd CL CL
    rw [hadamardPow_one]
  rw [← hCL2] at hk
  have hC2 : hadamardPow CL 2 = extendSubmodule φ (hadamardPow C 2) := by
    have h2 : hadamardPow C 2 = hadamardProd C C := by
      change hadamardProd (hadamardPow C 1) C = hadamardProd C C
      rw [hadamardPow_one]
    rw [hCL2, h2]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      refine Submodule.span_induction (p := fun v _ => v * y ∈ extendSubmodule φ (hadamardProd C C))
        (by
          rintro _ ⟨x₀, hx₀, rfl⟩
          refine Submodule.span_induction (p := fun w _ => (fun a => φ (x₀ a)) * w ∈ extendSubmodule φ (hadamardProd C C))
            (by
              rintro _ ⟨y₀, hy₀, rfl⟩
              refine Submodule.subset_span ⟨x₀ * y₀, mul_mem_hadamardProd hx₀ hy₀, ?_⟩
              ext a; simp [map_mul])
            (by simp) (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
            (fun c _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy)
        (by simp) (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨z, hz, rfl⟩
      refine Submodule.span_induction (p := fun v _ => (fun a => φ (v a)) ∈ hadamardProd CL CL)
        (by
          rintro _ ⟨x₀, hx₀, y₀, hy₀, rfl⟩
          have hxL : (fun a => φ (x₀ a)) ∈ CL := Submodule.subset_span ⟨x₀, hx₀, rfl⟩
          have hyL : (fun a => φ (y₀ a)) ∈ CL := Submodule.subset_span ⟨y₀, hy₀, rfl⟩
          have hmul : (fun a => φ ((x₀ * y₀) a)) = (fun a => φ (x₀ a)) * (fun a => φ (y₀ a)) := by
            ext a; simp [map_mul]
          rw [hmul]; exact mul_mem_hadamardProd hxL hyL)
        (by rw [show (fun a => φ ((0 : ι → K) a)) = 0 by ext a; simp [φ.map_zero]]; exact Submodule.zero_mem _)
        (fun v₁ v₂ _ _ ha hb => by
          rw [show (fun a => φ ((v₁ + v₂) a)) = (fun a => φ (v₁ a)) + (fun a => φ (v₂ a)) by ext a; simp [map_add]]
          exact Submodule.add_mem _ ha hb)
        (fun c v _ ha => by
          rw [show (fun a => φ ((c • v) a)) = φ c • (fun a => φ (v a)) by ext a; simp [map_mul]]
          exact Submodule.smul_mem _ (φ c) ha) hz
  rw [hC2, finrank_extendSubmodule φ C, finrank_extendSubmodule φ (hadamardPow C 2)] at hk
  rw [← hC2] at hk
  dsimp only [CL] at hk
  omega

/-- Over any field `K`, if `finrank K (C^2) < 2 * finrank K C - 1`, then the Schur stabilizer
    of `(C ⊗ RatFunc K)^2` is nontrivial (`finrank ≥ 2`). -/
theorem kneser_subcritical_nontrivial_stabilizer {K : Type u} {ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hfull : HasFullSupport C)
    (hsub : Module.finrank K (hadamardPow C 2) + 1 < 2 * Module.finrank K C) :
    ∃ (L : Type u) (_ : Field L) (_ : Infinite L) (φ : K →+* L),
      2 ≤ Module.finrank L (schurStab (hadamardPow (extendSubmodule φ C) 2)) := by
  let : Infinite (RatFunc K) := infinite_ratFunc K
  refine ⟨RatFunc K, inferInstance, inferInstance, RatFunc.C, ?_⟩
  have hb := kneser_square_stabilizer_bound (RatFunc.C : K →+* RatFunc K) C hfull
  omega

end StabilizerInverse

section GRSInverse

private def shiftChain {K ι : Type*} [Field K] (C : Submodule K (ι → K))
    (T : (ι → K) →ₗ[K] (ι → K)) : ℕ → Submodule K (ι → K)
  | 0 => C
  | j + 1 => shiftChain C T j ⊓ (shiftChain C T j).comap T

/-- **Theorem 5B (Shift-Compactness to Generalized Reed--Solomon Code)**:
    Over **any** field `K`, let `C ≤ (ι → K)` have dimension `d ≥ 1` such that:
    1. Every nonzero codeword `v ∈ C` has support size `|{a | v a ≠ 0}| ≥ d`;
    2. There exists an injective `α : ι → K` (with `α * v = 0 → v = 0` for `v ∈ C`)
       such that `finrank K (C ⊓ (α ⊙ C)) ≥ d - 1`.
    Then there exists `v₀ ∈ C`, `v₀ ≠ 0`, such that `C = GRS_d(α, v₀)`. -/
theorem shift_compact_mds_eq_grs [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hd : 1 ≤ Module.finrank K C)
    (hsupp : ∀ v ∈ C, v ≠ 0 → Module.finrank K C ≤ (Finset.univ.filter (fun a : ι => v a ≠ 0)).card)
    (α : ι → K) (hα_inj : Function.Injective α)
    (hα_mul_inj : ∀ v ∈ C, α * v = 0 → v = 0)
    (hshift : Module.finrank K C - 1 ≤
      Module.finrank K ↥(C ⊓ C.map (LinearMap.mulLeft K α))) :
    ∃ v₀ ∈ C, v₀ ≠ 0 ∧
      C = Submodule.span K (Set.range fun j : Fin (Module.finrank K C) => fun a => v₀ a * (α a) ^ j.1) := by
  classical
  let d := Module.finrank K C
  let T : (ι → K) →ₗ[K] (ι → K) := LinearMap.mulLeft K α
  let V : ℕ → Submodule K (ι → K) := shiftChain C T
  have hV_le : ∀ j, V j ≤ C := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact le_trans inf_le_left ih
  have hV_mono : ∀ j, V (j + 1) ≤ V j := fun j => inf_le_left
  have hV_map_eq : ∀ j, (V (j + 1)).map T = (V j).map T ⊓ V j := fun j => by
    ext z
    simp only [V, shiftChain, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨⟨x, hx1, rfl⟩, hx2⟩
    · rintro ⟨⟨x, hx1, rfl⟩, hx2⟩
      exact ⟨x, ⟨hx1, hx2⟩, rfl⟩
  have hV_fin_map : ∀ j, Module.finrank K ((V j).map T) = Module.finrank K (V j) := fun j => by
    have hinj : Function.Injective (T.domRestrict (V j)) := by
      intro x y hxy
      apply Subtype.ext
      have h0 : T (x.1 - y.1) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
      have hsub : x.1 - y.1 ∈ C := C.sub_mem (hV_le j x.2) (hV_le j y.2)
      exact sub_eq_zero.mp (hα_mul_inj (x.1 - y.1) hsub (by simpa [T] using h0))
    have hr := LinearMap.finrank_range_of_inj hinj
    rwa [show LinearMap.range (T.domRestrict (V j)) = (V j).map T by
      ext z; simp [Submodule.mem_map]] at hr
  -- Key step-drop bound: `finrank (V j) - finrank (V (j + 1)) ≤ 1` for all `j`.
  have hstep_drop : ∀ j, Module.finrank K (V j) ≤ Module.finrank K (V (j + 1)) + 1 := by
    intro j
    induction j with
    | zero =>
      have h1 : V 1 = C ⊓ C.comap T := rfl
      have hmap0 : (V 1).map T = C.map T ⊓ C := hV_map_eq 0
      have hfin1 : Module.finrank K (V 1) = Module.finrank K ↥(C ⊓ C.map T) := by
        rw [← hV_fin_map 1, hmap0, inf_comm (C.map T) C]
      have hd_eq : Module.finrank K (V 0) = d := rfl
      change Module.finrank K (V 0) ≤ Module.finrank K (V 1) + 1
      dsimp only [T] at hfin1
      omega
    | succ j ih =>
      -- `V (j + 1) ≤ V j` and `(V (j + 1)).map T ≤ V j`.
      have h1_le : (V (j + 1)).map T ≤ V j := by
        rw [hV_map_eq j]; exact inf_le_right
      have h2_le : V (j + 1) ≤ V j := hV_mono j
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((V (j + 1)).map T) (V (j + 1))
      have hsup_le : Module.finrank K ↥((V (j + 1)).map T ⊔ V (j + 1)) ≤ Module.finrank K (V j) :=
        Submodule.finrank_mono (sup_le h1_le h2_le)
      -- Notice `(V (j + 1)).map T ⊓ V (j + 1) = (V (j + 2)).map T`!
      have hinf_eq : (V (j + 1)).map T ⊓ V (j + 1) = (V (j + 2)).map T := (hV_map_eq (j + 1)).symm
      rw [hinf_eq, hV_fin_map (j + 1), hV_fin_map (j + 2)] at hsup
      have hj2 : j + 1 + 1 = j + 2 := rfl
      rw [hj2] at *
      omega
  have hV_dim : ∀ j, d - j ≤ Module.finrank K (V j) := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => have := hstep_drop j; omega
  have hV_last_pos : 0 < Module.finrank K (V (d - 1)) := by
    have := hV_dim (d - 1); omega
  -- Pick a nonzero `v₀ ∈ V (d - 1)`.
  have hV_ne_bot : V (d - 1) ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hV_last_pos; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne_bot
  have hv₀_C : v₀ ∈ C := hV_le (d - 1) hv₀_mem
  -- Show `(T^[r]) v₀ ∈ V (d - 1 - r)` for all `r ≤ d - 1`, hence in `C`.
  have hpow_in_V : ∀ r, r ≤ d - 1 → (T^[r]) v₀ ∈ V (d - 1 - r) := by
    intro r
    induction r with
    | zero => intro _; simpa using hv₀_mem
    | succ r ih =>
      intro hr
      have hr' : r ≤ d - 1 := by omega
      have hprev := ih hr'
      have hsucc_eq : d - 1 - r = (d - 1 - (r + 1)) + 1 := by omega
      rw [hsucc_eq] at hprev
      have hcomap : (T^[r]) v₀ ∈ (V (d - 1 - (r + 1))).comap T := hprev.2
      simpa [Function.iterate_succ_apply'] using hcomap
  have hiter_eq : ∀ r : ℕ, (T^[r]) v₀ = fun a => v₀ a * (α a) ^ r := by
    intro r
    induction r with
    | zero => ext a; simp
    | succ r ih =>
      ext a
      rw [Function.iterate_succ_apply', ih]
      simp only [T, LinearMap.mulLeft_apply, Pi.mul_apply, pow_succ]
      ring
  have hgen_mem : ∀ j : Fin d, (fun a => v₀ a * (α a) ^ j.1) ∈ C := fun j => by
    rw [← hiter_eq j.1]
    exact hV_le _ (hpow_in_V j.1 (by omega))
  -- Linear independence of `fun j : Fin d => fun a => v₀ a * (α a) ^ j.1` via polynomial root counting.
  have hli : LinearIndependent K (fun j : Fin d => fun a => v₀ a * (α a) ^ j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    let P : Polynomial K := ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ j.1
    have hP_deg : P.natDegree < d := by
      have hle : P.natDegree ≤ d - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ =>
          le_trans (Polynomial.natDegree_C_mul_X_pow_le (c j) j.1) (by omega)
      omega
    let supp := Finset.univ.filter (fun a : ι => v₀ a ≠ 0)
    have hsupp_card : d ≤ supp.card := hsupp v₀ hv₀_C hv₀_ne
    have hP_roots : ∀ a ∈ supp, P.IsRoot (α a) := by
      intro a ha
      have ha_ne : v₀ a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hpt := congr_fun hc a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
      have hsum_zero : v₀ a * ∑ j : Fin d, c j * (α a) ^ j.1 = 0 := by
        calc v₀ a * ∑ j : Fin d, c j * (α a) ^ j.1
            = ∑ j : Fin d, c j * (v₀ a * (α a) ^ j.1) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := hpt
      have heval0 : ∑ j : Fin d, c j * (α a) ^ j.1 = 0 :=
        (mul_eq_zero.mp hsum_zero).resolve_left ha_ne
      rw [Polynomial.IsRoot, show P.eval (α a) = (Polynomial.evalRingHom (α a)) P from rfl,
        map_sum (Polynomial.evalRingHom (α a))]
      simpa using heval0
    have hP_zero : P = 0 := by
      by_contra hPne
      have hle_roots : (supp.image α).card ≤ P.natDegree := by
        have hsub : supp.image α ⊆ P.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hP_roots a ha))
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P))
      rw [Finset.card_image_of_injective _ hα_inj] at hle_roots
      omega
    have hcoeff : ∑ j : Fin d, (Polynomial.C (c j) * Polynomial.X ^ j.1).coeff j₀.1 = 0 := by
      have h0 := congr_arg (Polynomial.lcoeff K j₀.1) hP_zero
      simpa [P, map_sum] using h0
    rw [Finset.sum_eq_single j₀] at hcoeff
    · simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
    · intro j _ hj
      simp [(Fin.val_inj.ne.mpr hj).symm]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  let GRS := Submodule.span K (Set.range fun j : Fin d => fun a => v₀ a * (α a) ^ j.1)
  have hGRS_le : GRS ≤ C := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hgen_mem j)
  have hGRS_dim : Module.finrank K GRS = d := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨v₀, hv₀_C, hv₀_ne, (Submodule.eq_of_le_of_finrank_eq hGRS_le hGRS_dim).symm⟩

end GRSInverse

section CriticalMDSInverse

/-- **Theorem 5C (Corrected General Inverse Theorem at Critical Dimension $\dim(C^2) \le 2d - 1$)**:
    Over **any** field `K`, let `C ≤ (ι → K)` be an MDS code of dimension `d ≥ 2` and length
    `|ι| ≥ 3 * d - 2` (i.e. every nonzero `v ∈ C` has at most `d - 1` zeros) such that
    `finrank K (hadamardPow C 2) ≤ 2 * d - 1`.
    Then there exists a punctured coordinate subset `I' : Finset ι` of cardinality
    `|I'| ≥ |ι| - (d - 1) ≥ 2 * d - 1`, an injective evaluation vector `α : I' → K`, and
    `v₀ ∈ C.map (restrictLM Subtype.val)` (`v₀ ≠ 0`) such that on `I'`, the code is **exact**
    Generalized Reed--Solomon:
      `C.map (restrictLM (Subtype.val : I' → ι)) = GRS_d(α, v₀)`. -/
theorem critical_mds_restrict_eq_grs [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hd : 2 ≤ Module.finrank K C)
    (hmds : ∀ v ∈ C, v ≠ 0 → (Finset.univ.filter (fun a : ι => v a = 0)).card ≤ Module.finrank K C - 1)
    (hN : 3 * Module.finrank K C - 2 ≤ Fintype.card ι)
    (hsq : Module.finrank K (hadamardPow C 2) ≤ 2 * Module.finrank K C - 1) :
    ∃ (I' : Finset ι) (α : I' → K) (v₀ : I' → K),
      Fintype.card ι - (Module.finrank K C - 1) ≤ I'.card ∧
      Function.Injective α ∧
      v₀ ∈ C.map (restrictLM (Subtype.val : I' → ι)) ∧ v₀ ≠ 0 ∧
      C.map (restrictLM (Subtype.val : I' → ι)) =
        Submodule.span K (Set.range fun j : Fin (Module.finrank K C) => fun a => v₀ a * (α a) ^ j.1) := by
  classical
  let d := Module.finrank K C
  -- 1. Pick `S ⊆ Finset.univ` of size `d - 2` and a superset `T ⊇ S` of size `d`.
  have hT_le : d ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
  obtain ⟨T, -, hT_card⟩ := Finset.exists_subset_card_eq hT_le
  have hS_le : d - 2 ≤ T.card := by rw [hT_card]; omega
  obtain ⟨S, hST, hS_card⟩ := Finset.exists_subset_card_eq hS_le
  -- 2. Show `res_T : C →ₗ[K] (T → K)` is injective, hence surjective (since `dim C = d = |T|`).
  let resT : C →ₗ[K] (T → K) := (restrictLM (Subtype.val : T → ι)).domRestrict C
  have hresT_inj : Function.Injective resT := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hvC⟩ hv0
    by_contra hvne
    have hvne' : v ≠ 0 := fun h => hvne (Subtype.ext h)
    have hzeros : T ⊆ Finset.univ.filter (fun a : ι => v a = 0) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_fun hv0 ⟨a, ha⟩⟩
    have hcard := Finset.card_le_card hzeros
    have hm := hmds v hvC hvne'
    rw [hT_card] at hcard
    omega
  have hresT_surj : Function.Surjective resT := by
    have hdim_eq : Module.finrank K C = Module.finrank K (T → K) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hT_card]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hresT_inj
  -- 3. Hence `resS : C →ₗ[K] (S → K)` is also surjective.
  let resS : C →ₗ[K] (S → K) := (restrictLM (Subtype.val : S → ι)).domRestrict C
  have hresS_surj : Function.Surjective resS := by
    intro g
    let gT : T → K := fun a => if h : a.1 ∈ S then g ⟨a.1, h⟩ else 0
    obtain ⟨v, hv⟩ := hresT_surj gT
    refine ⟨v, funext fun a => ?_⟩
    have haT : a.1 ∈ T := hST a.2
    have hpt := congr_fun hv ⟨a.1, haT⟩
    simpa [resT, resS, restrictLM, gT, a.2] using hpt
  -- 4. Pick `w₀ ∈ C` equal to `1` on `S`, so `resS_sq : hadamardPow C 2 →ₗ[K] (S → K)` is surjective.
  obtain ⟨w₀, hw₀⟩ := hresS_surj (fun _ => (1 : K))
  let resSq : (hadamardPow C 2) →ₗ[K] (S → K) :=
    (restrictLM (Subtype.val : S → ι)).domRestrict (hadamardPow C 2)
  have hresSq_surj : Function.Surjective resSq := by
    intro g
    obtain ⟨v, hv⟩ := hresS_surj g
    have hmul_mem : w₀.1 * v.1 ∈ hadamardPow C 2 := by
      rw [show hadamardPow C 2 = hadamardProd C C by
        change hadamardProd (hadamardPow C 1) C = hadamardProd C C; rw [hadamardPow_one]]
      exact mul_mem_hadamardProd w₀.2 v.2
    refine ⟨⟨w₀.1 * v.1, hmul_mem⟩, funext fun a => ?_⟩
    have h1 := congr_fun hw₀ a
    have h2 := congr_fun hv a
    simp only [resS, restrictLM, LinearMap.domRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
    simp only [resSq, restrictLM, LinearMap.domRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
    rw [h1, h2, one_mul]
  -- 5. Kernel `V_S = ker resS` has `dim ≥ 2`, and `ker resSq` has `dim ≤ d + 1`.
  have hVS_dim : 2 ≤ Module.finrank K (LinearMap.ker resS) := by
    have hdn := LinearMap.finrank_range_add_finrank_ker resS
    rw [LinearMap.range_eq_top.mpr hresS_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hS_card] at hdn
    omega
  have hkerSq_dim : Module.finrank K (LinearMap.ker resSq) ≤ d + 1 := by
    have hdn := LinearMap.finrank_range_add_finrank_ker resSq
    rw [LinearMap.range_eq_top.mpr hresSq_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hS_card] at hdn
    omega
  -- 6. Pick two linearly independent vectors `u, v ∈ V_S` (`u.1, v.1 ∈ C` vanishing on `S`).
  have hker_ne_bot : LinearMap.ker resS ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hVS_dim; omega
  obtain ⟨u_elem, hu_ker, hu_elem_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hnot_le : ¬ LinearMap.ker resS ≤ Submodule.span K {u_elem} := fun hle => by
    have h1 : Module.finrank K (LinearMap.ker resS) ≤ Module.finrank K (Submodule.span K {u_elem}) :=
      Submodule.finrank_mono hle
    have h2 : Module.finrank K (Submodule.span K {u_elem}) ≤ 1 := finrank_span_le_card {u_elem} |>.trans (by simp)
    omega
  obtain ⟨v_elem, hv_ker, hv_not_span⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  let u_vec : ι → K := u_elem.1
  let v_vec : ι → K := v_elem.1
  have huC : u_vec ∈ C := u_elem.2
  have hvC : v_vec ∈ C := v_elem.2
  have huS : ∀ a ∈ S, u_vec a = 0 := fun a ha =>
    congr_fun (LinearMap.mem_ker.mp hu_ker) ⟨a, ha⟩
  have hvS : ∀ a ∈ S, v_vec a = 0 := fun a ha =>
    congr_fun (LinearMap.mem_ker.mp hv_ker) ⟨a, ha⟩
  have hu_ne : u_vec ≠ 0 := fun h => hu_elem_ne (Subtype.ext h)
  have huv_li : ∀ c₁ c₂ : K, c₁ • u_vec + c₂ • v_vec = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hsum
    by_cases hc2 : c₂ = 0
    · subst hc2
      simp only [zero_smul, add_zero] at hsum
      rcases smul_eq_zero.mp hsum with hc1 | hu0
      · exact ⟨hc1, rfl⟩
      · exact absurd hu0 hu_ne
    · exfalso
      apply hv_not_span
      rw [Submodule.mem_span_singleton]
      refine ⟨-c₂⁻¹ * c₁, Subtype.ext ?_⟩
      have hsub : v_vec = (-c₂⁻¹ * c₁) • u_vec := by
        have h1 : c₂ • v_vec = -(c₁ • u_vec) := eq_neg_of_add_eq_zero_right hsum
        calc v_vec = c₂⁻¹ • (c₂ • v_vec) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
          _ = c₂⁻¹ • (-(c₁ • u_vec)) := by rw [h1]
          _ = (-c₂⁻¹ * c₁) • u_vec := by ext a; simp; ring
      exact hsub.symm
  -- 7. Define `I' := Finset.univ.filter (fun a : ι => a ∉ S ∧ u_vec a ≠ 0)`.
  let I' : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S ∧ u_vec a ≠ 0)
  have hI'_card : Fintype.card ι - (d - 1) ≤ I'.card := by
    have hcompl : Finset.univ \ I' ⊆ S ∪ (Finset.univ.filter (fun a : ι => u_vec a = 0)) := by
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I', Finset.mem_filter, not_and,
        not_not] at ha
      by_cases haS : a ∈ S
      · exact Finset.mem_union_left _ haS
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha haS⟩)
    -- Better: `S ⊆ filter (u_vec = 0)`, so `Finset.univ \ I' = filter (u_vec = 0)`!
    have hsub_zeros : Finset.univ \ I' ⊆ Finset.univ.filter (fun a : ι => u_vec a = 0) := by
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I', Finset.mem_filter, not_and,
        not_not] at ha
      by_cases haS : a ∈ S
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS a haS⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha haS⟩
    have hzeros_le := hmds u_vec huC hu_ne
    have hsdiff_card : (Finset.univ \ I').card = Fintype.card ι - I'.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle := Finset.card_le_card hsub_zeros
    omega
  -- 8. Restrict `C` to `I'`.
  let resI' : (ι → K) →ₗ[K] (I' → K) := restrictLM (Subtype.val : I' → ι)
  let C' : Submodule K (I' → K) := C.map resI'
  have hresI'_inj : Function.Injective (resI'.domRestrict C) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨w, hwC⟩ hw0
    by_contra hwne
    have hwne' : w ≠ 0 := fun h => hwne (Subtype.ext h)
    have hsub_zeros : I' ⊆ Finset.univ.filter (fun a : ι => w a = 0) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_fun hw0 ⟨a, ha⟩⟩
    have hc1 := Finset.card_le_card hsub_zeros
    have hc2 := hmds w hwC hwne'
    omega
  have hC'_dim : Module.finrank K C' = d := by
    have hr := LinearMap.finrank_range_of_inj hresI'_inj
    rwa [show LinearMap.range (resI'.domRestrict C) = C' by
      ext z; simp [C', Submodule.mem_map]] at hr
  have hC'_supp : ∀ w ∈ C', w ≠ 0 → Module.finrank K C' ≤ (Finset.univ.filter (fun a : I' => w a ≠ 0)).card := by
    rintro _ ⟨w, hwC, rfl⟩ hwne
    have hwne0 : w ≠ 0 := fun h => hwne (by subst h; rfl)
    have hzeros : (Finset.univ.filter (fun a : I' => resI' w a = 0)).card ≤ d - 1 := by
      have hinj : (Finset.univ.filter (fun a : I' => resI' w a = 0)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          Finset.univ.filter (fun a : ι => w a = 0) := by
        intro a ha
        rcases Finset.mem_map.mp ha with ⟨b, hb, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
      have hc := Finset.card_le_card hinj
      rw [Finset.card_map] at hc
      exact le_trans hc (hmds w hwC hwne0)
    have hcompl := (Finset.univ : Finset I').card_filter_add_card_filter_not (fun a : I' => resI' w a = 0)
    simp only [Finset.card_univ, Fintype.card_coe] at hcompl
    rw [hC'_dim]
    simp only [ne_eq]
    omega
  -- 9. Define `α : I' → K` by `α a = v_vec a / u_vec a`, prove `α` injective and `α * w ≠ 0` on `C' \ {0}`.
  let α : I' → K := fun a => v_vec a.1 / u_vec a.1
  have huI'_ne : ∀ a : I', u_vec a.1 ≠ 0 := fun a => (Finset.mem_filter.mp a.2).2.2
  have hα_inj : Function.Injective α := by
    intro a₁ a₂ heq
    by_contra hne
    let lam := α a₁
    let w := v_vec - lam • u_vec
    have hwC : w ∈ C := C.sub_mem hvC (C.smul_mem lam huC)
    have hw_ne : w ≠ 0 := fun h => by
      have := huv_li (-lam) 1 (by
        ext i
        have hi := congr_fun h i
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [neg_mul, one_mul, add_comm, ← sub_eq_add_neg]
        exact hi)
      exact one_ne_zero this.2
    have hzeros_sub : insert a₁.1 (insert a₂.1 S) ⊆ Finset.univ.filter (fun a : ι => w a = 0) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [w, lam, α, div_mul_cancel₀ _ (huI'_ne a₁)]
      · rcases Finset.mem_insert.mp hx' with rfl | hxS
        · have h2 : v_vec a₂.1 / u_vec a₂.1 = lam := heq.symm
          simp [w, ← h2, div_mul_cancel₀ _ (huI'_ne a₂)]
        · simp [w, hvS x hxS, huS x hxS]
    have ha1S : a₁.1 ∉ S := (Finset.mem_filter.mp a₁.2).2.1
    have ha2S : a₂.1 ∉ S := (Finset.mem_filter.mp a₂.2).2.1
    have ha12 : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h)
    have hcard_ins : (insert a₁.1 (insert a₂.1 S)).card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [ha1S, ha12]), Finset.card_insert_of_notMem ha2S]
    have hc := Finset.card_le_card hzeros_sub
    have hm := hmds w hwC hw_ne
    omega
  have hα_mul_inj : ∀ w ∈ C', α * w = 0 → w = 0 := by
    rintro _ ⟨w, hwC, rfl⟩ hmul
    by_contra hne
    have hwne : w ≠ 0 := fun h => hne (by subst h; rfl)
    -- Actually `α * resI' w = 0` means `∀ a : I', v_vec a.1 * w a.1 = 0`.
    -- Partition `I'` into `{a | v_vec a.1 = 0}` (size ≤ 1) and `{a | w a.1 = 0}` (size ≤ d - 1)!
    have hv_zeros : (Finset.univ.filter (fun a : I' => v_vec a.1 = 0)).card ≤ 1 := by
      have hv_ne : v_vec ≠ 0 := fun h => one_ne_zero (huv_li 0 1 (by simp [h])).2
      have hsub : S ∪ (Finset.univ.filter (fun a : I' => v_vec a.1 = 0)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          Finset.univ.filter (fun a : ι => v_vec a = 0) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxS | hxF
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS x hxS⟩
        · rcases Finset.mem_map.mp hxF with ⟨a, ha, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      have hdisj : Disjoint S ((Finset.univ.filter (fun a : I' => v_vec a.1 = 0)).map ⟨Subtype.val, Subtype.val_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hxS hxF
        rcases Finset.mem_map.mp hxF with ⟨a, _, rfl⟩
        exact (Finset.mem_filter.mp a.2).2.1 hxS
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hc
      have hm := hmds v_vec hvC hv_ne
      omega
    have hw_zeros : (Finset.univ.filter (fun a : I' => w a.1 = 0)).card ≤ d - 1 := by
      have hsub : (Finset.univ.filter (fun a : I' => w a.1 = 0)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          Finset.univ.filter (fun a : ι => w a = 0) := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map] at hc
      exact le_trans hc (hmds w hwC hwne)
    have hcov : (Finset.univ : Finset I') ⊆
        Finset.univ.filter (fun a : I' => v_vec a.1 = 0) ∪ Finset.univ.filter (fun a : I' => w a.1 = 0) := by
      intro a _
      have hpt := congr_fun hmul a
      simp only [Pi.mul_apply, Pi.zero_apply, α, div_mul_eq_mul_div, div_eq_zero_iff] at hpt
      rcases hpt with hvw | hu0
      · rcases mul_eq_zero.mp hvw with hv0 | hw0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩)
      · exact absurd hu0 (huI'_ne a)
    have hc := Finset.card_le_card hcov
    have hu_le := le_trans hc (Finset.card_union_le _ _)
    simp only [Finset.card_univ, Fintype.card_coe] at hu_le
    omega
  -- 10. Show `d - 1 ≤ finrank K (C' ⊓ C'.map (LinearMap.mulLeft K α))`.
  -- Notice `resI' (u_vec * w)` and `resI' (v_vec * w)` both lie in `(ker resSq).map resI'`,
  -- whose dimension is `≤ d + 1`.
  have hshift : Module.finrank K C' - 1 ≤
      Module.finrank K ↥(C' ⊓ C'.map (LinearMap.mulLeft K α)) := by
    let u' : I' → K := resI' u_vec
    let Tu' : (I' → K) →ₗ[K] (I' → K) := LinearMap.mulLeft K u'
    have hTu'_inj : Function.Injective Tu' := by
      rw [injective_iff_map_eq_zero]
      intro w hw; ext a
      have hpt := congr_fun hw a
      exact (mul_eq_zero.mp (by simpa [Tu', u', resI', restrictLM] using hpt)).resolve_left (huI'_ne a)
    have hC'_sub : C'.map Tu' ≤ (LinearMap.ker resSq).map (resI'.comp (hadamardPow C 2).subtype) := by
      rintro _ ⟨_, ⟨w, hwC, rfl⟩, rfl⟩
      have hmem2 : u_vec * w ∈ hadamardPow C 2 := by
        rw [show hadamardPow C 2 = hadamardProd C C by
          change hadamardProd (hadamardPow C 1) C = hadamardProd C C; rw [hadamardPow_one]]
        exact mul_mem_hadamardProd huC hwC
      have hker : ⟨u_vec * w, hmem2⟩ ∈ LinearMap.ker resSq := by
        rw [LinearMap.mem_ker]; ext a
        simp [resSq, restrictLM, huS a.1 a.2]
      refine ⟨⟨u_vec * w, hmem2⟩, hker, ?_⟩
      ext a; rfl
    have hαC'_sub : (C'.map (LinearMap.mulLeft K α)).map Tu' ≤
        (LinearMap.ker resSq).map (resI'.comp (hadamardPow C 2).subtype) := by
      rintro _ ⟨_, ⟨_, ⟨w, hwC, rfl⟩, rfl⟩, rfl⟩
      have hmem2 : v_vec * w ∈ hadamardPow C 2 := by
        rw [show hadamardPow C 2 = hadamardProd C C by
          change hadamardProd (hadamardPow C 1) C = hadamardProd C C; rw [hadamardPow_one]]
        exact mul_mem_hadamardProd hvC hwC
      have hker : ⟨v_vec * w, hmem2⟩ ∈ LinearMap.ker resSq := by
        rw [LinearMap.mem_ker]; ext a
        simp [resSq, restrictLM, hvS a.1 a.2]
      refine ⟨⟨v_vec * w, hmem2⟩, hker, ?_⟩
      ext a
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, resI', restrictLM,
        LinearMap.coe_mk, AddHom.coe_mk, Tu', LinearMap.mulLeft_apply, Pi.mul_apply, u', α]
      field_simp [huI'_ne a]
    have hsup_le : (C' ⊔ C'.map (LinearMap.mulLeft K α)).map Tu' ≤
        (LinearMap.ker resSq).map (resI'.comp (hadamardPow C 2).subtype) := by
      rw [Submodule.map_sup]
      exact sup_le hC'_sub hαC'_sub
    have hsup_dim : Module.finrank K ↥(C' ⊔ C'.map (LinearMap.mulLeft K α)) ≤ d + 1 := by
      have h1 := (Submodule.equivMapOfInjective Tu' hTu'_inj (C' ⊔ C'.map (LinearMap.mulLeft K α))).finrank_eq
      have h2 := Submodule.finrank_mono hsup_le
      have h3 := Submodule.finrank_map_le (resI'.comp (hadamardPow C 2).subtype) (LinearMap.ker resSq)
      omega
    have hα_dim : Module.finrank K (C'.map (LinearMap.mulLeft K α)) = d := by
      have hinj : Function.Injective ((LinearMap.mulLeft K α).domRestrict C') := by
        intro x y hxy
        apply Subtype.ext
        have h0 : α * (x.1 - y.1) = 0 := by
          have := congr_arg (fun z => z) hxy
          simp only [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply] at this
          rw [mul_sub, sub_eq_zero]; exact this
        exact sub_eq_zero.mp (hα_mul_inj (x.1 - y.1) (C'.sub_mem x.2 y.2) h0)
      have hr := LinearMap.finrank_range_of_inj hinj
      rwa [show LinearMap.range ((LinearMap.mulLeft K α).domRestrict C') = C'.map (LinearMap.mulLeft K α) by
        ext z; simp [Submodule.mem_map], hC'_dim] at hr
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq C' (C'.map (LinearMap.mulLeft K α))
    omega
  -- 11. Apply `shift_compact_mds_eq_grs` to `C'`!
  obtain ⟨v₀, hv₀C', hv₀_ne, hGRS⟩ :=
    shift_compact_mds_eq_grs C' (by rw [hC'_dim]; omega) hC'_supp α hα_inj hα_mul_inj hshift
  rw [hC'_dim] at hGRS
  exact ⟨I', α, v₀, hI'_card, hα_inj, hv₀C', hv₀_ne, hGRS⟩

end CriticalMDSInverse

end FiniteFieldFermat
