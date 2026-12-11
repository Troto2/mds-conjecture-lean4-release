/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import FiniteFieldFermat.Stage45HighDimTwistedHypersurfaceElimination

/-!
# Stage 46: Arbitrary-Dimension Zero-Locus Caps, Singular-Ray Rigidity & Global `G2` Untwisting

This module extends Stage 45's arbitrary-dimension `ℙ^r` (`Fin (r + 1)`) elimination framework
with sharp zero-locus bounds, pencil eigenspace caps, and global/near-global `G2` untwisting
over ANY field `F`, ANY projective dimension `r : ℕ`, and ANY field automorphism `σ : F ≃+* F`.

## Mathematical Highlights

1. **Exact Characterization of `elimCofactorVec M v = 0` & Singular-Ray Cap (Section 1)**:
   - `elimCofactorVec_eq_zero_iff_not_linearIndependent`:
     `elimCofactorVec M v = 0 ↔ ¬ LinearIndependent F (fun i : Fin r => (M i).transpose.mulVec v)`.
   - `elimCofactorVec_eq_zero_iff_exists_nonzero_comb`:
     `elimCofactorVec M v = 0 ↔ ∃ c : Fin r → F, c ≠ 0 ∧ (∑ i, c i • M i).transpose.mulVec v = 0`.
   - `arc_nonzero_mat_kernel_card_le_nullity` & `arc_nonzero_mat_kernel_card_le`:
     On any `ℙ^r`-arc, any nonzero `(r + 1) × (r + 1)` matrix kills at most `nullity ≤ r` points.
   - `elimCofactorVec_zero_locus_empty_of_nonsingular_span`:
     If `span(M_0, ..., M_{r-1})` contains no singular nonzero matrix, then `elimCofactorVec M v ≠ 0`
     for every nonzero `v` (empty zero locus `S₀ = ∅`).
   - `elimCofactorVec_zero_locus_card_le_sum_nullity`:
     If the singular rays of `span(M_0, ..., M_{r-1})` are covered by a finite set `C`, then on any
     `ℙ^r`-arc, `|S₀| ≤ ∑ c ∈ C, nullity((∑ i, c i • M i)ᵀ) ≤ C.card * r`.

2. **Arbitrary-Dimension Pencil Eigenspace Cap `≤ r + 1` (Section 2)**:
   - `eigenvector_sum_eq_zero`: arbitrary-dimension eigenspace independence.
   - `high_dim_pencil_dep_card_le` / `high_dim_pencil_dep_card_le_of_indep`:
     For ANY `r : ℕ`, ANY `ℙ^r`-arc `p`, and ANY two non-proportional matrices `M₀, M₁` with
     `M₀.det ≠ 0`, at most `r + 1` points satisfy `¬ LinearIndependent F ![M₀ᵀ (p j), M₁ᵀ (p j)]`.
     (Generalizes Stage 44's planar `≤ 3` eigenspace cap to arbitrary `ℙ^r`.)
   - `high_dim_dual_twist_pencil_cap`:
     For ANY `r : ℕ` and ANY automorphism `σ : F ≃+* F` (removing the `σ³ = id` restriction),
     a nondegenerate `(1, σ)`-hypersurface `M₀` and a `(1, σ⁻¹)`-hypersurface `M₁` with
     `(M₁.map σ)ᵀ` non-proportional to `M₀` yield `(M₁.map σ)ᵀ ∈ twistedHypersurfaceSpace σ p`
     with pencil degeneracy locus of cardinality `≤ r + 1`.

3. **Global & Near-Global `G2` Untwisting + Zero-Compression Rigidity in `ℙ^r` (Section 3)**:
   - `high_dim_global_untwist_G2_of_nonsingular_span`:
     Unpunctured global untwisting of `twistedVeroneseDep σ p`, every `G2` codeword, and scalar
     trace orthogonality whenever `span(M)` is nonsingular.
   - `high_dim_bounded_puncture_zero_compression`:
     Any `ℙ^r`-arc of length `N ≥ B + (r + 1)` with `|S₀| ≤ B` automatically satisfies zero
     linear compression for `elimCofactorVec M`.
   - `high_dim_singular_rays_near_global_untwist_and_rigidity`:
     Unified master theorem combining bounded singular rays, punctured `G2` untwisting, and
     zero-compression full-rank rigidity in arbitrary `ℙ^r`.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms).
-/

namespace FiniteFieldFermat.Stage46

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17
open FiniteFieldFermat.Stage37
open FiniteFieldFermat.Stage45

variable {F : Type*} [Field F]

/-! ## Section 1: Exact Characterization of `elimCofactorVec = 0` & Singular-Ray Kernel Cap -/

/-- Helper: if the rows of a square matrix `A` are linearly independent, then `A.det ≠ 0`. -/
private lemma det_ne_zero_of_row_linearIndependent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (hli : LinearIndependent F (fun i => A i)) :
    A.det ≠ 0 := by
  intro hdet
  have hdetT : A.transpose.det = 0 := by rwa [Matrix.det_transpose]
  have hnot_inj : ¬ Function.Injective A.transpose.mulVecLin := by
    intro hinj
    have hker : LinearMap.ker A.transpose.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hcard := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
    rw [hker, finrank_bot, add_zero] at hcard
    have hrange : LinearMap.range A.transpose.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq hcard
    have hsurj : Function.Surjective A.transpose.mulVecLin :=
      LinearMap.range_eq_top.mp hrange
    choose col hcol using fun j : Fin n => hsurj (Pi.single j (1 : F))
    let B : Matrix (Fin n) (Fin n) F := Matrix.of (fun i j => col j i)
    have hmul : A.transpose * B = 1 := by
      ext i j
      have hij := congr_fun (hcol j) i
      simp only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
        Pi.single_apply] at hij
      rw [eq_comm] at hij
      simpa [mul_comm] using hij.symm
    have h1 : (A.transpose * B).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, hdetT, zero_mul] at h1
    exact zero_ne_one h1
  have hker_ne : LinearMap.ker A.transpose.mulVecLin ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hcomb : ∑ i : Fin n, c i • A i = 0 := by
    ext j
    have hj := congr_fun (LinearMap.mem_ker.mp hc_mem) j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct] at hj
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hc0 : ∀ i : Fin n, c i = 0 := Fintype.linearIndependent_iff.mp hli c hcomb
  exact hc_ne (funext hc0)

/-- **Exact Characterization of `elimCofactorVec M v = 0`**:
`elimCofactorVec M v = 0` if and only if the `r` row vectors `(M i)ᵀ v` (`i : Fin r`)
are linearly dependent in `F^{r + 1}`. -/
theorem elimCofactorVec_eq_zero_iff_not_linearIndependent {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v : Fin (r + 1) → F) :
    elimCofactorVec M v = 0 ↔
      ¬ LinearIndependent F (fun i : Fin r => (M i).transpose.mulVec v) := by
  constructor
  · intro hQ hli
    let W : Submodule F (Fin (r + 1) → F) :=
      Submodule.span F (Set.range fun i : Fin r => (M i).transpose.mulVec v)
    have hW_dim : Module.finrank F W = r := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank F W = r + 1 := by
        rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    have hex_u : ∃ u : Fin (r + 1) → F, u ∉ W := by
      by_contra hall
      push Not at hall
      exact hW_ne_top (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨u, huW⟩ := hex_u
    have hrows_li : LinearIndependent F (fun i => elimMat M v u i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hcsum
      have hsplit : (∑ i : Fin r, c i.castSucc • (M i).transpose.mulVec v) +
          c (Fin.last r) • u = 0 := by
        rw [Fin.sum_univ_castSucc] at hcsum
        ext k
        simpa [elimMat, Matrix.of_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply] using congr_fun hcsum k
      have hclast : c (Fin.last r) = 0 := by
        by_contra hne
        have hu_eq : u = (-(c (Fin.last r))⁻¹) •
            ∑ i : Fin r, c i.castSucc • (M i).transpose.mulVec v := by
          have h1 : c (Fin.last r) • u =
              -(∑ i : Fin r, c i.castSucc • (M i).transpose.mulVec v) :=
            eq_neg_of_add_eq_zero_right hsplit
          have h2 := congr_arg ((c (Fin.last r))⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, ← neg_smul] at h2
          exact h2
        have hsum_mem : (∑ i : Fin r, c i.castSucc • (M i).transpose.mulVec v) ∈ W :=
          Submodule.sum_mem W fun i _ =>
            Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
        exact huW (hu_eq ▸ Submodule.smul_mem W _ hsum_mem)
      rw [hclast, zero_smul, add_zero] at hsplit
      have hcast : ∀ i : Fin r, c i.castSucc = 0 :=
        Fintype.linearIndependent_iff.mp hli (fun i => c i.castSucc) hsplit
      intro j
      refine Fin.lastCases ?_ ?_ j
      · exact hclast
      · exact hcast
    have hdet_ne : (elimMat M v u).det ≠ 0 :=
      det_ne_zero_of_row_linearIndependent (elimMat M v u) hrows_li
    have hdet_zero : (elimMat M v u).det = 0 := by
      rw [← dot_elimCofactorVec_eq_det, hQ]
      simp
    exact hdet_ne hdet_zero
  · intro hdep
    ext b
    simp only [elimCofactorVec, Pi.zero_apply]
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hcsum, i₀, hi₀⟩
    let c' : Fin (r + 1) → F := Fin.snoc c 0
    have hc'_ne : ∃ i : Fin (r + 1), c' i ≠ 0 := ⟨i₀.castSucc, by simpa [c'] using hi₀⟩
    have hrow_comb : ∑ i : Fin (r + 1), c' i • (elimMat M v (Pi.single b (1 : F))) i = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : c' (Fin.last r) = 0 := by simp [c']
      rw [hlast, zero_smul, add_zero]
      convert hcsum using 2
      ext j
      simp [c', elimMat]
    set A : Matrix (Fin (r + 1)) (Fin (r + 1)) F := elimMat M v (Pi.single b (1 : F))
    have hAt : A.transpose.mulVec c' = 0 := by
      ext j
      have hj := congr_fun hrow_comb j
      simpa [A, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hj
    by_contra hdet
    have hunit : IsUnit A.transpose.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hdet
    have hc0 : c' = 0 := by
      have h := congr_arg A.transpose⁻¹.mulVec hAt
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A.transpose hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
      exact h
    rcases hc'_ne with ⟨i, hi⟩
    exact hi (congr_fun hc0 i)

/-- **Singular-Combination Characterization of `elimCofactorVec M v = 0`**:
`elimCofactorVec M v = 0` iff there exists a nonzero `c : Fin r → F` such that
`(∑ i, c i • M i)ᵀ v = 0`. -/
theorem elimCofactorVec_eq_zero_iff_exists_nonzero_comb {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v : Fin (r + 1) → F) :
    elimCofactorVec M v = 0 ↔
      ∃ c : Fin r → F, c ≠ 0 ∧ (∑ i : Fin r, c i • M i).transpose.mulVec v = 0 := by
  rw [elimCofactorVec_eq_zero_iff_not_linearIndependent, Fintype.linearIndependent_iff]
  push Not
  constructor
  · rintro ⟨c, hsum, i₀, hi₀⟩
    refine ⟨c, fun h => hi₀ (congr_fun h i₀), ?_⟩
    rw [Matrix.transpose_sum, Matrix.sum_mulVec]
    convert hsum using 2 with i
    rw [Matrix.transpose_smul, Matrix.smul_mulVec]
  · rintro ⟨c, hc_ne, hzero⟩
    have hex : ∃ i₀ : Fin r, c i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨c, ?_, i₀, hi₀⟩
    rw [Matrix.transpose_sum, Matrix.sum_mulVec] at hzero
    convert hzero using 2 with i
    rw [Matrix.transpose_smul, Matrix.smul_mulVec]

/-- Every point of a `ℙ^r`-arc is nonzero. -/
private lemma arc_point_ne_zero {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    (j : Fin N) : p j ≠ 0 := by
  have hli := harc ({j} : Finset (Fin N)) (by simp)
  exact hli.ne_zero ⟨j, Finset.mem_singleton_self j⟩

/-- **Nonzero Matrix Kernel Cap on a `ℙ^r`-Arc (`≤ nullity ≤ r`)**:
On any `ℙ^r`-arc `p : Fin N → Fin (r + 1) → F`, any nonzero matrix
`A : Matrix (Fin (r + 1)) (Fin (r + 1)) F` kills at most `finrank F (ker A.mulVecLin) ≤ r`
points of `p`. -/
theorem arc_nonzero_mat_kernel_card_le_nullity [DecidableEq F] {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) F} (hA : A ≠ 0) :
    (Finset.univ.filter (fun j : Fin N => A.mulVec (p j) = 0)).card ≤
      Module.finrank F (LinearMap.ker A.mulVecLin) ∧
    Module.finrank F (LinearMap.ker A.mulVecLin) ≤ r := by
  set K := LinearMap.ker A.mulVecLin
  set d : ℕ := Module.finrank F K
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hA
    ext i k
    have hmem : Pi.single k (1 : F) ∈ K := by rw [htop]; trivial
    have h0 := congr_fun (LinearMap.mem_ker.mp hmem) i
    simpa [Matrix.mulVec_single] using h0
  have hd_lt : d < r + 1 := by
    have hlt := Submodule.finrank_lt hK_ne_top
    simpa [Module.finrank_fin_fun] using hlt
  have hd_le_r : d ≤ r := by omega
  refine ⟨?_, hd_le_r⟩
  set S : Finset (Fin N) := Finset.univ.filter (fun j => A.mulVec (p j) = 0)
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hgt
  have hT_li : LinearIndependent F (fun j : T => p j.1) := harc T (by omega)
  let q : T → K := fun j => ⟨p j.1, LinearMap.mem_ker.mpr (Finset.mem_filter.mp (hT_sub j.2)).2⟩
  have hq_li : LinearIndependent F q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ j : T, c j • p j.1 = 0 := by
      have h := congr_arg Subtype.val hc
      simpa [q, Submodule.coe_sum] using h
    exact Fintype.linearIndependent_iff.mp hT_li c hval
  have hcard_le : Fintype.card T ≤ d := hq_li.fintype_card_le_finrank
  rw [Fintype.card_coe, hT_card] at hcard_le
  omega

/-- **Empty Zero Locus from a Nonsingular Matrix Span**:
If every nonzero linear combination `∑ i, c i • M i` (`c : Fin r → F`, `c ≠ 0`) has nonzero
determinant, then `elimCofactorVec M v ≠ 0` for EVERY nonzero vector `v ∈ F^{r + 1}`. -/
theorem elimCofactorVec_zero_locus_empty_of_nonsingular_span {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    (hns : ∀ c : Fin r → F, c ≠ 0 → (∑ i : Fin r, c i • M i).det ≠ 0)
    {v : Fin (r + 1) → F} (hv : v ≠ 0) :
    elimCofactorVec M v ≠ 0 := by
  intro hQ
  obtain ⟨c, hc_ne, hkill⟩ := (elimCofactorVec_eq_zero_iff_exists_nonzero_comb M v).mp hQ
  set B : Matrix (Fin (r + 1)) (Fin (r + 1)) F := (∑ i : Fin r, c i • M i).transpose
  have hdetB : B.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hns c hc_ne
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdetB
  have hv0 : v = 0 := by
    have h := congr_arg B⁻¹.mulVec hkill
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact h
  exact hv hv0

/-- **Singular-Ray Zero-Locus Cap in Arbitrary `ℙ^r`**:
Suppose `M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F` is linearly independent and every
singular ray `c ≠ 0` with `det (∑ i, c i • M i) = 0` is a scalar multiple of some representative
in a finite set `C : Finset (Fin r → F)` of nonzero vectors. Then on ANY `ℙ^r`-arc `p`:
`# {j | elimCofactorVec M (p j) = 0} ≤ ∑ c ∈ C, nullity((∑ i, c i • M i)ᵀ) ≤ C.card * r`. -/
theorem elimCofactorVec_zero_locus_card_le_sum_nullity [DecidableEq F] {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM_li : LinearIndependent F M)
    (C : Finset (Fin r → F))
    (hC_nz : ∀ c ∈ C, c ≠ 0)
    (hC_cov : ∀ c : Fin r → F, c ≠ 0 → (∑ i : Fin r, c i • M i).det = 0 →
      ∃ c₀ ∈ C, ∃ t : F, t ≠ 0 ∧ c = t • c₀) :
    (Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) = 0)).card ≤
      ∑ c ∈ C, Module.finrank F (LinearMap.ker (∑ i : Fin r, c i • M i).transpose.mulVecLin) ∧
    (∑ c ∈ C, Module.finrank F (LinearMap.ker (∑ i : Fin r, c i • M i).transpose.mulVecLin)) ≤
      C.card * r := by
  set S₀ : Finset (Fin N) := Finset.univ.filter (fun j => elimCofactorVec M (p j) = 0)
  let fiber : (Fin r → F) → Finset (Fin N) := fun c =>
    Finset.univ.filter (fun j : Fin N => (∑ i : Fin r, c i • M i).transpose.mulVec (p j) = 0)
  have hsub : S₀ ⊆ C.biUnion fiber := by
    intro j hj
    have hQ : elimCofactorVec M (p j) = 0 := (Finset.mem_filter.mp hj).2
    obtain ⟨c, hc_ne, hkill⟩ := (elimCofactorVec_eq_zero_iff_exists_nonzero_comb M (p j)).mp hQ
    have hdet0 : (∑ i : Fin r, c i • M i).det = 0 := by
      by_contra hdet_ne
      set B : Matrix (Fin (r + 1)) (Fin (r + 1)) F := (∑ i : Fin r, c i • M i).transpose
      have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
      have hp0 : p j = 0 := by
        have h := congr_arg B⁻¹.mulVec hkill
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h
        exact h
      exact arc_point_ne_zero harc j hp0
    obtain ⟨c₀, hc₀C, t, ht_ne, rfl⟩ := hC_cov c hc_ne hdet0
    refine Finset.mem_biUnion.mpr ⟨c₀, hc₀C, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    have hcomb : (∑ i : Fin r, (t • c₀) i • M i).transpose =
        t • (∑ i : Fin r, c₀ i • M i).transpose := by
      rw [Matrix.transpose_sum, Matrix.transpose_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_smul, Matrix.transpose_smul]
    rw [hcomb, Matrix.smul_mulVec] at hkill
    exact (smul_eq_zero.mp hkill).resolve_left ht_ne
  have hbound_c : ∀ c ∈ C,
      (fiber c).card ≤
        Module.finrank F (LinearMap.ker (∑ i : Fin r, c i • M i).transpose.mulVecLin) ∧
      Module.finrank F (LinearMap.ker (∑ i : Fin r, c i • M i).transpose.mulVecLin) ≤ r := by
    intro c hc
    have hmat_ne : (∑ i : Fin r, c i • M i).transpose ≠ 0 := by
      intro h0
      have hsum0 : ∑ i : Fin r, c i • M i = 0 := Matrix.transpose_injective (by simpa using h0)
      have hc0 : ∀ i : Fin r, c i = 0 := Fintype.linearIndependent_iff.mp hM_li c hsum0
      exact hC_nz c hc (funext hc0)
    exact arc_nonzero_mat_kernel_card_le_nullity harc hmat_ne
  constructor
  · calc S₀.card
        ≤ (C.biUnion fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, (fiber c).card := Finset.card_biUnion_le
      _ ≤ ∑ c ∈ C, Module.finrank F
            (LinearMap.ker (∑ i : Fin r, c i • M i).transpose.mulVecLin) :=
          Finset.sum_le_sum fun c hc => (hbound_c c hc).1
  · calc ∑ c ∈ C, Module.finrank F (LinearMap.ker (∑ i : Fin r, c i • M i).transpose.mulVecLin)
        ≤ ∑ _c ∈ C, r := Finset.sum_le_sum fun c hc => (hbound_c c hc).2
      _ = C.card * r := by simp

/-! ## Section 2: Arbitrary-Dimension Pencil Eigenspace Cap (`≤ r + 1`) -/

/-- **Arbitrary-Dimension Eigenspace Independence**:
Eigenvectors of an `n × n` matrix `A` corresponding to distinct eigenvalues in a finite set `E`
sum to zero only if every term is zero. -/
theorem eigenvector_sum_eq_zero [DecidableEq F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (E : Finset F) (w : F → Fin n → F)
    (heig : ∀ μ ∈ E, A.mulVec (w μ) = μ • w μ)
    (hsum : ∑ μ ∈ E, w μ = 0) :
    ∀ μ ∈ E, w μ = 0 := by
  induction E using Finset.induction_on generalizing w with
  | empty =>
    intro μ hμ
    exact absurd hμ (Finset.notMem_empty μ)
  | @insert μ₀ E' hnotmem ih =>
    have hsum' : w μ₀ + ∑ μ ∈ E', w μ = 0 := by
      simpa [Finset.sum_insert hnotmem] using hsum
    have hAw : ∑ μ ∈ E', (μ - μ₀) • w μ = 0 := by
      have h1 : A.mulVec (w μ₀ + ∑ μ ∈ E', w μ) = 0 := by rw [hsum', Matrix.mulVec_zero]
      have h2 : μ₀ • (w μ₀ + ∑ μ ∈ E', w μ) = 0 := by rw [hsum', smul_zero]
      have hsub : A.mulVec (w μ₀ + ∑ μ ∈ E', w μ) - μ₀ • (w μ₀ + ∑ μ ∈ E', w μ) = 0 := by
        rw [h1, h2, sub_self]
      have hA_sum : A.mulVec (∑ μ ∈ E', w μ) = ∑ μ ∈ E', μ • w μ := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun μ hμ => heig μ (Finset.mem_insert_of_mem hμ)
      have hA_μ0 : A.mulVec (w μ₀) = μ₀ • w μ₀ := heig μ₀ (Finset.mem_insert_self μ₀ E')
      rw [Matrix.mulVec_add, hA_μ0, hA_sum, smul_add, Finset.smul_sum] at hsub
      have h3 : ∑ μ ∈ E', (μ • w μ - μ₀ • w μ) = 0 := by
        rw [Finset.sum_sub_distrib]
        ext i
        have hi := congr_fun hsub i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
        linear_combination hi
      refine Eq.trans ?_ h3
      refine Finset.sum_congr rfl fun μ _ => sub_smul μ μ₀ (w μ)
    have hscaled : ∀ μ ∈ E', (μ - μ₀) • w μ = 0 := by
      refine ih (fun μ => (μ - μ₀) • w μ) ?_ hAw
      intro μ hμ
      rw [Matrix.mulVec_smul, heig μ (Finset.mem_insert_of_mem hμ), smul_comm]
    have hE' : ∀ μ ∈ E', w μ = 0 := by
      intro μ hμ
      have hne : μ - μ₀ ≠ 0 := sub_ne_zero.mpr (fun h => hnotmem (h ▸ hμ))
      exact (smul_eq_zero.mp (hscaled μ hμ)).resolve_left hne
    have hμ₀ : w μ₀ = 0 := by
      have h0 : ∑ μ ∈ E', w μ = 0 := Finset.sum_eq_zero hE'
      rw [h0, add_zero] at hsum'
      exact hsum'
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμ'
    · exact hμ₀
    · exact hE' μ hμ'

/-- **Arbitrary-Dimension Pencil Eigenspace Cap (`≤ r + 1`)**:
Generalizes Stage 44's `elimQuadVec_zero_locus_card_le_three` from `ℙ²` (`≤ 3`) to ALL `ℙ^r`:
for ANY `r : ℕ`, ANY `ℙ^r`-arc `p : Fin N → Fin (r + 1) → F`, and ANY two non-proportional
`(r + 1) × (r + 1)` matrices `M₀, M₁` (`∀ c, M₁ ≠ c • M₀`) with `M₀.det ≠ 0`, at most `r + 1`
points of `p` make `M₀ᵀ (p j)` and `M₁ᵀ (p j)` linearly dependent. -/
theorem high_dim_pencil_dep_card_le {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {M₀ M₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hdet : M₀.det ≠ 0)
    (hnonprop : ∀ c : F, M₁ ≠ c • M₀)
    (S₀ : Finset (Fin N))
    (hS₀ : ∀ j ∈ S₀, ¬ LinearIndependent F ![M₀.transpose.mulVec (p j), M₁.transpose.mulVec (p j)]) :
    S₀.card ≤ r + 1 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hgt
  have hdetT : M₀.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hinv_mul : M₀.transpose⁻¹ * M₀.transpose = 1 :=
    Matrix.nonsing_inv_mul M₀.transpose (isUnit_iff_ne_zero.mpr hdetT)
  -- For each j ∈ T, M₀ᵀ (p j) ≠ 0 and ![M₀ᵀ (p j), M₁ᵀ (p j)] is linearly dependent,
  -- hence M₁ᵀ (p j) = lam • M₀ᵀ (p j).
  have hex : ∀ j : T, ∃ lam : F,
      M₁.transpose.mulVec (p j.1) = lam • M₀.transpose.mulVec (p j.1) := by
    intro j
    have hdep := hS₀ j.1 (hT_sub j.2)
    have hM0v_ne : M₀.transpose.mulVec (p j.1) ≠ 0 := by
      intro h0
      have hp0 : p j.1 = 0 := by
        have h1 := congr_arg M₀.transpose⁻¹.mulVec h0
        rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      exact arc_point_ne_zero harc j.1 hp0
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hcsum, i₀, hi₀⟩
    rw [Fin.sum_univ_two] at hcsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcsum
    have hc1_ne : c 1 ≠ 0 := by
      intro hc1
      rw [hc1, zero_smul, add_zero] at hcsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hcsum).resolve_right hM0v_ne
      fin_cases i₀
      · exact hi₀ hc0
      · exact hi₀ hc1
    refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
    have h1 : c 1 • M₁.transpose.mulVec (p j.1) = -(c 0 • M₀.transpose.mulVec (p j.1)) :=
      eq_neg_of_add_eq_zero_right hcsum
    have h2 := congr_arg ((c 1)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul, smul_neg, smul_smul, ← neg_smul,
      ← neg_mul] at h2
    exact h2
  choose lam hlam using hex
  let lamF : Fin N → F := fun j => if hj : j ∈ T then lam ⟨j, hj⟩ else 0
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) F := M₀.transpose⁻¹ * M₁.transpose
  have hAeig : ∀ j ∈ T, A.mulVec (p j) = lamF j • p j := by
    intro j hj
    have h1 : M₁.transpose.mulVec (p j) = lamF j • M₀.transpose.mulVec (p j) := by
      simpa [lamF, hj] using hlam ⟨j, hj⟩
    calc A.mulVec (p j)
        = M₀.transpose⁻¹.mulVec (M₁.transpose.mulVec (p j)) := by
          rw [← Matrix.mulVec_mulVec]
      _ = M₀.transpose⁻¹.mulVec (lamF j • M₀.transpose.mulVec (p j)) := by rw [h1]
      _ = lamF j • (M₀.transpose⁻¹.mulVec (M₀.transpose.mulVec (p j))) := Matrix.mulVec_smul _ _ _
      _ = lamF j • p j := by rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  -- Claim A: Every eigenvalue fiber T_μ has cardinality ≤ r.
  have hfiber_le : ∀ μ : F, (T.filter (fun j => lamF j = μ)).card ≤ r := by
    intro μ
    by_contra hr
    push Not at hr
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hr
    have hU_li : LinearIndependent F (fun j : U => p j.1) := harc U (by omega)
    have : Nonempty U := (Finset.card_pos.mp (by omega)).to_subtype
    have hU_span : Submodule.span F (Set.range (fun j : U => p j.1)) = ⊤ :=
      hU_li.span_eq_top_of_card_eq_finrank (by simp [Fintype.card_coe, hU_card])
    have hvan : ∀ j : U, (M₁.transpose - μ • M₀.transpose).mulVec (p j.1) = 0 := by
      intro j
      have hjf := Finset.mem_filter.mp (hU_sub j.2)
      have h1 : M₁.transpose.mulVec (p j.1) = μ • M₀.transpose.mulVec (p j.1) := by
        have h' := hlam ⟨j.1, hjf.1⟩
        have hμ : lam ⟨j.1, hjf.1⟩ = μ := by simpa [lamF, hjf.1] using hjf.2
        rwa [hμ] at h'
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, h1, sub_self]
    have hker : (M₁.transpose - μ • M₀.transpose).mulVecLin = 0 := by
      apply LinearMap.ext_on_range hU_span
      intro j
      exact hvan j
    have hmat : M₁.transpose - μ • M₀.transpose = 0 := by
      ext i k
      have hcol := congr_fun (congr_arg (fun f => f (Pi.single k (1 : F))) hker) i
      simpa [Matrix.mulVec_single] using hcol
    have hM1eq : M₁ = μ • M₀ := by
      have hT_eq : M₁.transpose = (μ • M₀).transpose := by
        simpa [Matrix.transpose_smul] using sub_eq_zero.mp hmat
      exact Matrix.transpose_injective hT_eq
    exact hnonprop μ hM1eq
  -- Claim B: The (r + 2) vectors {p j | j ∈ T} are linearly independent in F^{r + 1}.
  have hT_li : LinearIndependent F (fun j : T => p j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let E : Finset F := T.image lamF
    let w : F → Fin (r + 1) → F := fun μ =>
      ∑ j ∈ T.filter (fun j => lamF j = μ), (if hj : j ∈ T then c ⟨j, hj⟩ else 0) • p j
    have heig_w : ∀ μ ∈ E, A.mulVec (w μ) = μ • w μ := by
      intro μ _
      rw [Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjf := Finset.mem_filter.mp hj
      rw [Matrix.mulVec_smul, hAeig j hjf.1, hjf.2, smul_comm]
    have hsum_w : ∑ μ ∈ E, w μ = 0 := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := T) (t := E) (g := lamF)
        (f := fun j => (if hj : j ∈ T then c ⟨j, hj⟩ else 0) • p j)
        (fun j hj => Finset.mem_image_of_mem lamF hj)
      rw [hfib]
      have hattach : ∑ j ∈ T, (if hj : j ∈ T then c ⟨j, hj⟩ else 0) • p j =
          ∑ j : T, c j • p j.1 := by
        rw [← Finset.sum_attach T]
        refine Finset.sum_congr rfl fun j _ => by simp [j.2]
      rw [hattach]
      exact hc
    have hw0 : ∀ μ ∈ E, w μ = 0 := eigenvector_sum_eq_zero A E w heig_w hsum_w
    intro j
    let μ := lamF j.1
    have hμE : μ ∈ E := Finset.mem_image_of_mem lamF j.2
    let Tf := T.filter (fun x => lamF x = μ)
    have hTf_li : LinearIndependent F (fun x : Tf => p x.1) :=
      harc Tf (le_trans (hfiber_le μ) (by omega))
    have hTf_sum : ∑ x : Tf, (if hx : x.1 ∈ T then c ⟨x.1, hx⟩ else 0) • p x.1 = 0 := by
      have h0 : ∑ x ∈ Tf, (if hx : x ∈ T then c ⟨x, hx⟩ else 0) • p x = 0 := hw0 μ hμE
      rw [← Finset.sum_attach Tf] at h0
      exact h0
    have hjTf : j.1 ∈ Tf := Finset.mem_filter.mpr ⟨j.2, rfl⟩
    have hc0 := Fintype.linearIndependent_iff.mp hTf_li
      (fun x : Tf => if hx : x.1 ∈ T then c ⟨x.1, hx⟩ else 0) hTf_sum ⟨j.1, hjTf⟩
    simpa [j.2] using hc0
  have hcard_le : Fintype.card T ≤ Module.finrank F (Fin (r + 1) → F) :=
    hT_li.fintype_card_le_finrank
  simp only [Fintype.card_coe, hT_card, Module.finrank_fin_fun] at hcard_le
  omega

/-- Wrapper of `high_dim_pencil_dep_card_le` taking `LinearIndependent F ![M₀, M₁]`. -/
theorem high_dim_pencil_dep_card_le_of_indep {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {M₀ M₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hdet : M₀.det ≠ 0)
    (hind : LinearIndependent F ![M₀, M₁])
    (S₀ : Finset (Fin N))
    (hS₀ : ∀ j ∈ S₀, ¬ LinearIndependent F ![M₀.transpose.mulVec (p j), M₁.transpose.mulVec (p j)]) :
    S₀.card ≤ r + 1 := by
  refine high_dim_pencil_dep_card_le harc hdet (fun c hc => ?_) S₀ hS₀
  have hcomb : ∑ i : Fin 2, (![c, (-1 : F)] i) • (![M₀, M₁] i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [hc]
  have hzero := Fintype.linearIndependent_iff.mp hind ![c, (-1 : F)] hcomb (1 : Fin 2)
  simp at hzero

/-- **Arbitrary-Dimension, Arbitrary-Automorphism Dual-Twist Pencil Cap (`≤ r + 1`)**:
Generalizes Stage 44's `cubic_dual_twist_zero_locus_card_le_three` from `(r = 2, σ³ = id)` to
ALL projective dimensions `r : ℕ` and ALL field automorphisms `σ : F ≃+* F`:
if `M₀ ∈ twistedHypersurfaceSpace σ p` (`M₀.det ≠ 0`) and `M₁ ∈ twistedHypersurfaceSpace σ.symm p`
with `(M₁.map σ).transpose` non-proportional to `M₀`, then:
1. `(M₁.map σ).transpose ∈ twistedHypersurfaceSpace σ p`, and
2. at most `r + 1` points of any `ℙ^r`-arc make `M₀ᵀ (p j)` and `(M₁.map σ) (p j)` linearly
   dependent. -/
theorem high_dim_dual_twist_pencil_cap (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {M₀ M₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (_hM₀ : M₀ ∈ twistedHypersurfaceSpace σ p)
    (hM₁ : M₁ ∈ twistedHypersurfaceSpace σ.symm p)
    (hdet : M₀.det ≠ 0)
    (hnonprop : ∀ c : F, (M₁.map σ).transpose ≠ c • M₀) :
    (M₁.map σ).transpose ∈ twistedHypersurfaceSpace σ p ∧
    ∀ S₀ : Finset (Fin N),
      (∀ j ∈ S₀, ¬ LinearIndependent F ![M₀.transpose.mulVec (p j),
        (M₁.map σ).transpose.transpose.mulVec (p j)]) →
      S₀.card ≤ r + 1 := by
  have hM₁' : (M₁.map σ).transpose ∈ twistedHypersurfaceSpace σ p := by
    have hsym := (twistedHypersurfaceSpace_symm_iff σ.symm (M := M₁)).mp hM₁
    simpa [RingEquiv.symm_symm] using hsym
  exact ⟨hM₁', fun S₀ hS₀ => high_dim_pencil_dep_card_le harc hdet hnonprop S₀ hS₀⟩

/-! ## Section 3: Unpunctured Global Untwisting & Bounded-Puncture Rigidity in `ℙ^r` -/

/-- **Unpunctured Global Untwisting of `G2` in Arbitrary `ℙ^r`**:
Whenever `p : Fin N → Fin (r + 1) → F` (all points nonzero) lies on `r` `(1, σ)`-hypersurfaces
`M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F` whose linear span contains no singular nonzero
matrix (`∀ c ≠ 0, det (∑ i, c i • M i) ≠ 0`), the zero locus `S₀` is EMPTY and `G2` untwists
GLOBALLY with zero punctures:
1. `∃ μ : Fin N → F, ∀ j b, σ (p j b) = μ j * elimCofactorVec M (p j) b`;
2. Every `lam ∈ twistedVeroneseDep σ p` satisfies global untwisted degree-`(r + 1)` orthogonality
   `∑ j, (lam j * μ j) * p j a * elimCofactorVec M (p j) b = 0`;
3. Every `G2` codeword satisfies `twistedCodewordMap σ p lam α j = (lam j * μ j) * ∑ a, α a * Q(p j) a`;
4. Global scalar trace orthogonality `∑ j, (lam j * μ j) * dot (p j) (Q (p j)) = 0`. -/
theorem high_dim_global_untwist_G2_of_nonsingular_span [DecidableEq F] (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (hp_nz : ∀ j : Fin N, p j ≠ 0)
    {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ i : Fin r, M i ∈ twistedHypersurfaceSpace σ p)
    (hns : ∀ c : Fin r → F, c ≠ 0 → (∑ i : Fin r, c i • M i).det ≠ 0) :
    ∃ μ : Fin N → F,
      (∀ j : Fin N, ∀ b : Fin (r + 1), σ (p j b) = μ j * elimCofactorVec M (p j) b) ∧
      (∀ lam ∈ twistedVeroneseDep σ p, ∀ a b : Fin (r + 1),
        ∑ j : Fin N, (lam j * μ j) * p j a * elimCofactorVec M (p j) b = 0) ∧
      (∀ lam ∈ twistedVeroneseDep σ p, ∀ α : Fin (r + 1) → F,
        twistedCodewordMap σ p lam α ∈ galoisAggregatedDualSubspace p ∧
        ∀ j : Fin N,
          twistedCodewordMap σ p lam α j =
            (lam j * μ j) * ∑ a : Fin (r + 1), α a * elimCofactorVec M (p j) a) ∧
      (∀ lam ∈ twistedVeroneseDep σ p,
        ∑ j : Fin N, (lam j * μ j) * ∑ a : Fin (r + 1), p j a * elimCofactorVec M (p j) a = 0) := by
  have hQnz : ∀ j : Fin N, elimCofactorVec M (p j) ≠ 0 :=
    fun j => elimCofactorVec_zero_locus_empty_of_nonsingular_span M hns (hp_nz j)
  have hS0_empty : Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    exact hQnz j
  obtain ⟨μ, hμ, horth, hcw⟩ := high_dim_elimination_punctured_untwist_G2 σ hM
  have hμ_all : ∀ j : Fin N, ∀ b : Fin (r + 1), σ (p j b) = μ j * elimCofactorVec M (p j) b := by
    intro j b
    apply hμ j
    rw [hS0_empty]
    exact Finset.notMem_empty j
  have horth_all : ∀ lam ∈ twistedVeroneseDep σ p, ∀ a b : Fin (r + 1),
      ∑ j : Fin N, (lam j * μ j) * p j a * elimCofactorVec M (p j) b = 0 := by
    intro lam hlam a b
    have h := horth lam hlam a b
    simpa [hS0_empty] using h
  refine ⟨μ, hμ_all, horth_all, ?_, ?_⟩
  · intro lam hlam α
    refine ⟨totalTwistedDualSubspace_le_galoisAggregated σ p
      (Submodule.mem_iSup_of_mem ⟨lam, hlam⟩ ⟨α, rfl⟩),
      fun j => hcw lam hlam α j (by rw [hS0_empty]; exact Finset.notMem_empty j)⟩
  · intro lam hlam
    have hsum : ∑ a : Fin (r + 1),
        ∑ j : Fin N, (lam j * μ j) * p j a * elimCofactorVec M (p j) a = 0 :=
      Finset.sum_eq_zero fun a _ => horth_all lam hlam a a
    rw [Finset.sum_comm] at hsum
    convert hsum using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

/-- **Bounded-Puncture Zero-Compression Rigidity on Large `ℙ^r`-Arcs**:
On any `ℙ^r`-arc `p : Fin N → Fin (r + 1) → F` of length `N ≥ B + (r + 1)`, if at most `B`
points lie in the zero locus `S₀ = {j | elimCofactorVec M (p j) = 0}`, then `elimCofactorVec M`
has ZERO linear compression on `p` (`∀ α ≠ 0, ∃ j, ∑ a, α a * elimCofactorVec M (p j) a ≠ 0`).
(Generalizes Stage 44's `elimQuadVec_no_linear_compression_of_arc_ge_six` to arbitrary `ℙ^r`.) -/
theorem high_dim_bounded_puncture_zero_compression [DecidableEq F] (σ : F ≃+* F) {r N B : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ i : Fin r, M i ∈ twistedHypersurfaceSpace σ p)
    (hS0_le : (Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) = 0)).card ≤ B)
    (hN : B + (r + 1) ≤ N) :
    ∀ α : Fin (r + 1) → F, α ≠ 0 →
      ∃ j : Fin N, ∑ a : Fin (r + 1), α a * elimCofactorVec M (p j) a ≠ 0 := by
  have hsplit : (Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) = 0)).card +
      (Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) ≠ 0)).card = N := by
    simpa [Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun j => elimCofactorVec M (p j) = 0))
  have hgood : r + 1 ≤ (Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) ≠ 0)).card :=
    by omega
  intro α hα
  by_contra hall
  push Not at hall
  exact hα (high_dim_elimCofactorVec_no_linear_compression σ harc hM hgood (fun j _ => hall j))

/-- **Unified Master Theorem: Bounded Singular Rays `⇒` Near-Global `G2` Untwisting &
Zero-Compression Full-Rank Rigidity in Arbitrary `ℙ^r`**:
Combines `elimCofactorVec_zero_locus_card_le_sum_nullity`, Stage 45's
`high_dim_elimination_punctured_untwist_G2`, and `high_dim_bounded_puncture_zero_compression`. -/
theorem high_dim_singular_rays_near_global_untwist_and_rigidity [DecidableEq F]
    (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ i : Fin r, M i ∈ twistedHypersurfaceSpace σ p)
    (hM_li : LinearIndependent F M)
    (C : Finset (Fin r → F))
    (hC_nz : ∀ c ∈ C, c ≠ 0)
    (hC_cov : ∀ c : Fin r → F, c ≠ 0 → (∑ i : Fin r, c i • M i).det = 0 →
      ∃ c₀ ∈ C, ∃ t : F, t ≠ 0 ∧ c = t • c₀)
    (hN : C.card * r + (r + 1) ≤ N) :
    let S₀ : Finset (Fin N) := Finset.univ.filter (fun j => elimCofactorVec M (p j) = 0)
    S₀.card ≤ C.card * r ∧
    (∀ α : Fin (r + 1) → F, α ≠ 0 →
      ∃ j : Fin N, ∑ a : Fin (r + 1), α a * elimCofactorVec M (p j) a ≠ 0) ∧
    ∃ μ : Fin N → F,
      (∀ j : Fin N, j ∉ S₀ → ∀ b : Fin (r + 1), σ (p j b) = μ j * elimCofactorVec M (p j) b) ∧
      (∀ lam ∈ twistedVeroneseDep σ p, ∀ a b : Fin (r + 1),
        (∑ j ∈ Finset.univ \ S₀, (lam j * μ j) * p j a * elimCofactorVec M (p j) b) +
          (∑ j ∈ S₀, lam j * p j a * σ (p j b)) = 0) := by
  have hcap := elimCofactorVec_zero_locus_card_le_sum_nullity harc hM_li C hC_nz hC_cov
  have hS0_le : (Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) = 0)).card ≤
      C.card * r := le_trans hcap.1 hcap.2
  have hno_comp := high_dim_bounded_puncture_zero_compression σ harc hM hS0_le hN
  obtain ⟨μ, hμ, horth, _⟩ := high_dim_elimination_punctured_untwist_G2 σ hM
  exact ⟨hS0_le, hno_comp, μ, hμ, horth⟩

end FiniteFieldFermat.Stage46
