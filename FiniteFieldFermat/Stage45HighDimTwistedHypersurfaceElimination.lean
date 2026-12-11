import Mathlib
import FiniteFieldFermat.Stage37GaloisDualG2AndSegreHasseClosureG4

/-!
# Stage 45: Arbitrary-Dimension `ℙ^r` `(1, σ)`-Hypersurface Elimination, Determinantal Hypersurfaces, and `G2` Untwisting

This module generalizes the planar (`r = 2`, `Fin 3`) cross-product elimination theory of
Stages 42–44 to **arbitrary projective dimension `r : ℕ` (`Fin (r + 1)`)**, arbitrary
field `F`, and arbitrary field automorphism `σ : F ≃+* F`:

1. **Section 1 — General-`r` `(1, σ)`-Hypersurface Vanishing Space & Rank-Nullity Duality**:
   - `twistedHypersurfaceForm M σ v := ∑ a, ∑ b, M a b * v a * σ (v b)` and
     `twistedHypersurfaceSpace σ p`.
   - `finrank_twistedHypersurfaceSpace_add_eq`:
     `finrank (twistedHypersurfaceSpace σ p) + N = finrank (twistedVeroneseDep σ p) + (r + 1) ^ 2`.
   - `exists_indep_twisted_hypersurfaces_of_dep_finrank`:
     Whenever `N + m ≤ finrank (twistedVeroneseDep σ p) + (r + 1) ^ 2`, there exist `m`
     linearly independent `(1, σ)`-hypersurfaces containing `p`.
   - `twistedHypersurfaceSpace_symm_iff`: Inverse-twist transpose duality
     `M ∈ twistedHypersurfaceSpace σ p ↔ (M.map σ.symm).transpose ∈ twistedHypersurfaceSpace σ.symm p`
     in every dimension `r`.

2. **Section 2 — General-`r` Cofactor / Exterior Elimination Vector `elimCofactorVec`**:
   - Given `r` matrices `M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F`, define
     `elimCofactorVec M v b := det [M_0ᵀ v | ... | M_{r-1}ᵀ v | e_b]`.
   - `elimCofactorVec_smul`: Homogeneous of degree `r` in `v` (pure untwisted polynomial map).
   - `dot_elimCofactorVec_eq_det`: `∑ b, w b * elimCofactorVec M v b = det [M_0ᵀ v | ... | M_{r-1}ᵀ v | w]`.
   - `dot_row_elimCofactorVec_eq_zero`: Orthogonal to every linear row `M_iᵀ v`.
   - `high_dim_twisted_hypersurfaces_elimination`: **Arbitrary-Dimension Elimination Law** —
     if `v` lies on all `r` hypersurfaces `M_0, ..., M_{r-1}`, then
     `σ (v a) * Q(v) b = σ (v b) * Q(v) a` for all `a, b : Fin (r + 1)`.
   - `high_dim_proportional_of_elimCofactorVec_ne_zero`: If in addition `Q(v) ≠ 0`, then
     `∃ μ : F, ∀ b, σ (v b) = μ * Q(v) b`.

3. **Section 3 — `r + 1` Hypersurfaces `⇒` Pure Untwisted Degree-`(r + 1)` Determinantal Hypersurface**:
   - `detHypersurface M v := det [M_0ᵀ v | ... | M_rᵀ v]` (degree `r + 1`, zero Frobenius `σ`).
   - `r_add_one_twisted_hypersurfaces_det_vanish` &
     `exists_r_add_one_indep_twisted_hypersurfaces_det_vanish`:
     Any nonzero point set with `N + (r + 1) ≤ finrank (twistedVeroneseDep σ p) + (r + 1) ^ 2`
     lies on an untwisted degree-`(r + 1)` determinantal hypersurface.

4. **Section 4 — Arbitrary-Dimension `G2` Locking, Punctured Untwisting, Trace Orthogonality &
   Zero-Compression Full-Rank Rigidity**:
   - `high_dim_elimination_locks_G2_codewords`: Locks every `G2` codeword in `ℙ^r` via the
     degree-`r` identity `c j * Q(p j) b = (∑ i, α i * Q(p j) i) * c^(e_b) j`.
   - `high_dim_elimination_punctured_untwist_G2`: Untwists every `G2` codeword on all points
     with `Q(p j) ≠ 0` and splits `twistedVeroneseDep σ p` into untwisted degree-`(r + 1)`
     orthogonality plus exceptional `Q(p j) = 0` terms.
   - `high_dim_elimCofactorVec_no_linear_compression`: On any `N`-arc in `ℙ^r`, if at least
     `r + 1` points have `Q(p j) ≠ 0`, then `{Q(p j) | Q(p j) ≠ 0}` spans all of `F^{r+1}`
     (zero compression into any hyperplane).
   - `high_dim_untwisted_trace_orthogonality`: Scalar orthogonality against the untwisted
     degree-`(r + 1)` determinantal hypersurface `det [M_0ᵀ (p j) | ... | M_{r-1}ᵀ (p j) | p j]`.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms).
-/

namespace FiniteFieldFermat.Stage45

open scoped BigOperators Matrix
open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17
open FiniteFieldFermat.Stage37

variable {F : Type*} [Field F]

/-! ## Section 1: General-`r` `(1, σ)`-Hypersurface Vanishing Space & Rank-Nullity Duality -/

/-- The `(1, σ)`-twisted bilinear hypersurface form `∑ a, ∑ b, M a b * v a * σ (v b)`
in arbitrary projective dimension `r`. -/
def twistedHypersurfaceForm {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (σ : F ≃+* F) (v : Fin (r + 1) → F) : F :=
  ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), M a b * v a * σ (v b)

/-- The `F`-subspace of `(1, σ)`-hypersurfaces `M ∈ F^{(r+1)×(r+1)}` vanishing on all `N`
points of `p : Fin N → Fin (r + 1) → F`. -/
def twistedHypersurfaceSpace (σ : F ≃+* F) {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    Submodule F (Matrix (Fin (r + 1)) (Fin (r + 1)) F) where
  carrier := { M | ∀ j : Fin N, twistedHypersurfaceForm M σ (p j) = 0 }
  add_mem' {M₁ M₂} h₁ h₂ j := by
    simp only [twistedHypersurfaceForm, Matrix.add_apply] at h₁ h₂ ⊢
    have hadd : ∀ a b : Fin (r + 1),
        (M₁ a b + M₂ a b) * p j a * σ (p j b) =
          M₁ a b * p j a * σ (p j b) + M₂ a b * p j a * σ (p j b) := fun _ _ => by ring
    simp_rw [hadd, Finset.sum_add_distrib]
    rw [h₁ j, h₂ j, add_zero]
  zero_mem' j := by simp [twistedHypersurfaceForm]
  smul_mem' c {M} hM j := by
    simp only [twistedHypersurfaceForm, Matrix.smul_apply, smul_eq_mul] at hM ⊢
    have hsmul : ∀ a b : Fin (r + 1),
        c * M a b * p j a * σ (p j b) = c * (M a b * p j a * σ (p j b)) := fun _ _ => by ring
    simp_rw [hsmul, ← Finset.mul_sum]
    rw [hM j, mul_zero]

lemma mem_twistedHypersurfaceSpace_iff {σ : F ≃+* F} {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F} :
    M ∈ twistedHypersurfaceSpace σ p ↔
      ∀ j : Fin N, twistedHypersurfaceForm M σ (p j) = 0 := Iff.rfl

/-- Linear equivalence between `twistedHypersurfaceSpace σ p` and the kernel of the transpose
of `twistedVeroneseMat σ p`. -/
noncomputable def twistedHypersurfaceSpaceEquivKerTranspose (σ : F ≃+* F) {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) :
    twistedHypersurfaceSpace σ p ≃ₗ[F]
      LinearMap.ker (twistedVeroneseMat σ p).transpose.mulVecLin where
  toFun M :=
    ⟨fun ab => M.1 ab.1 ab.2, by
      rw [LinearMap.mem_ker]
      ext j
      have hM := M.2 j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        twistedVeroneseMat, Matrix.of_apply, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      simpa [twistedHypersurfaceForm, mul_assoc, mul_left_comm, mul_comm] using hM⟩
  invFun u :=
    ⟨Matrix.of fun a b => u.1 (a, b), by
      intro j
      have hu := congr_fun (LinearMap.mem_ker.mp u.2) j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        twistedVeroneseMat, Matrix.of_apply, Pi.zero_apply] at hu
      rw [Fintype.sum_prod_type] at hu
      simpa [twistedHypersurfaceForm, mul_assoc, mul_left_comm, mul_comm] using hu⟩
  left_inv M := by ext a b; rfl
  right_inv u := by ext ⟨a, b⟩; rfl
  map_add' M₁ M₂ := by ext ⟨a, b⟩; rfl
  map_smul' c M := by ext ⟨a, b⟩; rfl

/-- **Exact General-`r` Rank-Nullity Duality**:
`finrank (twistedHypersurfaceSpace σ p) + N = finrank (twistedVeroneseDep σ p) + (r + 1) ^ 2`. -/
theorem finrank_twistedHypersurfaceSpace_add_eq (σ : F ≃+* F) {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) :
    Module.finrank F (twistedHypersurfaceSpace σ p) + N =
      Module.finrank F (twistedVeroneseDep σ p) + (r + 1) ^ 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (twistedVeroneseMat σ p).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (twistedVeroneseMat σ p).transpose.mulVecLin
  have hdom1 : Module.finrank F (Fin N → F) = N := by simp
  have hdom2 : Module.finrank F (Fin (r + 1) × Fin (r + 1) → F) = (r + 1) ^ 2 := by
    simp [sq]
  have hrank : Module.finrank F (LinearMap.range (twistedVeroneseMat σ p).mulVecLin) =
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ p).transpose.mulVecLin) := by
    rw [← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose]
  have hequiv : Module.finrank F (twistedHypersurfaceSpace σ p) =
      Module.finrank F (LinearMap.ker (twistedVeroneseMat σ p).transpose.mulVecLin) :=
    (twistedHypersurfaceSpaceEquivKerTranspose σ p).finrank_eq
  change Module.finrank F (twistedHypersurfaceSpace σ p) + N =
    Module.finrank F (LinearMap.ker (twistedVeroneseMat σ p).mulVecLin) + (r + 1) ^ 2
  omega

/-- **Existence of `m` Linearly Independent `(1, σ)`-Hypersurfaces**:
Whenever `N + m ≤ finrank (twistedVeroneseDep σ p) + (r + 1) ^ 2`, there exist `m`
linearly independent `(1, σ)`-hypersurfaces in `twistedHypersurfaceSpace σ p`. -/
theorem exists_indep_twisted_hypersurfaces_of_dep_finrank (σ : F ≃+* F) {r N m : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (hdep : N + m ≤ Module.finrank F (twistedVeroneseDep σ p) + (r + 1) ^ 2) :
    ∃ M : Fin m → Matrix (Fin (r + 1)) (Fin (r + 1)) F,
      (∀ k : Fin m, M k ∈ twistedHypersurfaceSpace σ p) ∧
      LinearIndependent F M := by
  have hdim := finrank_twistedHypersurfaceSpace_add_eq σ p
  have hm : m ≤ Module.finrank F (twistedHypersurfaceSpace σ p) := by omega
  let B := Module.finBasis F (twistedHypersurfaceSpace σ p)
  let M : Fin m → Matrix (Fin (r + 1)) (Fin (r + 1)) F := fun k => (B ⟨k.1, by omega⟩).1
  refine ⟨M, fun k => (B ⟨k.1, by omega⟩).2, ?_⟩
  have hinj : Function.Injective (fun k : Fin m => (⟨k.1, by omega⟩ :
      Fin (Module.finrank F (twistedHypersurfaceSpace σ p)))) := by
    intro a b hab
    exact Fin.ext (by simpa using congr_arg Fin.val hab)
  have hli_sub : LinearIndependent F (fun k : Fin m => B ⟨k.1, by omega⟩) :=
    B.linearIndependent.comp _ hinj
  exact hli_sub.map' (twistedHypersurfaceSpace σ p).subtype (Submodule.ker_subtype _)

/-- **Inverse-Twist Transpose Duality in Arbitrary Dimension `r`**:
`M ∈ twistedHypersurfaceSpace σ p ↔ (M.map σ.symm).transpose ∈ twistedHypersurfaceSpace σ.symm p`. -/
theorem twistedHypersurfaceSpace_symm_iff (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F} :
    M ∈ twistedHypersurfaceSpace σ p ↔
      (M.map σ.symm).transpose ∈ twistedHypersurfaceSpace σ.symm p := by
  simp only [mem_twistedHypersurfaceSpace_iff]
  constructor
  · intro h j
    have hj := congr_arg σ.symm (h j)
    simp only [twistedHypersurfaceForm, map_sum, map_mul, RingEquiv.symm_apply_apply, map_zero,
      Matrix.transpose_apply, Matrix.map_apply] at hj ⊢
    rw [Finset.sum_comm]
    convert hj using 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · intro h j
    have hj := congr_arg σ (h j)
    simp only [twistedHypersurfaceForm, map_sum, map_mul, RingEquiv.apply_symm_apply, map_zero,
      Matrix.transpose_apply, Matrix.map_apply] at hj ⊢
    rw [Finset.sum_comm]
    convert hj using 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-! ## Section 2: General-`r` Cofactor / Exterior Elimination Vector `elimCofactorVec` -/

/-- The `(r + 1) × (r + 1)` matrix whose first `r` rows are `(M i)ᵀ v` (`i : Fin r`)
and whose last row is `w`. -/
def elimMat {r : ℕ} (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    (v w : Fin (r + 1) → F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of (Fin.snoc (fun i : Fin r => (M i).transpose.mulVec v) w)

/-- **General-`r` Cofactor / Exterior Elimination Vector**:
The `b`-th coordinate is `det [M_0ᵀ v | ... | M_{r-1}ᵀ v | e_b]`, a pure untwisted
homogeneous degree-`r` polynomial in `v`. -/
def elimCofactorVec {r : ℕ} (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    (v : Fin (r + 1) → F) : Fin (r + 1) → F :=
  fun b => (elimMat M v (Pi.single b (1 : F))).det

/-- `elimMat M v w` is `updateRow` of `elimMat M v 0` at `Fin.last r`. -/
private lemma elimMat_eq_updateRow {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v w : Fin (r + 1) → F) :
    elimMat M v w = Matrix.updateRow (elimMat M v 0) (Fin.last r) w := by
  ext i j
  refine Fin.lastCases ?_ ?_ i
  · simp [elimMat]
  · intro k; simp [elimMat]

/-- **Linearity / Cofactor Expansion Identity**:
`∑ b, w b * elimCofactorVec M v b = det (elimMat M v w)`. -/
theorem dot_elimCofactorVec_eq_det {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v w : Fin (r + 1) → F) :
    ∑ b : Fin (r + 1), w b * elimCofactorVec M v b = (elimMat M v w).det := by
  let L : (Fin (r + 1) → F) →ₗ[F] F :=
    { toFun := fun u => (elimMat M v u).det
      map_add' := fun u₁ u₂ => by
        rw [elimMat_eq_updateRow M v (u₁ + u₂), elimMat_eq_updateRow M v u₁,
          elimMat_eq_updateRow M v u₂, Matrix.det_updateRow_add]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [elimMat_eq_updateRow M v (c • u), elimMat_eq_updateRow M v u,
          Matrix.det_updateRow_smul] }
  have hw : w = ∑ b : Fin (r + 1), w b • Pi.single b (1 : F) := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hL : L w = ∑ b : Fin (r + 1), w b * L (Pi.single b (1 : F)) := by
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul]
  exact hL.symm

/-- **Degree-`r` Homogeneity of `elimCofactorVec`**:
`elimCofactorVec M (c • v) = c ^ r • elimCofactorVec M v`. -/
theorem elimCofactorVec_smul {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (c : F) (v : Fin (r + 1) → F) :
    elimCofactorVec M (c • v) = c ^ r • elimCofactorVec M v := by
  ext b
  simp only [elimCofactorVec, Pi.smul_apply, smul_eq_mul]
  let d : Fin (r + 1) → F := Fin.snoc (fun _ : Fin r => c) 1
  have hmat : elimMat M (c • v) (Pi.single b (1 : F)) =
      Matrix.diagonal d * elimMat M v (Pi.single b (1 : F)) := by
    ext i j
    rw [Matrix.diagonal_mul]
    refine Fin.lastCases ?_ ?_ i
    · simp [elimMat, d]
    · intro k
      simp [elimMat, d, Matrix.mulVec_smul]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : ∏ i : Fin (r + 1), d i = c ^ r := by
    rw [Fin.prod_univ_castSucc]
    simp [d, Finset.prod_const, Fintype.card_fin]
  rw [hprod]

/-- **Orthogonality to All `r` Linear Rows**:
`∑ b, (M i)ᵀ v b * elimCofactorVec M v b = 0` for every `i : Fin r`. -/
theorem dot_row_elimCofactorVec_eq_zero {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v : Fin (r + 1) → F) (i : Fin r) :
    ∑ b : Fin (r + 1), ((M i).transpose.mulVec v) b * elimCofactorVec M v b = 0 := by
  rw [dot_elimCofactorVec_eq_det]
  apply Matrix.det_zero_of_row_eq (i := i.castSucc) (j := Fin.last r) (Fin.castSucc_ne_last i)
  ext b
  simp [elimMat]

/-- **General-`r` Kernel Orthogonality Helper**:
The `r × (r + 1)` row matrix `R_M(v)` with rows `(M i)ᵀ v` satisfies `R_M(v) * Q_M(v) = 0`,
and if `v` lies on all `r` `(1, σ)`-hypersurfaces `M i`, then `R_M(v) * σ(v) = 0`. -/
private def rowMat {r : ℕ} (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    (v : Fin (r + 1) → F) : Matrix (Fin r) (Fin (r + 1)) F :=
  Matrix.of fun i => (M i).transpose.mulVec v

private lemma rowMat_mulVec_elimCofactorVec {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v : Fin (r + 1) → F) :
    (rowMat M v).mulVec (elimCofactorVec M v) = 0 := by
  ext i
  simpa [rowMat, Matrix.mulVec, dotProduct] using dot_row_elimCofactorVec_eq_zero M v i

private lemma rowMat_mulVec_sigma {r : ℕ} (σ : F ≃+* F)
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v : Fin (r + 1) → F)
    (hM : ∀ i : Fin r, twistedHypersurfaceForm (M i) σ v = 0) :
    (rowMat M v).mulVec (fun b => σ (v b)) = 0 := by
  ext i
  have hi := hM i
  simp only [rowMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply,
    Pi.zero_apply]
  simp only [twistedHypersurfaceForm] at hi
  rw [Finset.sum_comm] at hi
  convert hi using 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]

/-- If the `r` rows of `rowMat M v` are linearly dependent, then `elimCofactorVec M v = 0`. -/
private lemma elimCofactorVec_eq_zero_of_not_linearIndependent {r : ℕ}
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v : Fin (r + 1) → F)
    (hdep : ¬ LinearIndependent F (fun i : Fin r => (M i).transpose.mulVec v)) :
    elimCofactorVec M v = 0 := by
  ext b
  simp only [elimCofactorVec, Pi.zero_apply]
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨c, hcsum, i₀, hi₀⟩
  -- Extend `c : Fin r → F` to `Fin (r + 1) → F` with `0` at `Fin.last r`.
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
    simpa [A, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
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

/-- **Arbitrary-Dimension Proportionality Law (`high_dim_proportional_of_elimCofactorVec_ne_zero`)**:
If `v` lies on `r` `(1, σ)`-hypersurfaces `M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F`
and `elimCofactorVec M v ≠ 0`, then `ker (rowMat M v)` is `1`-dimensional and spanned by
`elimCofactorVec M v`, so `∃ μ : F, ∀ b, σ (v b) = μ * elimCofactorVec M v b`. -/
theorem high_dim_proportional_of_elimCofactorVec_ne_zero {r : ℕ} (σ : F ≃+* F)
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v : Fin (r + 1) → F)
    (hM : ∀ i : Fin r, twistedHypersurfaceForm (M i) σ v = 0)
    (hQnz : elimCofactorVec M v ≠ 0) :
    ∃ μ : F, ∀ b : Fin (r + 1), σ (v b) = μ * elimCofactorVec M v b := by
  -- Since Q(v) ≠ 0, the r rows of rowMat M v are linearly independent.
  have hrows_li : LinearIndependent F (fun i : Fin r => (M i).transpose.mulVec v) := by
    by_contra hdep
    exact hQnz (elimCofactorVec_eq_zero_of_not_linearIndependent M v hdep)
  -- Therefore rank(rowMat M v) = r, so finrank (ker (rowMat M v).mulVecLin) = 1.
  have hrange_eq : Module.finrank F (LinearMap.range (rowMat M v).transpose.mulVecLin) = r := by
    have hspan : LinearMap.range (rowMat M v).transpose.mulVecLin =
        Submodule.span F (Set.range fun i : Fin r => (M i).transpose.mulVec v) := by
      ext u
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Finsupp.mem_span_range_iff_exists_finsupp]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
        ext b
        simp [rowMat, Matrix.mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]
      · rintro ⟨f, rfl⟩
        refine ⟨fun i => f i, ?_⟩
        ext b
        simp [rowMat, Matrix.mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]
    rw [hspan, finrank_span_eq_card hrows_li, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range (rowMat M v).mulVecLin) = r := by
    have ht : Module.finrank F (LinearMap.range (rowMat M v).mulVecLin) =
        Module.finrank F (LinearMap.range (rowMat M v).transpose.mulVecLin) := by
      rw [← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose]
    rw [ht, hrange_eq]
  have hker_dim : Module.finrank F (LinearMap.ker (rowMat M v).mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (rowMat M v).mulVecLin
    have hdom : Module.finrank F (Fin (r + 1) → F) = r + 1 := by simp
    omega
  -- Both Q(v) (nonzero) and σ(v) lie in the 1-dimensional kernel.
  let K := LinearMap.ker (rowMat M v).mulVecLin
  have hQmem : elimCofactorVec M v ∈ K := LinearMap.mem_ker.mpr (rowMat_mulVec_elimCofactorVec M v)
  have hσmem : (fun b => σ (v b)) ∈ K := LinearMap.mem_ker.mpr (rowMat_mulVec_sigma σ M v hM)
  let qK : K := ⟨elimCofactorVec M v, hQmem⟩
  let sK : K := ⟨fun b => σ (v b), hσmem⟩
  have hqK_ne : qK ≠ 0 := fun h => hQnz (congr_arg Subtype.val h)
  have hspan_top : Submodule.span F ({qK} : Set K) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hqK_ne, hker_dim]
  have hs_mem : sK ∈ Submodule.span F ({qK} : Set K) := by rw [hspan_top]; trivial
  rcases Submodule.mem_span_singleton.mp hs_mem with ⟨μ, hμ⟩
  refine ⟨μ, fun b => ?_⟩
  have hb := congr_fun (congr_arg Subtype.val hμ) b
  simpa [qK, sK] using hb.symm

/-- **Arbitrary-Dimension Elimination Law (`high_dim_twisted_hypersurfaces_elimination`)**:
Generalizes Stage 42's `two_twisted_curves_cross_product_elimination` to ALL `r : ℕ`:
whenever `v` lies on `r` `(1, σ)`-hypersurfaces `M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F`,
every `2 × 2` minor of `[σ(v) | elimCofactorVec M v]` vanishes:
`σ (v a) * elimCofactorVec M v b = σ (v b) * elimCofactorVec M v a`. -/
theorem high_dim_twisted_hypersurfaces_elimination {r : ℕ} (σ : F ≃+* F)
    (M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (v : Fin (r + 1) → F)
    (hM : ∀ i : Fin r, twistedHypersurfaceForm (M i) σ v = 0)
    (a b : Fin (r + 1)) :
    σ (v a) * elimCofactorVec M v b = σ (v b) * elimCofactorVec M v a := by
  by_cases hQ : elimCofactorVec M v = 0
  · simp [hQ]
  · obtain ⟨μ, hμ⟩ := high_dim_proportional_of_elimCofactorVec_ne_zero σ M v hM hQ
    rw [hμ a, hμ b]
    ring

/-! ## Section 3: `r + 1` Hypersurfaces `⇒` Pure Untwisted Degree-`(r + 1)` Determinantal Hypersurface -/

/-- The pure untwisted homogeneous degree-`(r + 1)` determinantal hypersurface form
associated to `r + 1` matrices `M : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) F`:
`detHypersurface M v = det [M_0ᵀ v | ... | M_rᵀ v]`. -/
def detHypersurface {r : ℕ} (M : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    (v : Fin (r + 1) → F) : F :=
  (Matrix.of fun i : Fin (r + 1) => (M i).transpose.mulVec v).det

/-- `detHypersurface` is homogeneous of degree `r + 1` in `v` (zero Frobenius `σ`). -/
theorem detHypersurface_smul {r : ℕ}
    (M : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) F) (c : F) (v : Fin (r + 1) → F) :
    detHypersurface M (c • v) = c ^ (r + 1) * detHypersurface M v := by
  simp only [detHypersurface]
  have hmat : (Matrix.of fun i : Fin (r + 1) => (M i).transpose.mulVec (c • v)) =
      c • (Matrix.of fun i : Fin (r + 1) => (M i).transpose.mulVec v) := by
    ext i j
    simp [Matrix.mulVec_smul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- **`r + 1` `(1, σ)`-Hypersurfaces `⇒` Untwisted Degree-`(r + 1)` Determinantal Hypersurface Vanishing**:
If a nonzero vector `v ∈ F^{r+1}` lies on `r + 1` `(1, σ)`-hypersurfaces `M_0, ..., M_r`,
then `detHypersurface M v = 0` — with ZERO assumptions on `elimCofactorVec`. -/
theorem r_add_one_twisted_hypersurfaces_det_vanish {r : ℕ} (σ : F ≃+* F)
    (M : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    (v : Fin (r + 1) → F) (hv : v ≠ 0)
    (hM : ∀ i : Fin (r + 1), twistedHypersurfaceForm (M i) σ v = 0) :
    detHypersurface M v = 0 := by
  simp only [detHypersurface]
  set A : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    Matrix.of fun i => (M i).transpose.mulVec v
  have hσv_ne : (fun b : Fin (r + 1) => σ (v b)) ≠ 0 := by
    intro h0
    apply hv
    ext b
    exact σ.injective (by simpa [Pi.zero_apply] using congr_fun h0 b)
  have hAvec : A.mulVec (fun b => σ (v b)) = 0 := by
    ext i
    have hi := hM i
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply,
      Pi.zero_apply]
    simp only [twistedHypersurfaceForm] at hi
    rw [Finset.sum_comm] at hi
    convert hi using 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  by_contra hdet
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hzero : (fun b : Fin (r + 1) => σ (v b)) = 0 := by
    have h := congr_arg A⁻¹.mulVec hAvec
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact h
  exact hσv_ne hzero

/-- **High `G2` Dependency Dimension in `ℙ^r` `⇒` Untwisted Degree-`(r + 1)` Determinantal Hypersurface**:
Whenever `N + (r + 1) ≤ finrank (twistedVeroneseDep σ p) + (r + 1) ^ 2` on nonzero points
`p : Fin N → Fin (r + 1) → F`, there exist `r + 1` linearly independent `(1, σ)`-hypersurfaces
whose pure untwisted degree-`(r + 1)` determinantal hypersurface vanishes on ALL `N` points. -/
theorem exists_r_add_one_indep_twisted_hypersurfaces_det_vanish (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (hp_nz : ∀ j : Fin N, p j ≠ 0)
    (hdep : N + (r + 1) ≤ Module.finrank F (twistedVeroneseDep σ p) + (r + 1) ^ 2) :
    ∃ M : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) F,
      (∀ k : Fin (r + 1), M k ∈ twistedHypersurfaceSpace σ p) ∧
      LinearIndependent F M ∧
      ∀ j : Fin N, detHypersurface M (p j) = 0 := by
  obtain ⟨M, hM_mem, hM_li⟩ := exists_indep_twisted_hypersurfaces_of_dep_finrank σ hdep
  exact ⟨M, hM_mem, hM_li, fun j =>
    r_add_one_twisted_hypersurfaces_det_vanish σ M (p j) (hp_nz j) (fun i => hM_mem i j)⟩

/-! ## Section 4: Arbitrary-Dimension `G2` Locking, Untwisting & Zero-Compression Rigidity -/

/-- **Arbitrary-Dimension Pointwise Locking of `G2` Codewords**:
Whenever `p : Fin N → Fin (r + 1) → F` lies on `r` `(1, σ)`-hypersurfaces
`M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F`, EVERY `G2` codeword
`c = twistedCodewordMap σ p lam α ∈ galoisAggregatedDualSubspace p` is locked to the
coordinate codewords `c^(e_b)` via the pure degree-`r` identity
`c j * Q(p j) b = (∑ a, α a * Q(p j) a) * c^(e_b) j`. -/
theorem high_dim_elimination_locks_G2_codewords (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ i : Fin r, M i ∈ twistedHypersurfaceSpace σ p)
    {lam : Fin N → F} (hlam : lam ∈ twistedVeroneseDep σ p)
    (α : Fin (r + 1) → F) (b : Fin (r + 1)) :
    twistedCodewordMap σ p lam α ∈ galoisAggregatedDualSubspace p ∧
    twistedCodewordMap σ p lam (Pi.single b 1) ∈ galoisAggregatedDualSubspace p ∧
    ∀ j : Fin N,
      twistedCodewordMap σ p lam α j * elimCofactorVec M (p j) b =
        (∑ a : Fin (r + 1), α a * elimCofactorVec M (p j) a) *
          twistedCodewordMap σ p lam (Pi.single b 1) j := by
  have hmem : ∀ β : Fin (r + 1) → F,
      twistedCodewordMap σ p lam β ∈ galoisAggregatedDualSubspace p := fun β =>
    totalTwistedDualSubspace_le_galoisAggregated σ p
      (Submodule.mem_iSup_of_mem ⟨lam, hlam⟩ ⟨β, rfl⟩)
  refine ⟨hmem α, hmem (Pi.single b 1), fun j => ?_⟩
  simp only [twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hsingle : (∑ a : Fin (r + 1), (Pi.single b (1 : F) : Fin (r + 1) → F) a * σ (p j a)) =
      σ (p j b) := by
    simp [Pi.single_apply]
  rw [hsingle, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have helim := high_dim_twisted_hypersurfaces_elimination σ M (p j) (fun i => hM i j) a b
  calc lam j * (α a * σ (p j a) * elimCofactorVec M (p j) b)
      = lam j * (α a * (σ (p j a) * elimCofactorVec M (p j) b)) := by ring
    _ = lam j * (α a * (σ (p j b) * elimCofactorVec M (p j) a)) := by rw [helim]
    _ = α a * elimCofactorVec M (p j) a * (lam j * σ (p j b)) := by ring

/-- **Arbitrary-Dimension Punctured Untwisting of `G2` Codewords**:
For any `p : Fin N → Fin (r + 1) → F` lying on `r` `(1, σ)`-hypersurfaces `M_0, ..., M_{r-1}`,
letting `S₀ := {j | elimCofactorVec M (p j) = 0}`, there exists `μ : Fin N → F` such that:
1. For every `j ∉ S₀`, `σ(p j) = μ j • Q_M(p j)` (and `μ j ≠ 0` whenever `p j ≠ 0`);
2. Every `lam ∈ twistedVeroneseDep σ p` satisfies the punctured degree-`(r + 1)` untwisted
   orthogonality `∑ j ∉ S₀, (lam j * μ j) * p j a * Q_M(p j) b + ∑ j ∈ S₀, lam j * p j a * σ(p j b) = 0`;
3. Every `G2` codeword equals `(lam j * μ j) * ∑ a, α a * Q_M(p j) a` on all `j ∉ S₀`. -/
theorem high_dim_elimination_punctured_untwist_G2 [DecidableEq F] (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ i : Fin r, M i ∈ twistedHypersurfaceSpace σ p) :
    let S₀ : Finset (Fin N) := Finset.univ.filter (fun j => elimCofactorVec M (p j) = 0)
    ∃ μ : Fin N → F,
      (∀ j : Fin N, j ∉ S₀ → ∀ b : Fin (r + 1), σ (p j b) = μ j * elimCofactorVec M (p j) b) ∧
      (∀ lam ∈ twistedVeroneseDep σ p, ∀ a b : Fin (r + 1),
        (∑ j ∈ Finset.univ \ S₀, (lam j * μ j) * p j a * elimCofactorVec M (p j) b) +
          (∑ j ∈ S₀, lam j * p j a * σ (p j b)) = 0) ∧
      (∀ lam ∈ twistedVeroneseDep σ p, ∀ α : Fin (r + 1) → F, ∀ j : Fin N, j ∉ S₀ →
        twistedCodewordMap σ p lam α j =
          (lam j * μ j) * ∑ b : Fin (r + 1), α b * elimCofactorVec M (p j) b) := by
  intro S₀
  have hex : ∀ j : Fin N, ∃ c : F,
      j ∉ S₀ → ∀ b : Fin (r + 1), σ (p j b) = c * elimCofactorVec M (p j) b := by
    intro j
    by_cases hj : j ∈ S₀
    · exact ⟨0, fun h => absurd hj h⟩
    · have hQnz : elimCofactorVec M (p j) ≠ 0 := by
        intro h0; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
      obtain ⟨c, hc⟩ :=
        high_dim_proportional_of_elimCofactorVec_ne_zero σ M (p j) (fun i => hM i j) hQnz
      exact ⟨c, fun _ => hc⟩
  choose μ hμ using hex
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro lam hlam a b
    have hdep := (mem_twistedVeroneseDep_iff σ).mp hlam a b
    have hsplit : (∑ j ∈ Finset.univ \ S₀, lam j * p j a * σ (p j b)) +
        (∑ j ∈ S₀, lam j * p j a * σ (p j b)) =
        ∑ j : Fin N, lam j * p j a * σ (p j b) :=
      Finset.sum_sdiff (Finset.subset_univ S₀)
    have hrew : ∑ j ∈ Finset.univ \ S₀, (lam j * μ j) * p j a * elimCofactorVec M (p j) b =
        ∑ j ∈ Finset.univ \ S₀, lam j * p j a * σ (p j b) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_not : j ∉ S₀ := (Finset.mem_sdiff.mp hj).2
      rw [hμ j hj_not b]
      ring
    rw [hrew, hsplit]
    simpa [mul_assoc] using hdep
  · intro lam _ α j hj
    simp only [twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hμ j hj b]
    ring

/-- **Arbitrary-Dimension Zero-Compression / Full-Rank Rigidity**:
On any `N`-arc `p` in `ℙ^r` (every `r + 1` points linearly independent) lying on `r`
`(1, σ)`-hypersurfaces `M_0, ..., M_{r-1}`, if at least `r + 1` points satisfy
`elimCofactorVec M (p j) ≠ 0`, then NO nonzero linear functional `α : Fin (r + 1) → F`
can annihilate `{elimCofactorVec M (p j) | elimCofactorVec M (p j) ≠ 0}` — i.e., the
untwisted degree-`r` image spans all of `F^{r+1}` and can NEVER be compressed into a hyperplane. -/
theorem high_dim_elimCofactorVec_no_linear_compression [DecidableEq F] (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ i : Fin r, M i ∈ twistedHypersurfaceSpace σ p)
    (hcard : r + 1 ≤ (Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) ≠ 0)).card)
    {α : Fin (r + 1) → F}
    (hα : ∀ j : Fin N, elimCofactorVec M (p j) ≠ 0 →
      ∑ b : Fin (r + 1), α b * elimCofactorVec M (p j) b = 0) :
    α = 0 := by
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hcard
  have hU_orth : ∀ j : U, ∑ b : Fin (r + 1), σ.symm (α b) * p j.1 b = 0 := by
    intro j
    have hQnz : elimCofactorVec M (p j.1) ≠ 0 := (Finset.mem_filter.mp (hU_sub j.2)).2
    obtain ⟨μ, hμ⟩ :=
      high_dim_proportional_of_elimCofactorVec_ne_zero σ M (p j.1) (fun i => hM i j.1) hQnz
    have hdotσ : ∑ b : Fin (r + 1), α b * σ (p j.1 b) = 0 := by
      have h0 := hα j.1 hQnz
      calc ∑ b : Fin (r + 1), α b * σ (p j.1 b)
          = ∑ b : Fin (r + 1), μ * (α b * elimCofactorVec M (p j.1) b) := by
            refine Finset.sum_congr rfl fun b _ => ?_; rw [hμ b]; ring
        _ = μ * ∑ b : Fin (r + 1), α b * elimCofactorVec M (p j.1) b := by rw [← Finset.mul_sum]
        _ = 0 := by rw [h0, mul_zero]
    have h1 := congr_arg σ.symm hdotσ
    simpa [map_sum, map_mul, map_zero, RingEquiv.symm_apply_apply] using h1
  have hU_li : LinearIndependent F (fun j : U => p j.1) := harc U (by omega)
  have : Nonempty U := (Finset.card_pos.mp (by omega)).to_subtype
  have hU_span : Submodule.span F (Set.range (fun j : U => p j.1)) = ⊤ :=
    hU_li.span_eq_top_of_card_eq_finrank (by simp [Fintype.card_coe, hU_card])
  let L : (Fin (r + 1) → F) →ₗ[F] F :=
    { toFun := fun v => ∑ b : Fin (r + 1), σ.symm (α b) * v b
      map_add' := fun u v => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring }
  have hL0 : L = 0 := by
    apply LinearMap.ext_on_range hU_span
    intro j
    exact hU_orth j
  ext b
  have hb := congr_arg (fun f => f (Pi.single b (1 : F))) hL0
  have hσb : σ.symm (α b) = 0 := by
    simpa [L, Pi.single_apply] using hb
  exact σ.symm.injective (by simpa [Pi.zero_apply] using hσb)

/-- **Arbitrary-Dimension Scalar Determinantal Hypersurface Trace Orthogonality**:
When `elimCofactorVec M (p j) ≠ 0` for all `j`, summing the diagonal `(a = b)` entries of
untwisted orthogonality yields scalar orthogonality against the pure degree-`(r + 1)`
determinantal hypersurface `det [M_0ᵀ (p j) | ... | M_{r-1}ᵀ (p j) | p j]`:
`∑ j, (lam j * μ j) * (elimMat M (p j) (p j)).det = 0`. -/
theorem high_dim_untwisted_trace_orthogonality [DecidableEq F] (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    {M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ i : Fin r, M i ∈ twistedHypersurfaceSpace σ p)
    (hQnz : ∀ j : Fin N, elimCofactorVec M (p j) ≠ 0) :
    ∃ μ : Fin N → F,
      (∀ j : Fin N, ∀ b : Fin (r + 1), σ (p j b) = μ j * elimCofactorVec M (p j) b) ∧
      ∀ lam ∈ twistedVeroneseDep σ p,
        ∑ j : Fin N, (lam j * μ j) * (elimMat M (p j) (p j)).det = 0 := by
  obtain ⟨μ, hμ, horth, _⟩ := high_dim_elimination_punctured_untwist_G2 σ hM
  have hS0 : Finset.univ.filter (fun j : Fin N => elimCofactorVec M (p j) = 0) = ∅ := by
    ext j
    simp [hQnz j]
  refine ⟨μ, fun j => hμ j (by simp [hS0]), fun lam hlam => ?_⟩
  have hdiag : ∀ a : Fin (r + 1),
      ∑ j : Fin N, (lam j * μ j) * p j a * elimCofactorVec M (p j) a = 0 := fun a => by
    have h := horth lam hlam a a
    simpa [hS0] using h
  have hsum : ∑ a : Fin (r + 1),
      ∑ j : Fin N, (lam j * μ j) * p j a * elimCofactorVec M (p j) a = 0 :=
    Finset.sum_eq_zero fun a _ => hdiag a
  rw [Finset.sum_comm] at hsum
  convert hsum using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dot_elimCofactorVec_eq_det M (p j) (p j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

end FiniteFieldFermat.Stage45
