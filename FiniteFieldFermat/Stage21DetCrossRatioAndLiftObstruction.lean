import FiniteFieldFermat.Stage20RNCTwistedVeroneseRank

/-!
# Stage 21: Coordinate-Free Determinant Cross-Ratio Frobenius Reciprocity & Complete-Arc Lift Obstruction

This module lifts Stage 19's standard-form `[I_{r+1} | M]` `σ`-unitary and cross-ratio
Frobenius reciprocity theorems to **arbitrary** `(2r + 2)`-arcs `p : Fin (2 * r + 2) → Fin (r + 1) → F`
in `ℙ^r(F)`, and directly connects them to Stage 16's complete-arc unliftability obstruction:

1. **Invertible Linear-Equivalence Invariance (`twistedVeroneseDep_map_isUnit_eq`,
   `finrank_twistedVeroneseDep_map_isUnit`)**:
   - Any invertible matrix `A` (`IsUnit A.det`) leaves `twistedVeroneseDep σ p` strictly
     unchanged as a submodule of `Fin N → F`.
2. **Canonical Standard-Form Reduction & Cramer Single-Swap Determinant Identities
   (`det_one_updateCol`, `det_updateCol_eq_det_mul_inv_mulVec`, `swapDet₀_eq`, `swapDet₁_eq`)**:
   - Splitting any `(2r + 2)`-arc `p` into its first `r + 1` columns `leftBlock p` and
     last `r + 1` columns `rightBlock p`, both blocks are invertible and
     `stdMat p := (leftBlock p)⁻¹ * rightBlock p` puts `p` into standard form `stdArc (stdMat p)`.
   - Defining the coordinate-free single-swap determinants
     `swapDet₀ p i j := ((leftBlock p).updateCol i (p (rightIdx j))).det` and
     `swapDet₁ p i j := ((rightBlock p).updateCol j (p (leftIdx i))).det`,
     we prove the exact sign-free Cramer identities:
     - `swapDet₀ p i j = (leftBlock p).det * (stdMat p) i j`,
     - `swapDet₁ p i j = (rightBlock p).det * (stdMat p)⁻¹ᵀ i j`.
3. **Coordinate-Free Dual-Pencil Determinant Cross-Ratio Frobenius Reciprocity
   (`twistedVeroneseDep_ne_bot_iff_det_crossRatio_frob`)**:
   - For **any** `(2r + 2)`-arc `p` in `ℙ^r(F)`, `twistedVeroneseDep σ p ≠ ⊥` **if and only if**
     for all `i₁, i₂, j₁, j₂ : Fin (r + 1)`,
     `(swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) / (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
      σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) / (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁))`.
4. **Direct Complete-Arc Unliftability from Determinant Cross-Ratio Reciprocity
   (`no_arc_lift_of_complete_of_det_crossRatio_frob`,
   `no_arc_lift_of_complete_stdArc_of_crossRatio_frob`)**:
   - Any complete `(2r + 2)`-arc in `ℙ^r(F)` satisfying determinant cross-ratio Frobenius
     reciprocity for **some** field automorphism `σ : F ≃+* F` admits **no** arc lift to `ℙ^(r+1)(F)`.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage21

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage19
open scoped Matrix

variable {F : Type*} [Field F]

/-! ### Part 1: Invertible Linear-Equivalence Invariance -/

/-- Applying an invertible matrix `A` (`IsUnit A.det`) preserves `twistedVeroneseDep σ`
as an exact equality of submodules. -/
theorem twistedVeroneseDep_map_isUnit_eq (σ : F ≃+* F) {r N : ℕ}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) F} (hA : IsUnit A.det)
    (p : Fin N → Fin (r + 1) → F) :
    twistedVeroneseDep σ (fun j => A.mulVec (p j)) = twistedVeroneseDep σ p := by
  apply le_antisymm
  · intro lam hlam
    have hback := twistedVeroneseDep_map_linear σ A⁻¹ hlam
    have hsimp : (fun j => A⁻¹.mulVec (A.mulVec (p j))) = p := by
      ext j i
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
    rwa [hsimp] at hback
  · intro lam hlam
    exact twistedVeroneseDep_map_linear σ A hlam

/-- Invertible linear equivalence preserves `finrank (twistedVeroneseDep σ p)`. -/
theorem finrank_twistedVeroneseDep_map_isUnit (σ : F ≃+* F) {r N : ℕ}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) F} (hA : IsUnit A.det)
    (p : Fin N → Fin (r + 1) → F) :
    Module.finrank F (twistedVeroneseDep σ (fun j => A.mulVec (p j))) =
      Module.finrank F (twistedVeroneseDep σ p) := by
  rw [twistedVeroneseDep_map_isUnit_eq σ hA p]

/-- Applying an invertible matrix `A` preserves the arc property. -/
lemma isArc_map_isUnit {r N : ℕ}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) F} (hA : IsUnit A.det)
    {p : Fin N → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1)) :
    ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => A.mulVec (p j.1)) := by
  intro S hS
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ x : S, c x • p x.1 = 0 := by
    have hmul : A⁻¹.mulVec (∑ x : S, c x • A.mulVec (p x.1)) = 0 := by
      rw [hc, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum] at hmul
    simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA,
      Matrix.one_mulVec] using hmul
  exact (Fintype.linearIndependent_iff.mp (hp S hS)) c hc'

/-! ### Part 2: Elementary Cramer Identity for Column Replacement -/

/-- Replacing column `j` of the identity matrix by `u` gives determinant `u j`. -/
theorem det_one_updateCol {n : Type*} [Fintype n] [DecidableEq n]
    (j : n) (u : n → F) :
    ((1 : Matrix n n F).updateCol j u).det = u j := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single j]
    · simp [Matrix.updateCol_self]
    · intro k _ hkj
      simp [Matrix.updateCol_ne hkj]
    · intro hnotmem
      exact absurd (Finset.mem_univ j) hnotmem
  · intro τ _ hτ
    have hex : ∃ k : n, k ≠ j ∧ τ k ≠ k := by
      by_contra h
      push Not at h
      apply hτ
      ext k
      by_cases hkj : k = j
      · subst hkj
        by_contra hne
        have hfix : τ (τ k) = τ k := h (τ k) hne
        exact hne (τ.injective hfix)
      · exact h k hkj
    rcases hex with ⟨k, hkj, hτk⟩
    have hzero : ∏ i : n, ((1 : Matrix n n F).updateCol j u) (τ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [Matrix.updateCol_ne hkj, Matrix.one_apply_ne hτk]
    rw [hzero, smul_zero]
  · intro hnotmem
    exact absurd (Finset.mem_univ _) hnotmem

/-- **Cramer's Column-Replacement Determinant Identity**:
For any invertible matrix `M` (`IsUnit M.det`), replacing column `j` of `M` by `v`
yields `(M.updateCol j v).det = M.det * (M⁻¹.mulVec v) j`. -/
theorem det_updateCol_eq_det_mul_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n F} (hM : IsUnit M.det) (j : n) (v : n → F) :
    (M.updateCol j v).det = M.det * (M⁻¹.mulVec v) j := by
  have hfac : M.updateCol j v = M * ((1 : Matrix n n F).updateCol j (M⁻¹.mulVec v)) := by
    ext row col
    by_cases hcj : col = j
    · subst hcj
      rw [Matrix.updateCol_self, Matrix.mul_apply]
      have hcol : ∀ k, ((1 : Matrix n n F).updateCol col (M⁻¹.mulVec v)) k col = (M⁻¹.mulVec v) k :=
        fun k => by simp [Matrix.updateCol_self]
      simp_rw [hcol]
      change v row = (M.mulVec (M⁻¹.mulVec v)) row
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
    · rw [Matrix.updateCol_ne hcj, Matrix.mul_apply]
      have hcol : ∀ k, ((1 : Matrix n n F).updateCol j (M⁻¹.mulVec v)) k col =
          (1 : Matrix n n F) k col := fun k => by simp [Matrix.updateCol_ne hcj]
      simp_rw [hcol]
      simp [Matrix.one_apply]
  rw [hfac, Matrix.det_mul, det_one_updateCol]

/-! ### Part 3: Canonical Standard-Form Reduction & Single-Swap Determinants -/

/-- Index of the `i`-th point in the left block `{0, ..., r}` of `Fin (2 * r + 2)`. -/
def leftIdx {r : ℕ} (i : Fin (r + 1)) : Fin (2 * r + 2) :=
  ⟨i.1, by omega⟩

/-- Index of the `j`-th point in the right block `{r + 1, ..., 2r + 1}` of `Fin (2 * r + 2)`. -/
def rightIdx {r : ℕ} (j : Fin (r + 1)) : Fin (2 * r + 2) :=
  ⟨r + 1 + j.1, by omega⟩

/-- The `(r + 1) × (r + 1)` matrix formed by the first `r + 1` points of a `(2r + 2)`-tuple
as columns. -/
def leftBlock {r : ℕ} (p : Fin (2 * r + 2) → Fin (r + 1) → F) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun row i => p (leftIdx i) row

/-- The `(r + 1) × (r + 1)` matrix formed by the last `r + 1` points of a `(2r + 2)`-tuple
as columns. -/
def rightBlock {r : ℕ} (p : Fin (2 * r + 2) → Fin (r + 1) → F) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun row j => p (rightIdx j) row

/-- The canonical standard-form matrix `M = ((leftBlock p)⁻¹ * rightBlock p)ᵀ`, whose rows
are the coordinates of the last `r + 1` points in the basis of the first `r + 1` points. -/
noncomputable def stdMat {r : ℕ} (p : Fin (2 * r + 2) → Fin (r + 1) → F) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  ((leftBlock p)⁻¹ * rightBlock p)ᵀ

/-- Single-swap determinant replacing column `i` of `leftBlock p` with the `(r + 1 + j)`-th point. -/
def swapDet₀ {r : ℕ} (p : Fin (2 * r + 2) → Fin (r + 1) → F) (i j : Fin (r + 1)) : F :=
  ((leftBlock p).updateCol i (p (rightIdx j))).det

/-- Single-swap determinant replacing column `j` of `rightBlock p` with the `i`-th point. -/
def swapDet₁ {r : ℕ} (p : Fin (2 * r + 2) → Fin (r + 1) → F) (i j : Fin (r + 1)) : F :=
  ((rightBlock p).updateCol j (p (leftIdx i))).det

/-- For any `(2r + 2)`-arc `p`, `leftBlock p` is invertible. -/
theorem leftBlock_isUnit_det {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1)) :
    IsUnit (leftBlock p).det := by
  have hlinj : Function.Injective (leftIdx : Fin (r + 1) → Fin (2 * r + 2)) := by
    intro a b h
    exact Fin.ext (by simpa [leftIdx] using congr_arg Fin.val h)
  let S : Finset (Fin (2 * r + 2)) := Finset.univ.image leftIdx
  have hS : S.card ≤ r + 1 := by
    rw [Finset.card_image_of_injective _ hlinj, Finset.card_fin]
  have hli := hp S hS
  rw [← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit,
    Fintype.linearIndependent_iff]
  intro c hc
  let e : Fin (r + 1) ≃ S :=
    Equiv.ofBijective
      (fun i => ⟨leftIdx i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun a b h => hlinj (congr_arg Subtype.val h), fun ⟨y, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩⟩
  let cS : S → F := fun x => c (e.symm x)
  have hcS : ∑ x : S, cS x • p x.1 = 0 := by
    ext row
    have hrow := congr_fun hc row
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, leftBlock] at hrow ⊢
    rw [← Equiv.sum_comp e]
    simpa [cS, Function.swap, show ∀ i, (e i).1 = leftIdx i from fun _ => rfl] using hrow
  intro i
  have := Fintype.linearIndependent_iff.mp hli cS hcS (e i)
  simpa [cS] using this

/-- For any `(2r + 2)`-arc `p`, `rightBlock p` is invertible. -/
theorem rightBlock_isUnit_det {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1)) :
    IsUnit (rightBlock p).det := by
  have hrinj : Function.Injective (rightIdx : Fin (r + 1) → Fin (2 * r + 2)) := by
    intro a b h
    have hv : r + 1 + a.1 = r + 1 + b.1 := by simpa [rightIdx] using congr_arg Fin.val h
    exact Fin.ext (by omega)
  let S : Finset (Fin (2 * r + 2)) := Finset.univ.image rightIdx
  have hS : S.card ≤ r + 1 := by
    rw [Finset.card_image_of_injective _ hrinj, Finset.card_fin]
  have hli := hp S hS
  rw [← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit,
    Fintype.linearIndependent_iff]
  intro c hc
  let e : Fin (r + 1) ≃ S :=
    Equiv.ofBijective
      (fun j => ⟨rightIdx j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun a b h => hrinj (congr_arg Subtype.val h), fun ⟨y, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩⟩
  let cS : S → F := fun x => c (e.symm x)
  have hcS : ∑ x : S, cS x • p x.1 = 0 := by
    ext row
    have hrow := congr_fun hc row
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, rightBlock] at hrow ⊢
    rw [← Equiv.sum_comp e]
    simpa [cS, Function.swap, show ∀ j, (e j).1 = rightIdx j from fun _ => rfl] using hrow
  intro j
  have := Fintype.linearIndependent_iff.mp hli cS hcS (e j)
  simpa [cS] using this

/-- Left-multiplying `p` by `(leftBlock p)⁻¹` produces `stdArc (stdMat p)`. -/
lemma map_inv_leftBlock_eq_stdArc {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1)) :
    (fun k => (leftBlock p)⁻¹.mulVec (p k)) = stdArc (stdMat p) := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  ext k row
  by_cases hk : k.1 < r + 1
  · let i : Fin (r + 1) := ⟨k.1, hk⟩
    have hk_eq : k = leftIdx i := Fin.ext rfl
    rw [hk_eq]
    have hcol : p (leftIdx i) = (leftBlock p).mulVec (Pi.single i 1) := by
      ext row'
      simp [leftBlock, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec]
    simp [stdArc, leftIdx, hk, i, Pi.single_apply]
  · let j : Fin (r + 1) := ⟨k.1 - (r + 1), by omega⟩
    have hk_eq : k = rightIdx j := Fin.ext (by simp [rightIdx, j]; omega)
    rw [hk_eq]
    have hcol : p (rightIdx j) = (rightBlock p).mulVec (Pi.single j 1) := by
      ext row'
      simp [rightBlock, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, Matrix.mulVec_mulVec]
    have hstd : stdArc (stdMat p) (rightIdx j) row = (stdMat p) j row := by
      simp only [stdArc, rightIdx]
      have hnotlt : ¬ (r + 1 + j.1 < r + 1) := by omega
      simp [hnotlt, show r + 1 + j.1 - (r + 1) = j.1 by omega]
    rw [hstd]
    simp [stdMat, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Exact Cramer Identity for `swapDet₀`**:
`swapDet₀ p i j = (leftBlock p).det * (stdMat p) j i`. -/
theorem swapDet₀_eq {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i j : Fin (r + 1)) :
    swapDet₀ p i j = (leftBlock p).det * (stdMat p) j i := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  rw [swapDet₀, det_updateCol_eq_det_mul_inv_mulVec hL]
  congr 1

/-- **Exact Cramer Identity for `swapDet₁`**:
`swapDet₁ p i j = (rightBlock p).det * (stdMat p)⁻¹ᵀ j i`. -/
theorem swapDet₁_eq {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i j : Fin (r + 1)) :
    swapDet₁ p i j = (rightBlock p).det * (stdMat p)⁻¹ᵀ j i := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  have hR : IsUnit (rightBlock p).det := rightBlock_isUnit_det hp
  rw [swapDet₁, det_updateCol_eq_det_mul_inv_mulVec hR]
  congr 1
  have hM_inv : (stdMat p)⁻¹ = ((rightBlock p)⁻¹ * leftBlock p)ᵀ := by
    have hmul : ((rightBlock p)⁻¹ * leftBlock p)ᵀ * stdMat p = 1 := by
      have hprod : ((leftBlock p)⁻¹ * rightBlock p) * ((rightBlock p)⁻¹ * leftBlock p) = 1 := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (rightBlock p), Matrix.mul_nonsing_inv _ hR, Matrix.one_mul,
          Matrix.nonsing_inv_mul _ hL]
      calc
        ((rightBlock p)⁻¹ * leftBlock p)ᵀ * stdMat p
            = (((leftBlock p)⁻¹ * rightBlock p) * ((rightBlock p)⁻¹ * leftBlock p))ᵀ := by
                simp [stdMat, Matrix.transpose_mul]
        _ = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F)ᵀ := by rw [hprod]
        _ = 1 := Matrix.transpose_one
    exact Matrix.inv_eq_left_inv hmul
  have hcol : p (leftIdx i) = (leftBlock p).mulVec (Pi.single i 1) := by
    ext row
    simp [leftBlock, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.transpose_apply, hM_inv, Matrix.transpose_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `swapDet₀ p i j ≠ 0` for any `(2r + 2)`-arc `p`. -/
theorem swapDet₀_ne_zero {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i j : Fin (r + 1)) :
    swapDet₀ p i j ≠ 0 := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  have hstd_arc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun k : S => stdArc (stdMat p) k.1) := by
    rw [← map_inv_leftBlock_eq_stdArc hp]
    exact isArc_map_isUnit (by rw [Matrix.det_nonsing_inv]; exact hL.ringInverse) hp
  rw [swapDet₀_eq hp]
  exact mul_ne_zero hL.ne_zero (stdArc_entry_ne_zero hstd_arc j i)

/-- `swapDet₁ p i j ≠ 0` for any `(2r + 2)`-arc `p`. -/
theorem swapDet₁_ne_zero {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i j : Fin (r + 1)) :
    swapDet₁ p i j ≠ 0 := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  have hR : IsUnit (rightBlock p).det := rightBlock_isUnit_det hp
  have hstd_arc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun k : S => stdArc (stdMat p) k.1) := by
    rw [← map_inv_leftBlock_eq_stdArc hp]
    exact isArc_map_isUnit (by rw [Matrix.det_nonsing_inv]; exact hL.ringInverse) hp
  rw [swapDet₁_eq hp]
  exact mul_ne_zero hR.ne_zero
    (by simpa [Matrix.transpose_apply] using stdArc_inv_entry_ne_zero hstd_arc j i)

/-! ### Part 4: Coordinate-Free Determinant Cross-Ratio Frobenius Reciprocity & Lift Obstruction -/

/-- **Coordinate-Free Dual-Pencil Determinant Cross-Ratio Frobenius Reciprocity**:
For **any** `(2r + 2)`-arc `p : Fin (2 * r + 2) → Fin (r + 1) → F`,
`twistedVeroneseDep σ p ≠ ⊥` **if and only if** the dual-pencil determinant cross-ratios
satisfy Frobenius reciprocity:
`(swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) / (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
  σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) / (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁))`. -/
theorem twistedVeroneseDep_ne_bot_iff_det_crossRatio_frob (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1)) :
    twistedVeroneseDep σ p ≠ ⊥ ↔
      ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
        (swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) /
            (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
          σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) /
              (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁)) := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  have hR : IsUnit (rightBlock p).det := rightBlock_isUnit_det hp
  have hLinv : IsUnit (leftBlock p)⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hL.ringInverse
  have hdep_eq : twistedVeroneseDep σ p = twistedVeroneseDep σ (stdArc (stdMat p)) := by
    rw [← map_inv_leftBlock_eq_stdArc hp]
    exact (twistedVeroneseDep_map_isUnit_eq σ hLinv p).symm
  have hstd_arc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun k : S => stdArc (stdMat p) k.1) := by
    rw [← map_inv_leftBlock_eq_stdArc hp]
    exact isArc_map_isUnit hLinv hp
  rw [hdep_eq, twistedVeroneseDep_stdArc_ne_bot_iff_crossRatio_frob σ hstd_arc]
  have hL0 : (leftBlock p).det ≠ 0 := hL.ne_zero
  have hR0 : (rightBlock p).det ≠ 0 := hR.ne_zero
  have hcancel : ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
      ((swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) / (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
        σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) / (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁))) ↔
      (((stdMat p)⁻¹ᵀ j₁ i₁ * (stdMat p)⁻¹ᵀ j₂ i₂) / ((stdMat p)⁻¹ᵀ j₁ i₂ * (stdMat p)⁻¹ᵀ j₂ i₁) =
        σ (((stdMat p) j₁ i₁ * (stdMat p) j₂ i₂) / ((stdMat p) j₁ i₂ * (stdMat p) j₂ i₁))) := by
    intro i₁ i₂ j₁ j₂
    have h0_cancel :
        (swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) / (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁) =
          ((stdMat p) j₁ i₁ * (stdMat p) j₂ i₂) / ((stdMat p) j₁ i₂ * (stdMat p) j₂ i₁) := by
      simp only [swapDet₀_eq hp]
      have hnum : (leftBlock p).det * (stdMat p) j₁ i₁ * ((leftBlock p).det * (stdMat p) j₂ i₂) =
          ((leftBlock p).det * (leftBlock p).det) * ((stdMat p) j₁ i₁ * (stdMat p) j₂ i₂) := by ring
      have hden : (leftBlock p).det * (stdMat p) j₂ i₁ * ((leftBlock p).det * (stdMat p) j₁ i₂) =
          ((leftBlock p).det * (leftBlock p).det) * ((stdMat p) j₁ i₂ * (stdMat p) j₂ i₁) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hL0 hL0)]
    have h1_cancel :
        (swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) / (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
          ((stdMat p)⁻¹ᵀ j₁ i₁ * (stdMat p)⁻¹ᵀ j₂ i₂) /
            ((stdMat p)⁻¹ᵀ j₁ i₂ * (stdMat p)⁻¹ᵀ j₂ i₁) := by
      simp only [swapDet₁_eq hp]
      have hnum : (rightBlock p).det * (stdMat p)⁻¹ᵀ j₁ i₁ * ((rightBlock p).det * (stdMat p)⁻¹ᵀ j₂ i₂) =
          ((rightBlock p).det * (rightBlock p).det) * ((stdMat p)⁻¹ᵀ j₁ i₁ * (stdMat p)⁻¹ᵀ j₂ i₂) := by
        ring
      have hden : (rightBlock p).det * (stdMat p)⁻¹ᵀ j₂ i₁ * ((rightBlock p).det * (stdMat p)⁻¹ᵀ j₁ i₂) =
          ((rightBlock p).det * (rightBlock p).det) * ((stdMat p)⁻¹ᵀ j₁ i₂ * (stdMat p)⁻¹ᵀ j₂ i₁) := by
        ring
      rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hR0 hR0)]
    rw [h0_cancel, h1_cancel]
  constructor
  · intro h i₁ i₂ j₁ j₂
    exact (hcancel i₁ i₂ j₁ j₂).mpr (h j₁ j₂ i₁ i₂)
  · intro h j₁ j₂ i₁ i₂
    exact (hcancel i₁ i₂ j₁ j₂).mp (h i₁ i₂ j₁ j₂)

/-- **Complete-Arc Lift Obstruction via Determinant Cross-Ratio Frobenius Reciprocity**:
If a complete `(2r + 2)`-arc `p` in `ℙ^r(F)` satisfies the dual-pencil determinant cross-ratio
Frobenius reciprocity for *any* field automorphism `σ : F ≃+* F`, then `p` cannot be lifted
to a `(2r + 2)`-arc in `ℙ^(r+1)(F)`. -/
theorem no_arc_lift_of_complete_of_det_crossRatio_frob (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hcomp : IsCompleteArc p)
    (hcr : ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
      (swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) /
          (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
        σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) /
            (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁))) :
    ¬ ∃ z : Fin (2 * r + 2) → F,
        ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 2 →
          LinearIndependent F (fun j : S => liftPoint p z j.1) := by
  have hne : twistedVeroneseDep σ p ≠ ⊥ :=
    (twistedVeroneseDep_ne_bot_iff_det_crossRatio_frob σ hp).mpr hcr
  rintro ⟨z, hz⟩
  exact no_arc_lift_of_complete_of_twistedVeroneseDep σ hp hcomp hne z (fun T hT => hz T hT.le)

/-- **Standard-Form Complete-Arc Lift Obstruction via Cross-Ratio Frobenius Reciprocity**:
If a complete standard-form `(2r + 2)`-arc `stdArc M` satisfies cross-ratio Frobenius
reciprocity for *any* field automorphism `σ : F ≃+* F`, then `stdArc M` cannot be lifted
to a `(2r + 2)`-arc in `ℙ^(r+1)(F)`. -/
theorem no_arc_lift_of_complete_stdArc_of_crossRatio_frob (σ : F ≃+* F) {r : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => stdArc M j.1))
    (hcomp : IsCompleteArc (stdArc M))
    (hcr : ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
      (M⁻¹ᵀ i₁ j₁ * M⁻¹ᵀ i₂ j₂) / (M⁻¹ᵀ i₁ j₂ * M⁻¹ᵀ i₂ j₁) =
        σ ((M i₁ j₁ * M i₂ j₂) / (M i₁ j₂ * M i₂ j₁))) :
    ¬ ∃ z : Fin (2 * r + 2) → F,
        ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 2 →
          LinearIndependent F (fun j : S => liftPoint (stdArc M) z j.1) := by
  have hne : twistedVeroneseDep σ (stdArc M) ≠ ⊥ :=
    (twistedVeroneseDep_stdArc_ne_bot_iff_crossRatio_frob σ hM).mpr hcr
  rintro ⟨z, hz⟩
  exact no_arc_lift_of_complete_of_twistedVeroneseDep σ hM hcomp hne z (fun T hT => hz T hT.le)

end FiniteFieldFermat.Stage21
