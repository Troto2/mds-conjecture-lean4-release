import FiniteFieldFermat.Stage21DetCrossRatioAndLiftObstruction

/-!
# Stage 22: Hyperplane-Pencil Forms, Explicit `swapDet` Weights & Multi-Dimensional Lift Obstruction

This module bridges Stage 21's coordinate-free determinant cross-ratio Frobenius reciprocity
with Ball's hyperplane-pencil linear forms and Stage 17's multi-dimensional arc-lift obstruction:

1. **Left and Right Hyperplane-Pencil Forms (`leftPencilForm`, `rightPencilForm`)**:
   - For any `(2r + 2)`-arc `p`, `leftPencilForm p i v := ((leftBlock p).updateCol i v).det`
     is a nonzero linear form vanishing on the `r` points `{p (leftIdx k) | k ≠ i}` and
     evaluating to `swapDet₀ p i j` at `p (rightIdx j)`.
   - Symmetrically, `rightPencilForm p j v := ((rightBlock p).updateCol j v).det` is a
     nonzero linear form vanishing on `{p (rightIdx k) | k ≠ j}` and evaluating to
     `swapDet₁ p i j` at `p (leftIdx i)`.
   - Thus for any distinct `i₁, i₂`, the pair `(leftPencilForm p i₁, leftPencilForm p i₂)`
     spans the pencil of hyperplanes through the `(r - 1)`-subset `{p (leftIdx k) | k ≠ i₁, i₂}`,
     and `swapDet₀ p i₁ j / swapDet₀ p i₂ j` is the exact projective coordinate of `p (rightIdx j)`
     in that pencil.
2. **Explicit Closed-Form `σ`-Twisted Veronese Weight from `swapDet₀` and `swapDet₁`
   (`explicitTwistedWeight_ne_zero`, `explicitTwistedWeight_mem_twistedVeroneseDep`,
   `twistedVeroneseDep_eq_span_explicitTwistedWeight`)**:
   - Under determinant cross-ratio Frobenius reciprocity, we construct an **explicit, closed-form,
     nowhere-zero** vector `explicitTwistedWeight σ p i₀ j₀` purely from `swapDet₀`, `swapDet₁`,
     `(leftBlock p).det`, and `(rightBlock p).det`, prove it lies in `twistedVeroneseDep σ p`,
     and prove it spans the entire 1-dimensional space `twistedVeroneseDep σ p`.
3. **Multi-Dimensional Lift Obstruction via Determinant Cross-Ratio Frobenius Reciprocity
   (`multiLift_hyperplane_incidence_lt_of_det_crossRatio_frob`,
   `no_multiLift_of_secant_hyperplane_cover_of_det_crossRatio_frob`)**:
   - Connects Stage 21 directly to Stage 17: any `(2r + 2)`-arc satisfying determinant cross-ratio
     Frobenius reciprocity for *some* automorphism `σ` obeys the sharp hyperplane-incidence
     upper bound `< r + 1 - d` on `d`-dimensional lifts and cannot be lifted by `d` dimensions
     whenever every `d`-tuple is covered by a hyperplane meeting `p` in `≥ r + 1 - d` points.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage22

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17
open FiniteFieldFermat.Stage19
open FiniteFieldFermat.Stage21
open scoped Matrix

variable {F : Type*} [Field F]

/-! ### Part 1: Left and Right Hyperplane-Pencil Linear Forms -/

/-- The hyperplane-pencil linear form `v ↦ ((leftBlock p).updateCol i v).det`,
whose kernel is the unique hyperplane spanned by `{p (leftIdx k) | k ≠ i}`. -/
noncomputable def leftPencilForm {r : ℕ} (p : Fin (2 * r + 2) → Fin (r + 1) → F)
    (i : Fin (r + 1)) : (Fin (r + 1) → F) →ₗ[F] F where
  toFun v := (leftBlock p).det * ((leftBlock p)⁻¹.mulVec v) i
  map_add' v₁ v₂ := by
    rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
  map_smul' c v := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- The dual hyperplane-pencil linear form `v ↦ ((rightBlock p).updateCol j v).det`,
whose kernel is the unique hyperplane spanned by `{p (rightIdx k) | k ≠ j}`. -/
noncomputable def rightPencilForm {r : ℕ} (p : Fin (2 * r + 2) → Fin (r + 1) → F)
    (j : Fin (r + 1)) : (Fin (r + 1) → F) →ₗ[F] F where
  toFun v := (rightBlock p).det * ((rightBlock p)⁻¹.mulVec v) j
  map_add' v₁ v₂ := by
    rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
  map_smul' c v := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- For any `(2r + 2)`-arc `p`, `leftPencilForm p i v = ((leftBlock p).updateCol i v).det`. -/
theorem leftPencilForm_apply {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i : Fin (r + 1)) (v : Fin (r + 1) → F) :
    leftPencilForm p i v = ((leftBlock p).updateCol i v).det :=
  (det_updateCol_eq_det_mul_inv_mulVec (leftBlock_isUnit_det hp) i v).symm

/-- For any `(2r + 2)`-arc `p`, `rightPencilForm p j v = ((rightBlock p).updateCol j v).det`. -/
theorem rightPencilForm_apply {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (j : Fin (r + 1)) (v : Fin (r + 1) → F) :
    rightPencilForm p j v = ((rightBlock p).updateCol j v).det :=
  (det_updateCol_eq_det_mul_inv_mulVec (rightBlock_isUnit_det hp) j v).symm

/-- `leftPencilForm p i` vanishes on every other point `p (leftIdx k)` (`k ≠ i`). -/
theorem leftPencilForm_left_of_ne {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {i k : Fin (r + 1)} (hki : k ≠ i) :
    leftPencilForm p i (p (leftIdx k)) = 0 := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  have hcol : p (leftIdx k) = (leftBlock p).mulVec (Pi.single k 1) := by
    ext row
    simp [leftBlock, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [leftPencilForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec]
  simp [Ne.symm hki]

/-- `leftPencilForm p i` evaluates to `(leftBlock p).det` (nonzero) at `p (leftIdx i)`. -/
theorem leftPencilForm_left_self {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i : Fin (r + 1)) :
    leftPencilForm p i (p (leftIdx i)) = (leftBlock p).det := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  have hcol : p (leftIdx i) = (leftBlock p).mulVec (Pi.single i 1) := by
    ext row
    simp [leftBlock, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [leftPencilForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec]
  simp

/-- `leftPencilForm p i (p (rightIdx j)) = swapDet₀ p i j`. -/
theorem leftPencilForm_right {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i j : Fin (r + 1)) :
    leftPencilForm p i (p (rightIdx j)) = swapDet₀ p i j := by
  rw [leftPencilForm_apply hp, swapDet₀]

/-- `rightPencilForm p j` vanishes on every other point `p (rightIdx k)` (`k ≠ j`). -/
theorem rightPencilForm_right_of_ne {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {j k : Fin (r + 1)} (hkj : k ≠ j) :
    rightPencilForm p j (p (rightIdx k)) = 0 := by
  have hR : IsUnit (rightBlock p).det := rightBlock_isUnit_det hp
  have hcol : p (rightIdx k) = (rightBlock p).mulVec (Pi.single k 1) := by
    ext row
    simp [rightBlock, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [rightPencilForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]
  simp [Ne.symm hkj]

/-- `rightPencilForm p j (p (leftIdx i)) = swapDet₁ p i j`. -/
theorem rightPencilForm_left {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i j : Fin (r + 1)) :
    rightPencilForm p j (p (leftIdx i)) = swapDet₁ p i j := by
  rw [rightPencilForm_apply hp, swapDet₁]

/-! ### Part 2: Explicit Closed-Form `σ`-Twisted Veronese Weight from `swapDet₀` and `swapDet₁` -/

/-- The Frobenius ratio `swapDet₁ p i j / σ (swapDet₀ p i j)`. -/
def swapRatio (σ : F ≃+* F) {r : ℕ} (p : Fin (2 * r + 2) → Fin (r + 1) → F)
    (i j : Fin (r + 1)) : F :=
  swapDet₁ p i j / σ (swapDet₀ p i j)

lemma swapRatio_ne_zero (σ : F ≃+* F) {r : ℕ} {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i j : Fin (r + 1)) :
    swapRatio σ p i j ≠ 0 := by
  refine div_ne_zero (swapDet₁_ne_zero hp i j) ?_
  intro h0
  exact swapDet₀_ne_zero hp i j (σ.injective (h0.trans (map_zero σ).symm))

/-- Explicit closed-form `σ`-twisted Veronese weight vector built purely from `swapDet₀`,
`swapDet₁`, `(leftBlock p).det`, and `(rightBlock p).det` anchored at `(i₀, j₀)`. -/
def explicitTwistedWeight (σ : F ≃+* F) {r : ℕ}
    (p : Fin (2 * r + 2) → Fin (r + 1) → F) (i₀ j₀ : Fin (r + 1)) :
    Fin (2 * r + 2) → F :=
  fun k =>
    if hk : k.1 < r + 1 then
      (swapRatio σ p ⟨k.1, hk⟩ j₀)⁻¹
    else
      - (σ (leftBlock p).det / (rightBlock p).det) *
        (swapRatio σ p i₀ ⟨k.1 - (r + 1), by omega⟩ / swapRatio σ p i₀ j₀)

/-- Every entry of `explicitTwistedWeight σ p i₀ j₀` is nonzero for any `(2r + 2)`-arc `p`. -/
theorem explicitTwistedWeight_ne_zero (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (i₀ j₀ : Fin (r + 1)) (k : Fin (2 * r + 2)) :
    explicitTwistedWeight σ p i₀ j₀ k ≠ 0 := by
  unfold explicitTwistedWeight
  split_ifs with hk
  · exact inv_ne_zero (swapRatio_ne_zero σ hp ⟨k.1, hk⟩ j₀)
  · have hL0 : σ (leftBlock p).det ≠ 0 := by
      intro h0
      exact (leftBlock_isUnit_det hp).ne_zero (σ.injective (h0.trans (map_zero σ).symm))
    have hR0 : (rightBlock p).det ≠ 0 := (rightBlock_isUnit_det hp).ne_zero
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hL0 hR0))
      (div_ne_zero (swapRatio_ne_zero σ hp i₀ ⟨k.1 - (r + 1), by omega⟩)
        (swapRatio_ne_zero σ hp i₀ j₀))

/-- **Explicit Closed-Form Witness Theorem**:
Whenever a `(2r + 2)`-arc `p` satisfies determinant cross-ratio Frobenius reciprocity for `σ`,
`explicitTwistedWeight σ p i₀ j₀` belongs to `twistedVeroneseDep σ p`. -/
theorem explicitTwistedWeight_mem_twistedVeroneseDep (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hcr : ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
      (swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) /
          (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
        σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) /
            (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁)))
    (i₀ j₀ : Fin (r + 1)) :
    explicitTwistedWeight σ p i₀ j₀ ∈ twistedVeroneseDep σ p := by
  have hL : IsUnit (leftBlock p).det := leftBlock_isUnit_det hp
  have hR : IsUnit (rightBlock p).det := rightBlock_isUnit_det hp
  have hLinv : IsUnit (leftBlock p)⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hL.ringInverse
  have hdep_eq : twistedVeroneseDep σ p = twistedVeroneseDep σ (stdArc (stdMat p)) := by
    rw [← map_inv_leftBlock_eq_stdArc hp]
    exact (twistedVeroneseDep_map_isUnit_eq σ hLinv p).symm
  rw [hdep_eq, mem_twistedVeroneseDep_stdArc_iff]
  set M := stdMat p
  have hstd_arc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun k : S => stdArc M k.1) := by
    rw [← map_inv_leftBlock_eq_stdArc hp]
    exact isArc_map_isUnit hLinv hp
  have hM : IsUnit M.det := stdArc_isUnit_det hstd_arc
  -- First show `swapRatio σ p i j = swapRatio σ p i j₀ * swapRatio σ p i₀ j / swapRatio σ p i₀ j₀`.
  have hratio_fac : ∀ i j : Fin (r + 1),
      swapRatio σ p i j =
        swapRatio σ p i j₀ * swapRatio σ p i₀ j / swapRatio σ p i₀ j₀ := by
    intro i j
    have h := hcr i i₀ j j₀
    have h0_ij : σ (swapDet₀ p i j) ≠ 0 := fun h0 =>
      swapDet₀_ne_zero hp i j (σ.injective (h0.trans (map_zero σ).symm))
    have h0_ij0 : σ (swapDet₀ p i j₀) ≠ 0 := fun h0 =>
      swapDet₀_ne_zero hp i j₀ (σ.injective (h0.trans (map_zero σ).symm))
    have h0_i0j : σ (swapDet₀ p i₀ j) ≠ 0 := fun h0 =>
      swapDet₀_ne_zero hp i₀ j (σ.injective (h0.trans (map_zero σ).symm))
    have h0_i0j0 : σ (swapDet₀ p i₀ j₀) ≠ 0 := fun h0 =>
      swapDet₀_ne_zero hp i₀ j₀ (σ.injective (h0.trans (map_zero σ).symm))
    have h1_ij0 : swapDet₁ p i j₀ ≠ 0 := swapDet₁_ne_zero hp i j₀
    have h1_i0j : swapDet₁ p i₀ j ≠ 0 := swapDet₁_ne_zero hp i₀ j
    have h1_i0j0 : swapDet₁ p i₀ j₀ ≠ 0 := swapDet₁_ne_zero hp i₀ j₀
    rw [map_div₀, map_mul, map_mul] at h
    unfold swapRatio
    field_simp [h0_ij, h0_ij0, h0_i0j, h0_i0j0, h1_ij0, h1_i0j, h1_i0j0] at h ⊢
    linear_combination h
  -- Rewrite `M⁻¹ᵀ j i` from `hratio_fac`.
  let α : Fin (r + 1) → F := fun i => explicitTwistedWeight σ p i₀ j₀ ⟨i.1, by omega⟩
  let β : Fin (r + 1) → F := fun j => explicitTwistedWeight σ p i₀ j₀ ⟨r + 1 + j.1, by omega⟩
  have hα_val : ∀ i : Fin (r + 1), α i = (swapRatio σ p i j₀)⁻¹ := by
    intro i
    simp only [α, explicitTwistedWeight, i.2, ↓reduceDIte]
  have hβ_val : ∀ j : Fin (r + 1),
      β j = - (σ (leftBlock p).det / (rightBlock p).det) *
        (swapRatio σ p i₀ j / swapRatio σ p i₀ j₀) := by
    intro j
    have hnot : ¬ (r + 1 + j.1 < r + 1) := by omega
    have hfin : (⟨r + 1 + j.1 - (r + 1), by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp)
    simp only [β, explicitTwistedWeight, hnot, ↓reduceDIte, hfin]
  have hM_inv_entry : ∀ j i : Fin (r + 1),
      M⁻¹ᵀ j i = - (β j * σ (M j i) * (α i)⁻¹) := by
    intro j i
    have hr := hratio_fac i j
    have hL0 : σ (leftBlock p).det ≠ 0 := fun h0 =>
      hL.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
    have hR0 : (rightBlock p).det ≠ 0 := hR.ne_zero
    have h0 : σ (swapDet₀ p i j) = σ (leftBlock p).det * σ (M j i) := by
      rw [swapDet₀_eq hp, map_mul]
    have h1 : swapDet₁ p i j = (rightBlock p).det * M⁻¹ᵀ j i := swapDet₁_eq hp i j
    have h0_ne : σ (swapDet₀ p i j) ≠ 0 := fun h =>
      swapDet₀_ne_zero hp i j (σ.injective (h.trans (map_zero σ).symm))
    have hq_ij0 : swapRatio σ p i j₀ ≠ 0 := swapRatio_ne_zero σ hp i j₀
    have hq_i0j0 : swapRatio σ p i₀ j₀ ≠ 0 := swapRatio_ne_zero σ hp i₀ j₀
    rw [hα_val, hβ_val, inv_inv]
    have hstep : swapDet₁ p i j =
        swapRatio σ p i j₀ * swapRatio σ p i₀ j / swapRatio σ p i₀ j₀ * σ (swapDet₀ p i j) := by
      rw [← hr, swapRatio, div_mul_cancel₀ _ h0_ne]
    rw [h1, h0] at hstep
    field_simp [hR0, hq_i0j0] at hstep ⊢
    linear_combination hstep
  -- Assemble the matrix equation `diag α + Mᵀ * diag β * M.map σ = 0`.
  have hmat_inv : M⁻¹ᵀ = - (Matrix.diagonal β * M.map σ * Matrix.diagonal (fun i => (α i)⁻¹)) := by
    ext j i
    rw [hM_inv_entry j i]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.map_apply]
  have hMt_mul : Mᵀ * M⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hM, Matrix.transpose_one]
  have hdiag_mul : Matrix.diagonal (fun i => (α i)⁻¹) * Matrix.diagonal α = 1 := by
    ext a b
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have hα_ne : α a ≠ 0 := by rw [hα_val]; exact inv_ne_zero (swapRatio_ne_zero σ hp a j₀)
      simp [inv_mul_cancel₀ hα_ne]
    · simp [hab]
  have hprod :
      Mᵀ * Matrix.diagonal β * M.map σ = - Matrix.diagonal α := by
    calc
      Mᵀ * Matrix.diagonal β * M.map σ
          = (Mᵀ * Matrix.diagonal β * M.map σ) * 1 := (Matrix.mul_one _).symm
      _ = (Mᵀ * Matrix.diagonal β * M.map σ) *
            (Matrix.diagonal (fun i => (α i)⁻¹) * Matrix.diagonal α) := by rw [hdiag_mul]
      _ = (Mᵀ * (Matrix.diagonal β * M.map σ * Matrix.diagonal (fun i => (α i)⁻¹))) *
            Matrix.diagonal α := by simp only [Matrix.mul_assoc]
      _ = (Mᵀ * (- M⁻¹ᵀ)) * Matrix.diagonal α := by rw [hmat_inv, neg_neg]
      _ = - ((Mᵀ * M⁻¹ᵀ) * Matrix.diagonal α) := by simp
      _ = - Matrix.diagonal α := by rw [hMt_mul, Matrix.one_mul]
  simpa [α, β, Matrix.diagonal_neg] using hprod

/-- **Exact 1-Dimensional Basis Theorem**:
Whenever a `(2r + 2)`-arc `p` satisfies determinant cross-ratio Frobenius reciprocity for `σ`,
`twistedVeroneseDep σ p` is spanned by the single explicit closed-form vector
`explicitTwistedWeight σ p i₀ j₀`. -/
theorem twistedVeroneseDep_eq_span_explicitTwistedWeight (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hcr : ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
      (swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) /
          (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
        σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) /
            (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁)))
    (i₀ j₀ : Fin (r + 1)) :
    twistedVeroneseDep σ p = Submodule.span F {explicitTwistedWeight σ p i₀ j₀} := by
  classical
  have hmem : explicitTwistedWeight σ p i₀ j₀ ∈ twistedVeroneseDep σ p :=
    explicitTwistedWeight_mem_twistedVeroneseDep σ hp hcr i₀ j₀
  have hne : explicitTwistedWeight σ p i₀ j₀ ≠ 0 := fun h0 =>
    explicitTwistedWeight_ne_zero σ hp i₀ j₀ ⟨0, by omega⟩ (congr_fun h0 ⟨0, by omega⟩)
  have hle : Submodule.span F {explicitTwistedWeight σ p i₀ j₀} ≤ twistedVeroneseDep σ p :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hfin_span : Module.finrank F (Submodule.span F {explicitTwistedWeight σ p i₀ j₀}) = 1 :=
    finrank_span_singleton hne
  have hfin_dep : Module.finrank F (twistedVeroneseDep σ p) ≤ 1 :=
    finrank_twistedVeroneseDep_le_one_of_card_eq σ hp
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-! ### Part 3: Multi-Dimensional Lift Obstruction via Determinant Cross-Ratio Reciprocity -/

/-- **Multi-Lift Hyperplane Incidence Bound from Determinant Cross-Ratio Reciprocity**:
If a `(2r + 2)`-arc `p` satisfies determinant cross-ratio Frobenius reciprocity for `σ` and
admits a `d`-dimensional arc lift `multiLiftPoint p Z` (`d ≤ r + 1`), then every nonzero
hyperplane containing the `d` dual target points (for the explicit weight
`explicitTwistedWeight σ p i₀ j₀`) meets `p` in strictly fewer than `r + 1 - d` points. -/
theorem multiLift_hyperplane_incidence_lt_of_det_crossRatio_frob [DecidableEq F]
    (σ : F ≃+* F) {r d : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hd : d ≤ r + 1)
    (hcr : ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
      (swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) /
          (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
        σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) /
            (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁)))
    (i₀ j₀ : Fin (r + 1))
    {Z : Fin d → Fin (2 * r + 2) → F}
    (hlift : ∀ T : Finset (Fin (2 * r + 2)), T.card = (r + 1) + d →
      LinearIndependent F (fun j : T => multiLiftPoint p Z j.1))
    {α : Fin (r + 1) → F} (hα_ne : α ≠ 0)
    (horth : ∀ t : Fin d,
      ∑ a : Fin (r + 1),
        α a * dualTargetPoint σ p (explicitTwistedWeight σ p i₀ j₀) (Z t) a = 0) :
    (Finset.univ.filter (fun j : Fin (2 * r + 2) =>
      ∑ a : Fin (r + 1), α a * p j a = 0)).card < r + 1 - d := by
  have hlt := multiLift_hyperplane_incidence_le σ hp (by omega)
    (explicitTwistedWeight_mem_twistedVeroneseDep σ hp hcr i₀ j₀)
    (explicitTwistedWeight_ne_zero σ hp i₀ j₀) hlift hα_ne horth
  omega

/-- **Multi-Dimensional Lift Obstruction Criterion via Determinant Cross-Ratio Reciprocity**:
If a `(2r + 2)`-arc `p` in `ℙ^r(F)` satisfies determinant cross-ratio Frobenius reciprocity
for *some* automorphism `σ : F ≃+* F`, `d ≤ r + 1`, and every `d`-tuple of points in `F^{r+1}`
lies on some nonzero hyperplane meeting `p` in at least `r + 1 - d` points, then NO
`d`-dimensional arc lift of `p` to `ℙ^{r+d}(F)` exists. -/
theorem no_multiLift_of_secant_hyperplane_cover_of_det_crossRatio_frob [DecidableEq F]
    (σ : F ≃+* F) {r d : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (hp : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hd : d ≤ r + 1)
    (hcr : ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
      (swapDet₁ p i₁ j₁ * swapDet₁ p i₂ j₂) /
          (swapDet₁ p i₁ j₂ * swapDet₁ p i₂ j₁) =
        σ ((swapDet₀ p i₁ j₁ * swapDet₀ p i₂ j₂) /
            (swapDet₀ p i₁ j₂ * swapDet₀ p i₂ j₁)))
    (hcover : ∀ w : Fin d → Fin (r + 1) → F,
      ∃ α : Fin (r + 1) → F, α ≠ 0 ∧
        (∀ t : Fin d, ∑ a : Fin (r + 1), α a * w t a = 0) ∧
        r + 1 - d ≤ (Finset.univ.filter (fun j : Fin (2 * r + 2) =>
          ∑ a : Fin (r + 1), α a * p j a = 0)).card)
    (Z : Fin d → Fin (2 * r + 2) → F) :
    ¬ (∀ T : Finset (Fin (2 * r + 2)), T.card = (r + 1) + d →
        LinearIndependent F (fun j : T => multiLiftPoint p Z j.1)) := by
  let i₀ : Fin (r + 1) := ⟨0, by omega⟩
  refine no_multiLift_of_secant_hyperplane_cover σ hp (by omega)
    (explicitTwistedWeight_mem_twistedVeroneseDep σ hp hcr i₀ i₀)
    (explicitTwistedWeight_ne_zero σ hp i₀ i₀) ?_ Z
  intro w
  rcases hcover w with ⟨α, hα_ne, horth, hge⟩
  exact ⟨α, hα_ne, horth, by omega⟩

end FiniteFieldFermat.Stage22
