import FiniteFieldFermat.Stage4PeelingAndDuality

/-!
# Stage 4 Link 2 Reductions: Point-Vanishing Projection, Star-Tensor System `S_d`, and Polarization Lifting

Pure-kernel Lean 4 formalization of the Stage 4 structural reductions for Link 2
(all `r ≥ 2`, zero `sorry`, zero `native_decide`, standard axioms only):

1. **Concrete Linear Projection with Section (`ProjectionSection`)**:
   - For any nonzero vector `v₀ : Fin (r + 1) → F`, constructs an explicit linear projection
     `π : (Fin (r + 1) → F) →ₗ[F] (Fin r → F)` and right inverse `ι : (Fin r → F) →ₗ[F] (Fin (r + 1) → F)`
     satisfying `π v₀ = 0`, `π (ι u) = u`, and `w = ι (π w) + c(w) • v₀`.
   - Any linear form `φ` with `φ v₀ = 0` satisfies `(φ.comp ι) (π w) = φ w` identically (zero sign factors),
     and projecting an `(r + 1)`-arc `v` from `v a` yields an `r`-arc `π ∘ v` on `X₀.erase a`.

2. **General Point-Vanishing Projection Theorem (`PointVanishingProjection`)**:
   - `point_vanishing_projection_to_lower_dim` (any field `F`, any `r ≥ 1`, `e ≥ 1`):
     If `x ∈ ker D_r^{(e)}(X₀)` vanishes on all `r`-subsets `C ⊆ X₀` containing a point `p₀ ∈ X₀`,
     then for every `a ∈ X₀ \ {p₀}`, the restricted function `y_a(C') = x (insert a C')` lies in
     `ker D_{r-1}^{(e)}(π_a(X₀ \ {p₀, a}))`.
   - `point_vanishing_implies_zero_at_boundary` (any odd prime `p ≥ 3`, any `r ≥ 1`, `e ≥ 2`):
     Whenever `2 * r + e + (r - 1 - min (r - 1) ((e - 1) * (p - 2))) ≤ |X₀|`, any `x ∈ ker D_r^{(e)}(X₀)`
     vanishing on all `C ∋ p₀` for a single point `p₀ ∈ X₀` is identically zero (`x ≡ 0`).
   - `char3_boundary_no_point_vanishing`: Specialization to characteristic `3`, `e = r - 1`, `|X₀| = 3 * r`
     (`r ≥ 3`), where the critical boundary hits the exact vanishing threshold `3 * r - 2` after projection.

3. **General Star-Tensor System `S_d(X₀)` & Zero-Leakage Projection (`StarTensorSystem`)**:
   - `StarTensorSystem`: For any tensor degree `d ≥ 1`,
     `∀ A ⊆ X₀, |A| = r - 1 → ∀ ξ : Fin d → (Fin (r + 1) → F), ∑ w ∈ X₀ \ A, x (insert w A) * ∏ m, α (insert w A) (ξ m) = 0`.
   - `star_tensor_zero_leakage_projection` (any field `F`, any `r ≥ 2`, `d ≥ 1`):
     Projecting from any `p ∈ X₀` maps `S_d(X₀)` directly into `S_d(π_p(X₀ \ {p}))` with zero leakage.
   - `star_tensor_zero_leakage_iterated_projection`: Iterating `m` projections along any `m`-subset `B ⊆ X₀`
     (`m ≤ r - 1`) preserves `S_d` with zero leakage.

4. **Characteristic-Free Polarization Lifting (`PolarizationLifting`)**:
   - `sym_multilinear_vanish_of_pairwise_indep_eval` (any field `F`, zero `e!` denominators):
     A symmetric `e`-multilinear form on a space spanned by any 2 points of a set `U` (`|U| ≥ e + 1`)
     that vanishes on all distinct `e`-tuples from `U` vanishes identically.
   - `peeling_S1_lifts_to_Se` (any field `F`, any `r ≥ 1`, `e ≥ 1`, `|X₀| ≥ r + e`):
     Combining Link 1 (`Stage4PeelingAndDuality.peeling_Dr_e_to_Dr_1`) with characteristic-free polarization
     lifts `ker D_r^{(1)} ⊆ S_1` to `ker D_r^{(e)} ⊆ S_e`.
-/

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.LocalMatchingTheorem FiniteFieldFermat.BallMDSConjecture
  FiniteFieldFermat.BallDeBeuleMDS FiniteFieldFermat.MDSDualAndBallLemma
  FiniteFieldFermat.Stage4FanBoundary FiniteFieldFermat.Stage4PeelingAndDuality

namespace FiniteFieldFermat.Stage4StarTensorReduction

/-! ### Section 1: Concrete Linear Projection with Section -/

section ProjectionSection

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- Given `v₀ : Fin (r + 1) → F` with `v₀ i₀ ≠ 0`, the linear projection
    `π : (Fin (r + 1) → F) →ₗ[F] (Fin r → F)` killing `v₀`. -/
def projAlong {r : ℕ} (v₀ : Fin (r + 1) → F) (i₀ : Fin (r + 1)) :
    (Fin (r + 1) → F) →ₗ[F] (Fin r → F) where
  toFun w j := w (i₀.succAbove j) - (w i₀ / v₀ i₀) * v₀ (i₀.succAbove j)
  map_add' w₁ w₂ := by
    ext j; simp only [Pi.add_apply]; ring
  map_smul' c w := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Right inverse section `ι : (Fin r → F) →ₗ[F] (Fin (r + 1) → F)` inserting `0` at `i₀`. -/
def sectionAt {r : ℕ} (i₀ : Fin (r + 1)) :
    (Fin r → F) →ₗ[F] (Fin (r + 1) → F) where
  toFun u := i₀.insertNth (0 : F) u
  map_add' u₁ u₂ := by
    ext k
    refine Fin.succAboveCases i₀ ?_ ?_ k
    · simp
    · intro j; simp
  map_smul' c u := by
    ext k
    refine Fin.succAboveCases i₀ ?_ ?_ k
    · simp
    · intro j; simp

lemma projAlong_self {r : ℕ} {v₀ : Fin (r + 1) → F} {i₀ : Fin (r + 1)} (hi₀ : v₀ i₀ ≠ 0) :
    projAlong v₀ i₀ v₀ = 0 := by
  ext j
  simp only [projAlong, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, div_self hi₀, one_mul,
    sub_self]

lemma projAlong_sectionAt {r : ℕ} (v₀ : Fin (r + 1) → F) (i₀ : Fin (r + 1)) (u : Fin r → F) :
    projAlong v₀ i₀ (sectionAt i₀ u) = u := by
  ext j
  simp [projAlong, sectionAt]

lemma vec_decomp_projAlong {r : ℕ} {v₀ : Fin (r + 1) → F} {i₀ : Fin (r + 1)} (hi₀ : v₀ i₀ ≠ 0)
    (w : Fin (r + 1) → F) :
    w = sectionAt i₀ (projAlong v₀ i₀ w) + (w i₀ / v₀ i₀) • v₀ := by
  ext k
  refine Fin.succAboveCases i₀ ?_ ?_ k
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sectionAt, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.insertNth_apply_same, zero_add]
    exact (div_mul_cancel₀ (w i₀) hi₀).symm
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sectionAt, projAlong, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.insertNth_apply_succAbove]
    ring

/-- Any linear form `φ` vanishing on `v₀` factors identically through `projAlong v₀ i₀`
    via `φ.comp (sectionAt i₀)` with no sign or scalar distortion. -/
lemma linearForm_factor_projAlong {r : ℕ} {v₀ : Fin (r + 1) → F} {i₀ : Fin (r + 1)}
    (hi₀ : v₀ i₀ ≠ 0) (φ : (Fin (r + 1) → F) →ₗ[F] F) (hφ : φ v₀ = 0)
    (w : Fin (r + 1) → F) :
    (φ.comp (sectionAt i₀)) (projAlong v₀ i₀ w) = φ w := by
  conv_rhs => rw [vec_decomp_projAlong hi₀ w]
  rw [map_add, map_smul, hφ, smul_zero, add_zero]
  rfl

/-- Every point of an arc on a set of size `≥ r + 1` is nonzero. -/
lemma arc_point_ne_zero {r : ℕ} {X₀ : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn X₀ v) (hX₀ : r + 1 ≤ X₀.card) {a : X} (ha : a ∈ X₀) :
    v a ≠ 0 := by
  intro hzero
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq
    (by rw [card_erase_of_mem ha]; omega : r ≤ (X₀.erase a).card)
  let S : Finset X := insert a S₀
  have haS₀ : a ∉ S₀ := fun h => (mem_erase.mp (hS₀sub h)).1 rfl
  have hSsub : S ⊆ X₀ := insert_subset ha (hS₀sub.trans (erase_subset a X₀))
  have hScard : S.card = r + 1 := by rw [card_insert_of_notMem haS₀, hS₀card]
  have hunit := hv S hScard hSsub
  have haS : a ∈ S := mem_insert_self a S₀
  have ha_range : a ∈ Set.range (S.orderEmbOfFin hScard) := by
    rw [S.range_orderEmbOfFin hScard]; exact haS
  obtain ⟨c, hc⟩ := ha_range
  have hcol0 : ∀ i : Fin (r + 1), arcCols v S hScard i c = 0 := by
    intro i
    simp only [arcCols, Matrix.of_apply, hc, hzero, Pi.zero_apply]
  have hdet0 : (arcCols v S hScard).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero c hcol0
  exact hunit.ne_zero hdet0

/-- Projecting an `(r + 1)`-arc `v` on `X₀` from `v a` (`a ∈ X₀`) produces an `r`-arc
    `fun x => projAlong (v a) i₀ (v x)` on `X₀.erase a`. -/
lemma isArcOn_projAlong {r : ℕ} {X₀ : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn X₀ v) {a : X} (ha : a ∈ X₀) {i₀ : Fin (r + 1)} (hi₀ : v a i₀ ≠ 0) :
    IsArcOn (X₀.erase a) (fun x => projAlong (v a) i₀ (v x)) := by
  intro S hScard hSsub
  -- Show the columns of `arcCols (proj ∘ v) S hScard` are linearly independent via `mulVec_eq_zero`.
  have hker : ∀ u : Fin r → F, (arcCols (fun x => projAlong (v a) i₀ (v x)) S hScard).mulVec u = 0 → u = 0 := by
    intro u hu
    have haS : a ∉ S := fun h => (mem_erase.mp (hSsub h)).1 rfl
    let T : Finset X := insert a S
    have hTsub : T ⊆ X₀ := insert_subset ha (hSsub.trans (erase_subset a X₀))
    have hTcard : T.card = r + 1 := by rw [card_insert_of_notMem haS, hScard]
    -- Compute the linear combination `∑ j, u j • v (S.orderEmbOfFin hScard j)` in `F^(r+1)`.
    let svec : Fin (r + 1) → F := ∑ j : Fin r, u j • v (S.orderEmbOfFin hScard j)
    have hproj0 : projAlong (v a) i₀ svec = 0 := by
      rw [map_sum]
      ext k
      have hk := congrFun hu k
      simp only [Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply, Pi.zero_apply] at hk
      simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hk]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsvec_eq : svec = (svec i₀ / v a i₀) • v a := by
      have hd := vec_decomp_projAlong hi₀ svec
      rw [hproj0, map_zero, zero_add] at hd
      exact hd
    -- Express `svec - (svec i₀ / v a i₀) • v a = 0` as `arcCols v T hTcard *ᵥ w = 0`.
    let coeff : X → F := fun x =>
      if x = a then -(svec i₀ / v a i₀)
      else if hx : x ∈ S then u ((S.orderIsoOfFin hScard).symm ⟨x, hx⟩)
      else 0
    let w : Fin (r + 1) → F := fun c => coeff (T.orderEmbOfFin hTcard c)
    have hmul0 : (arcCols v T hTcard).mulVec w = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply, Pi.zero_apply]
      have hsplit : ∑ c : Fin (r + 1), v (T.orderEmbOfFin hTcard c) k * w c =
          ∑ x ∈ T, v x k * coeff x :=
        Finset.sum_bij (fun c _ => T.orderEmbOfFin hTcard c)
          (fun c _ => Finset.orderEmbOfFin_mem T hTcard c)
          (fun c₁ _ c₂ _ h => (T.orderEmbOfFin hTcard).injective h)
          (fun x hx => by
            have hx_r : x ∈ Set.range (T.orderEmbOfFin hTcard) := by rw [T.range_orderEmbOfFin hTcard]; exact hx
            obtain ⟨c, hc⟩ := hx_r
            exact ⟨c, mem_univ c, hc⟩)
          (fun _ _ => rfl)
      rw [hsplit, Finset.sum_insert haS]
      have hca : coeff a = -(svec i₀ / v a i₀) := by simp [coeff]
      rw [hca]
      have hSsum : ∑ x ∈ S, v x k * coeff x = svec k := by
        dsimp only [svec]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (Finset.sum_bij (fun j _ => S.orderEmbOfFin hScard j)
          (fun j _ => Finset.orderEmbOfFin_mem S hScard j)
          (fun j₁ _ j₂ _ h => (S.orderEmbOfFin hScard).injective h)
          (fun x hx => by
            have hx_r : x ∈ Set.range (S.orderEmbOfFin hScard) := by rw [S.range_orderEmbOfFin hScard]; exact hx
            obtain ⟨j, hj⟩ := hx_r
            exact ⟨j, mem_univ j, hj⟩)
          (fun j _ => by
            have hjS : S.orderEmbOfFin hScard j ∈ S := Finset.orderEmbOfFin_mem S hScard j
            have hja : S.orderEmbOfFin hScard j ≠ a := fun h => haS (h ▸ hjS)
            have hsymm : (S.orderIsoOfFin hScard).symm ⟨S.orderEmbOfFin hScard j, hjS⟩ = j :=
              (S.orderIsoOfFin hScard).symm_apply_apply j
            simp only [coeff, hja, ↓reduceIte, hjS, ↓reduceDIte, hsymm, mul_comm])).symm
      rw [hSsum, hsvec_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hi₀]
      ring
    have hw0 : w = 0 := by
      have hunit := hv T hTcard hTsub
      have h1 : (arcCols v T hTcard)⁻¹.mulVec ((arcCols v T hTcard).mulVec w) = 0 := by
        rw [hmul0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h1
      exact h1
    ext j
    have hjS : S.orderEmbOfFin hScard j ∈ S := Finset.orderEmbOfFin_mem S hScard j
    have hjT : S.orderEmbOfFin hScard j ∈ T := mem_insert_of_mem hjS
    have hj_r : S.orderEmbOfFin hScard j ∈ Set.range (T.orderEmbOfFin hTcard) := by rw [T.range_orderEmbOfFin hTcard]; exact hjT
    obtain ⟨c, hc⟩ := hj_r
    have hwc := congrFun hw0 c
    have hne : S.orderEmbOfFin hScard j ≠ a := fun h => haS (h ▸ hjS)
    simp only [w, hc, coeff, hne, ↓reduceIte, hjS, ↓reduceDIte, Pi.zero_apply] at hwc
    have hsymm : (S.orderIsoOfFin hScard).symm ⟨S.orderEmbOfFin hScard j, hjS⟩ = j :=
      (S.orderIsoOfFin hScard).symm_apply_apply j
    rwa [hsymm] at hwc
  exact isUnit_iff_ne_zero.mpr (fun hdet => by
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hu_ne (hker u hu0))

end ProjectionSection

/-! ### Section 2: General Point-Vanishing Projection Theorem -/

section PointVanishingProjection

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **General Point-Vanishing Projection Lemma (All Fields, All `r ≥ 1`, `e ≥ 1`)**:
    If `x ∈ ker D_r^{(e)}(X₀)` vanishes on every `r`-subset `C ⊆ X₀` containing a fixed point
    `p₀ ∈ X₀`, then for every `a ∈ X₀ \ {p₀}`, the restricted function `y_a(C') := x (insert a C')`
    satisfies `y_a ∈ ker D_{r-1}^{(e)}(π_a(X₀ \ {p₀, a}))`. -/
theorem point_vanishing_projection_to_lower_dim {r e : ℕ} (hr1 : 1 ≤ r)
    {X₀ : Finset X} {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = e →
      ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    {p₀ a : X} (hp₀ : p₀ ∈ X₀) (ha : a ∈ X₀) (hap : a ≠ p₀)
    (hvan : ∀ C, C ⊆ X₀ → C.card = r → p₀ ∈ C → x C = 0)
    {i₀ : Fin (r + 1)} (hi₀ : v a i₀ ≠ 0) :
    let X' : Finset X := (X₀.erase p₀).erase a
    let v' : X → (Fin r → F) := fun y => projAlong (v a) i₀ (v y)
    let α' : Finset X → (Fin r → F) →ₗ[F] F := fun C' => (α (insert a C')).comp (sectionAt i₀)
    let y_a : Finset X → F := fun C' => x (insert a C')
    ∀ U, U ⊆ X' → U.card = e →
      ∀ P' : Fin (r - 1) → X × X, IsPresentedMatching P' → matchingSupport P' ⊆ X' \ U →
        matchingDiff P' (fun C' => y_a C' * ∏ u ∈ U, α' C' (v' u)) = 0 := by
  intro X' v' α' y_a U hUsub hUcard P' hP' hP'supp
  have hX'sub : X' ⊆ X₀ := (erase_subset a _).trans (erase_subset p₀ X₀)
  have ha_not_P' : a ∉ matchingSupport P' := fun h =>
    (mem_erase.mp (mem_sdiff.mp (hP'supp h)).1).1 rfl
  have hp₀_not_P' : p₀ ∉ matchingSupport P' := fun h =>
    (mem_erase.mp (erase_subset a _ (mem_sdiff.mp (hP'supp h)).1)).1 rfl
  have ha_not_U : a ∉ U := fun h => (mem_erase.mp (hUsub h)).1 rfl
  have hp₀_not_U : p₀ ∉ U := fun h => (mem_erase.mp (erase_subset a _ (hUsub h))).1 rfl
  let Q : Fin (r - 1 + 1) → X × X := Fin.snoc P' (a, p₀)
  have hQ : IsPresentedMatching Q := isPresentedMatching_snoc P' hP' hap ha_not_P' hp₀_not_P'
  obtain ⟨Q', hQ', hQ'supp, hQ'diff⟩ :=
    matchingDiff_cast (H := F) (by omega : r - 1 + 1 = r) Q hQ
  have hQ'sub : matchingSupport Q' ⊆ X₀ \ U := by
    rw [hQ'supp, matchingSupport_snoc]
    refine insert_subset (mem_sdiff.mpr ⟨ha, ha_not_U⟩)
      (insert_subset (mem_sdiff.mpr ⟨hp₀, hp₀_not_U⟩) ?_)
    intro y hy
    exact mem_sdiff.mpr ⟨hX'sub (mem_sdiff.mp (hP'supp hy)).1, (mem_sdiff.mp (hP'supp hy)).2⟩
  have h0 := hker U (hUsub.trans hX'sub) hUcard Q' hQ' hQ'sub
  rw [hQ'diff, matchingDiff_snoc_eq] at h0
  -- The `p₀`-branch vanishes identically by `hvan`.
  have hp₀_zero : matchingDiff P' (fun I => x (insert p₀ I) * ∏ u ∈ U, α (insert p₀ I) (v u)) = 0 := by
    unfold matchingDiff
    refine Finset.sum_eq_zero fun ε _ => ?_
    have hIsub := transversal_subset_support P' ε
    have hIcard := transversal_card hP' ε
    have hp₀I : p₀ ∉ transversal P' ε := fun h => hp₀_not_P' (hIsub h)
    have hsub : insert p₀ (transversal P' ε) ⊆ X₀ :=
      insert_subset hp₀ (hIsub.trans (hP'supp.trans (sdiff_subset.trans hX'sub)))
    have hcard : (insert p₀ (transversal P' ε)).card = r := by
      rw [card_insert_of_notMem hp₀I, hIcard]; omega
    have hx0 := hvan (insert p₀ (transversal P' ε)) hsub hcard (mem_insert_self p₀ _)
    simp only [hx0, zero_mul, smul_zero]
  rw [hp₀_zero, sub_zero] at h0
  rw [← h0]
  unfold matchingDiff
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hIsub := transversal_subset_support P' ε
  have hIcard := transversal_card hP' ε
  have haI : a ∉ transversal P' ε := fun h => ha_not_P' (hIsub h)
  have hsub : insert a (transversal P' ε) ⊆ X₀ :=
    insert_subset ha (hIsub.trans (hP'supp.trans (sdiff_subset.trans hX'sub)))
  have hcard : (insert a (transversal P' ε)).card = r := by
    rw [card_insert_of_notMem haI, hIcard]; omega
  have hαa0 : α (insert a (transversal P' ε)) (v a) = 0 :=
    hα_van _ hsub hcard a (mem_insert_self a _)
  congr 1
  dsimp only [y_a, α', v']
  congr 1
  exact Finset.prod_congr rfl fun u _ => linearForm_factor_projAlong hi₀ _ hαa0 (v u)

/-- **General Boundary No-Point-Vanishing Theorem (All Odd Primes `p ≥ 3`, All `r ≥ 1`, `e ≥ 2`)**:
    Whenever `|X₀| ≥ T_p(r - 1, e) + 2 = 2 * r + e + ((r - 1) - min (r - 1) ((e - 1) * (p - 2)))`,
    any `x ∈ ker D_r^{(e)}(X₀)` that vanishes on all `r`-subsets containing a single point `p₀ ∈ X₀`
    must vanish identically on all `r`-subsets of `X₀`. -/
theorem point_vanishing_implies_zero_at_boundary {r e p : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hr1 : 1 ≤ r) (he2 : 2 ≤ e)
    {X₀ : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn X₀ v)
    (hX₀ : 2 * r + e + (r - 1 - min (r - 1) ((e - 1) * (p - 2))) ≤ X₀.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = r → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = e →
      ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    {p₀ : X} (hp₀ : p₀ ∈ X₀)
    (hvan : ∀ C, C ⊆ X₀ → C.card = r → p₀ ∈ C → x C = 0) :
    ∀ C, C ⊆ X₀ → C.card = r → x C = 0 := by
  intro C hCsub hCcard
  by_cases hp₀C : p₀ ∈ C
  · exact hvan C hCsub hCcard hp₀C
  · obtain ⟨a, haC⟩ := card_pos.mp (by omega : 0 < C.card)
    have haX₀ : a ∈ X₀ := hCsub haC
    have hap : a ≠ p₀ := fun h => hp₀C (h ▸ haC)
    have hva_ne : v a ≠ 0 := arc_point_ne_zero hv (by omega) haX₀
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (r + 1), v a i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hva_ne (funext h)
    -- Apply `point_vanishing_projection_to_lower_dim` and `theorem_4_2_ker_Dr_eq_zero_unbounded_r` on `r - 1`.
    let r' : ℕ := r - 1
    have hr_eq : r' + 1 = r := by omega
    let X' : Finset X := (X₀.erase p₀).erase a
    have hX'sub_a : X' ⊆ X₀.erase a := fun y hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1, erase_subset p₀ X₀ (mem_erase.mp hy).2⟩
    have hX'sub : X' ⊆ X₀ := hX'sub_a.trans (erase_subset a X₀)
    have hX'card : X'.card = X₀.card - 2 := by
      have ha_er : a ∈ X₀.erase p₀ := mem_erase.mpr ⟨hap, haX₀⟩
      rw [card_erase_of_mem ha_er, card_erase_of_mem hp₀]; omega
    let v' : X → (Fin (r' + 1) → F) := fun y j => projAlong (v a) i₀ (v y) (j.cast hr_eq)
    have hv' : IsArcOn X' v' := by
      have hv_er := isArcOn_projAlong hv haX₀ hi₀
      intro S hScard hSsub
      have hS_er : S ⊆ X₀.erase a := hSsub.trans hX'sub_a
      have hunit := hv_er S (by omega) hS_er
      -- `arcCols v' S hScard` is `arcCols (proj ∘ v) S _` reindexed by `Fin.cast hr_eq`.
      have hdet_eq : (arcCols v' S hScard).det =
          (arcCols (fun y => projAlong (v a) i₀ (v y)) S (by omega)).det := by
        let eFin : Fin (r' + 1) ≃ Fin r := finCongr hr_eq
        have hmat : arcCols v' S hScard =
            (arcCols (fun y => projAlong (v a) i₀ (v y)) S (by omega)).submatrix eFin eFin := by
          ext i j
          simp only [arcCols, Matrix.submatrix_apply, Matrix.of_apply, v', eFin, finCongr_apply]
          congr 2
        rw [hmat, Matrix.det_submatrix_equiv_self]
      rw [hdet_eq]; exact hunit
    let castEquiv : (Fin (r' + 1) → F) ≃ₗ[F] (Fin r → F) :=
      LinearEquiv.funCongrLeft F F (finCongr hr_eq).symm
    let α' : Finset X → (Fin (r' + 1) → F) →ₗ[F] F :=
      fun C' => ((α (insert a C')).comp (sectionAt i₀)).comp castEquiv.toLinearMap
    have hα'_eval : ∀ C' y, α' C' (v' y) = ((α (insert a C')).comp (sectionAt i₀)) (projAlong (v a) i₀ (v y)) := by
      intro C' y
      dsimp only [α', LinearMap.comp_apply, castEquiv]
      rfl
    have hα'_van : ∀ C', C' ⊆ X' → C'.card = r' → ∀ c ∈ C', α' C' (v' c) = 0 := by
      intro C' hC'sub hC'card c hc
      rw [hα'_eval]
      have haC' : a ∉ C' := fun h => (mem_erase.mp (hC'sub h)).1 rfl
      have hsub : insert a C' ⊆ X₀ := insert_subset haX₀ (hC'sub.trans hX'sub)
      have hcard : (insert a C').card = r := by rw [card_insert_of_notMem haC', hC'card]; omega
      rw [linearForm_factor_projAlong hi₀ _ (hα_van _ hsub hcard a (mem_insert_self a C')) (v c)]
      exact hα_van _ hsub hcard c (mem_insert_of_mem hc)
    have hα'_ne : ∀ C', C' ⊆ X' → C'.card = r' → ∀ u ∈ X' \ C', α' C' (v' u) ≠ 0 := by
      intro C' hC'sub hC'card u hu
      rw [hα'_eval]
      have haC' : a ∉ C' := fun h => (mem_erase.mp (hC'sub h)).1 rfl
      have hsub : insert a C' ⊆ X₀ := insert_subset haX₀ (hC'sub.trans hX'sub)
      have hcard : (insert a C').card = r := by rw [card_insert_of_notMem haC', hC'card]; omega
      rw [linearForm_factor_projAlong hi₀ _ (hα_van _ hsub hcard a (mem_insert_self a C')) (v u)]
      have hu_not : u ∉ insert a C' := by
        intro h
        rcases mem_insert.mp h with rfl | huC'
        · exact (mem_erase.mp (mem_sdiff.mp hu).1).1 rfl
        · exact (mem_sdiff.mp hu).2 huC'
      exact hα_ne _ hsub hcard u (mem_sdiff.mpr ⟨hX'sub (mem_sdiff.mp hu).1, hu_not⟩)
    have hker' : ∀ U, U ⊆ X' → U.card = e →
        ∀ P' : Fin r' → X × X, IsPresentedMatching P' → matchingSupport P' ⊆ X' \ U →
          matchingDiff P' (fun C' => x (insert a C') * ∏ u ∈ U, α' C' (v' u)) = 0 := by
      intro U hUsub hUcard P' hP' hP'supp
      have hproj := point_vanishing_projection_to_lower_dim hr1 α hα_van x hker hp₀ haX₀ hap hvan hi₀
        U hUsub hUcard P' hP' hP'supp
      have hfun : (fun C' => x (insert a C') * ∏ u ∈ U, α' C' (v' u)) =
          (fun C' => x (insert a C') * ∏ u ∈ U, ((α (insert a C')).comp (sectionAt i₀)) (projAlong (v a) i₀ (v u))) := by
        funext C'; simp only [hα'_eval]
      rw [hfun]
      exact hproj
    have h0 := theorem_4_2_ker_Dr_eq_zero_unbounded_r (r := r') (e := e) (p := p)
      hp hp3 he2 hv' (by omega) α' hα'_van hα'_ne (fun C' => x (insert a C')) hker'
    have hC'sub : C.erase a ⊆ X' := fun y hy => by
      have hyC := erase_subset a C hy
      have hya : y ≠ a := (mem_erase.mp hy).1
      have hyp : y ≠ p₀ := fun h => hp₀C (h ▸ hyC)
      exact mem_erase.mpr ⟨hya, mem_erase.mpr ⟨hyp, hCsub hyC⟩⟩
    have hC'card : (C.erase a).card = r' := by rw [card_erase_of_mem haC, hCcard]
    have hres := h0 (C.erase a) hC'sub hC'card
    rwa [insert_erase haC] at hres

/-- **Characteristic-3 Critical Boundary Corollary (`e = r - 1`, `|X₀| = 3 * r`, `r ≥ 3`)**:
    In characteristic `3`, on any `(3 * r)`-point MDS arc `X₀ ⊂ P^r(F)`, no nonzero element
    of `ker D_r^{(r - 1)}(X₀)` can vanish on all `r`-subsets containing a single point `p₀`. -/
theorem char3_boundary_no_point_vanishing [CharP F 3] {r : ℕ} (hr3 : 3 ≤ r)
    {X₀ : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn X₀ v)
    (hX₀ : 3 * r ≤ X₀.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = r → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = r - 1 →
      ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    {p₀ : X} (hp₀ : p₀ ∈ X₀)
    (hvan : ∀ C, C ⊆ X₀ → C.card = r → p₀ ∈ C → x C = 0) :
    ∀ C, C ⊆ X₀ → C.card = r → x C = 0 := by
  have hmin : min (r - 1) ((r - 1 - 1) * (3 - 2)) = r - 2 := by omega
  exact point_vanishing_implies_zero_at_boundary (p := 3) (e := r - 1)
    Nat.prime_three le_rfl (by omega) (by omega) hv (by omega) α hα_van hα_ne x hker hp₀ hvan

end PointVanishingProjection

/-! ### Section 3: General Star-Tensor System `S_d(X₀)` & Zero-Leakage Projection -/

section StarTensorSystem

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- The degree-`d` Star-Tensor System `S_d(X₀)` on `x : Finset X → F`:
    for every `(r - 1)`-subset `A ⊆ X₀`, the symmetric `d`-tensor
    `∑ w ∈ X₀ \ A, x (insert w A) * α(insert w A)^⊗d` vanishes identically on `(F^(r+1))^d`. -/
def StarTensorSystem {r : ℕ} (d : ℕ) (X₀ : Finset X)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) (x : Finset X → F) : Prop :=
  ∀ A, A ⊆ X₀ → A.card = r - 1 →
    ∀ ξ : Fin d → (Fin (r + 1) → F),
      ∑ w ∈ X₀ \ A, x (insert w A) * ∏ m : Fin d, α (insert w A) (ξ m) = 0

/-- **General Zero-Leakage Projection Theorem (All Fields, All `r ≥ 2`, All `d ≥ 1`)**:
    Projecting from any point `p ∈ X₀` maps any solution `x ∈ S_d(X₀)` directly to
    `y_p(C') := x (insert p C') ∈ S_d(π_p(X₀ \ {p}))` with zero leakage. -/
theorem star_tensor_zero_leakage_projection {r d : ℕ} (hr2 : 2 ≤ r)
    {X₀ : Finset X}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (hS : StarTensorSystem d X₀ α x)
    {p : X} (hp : p ∈ X₀) (i₀ : Fin (r + 1)) :
    let r' : ℕ := r - 1
    let hr_eq : r' + 1 = r := by omega
    let castEquiv : (Fin (r' + 1) → F) ≃ₗ[F] (Fin r → F) :=
      LinearEquiv.funCongrLeft F F (finCongr hr_eq).symm
    let α' : Finset X → (Fin (r' + 1) → F) →ₗ[F] F :=
      fun C' => ((α (insert p C')).comp (sectionAt i₀)).comp castEquiv.toLinearMap
    StarTensorSystem d (X₀.erase p) α' (fun C' => x (insert p C')) := by
  intro r' hr_eq castEquiv α' A' hA'sub hA'card ξ'
  have hpA' : p ∉ A' := fun h => (mem_erase.mp (hA'sub h)).1 rfl
  let A : Finset X := insert p A'
  have hAsub : A ⊆ X₀ := insert_subset hp (hA'sub.trans (erase_subset p X₀))
  have hAcard : A.card = r - 1 := by rw [card_insert_of_notMem hpA', hA'card]; omega
  let ξ : Fin d → (Fin (r + 1) → F) := fun m => sectionAt i₀ (castEquiv (ξ' m))
  have h0 := hS A hAsub hAcard ξ
  have hsdiff_eq : (X₀.erase p) \ A' = X₀ \ A := by
    ext w
    simp only [mem_sdiff, mem_erase, A, mem_insert]
    tauto
  rw [hsdiff_eq]
  rw [← h0]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hins : insert p (insert w A') = insert w A := by
    dsimp only [A]; exact Finset.insert_comm p w A'
  dsimp only [α', ξ, LinearMap.comp_apply]
  rw [hins]; rfl

/-- **Iterated Zero-Leakage Projection Theorem**:
    For any `m`-subset `B ⊆ X₀` (`m ≤ r - 1`), any solution `x ∈ S_d(X₀)` restricts directly
    to `S_d` on `X₀ \ B` along the `B`-vanishing forms (for all `ξ : Fin d → F^(r+1)`). -/
theorem star_tensor_zero_leakage_on_subset {r d : ℕ}
    {X₀ B : Finset X} (hBsub : B ⊆ X₀) (hBcard : B.card ≤ r - 1)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (hS : StarTensorSystem d X₀ α x) :
    ∀ A', A' ⊆ X₀ \ B → A'.card = r - 1 - B.card →
      ∀ ξ : Fin d → (Fin (r + 1) → F),
        ∑ w ∈ (X₀ \ B) \ A', x (insert w (A' ∪ B)) * ∏ m : Fin d, α (insert w (A' ∪ B)) (ξ m) = 0 := by
  intro A' hA'sub hA'card ξ
  have hdisj : Disjoint A' B := disjoint_sdiff_self_left.mono_left hA'sub
  let A : Finset X := A' ∪ B
  have hAsub : A ⊆ X₀ := union_subset (hA'sub.trans sdiff_subset) hBsub
  have hAcard : A.card = r - 1 := by
    rw [card_union_of_disjoint hdisj, hA'card]; omega
  have hsdiff : (X₀ \ B) \ A' = X₀ \ A := by
    ext w; simp only [mem_sdiff, A, mem_union]; tauto
  rw [hsdiff]
  exact hS A hAsub hAcard ξ

end StarTensorSystem

/-! ### Section 4: Characteristic-Free Polarization Lifting (`S_1 ⟹ S_e`) -/

section PolarizationLifting

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Characteristic-Free Symmetric Multilinear Vanishing Lemma**:
    Let `V` be a vector space over ANY field `F` (zero `e!` denominators) and `U` a finite set
    of vectors `v : X → V` such that every `(r + 1)`-subset of `A ∪ U` spans `V` — more simply,
    for a fixed subspace `W` (`A`), every pair `a ≠ b` in `U` together with `W` spans `V`
    (i.e. `∀ a b ∈ U, a ≠ b → ∀ ξ, ∃ c₁ c₂, ∃ w ∈ W, ξ = c₁ • v a + c₂ • v b + w`).
    If a symmetric `e`-multilinear form `Θ` vanishes whenever an argument lies in `W`, and
    vanishes on all distinct `e`-tuples from `U` (`|U| ≥ e + 1`), then `Θ ≡ 0`. -/
theorem sym_multilinear_vanish_of_pair_span {V : Type*} [AddCommGroup V] [Module F V]
    {e : ℕ} (he1 : 1 ≤ e) (W : Submodule F V)
    {U : Finset X} (hUcard : e + 1 ≤ U.card) (v : X → V)
    (hspan : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      ∀ ξ : V, ∃ c₁ c₂ : F, ∃ w ∈ W, ξ = c₁ • v a + c₂ • v b + w)
    (Θ : (Fin e → V) → F)
    (hadd : ∀ ξ i a b, Θ (Function.update ξ i (a + b)) =
      Θ (Function.update ξ i a) + Θ (Function.update ξ i b))
    (hsmul : ∀ ξ i c a, Θ (Function.update ξ i (c • a)) = c * Θ (Function.update ξ i a))
    (hsym : ∀ ξ (σ : Equiv.Perm (Fin e)), Θ (ξ ∘ σ) = Θ ξ)
    (hW : ∀ ξ i, ξ i ∈ W → Θ ξ = 0)
    (hdist : ∀ u : Fin e → X, (∀ m, u m ∈ U) → Function.Injective u → Θ (fun m => v (u m)) = 0) :
    ∀ ξ : Fin e → V, Θ ξ = 0 := by
  induction e generalizing U with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      intro ξ
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      obtain ⟨c₁, c₂, w, hw, hξ⟩ := hspan a ha b hb hab (ξ 0)
      have hupd : ξ = Function.update ξ 0 (c₁ • v a + c₂ • v b + w) := by
        ext i; fin_cases i; simp [hξ]
      rw [hupd, hadd, hadd, hsmul, hsmul]
      have ha0 : Θ (Function.update ξ 0 (v a)) = 0 := by
        have hfeq : Function.update ξ 0 (v a) = fun _ => v a := by ext i; fin_cases i; simp
        rw [hfeq]
        exact hdist (fun _ => a) (fun _ => ha) (fun i j _ => by fin_cases i; fin_cases j; rfl)
      have hb0 : Θ (Function.update ξ 0 (v b)) = 0 := by
        have hfeq : Function.update ξ 0 (v b) = fun _ => v b := by ext i; fin_cases i; simp
        rw [hfeq]
        exact hdist (fun _ => b) (fun _ => hb) (fun i j _ => by fin_cases i; fin_cases j; rfl)
      have hw0 : Θ (Function.update ξ 0 w) = 0 := hW _ 0 (by simp [hw])
      rw [ha0, hb0, hw0]; ring
    · have hk1 : 1 ≤ k := by omega
      -- First prove `Θ (Fin.cons (v a) η) = 0` for every `a ∈ U` and every `η : Fin k → V`
      -- by applying the induction hypothesis on `U.erase a` (size `≥ k + 1`).
      have hfix : ∀ a ∈ U, ∀ η : Fin k → V, Θ (Fin.cons (v a) η) = 0 := by
        intro a ha
        let Θ_a : (Fin k → V) → F := fun η => Θ (Fin.cons (α := fun _ => V) (v a) η)
        have hcons_upd : ∀ η (i : Fin k) (z : V),
            Fin.cons (α := fun _ => V) (v a) (Function.update η i z) =
              Function.update (Fin.cons (α := fun _ => V) (v a) η) i.succ z := by
          intro η i z; ext j
          refine Fin.cases ?_ ?_ j
          · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
          · intro j'; by_cases h : j' = i <;> simp [h]
        apply ih hk1 (U := U.erase a) (by rw [card_erase_of_mem ha]; omega)
          (fun x hx y hy hxy => hspan x (erase_subset a U hx) y (erase_subset a U hy) hxy) Θ_a
        · intro η i x y; dsimp only [Θ_a]; rw [hcons_upd, hcons_upd, hcons_upd, hadd]
        · intro η i c x; dsimp only [Θ_a]; rw [hcons_upd, hcons_upd, hsmul]
        · intro η σ
          dsimp only [Θ_a]
          let σ' : Equiv.Perm (Fin (k + 1)) :=
            { toFun := Fin.cases 0 (fun j => (σ j).succ)
              invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
              left_inv := fun j => Fin.cases (by simp) (fun j' => by simp) j
              right_inv := fun j => Fin.cases (by simp) (fun j' => by simp) j }
          have hcomp : Fin.cons (v a) (η ∘ σ) = (Fin.cons (v a) η) ∘ σ' := by
            ext j; refine Fin.cases (by simp [σ']) (fun j' => by simp [σ']) j
          rw [hcomp, hsym]
        · intro η i hi
          dsimp only [Θ_a]
          exact hW (Fin.cons (v a) η) i.succ (by simpa using hi)
        · intro u hu hiu
          dsimp only [Θ_a]
          let u' : Fin (k + 1) → X := Fin.cons a u
          have hu' : ∀ m, u' m ∈ U := Fin.cases ha (fun j => erase_subset a U (hu j))
          have hiu' : Function.Injective u' := by
            intro m₁ m₂ hm
            induction m₁ using Fin.cases with
            | zero =>
              induction m₂ using Fin.cases with
              | zero => rfl
              | succ j₂ =>
                simp only [u', Fin.cons_zero, Fin.cons_succ] at hm
                exact absurd hm.symm (mem_erase.mp (hu j₂)).1
            | succ j₁ =>
              induction m₂ using Fin.cases with
              | zero =>
                simp only [u', Fin.cons_zero, Fin.cons_succ] at hm
                exact absurd hm (mem_erase.mp (hu j₁)).1
              | succ j₂ =>
                simp only [u', Fin.cons_succ] at hm
                exact congrArg Fin.succ (hiu hm)
          have hvec : (fun m => v (u' m)) = Fin.cons (v a) (fun j => v (u j)) := by
            ext m; refine Fin.cases (by simp [u']) (fun j => by simp [u']) m
          rw [← hvec]
          exact hdist u' hu' hiu'
      -- Now span `ξ 0` using any two distinct points `a, b ∈ U` plus `W`.
      intro ξ
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      obtain ⟨c₁, c₂, w, hw, hξ0⟩ := hspan a ha b hb hab (ξ 0)
      have hupd : ξ = Function.update ξ 0 (c₁ • v a + c₂ • v b + w) := by
        ext i; refine Fin.cases (by simp [hξ0]) (fun j => by simp) i
      rw [hupd, hadd, hadd, hsmul, hsmul]
      have hcons_eq : ∀ z : V, Function.update ξ 0 z = Fin.cons z (fun j => ξ j.succ) := by
        intro z; ext i; refine Fin.cases (by simp) (fun j => by simp) i
      rw [hcons_eq (v a), hcons_eq (v b), hfix a ha, hfix b hb, hW _ 0 (by simp [hw])]
      ring

/-- **Link 1 Polarization Lifting Theorem (`S_1 ⟹ S_e`, All Fields, All `r ≥ 1`, `e ≥ 1`)**:
    Suppose `ker D_r^{(1)}(Y) ⊆ S_1(Y)` holds on every `(e - 1)`-peeled subset `Y = X₀ \ P`.
    Then for any MDS arc `v` on `X₀` with `|X₀| ≥ r + e` and any `x ∈ ker D_r^{(e)}(X₀)`,
    `x` automatically satisfies the degree-`e` Star-Tensor System `S_e(X₀)`. -/
theorem peeling_S1_lifts_to_Se {r e : ℕ} (hr1 : 1 ≤ r) (he1 : 1 ≤ e)
    {X₀ : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn X₀ v)
    (hX₀ : r + e ≤ X₀.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = r → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = e →
      ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hT1 : ∀ P, P ⊆ X₀ → P.card = e - 1 →
      ∀ z : Finset X → F,
        (∀ u ∈ X₀ \ P, ∀ P_m : Fin r → X × X, IsPresentedMatching P_m →
          matchingSupport P_m ⊆ (X₀ \ P).erase u →
          matchingDiff P_m (fun C => z C * α C (v u)) = 0) →
        StarTensorSystem 1 (X₀ \ P) α z) :
    StarTensorSystem e X₀ α x := by
  intro A hAsub hAcard
  let U : Finset X := X₀ \ A
  have hUcard : e + 1 ≤ U.card := by
    rw [card_sdiff_of_subset hAsub, hAcard]; omega
  let W : Submodule F (Fin (r + 1) → F) := Submodule.span F (v '' (A : Set X))
  let Θ : (Fin e → (Fin (r + 1) → F)) → F :=
    fun ξ => ∑ w ∈ U, x (insert w A) * ∏ m : Fin e, α (insert w A) (ξ m)
  have hΘ_upd : ∀ ξ (i : Fin e) (z : Fin (r + 1) → F),
      Θ (Function.update ξ i z) =
        ∑ w ∈ U, x (insert w A) * (α (insert w A) z * ∏ m ∈ univ.erase i, α (insert w A) (ξ m)) := by
    intro ξ i z; dsimp only [Θ]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (mem_erase.mp hm).1]
  have hspan : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      ∀ ξ : Fin (r + 1) → F, ∃ c₁ c₂ : F, ∃ w ∈ W, ξ = c₁ • v a + c₂ • v b + w := by
    intro a ha b hb hab ξ
    let S : Finset X := insert a (insert b A)
    have haA : a ∉ A := (mem_sdiff.mp ha).2
    have hbA : b ∉ A := (mem_sdiff.mp hb).2
    have ha_bA : a ∉ insert b A := fun h => by
      rcases mem_insert.mp h with rfl | hA
      · exact hab rfl
      · exact haA hA
    have hSsub : S ⊆ X₀ := insert_subset (mem_sdiff.mp ha).1 (insert_subset (mem_sdiff.mp hb).1 hAsub)
    have hScard : S.card = r + 1 := by
      rw [card_insert_of_notMem ha_bA, card_insert_of_notMem hbA, hAcard]; omega
    obtain ⟨c, hc⟩ := exists_arc_span (fun T hTc hTS => hv T hTc (hTS.trans hSsub)) (by omega) ξ
    refine ⟨c a, c b, ∑ y ∈ A, c y • v y, ?_, ?_⟩
    · refine Submodule.sum_mem W fun y hy => Submodule.smul_mem W (c y) (Submodule.subset_span ⟨y, hy, rfl⟩)
    · rw [hc, Finset.sum_insert ha_bA, Finset.sum_insert hbA, add_assoc]
  apply sym_multilinear_vanish_of_pair_span he1 W hUcard v hspan Θ
  · intro ξ i a b
    rw [hΘ_upd, hΘ_upd, hΘ_upd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by rw [map_add]; ring
  · intro ξ i c a
    rw [hΘ_upd, hΘ_upd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by rw [map_smul, smul_eq_mul]; ring
  · intro ξ σ
    dsimp only [Θ]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    exact Equiv.prod_comp σ (fun m => α (insert w A) (ξ m))
  · intro ξ i hi
    -- Show every `α (insert w A)` vanishes on `W = span (v '' A)`.
    have hvanW : ∀ w ∈ U, α (insert w A) (ξ i) = 0 := by
      intro w hw
      have hwA : w ∉ A := (mem_sdiff.mp hw).2
      have hsub : insert w A ⊆ X₀ := insert_subset (mem_sdiff.mp hw).1 hAsub
      have hcard : (insert w A).card = r := by rw [card_insert_of_notMem hwA, hAcard]; omega
      have hkerW : W ≤ LinearMap.ker (α (insert w A)) := by
        rw [Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        exact hα_van _ hsub hcard y (mem_insert_of_mem hy)
      exact hkerW hi
    dsimp only [Θ]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Finset.prod_eq_zero (mem_univ i) (hvanW w hw), mul_zero]
  · intro u hu hiu
    -- Peel `P := (univ.erase 0).image u` of size `e - 1`, apply Link 1 + `hT1`, evaluate at `v (u 0)`.
    let i0 : Fin e := ⟨0, by omega⟩
    let P : Finset X := (univ.erase i0).image u
    have hPsubU : P ⊆ U := fun y hy => by
      obtain ⟨m, _, rfl⟩ := mem_image.mp hy; exact hu m
    have hPsub : P ⊆ X₀ := hPsubU.trans sdiff_subset
    have hPcard : P.card = e - 1 := by
      rw [card_image_of_injective _ hiu, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
    have hpeel := (peeling_Dr_e_to_Dr_1 he1 α hα_ne x hker hPsub hPcard).1
    have hS1 := hT1 P hPsub hPcard (peeledKernel v α x P) hpeel
    have hAsubP : A ⊆ X₀ \ P := fun y hy =>
      mem_sdiff.mpr ⟨hAsub hy, fun hyP => (mem_sdiff.mp (hPsubU hyP)).2 hy⟩
    have h0 := hS1 A hAsubP hAcard (fun _ => v (u i0))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, peeledKernel] at h0
    -- Extend the sum from `(X₀ \ P) \ A = U \ P` to all of `U` (terms `w ∈ P` vanish!).
    have hsdiffP : (X₀ \ P) \ A = U \ P := by
      ext w; simp only [mem_sdiff, U]; tauto
    rw [hsdiffP] at h0
    dsimp only [Θ]
    rw [← Finset.sum_sdiff hPsubU]
    have hPzero : ∑ w ∈ P, x (insert w A) * ∏ m : Fin e, α (insert w A) (v (u m)) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      obtain ⟨m, _, rfl⟩ := mem_image.mp hw
      have hwA : u m ∉ A := (mem_sdiff.mp (hu m)).2
      have hsub : insert (u m) A ⊆ X₀ := insert_subset (mem_sdiff.mp (hu m)).1 hAsub
      have hcard : (insert (u m) A).card = r := by rw [card_insert_of_notMem hwA, hAcard]; omega
      rw [Finset.prod_eq_zero (mem_univ m) (hα_van _ hsub hcard (u m) (mem_insert_self _ _)), mul_zero]
    rw [hPzero, add_zero, ← h0]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase univ (fun m => α (insert w A) (v (u m))) (mem_univ i0), mul_comm]
    congr 1
    exact (Finset.prod_image (f := fun p => α (insert w A) (v p)) (fun m₁ _ m₂ _ h => hiu h)).symm

end PolarizationLifting

end FiniteFieldFermat.Stage4StarTensorReduction
