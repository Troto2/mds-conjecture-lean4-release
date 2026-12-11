import FiniteFieldFermat.ExteriorMatchingDescent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Arc Support Repair, Quotient Projection, and the Exterior Lifting Complex

Module 3 of the pure-kernel formalization of linear-in-`q` extension-field MDS bounds
(Section 3 of Fan 2026):

1. **Arcs and Basis-Change Transport**: `IsArc`, column-matrix equivalence `extEquiv`,
   and quotient projection `Q = P * A⁻¹ : F^{D+1} → F^D` with explicit right inverse
   `R = A * Pᵀ` and exact support correspondence
   `extMap Q ω ∈ extSupport w̄ I ↔ ω ∈ extSupport w (insert x I)`.
2. **Arc-Level Support Repair & Lemma 2.6** (by induction on `|Y| - D`):
   - `support_repair_upOp_arc` (Lemma 3.3(1) / Lemma 2.5(1))
   - `support_repair_incOp_arc` (Lemma 3.3(2) / Lemma 2.5(2))
   - `supported_lower_decomp_arc` (Lemma 2.6)
3. **Alternating Exterior Complex `C_e(μ, b)`**, boundary `extBdry` (`∂² = 0`, `∂ E = E ∂`,
   exactness on arcs for `μ + b ≤ D`), **Lemma 3.2 (Exterior Lifting)**, **Lemma 3.3**,
   and **Theorem 3.4 (Local Matching Theorem)**.
-/

namespace FiniteFieldFermat.ExteriorLiftingComplex

open Finset BigOperators FiniteFieldFermat.InclusionBallot FiniteFieldFermat.ExteriorMatchingDescent

/-! ### Part 1: Arcs, Basis-Change Transport, and Quotient Projection -/

section ArcsAndQuotients

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- Column matrix of a `D`-subset `S ⊆ X` under `w : X → (Fin D → F)`. -/
def arcCols {D : ℕ} (w : X → (Fin D → F)) (S : Finset X) (hS : S.card = D) :
    Matrix (Fin D) (Fin D) F :=
  Matrix.of fun r c => w (S.orderEmbOfFin hS c) r

/-- An arc on `Y ⊆ X` in `F^D`: every `D`-subset of `Y` forms a basis of `F^D`. -/
def IsArcOn {D : ℕ} (Y : Finset X) (w : X → (Fin D → F)) : Prop :=
  ∀ (S : Finset X) (hS : S.card = D), S ⊆ Y → IsUnit (arcCols w S hS).det

lemma arcCols_mulVec_stdBasis {D : ℕ} (w : X → (Fin D → F)) (S : Finset X) (hS : S.card = D)
    (c : Fin D) :
    (arcCols w S hS).mulVec (stdBasis D F c) = w (S.orderEmbOfFin hS c) := by
  ext r
  simp only [arcCols, Matrix.mulVec, dotProduct, stdBasis, Matrix.of_apply]
  rw [sum_eq_single c (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => absurd (mem_univ c) h)]
  simp [Pi.single_eq_same]

/-- Exact transport of `extSupport` along an invertible matrix `A` (`A * B = 1`, `B * A = 1`). -/
lemma mem_extSupport_map_iff {D e : ℕ} {A B : Matrix (Fin D) (Fin D) F}
    (hAB : A * B = 1) (hBA : B * A = 1) (w : X → (Fin D → F)) (I : Finset X)
    (ω : ExtPower D (e + 1) F) :
    extMap A ω ∈ extSupport (fun i => A.mulVec (w i)) I ↔ ω ∈ extSupport w I := by
  constructor
  · intro h
    have h1 := extSupport_map_extMap B (fun i => A.mulVec (w i)) I (Submodule.mem_map_of_mem h)
    have h2 : extMap B (extMap A ω) = ω := by
      have := congrArg (fun f => f ω) (extMap_mul B A)
      rw [hBA, extMap_one] at this; exact this.symm
    have h3 : (fun i => B.mulVec (A.mulVec (w i))) = w := by
      funext i; rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    rw [h2, h3] at h1; exact h1
  · intro h
    exact extSupport_map_extMap A w I (Submodule.mem_map_of_mem h)

/-- Transport of `extSupport` from `stdBasis D F` to a `D`-subset `S` of an arc. -/
lemma extSupport_arcCols_iff {D e : ℕ} (w : X → (Fin D → F)) (S : Finset X) (hS : S.card = D)
    (hdet : IsUnit (arcCols w S hS).det) (I : Finset (Fin D)) (ω : ExtPower D (e + 1) F) :
    ω ∈ extSupport w (I.image (S.orderEmbOfFin hS)) ↔
      extMap (arcCols w S hS)⁻¹ ω ∈ extSupport (stdBasis D F) I := by
  let A := arcCols w S hS
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hmap : extMap A (extMap A⁻¹ ω) = ω := by
    have := congrArg (fun f => f ω) (extMap_mul A A⁻¹)
    rw [hAB, extMap_one] at this; exact this.symm
  have hsupp_eq : extSupport (e := e) w (I.image (S.orderEmbOfFin hS)) =
      extSupport (e := e) (fun c : Fin D => A.mulVec (stdBasis D F c)) I := by
    unfold extSupport
    apply le_antisymm
    · refine iSup₂_le fun x hx => ?_
      obtain ⟨c, hcI, rfl⟩ := mem_image.mp hx
      rw [← arcCols_mulVec_stdBasis w S hS c]
      exact le_iSup₂ (f := fun c (_ : c ∈ I) => LinearMap.range (wedgeVecLin (e := e) (A.mulVec (stdBasis D F c)))) c hcI
    · refine iSup₂_le fun c hcI => ?_
      dsimp only [A]; rw [arcCols_mulVec_stdBasis w S hS c]
      exact le_iSup₂ (f := fun x (_ : x ∈ I.image (S.orderEmbOfFin hS)) => LinearMap.range (wedgeVecLin (e := e) (w x)))
        (S.orderEmbOfFin hS c) (mem_image_of_mem _ hcI)
  rw [hsupp_eq]; conv_lhs => rw [← hmap]
  exact mem_extSupport_map_iff hAB hBA (stdBasis D F) I (extMap A⁻¹ ω)

/-- Drop-last-coordinate projection `P : Matrix (Fin D) (Fin (D + 1)) F`. -/
def dropLastMat (D : ℕ) (F : Type*) [Field F] : Matrix (Fin D) (Fin (D + 1)) F :=
  Matrix.of fun r c => if c = r.castSucc then 1 else 0

/-- Inclusion `Pᵀ : Matrix (Fin (D + 1)) (Fin D) F` into the first `D` coordinates. -/
def liftFirstMat (D : ℕ) (F : Type*) [Field F] : Matrix (Fin (D + 1)) (Fin D) F :=
  Matrix.of fun r c => if r = c.castSucc then 1 else 0

lemma dropLastMat_mul_liftFirstMat (D : ℕ) :
    dropLastMat D F * liftFirstMat D F = (1 : Matrix (Fin D) (Fin D) F) := by
  ext r c
  simp only [dropLastMat, liftFirstMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [sum_eq_single r.castSucc (fun k _ hk => by simp [hk]) (fun h => absurd (mem_univ _) h)]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : r.castSucc ≠ c.castSucc := fun h => hrc (Fin.castSucc_injective D h)
    simp [hne, hrc]

lemma dropLastMat_mulVec_last (D : ℕ) :
    (dropLastMat D F).mulVec (stdBasis (D + 1) F (Fin.last D)) = 0 := by
  ext r
  simp only [dropLastMat, Matrix.mulVec, dotProduct, stdBasis, Matrix.of_apply, Pi.zero_apply]
  rw [sum_eq_single (Fin.last D) (fun c _ hc => by simp [Pi.single_eq_of_ne hc])
    (fun h => absurd (mem_univ _) h)]
  simp [Pi.single_eq_same, (Fin.castSucc_lt_last r).ne']

/-- Action of `extMap (dropLastMat D F)` on Plücker coordinates: restricts to subsets of `{0..D-1}`. -/
lemma extMap_dropLastMat_apply {D e : ℕ} (ω : ExtPower (D + 1) e F)
    (K' : {S : Finset (Fin D) // S.card = e}) :
    extMap (dropLastMat D F) ω K' =
      ω ⟨K'.1.image Fin.castSucc, by rw [card_image_of_injective _ (Fin.castSucc_injective D), K'.2]⟩ := by
  simp only [extMap, LinearMap.coe_mk, AddHom.coe_mk]
  let K0 : {S : Finset (Fin (D + 1)) // S.card = e} :=
    ⟨K'.1.image Fin.castSucc, by rw [card_image_of_injective _ (Fin.castSucc_injective D), K'.2]⟩
  rw [sum_eq_single K0]
  · -- Show `(extSubmatrix (dropLastMat D F) K' K0).det = 1` (it is the identity matrix!)
    have hK0_emb : ∀ i : Fin e, K0.1.orderEmbOfFin K0.2 i = (K'.1.orderEmbOfFin K'.2 i).castSucc := by
      let g : Fin e ↪o Fin (D + 1) := (K'.1.orderEmbOfFin K'.2).trans
        ⟨⟨Fin.castSucc, Fin.castSucc_injective D⟩, by intro a b; exact Fin.castSucc_le_castSucc_iff⟩
      have heq : g = K0.1.orderEmbOfFin K0.2 :=
        orderEmbOfFin_unique' K0.2 fun i => mem_image_of_mem _ (orderEmbOfFin_mem K'.1 K'.2 i)
      intro i; exact (congrFun (congrArg (fun (e' : Fin e ↪o Fin (D + 1)) => (e' : Fin e → Fin (D + 1))) heq) i).symm
    have hmat : extSubmatrix (dropLastMat D F) K' K0 = (1 : Matrix (Fin e) (Fin e) F) := by
      ext r c
      simp only [extSubmatrix, Matrix.submatrix_apply, dropLastMat, Matrix.of_apply,
        Matrix.one_apply, hK0_emb]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (K'.1.orderEmbOfFin K'.2 c).castSucc ≠ (K'.1.orderEmbOfFin K'.2 r).castSucc :=
          fun h => hrc ((K'.1.orderEmbOfFin K'.2).injective (Fin.castSucc_injective D h)).symm
        simp [hne, hrc]
    rw [hmat, Matrix.det_one, one_mul]
  · intro K _ hne
    -- Since `K ≠ K0`, some `y ∈ K.1` is not in `K0.1`; the corresponding column of `extSubmatrix` is 0!
    have hex : ∃ c : Fin e, K.1.orderEmbOfFin K.2 c ∉ K0.1 := by
      by_contra hall; push Not at hall
      have hsub : K.1 ⊆ K0.1 := fun y hy => by
        have hmem : y ∈ (K.1 : Set (Fin (D + 1))) := hy
        rw [← range_orderEmbOfFin K.1 K.2] at hmem
        obtain ⟨c, rfl⟩ := hmem; exact hall c
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [K.2, K0.2])))
    obtain ⟨c, hc⟩ := hex
    have hcol0 : ∀ r : Fin e, extSubmatrix (dropLastMat D F) K' K r c = 0 := by
      intro r
      simp only [extSubmatrix, Matrix.submatrix_apply, dropLastMat, Matrix.of_apply]
      have hne' : K.1.orderEmbOfFin K.2 c ≠ (K'.1.orderEmbOfFin K'.2 r).castSucc := fun h =>
        hc (h ▸ mem_image_of_mem _ (orderEmbOfFin_mem K'.1 K'.2 r))
      simp [hne']
    have hdet0 : (extSubmatrix (dropLastMat D F) K' K).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero c hcol0
    rw [hdet0, zero_mul]
  · exact fun h => absurd (mem_univ K0) h

/-- Exact kernel of `extMap (dropLastMat D F)`: precisely `range (wedgeVecLin e_{last})`. -/
lemma ker_extMap_dropLastMat {D e : ℕ} (ω : ExtPower (D + 1) (e + 1) F) :
    extMap (dropLastMat D F) ω = 0 ↔ ω ∈ extSupport (stdBasis (D + 1) F) {Fin.last D} := by
  rw [mem_extSupport_stdBasis_iff]
  constructor
  · intro h0 K hdisj
    have hlast : Fin.last D ∉ K.1 := disjoint_right.mp hdisj (mem_singleton_self _)
    let K' : Finset (Fin D) := univ.filter fun r : Fin D => r.castSucc ∈ K.1
    have hK'_img : K'.image Fin.castSucc = K.1 := by
      ext y; simp only [K', mem_image, mem_filter, mem_univ, true_and]
      refine ⟨by rintro ⟨_, hy, rfl⟩; exact hy, fun hy => ?_⟩
      have hlt : y.1 < D := lt_of_le_of_ne (Nat.lt_succ_iff.mp y.2) (fun heq => hlast ((Fin.ext (by simpa using heq) : y = Fin.last D) ▸ hy))
      exact ⟨⟨y.1, hlt⟩, hy, rfl⟩
    have hK'_card : K'.card = e + 1 := by
      rw [← card_image_of_injective _ (Fin.castSucc_injective D), hK'_img, K.2]
    have h1 := congrFun h0 ⟨K', hK'_card⟩
    rw [extMap_dropLastMat_apply] at h1
    have hsub : (⟨K'.image Fin.castSucc, by rw [card_image_of_injective _ (Fin.castSucc_injective D), hK'_card]⟩ :
        {S : Finset (Fin (D + 1)) // S.card = e + 1}) = K := Subtype.ext hK'_img
    rwa [hsub] at h1
  · intro h0; ext K'
    rw [extMap_dropLastMat_apply, Pi.zero_apply]
    apply h0
    rw [disjoint_singleton_right]; intro hmem
    obtain ⟨r, _, hr⟩ := mem_image.mp hmem
    exact (Fin.castSucc_lt_last r).ne hr

/-- **Quotient Projection Theorem for an Arc**:
    Given an arc `w` on `Y ⊆ X` in `F^{D+1}` (`D + 1 < Y.card`) and any `x ∈ Y`,
    there exist matrices `Q : Matrix (Fin D) (Fin (D + 1)) F` and `R : Matrix (Fin (D + 1)) (Fin D) F`
    such that:
    1. `Q * R = 1` (so `extMap Q` is surjective with right inverse `extMap R`),
    2. `Q.mulVec (w x) = 0`,
    3. `w̄ y := Q.mulVec (w y)` is an arc on `Y.erase x` in `F^D`,
    4. `∀ I ⊆ Y.erase x, ∀ ω, extMap Q ω ∈ extSupport w̄ I ↔ ω ∈ extSupport w (insert x I)`. -/
theorem exists_arc_quotient_proj {D : ℕ} {Y : Finset X} {w : X → (Fin (D + 1) → F)}
    (hw : IsArcOn Y w) (hY : D + 1 ≤ Y.card) {x : X} (hx : x ∈ Y) :
    ∃ (Q : Matrix (Fin D) (Fin (D + 1)) F) (R : Matrix (Fin (D + 1)) (Fin D) F),
      Q * R = 1 ∧
      Q.mulVec (w x) = 0 ∧
      IsArcOn (Y.erase x) (fun y => Q.mulVec (w y)) ∧
      ∀ (e : ℕ) (I : Finset X) (ω : ExtPower (D + 1) (e + 1) F),
        (extMap Q ω ∈ extSupport (fun y => Q.mulVec (w y)) I ↔
          ω ∈ extSupport w (insert x I)) := by
  -- Pick a `D`-subset `B ⊆ Y.erase x`; then `insert x B` has size `D + 1`!
  have hcard_er : D ≤ (Y.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard_er
  have hxB : x ∉ B := fun h => (mem_erase.mp (hBsub h)).1 rfl
  let S0 := insert x B
  have hS0_card : S0.card = D + 1 := by rw [card_insert_of_notMem hxB, hBcard]
  have hS0_sub : S0 ⊆ Y := Finset.insert_subset hx (hBsub.trans (erase_subset x Y))
  -- Build invertible matrix `A` with columns `w (B[0]), ..., w (B[D-1]), w x`!
  let colIdx : Fin (D + 1) → X := fun c =>
    Fin.lastCases x (fun i => B.orderEmbOfFin hBcard i) c
  let A : Matrix (Fin (D + 1)) (Fin (D + 1)) F := Matrix.of fun r c => w (colIdx c) r
  -- `A` is a column permutation of `arcCols w S0 hS0_card`, hence `IsUnit A.det`!
  have hcolIdx_inj : Function.Injective colIdx := by
    intro a b
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) b
      simp only [colIdx, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd (h ▸ orderEmbOfFin_mem B hBcard j) hxB
    · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) b
      · simp only [colIdx, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd (h.symm ▸ orderEmbOfFin_mem B hBcard i) hxB
      · simp only [colIdx, Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc ((B.orderEmbOfFin hBcard).injective h)
  have hcolIdx_mem : ∀ c : Fin (D + 1), colIdx c ∈ S0 := fun c => by
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp only [colIdx, Fin.lastCases_last, S0]; exact mem_insert_self x B
    · simp only [colIdx, Fin.lastCases_castSucc, S0]; exact mem_insert_of_mem (orderEmbOfFin_mem B hBcard i)
  have hA_det : IsUnit A.det := by
    let f0 := S0.orderEmbOfFin hS0_card
    have hperm_ex : ∀ c : Fin (D + 1), ∃ k : Fin (D + 1), f0 k = colIdx c := fun c => by
      have hmem : colIdx c ∈ (S0 : Set X) := hcolIdx_mem c
      rw [← range_orderEmbOfFin S0 hS0_card] at hmem; exact hmem
    choose σ hσ using hperm_ex
    have hσ_inj : Function.Injective σ := fun a b h => hcolIdx_inj (by rw [← hσ a, ← hσ b, h])
    let eσ : Equiv.Perm (Fin (D + 1)) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    have hA_eq : A = (arcCols w S0 hS0_card).submatrix id eσ := by
      ext r c; simp only [A, arcCols, Matrix.submatrix_apply, id_eq, Matrix.of_apply, eσ,
        Equiv.ofBijective_apply, f0, hσ]
    rw [hA_eq, Matrix.det_permute']
    have hs : IsUnit ((Equiv.Perm.sign eσ : ℤ) : F) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign eσ) with h | h <;> simp [h]
    exact hs.mul (hw S0 hS0_card hS0_sub)
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
  have hA_last : A.mulVec (stdBasis (D + 1) F (Fin.last D)) = w x := by
    ext r; simp only [A, Matrix.mulVec, dotProduct, stdBasis, Matrix.of_apply]
    rw [sum_eq_single (Fin.last D) (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (fun h => absurd (mem_univ _) h)]
    simp [colIdx, Pi.single_eq_same]
  have hAinv_wx : A⁻¹.mulVec (w x) = stdBasis (D + 1) F (Fin.last D) := by
    rw [← hA_last, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
  let P := dropLastMat D F
  let Q := P * A⁻¹
  let R := A * liftFirstMat D F
  have hQR : Q * R = 1 := by
    calc Q * R = P * (A⁻¹ * A) * liftFirstMat D F := by simp only [Q, R, Matrix.mul_assoc]
      _ = P * liftFirstMat D F := by rw [hAinvA, Matrix.mul_one]
      _ = 1 := dropLastMat_mul_liftFirstMat D
  have hQwx : Q.mulVec (w x) = 0 := by
    rw [show Q = P * A⁻¹ from rfl, ← Matrix.mulVec_mulVec, hAinv_wx]
    exact dropLastMat_mulVec_last D
  -- Check `IsArcOn (Y.erase x) (fun y => Q.mulVec (w y))`
  have hQarc : IsArcOn (Y.erase x) (fun y => Q.mulVec (w y)) := by
    intro S hS hSsub
    have hxS : x ∉ S := fun h => (mem_erase.mp (hSsub h)).1 rfl
    let Sx := insert x S
    have hSx_card : Sx.card = D + 1 := by rw [card_insert_of_notMem hxS, hS]
    have hSx_sub : Sx ⊆ Y := Finset.insert_subset hx (hSsub.trans (erase_subset x Y))
    -- Build `(D+1) × (D+1)` matrix `M` with columns `A⁻¹ (w (S[i]))` and `A⁻¹ (w x) = e_{last}`!
    let M : Matrix (Fin (D + 1)) (Fin (D + 1)) F :=
      Matrix.of fun r c => Fin.lastCases (stdBasis (D + 1) F (Fin.last D) r)
        (fun j => (A⁻¹.mulVec (w (S.orderEmbOfFin hS j))) r) c
    -- Its top-left `D × D` submatrix is literally `arcCols (fun y => Q.mulVec (w y)) S hS`!
    have hM_last_col : ∀ r : Fin (D + 1), M r (Fin.last D) = if r = Fin.last D then 1 else 0 := by
      intro r; simp only [M, Matrix.of_apply, Fin.lastCases_last, stdBasis]
      by_cases hr : r = Fin.last D
      · subst hr; simp [Pi.single_eq_same]
      · simp [hr]
    have hM_sub : M.submatrix Fin.castSucc Fin.castSucc = arcCols (fun y => Q.mulVec (w y)) S hS := by
      ext r c
      simp only [M, arcCols, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_castSucc]
      rw [show Q.mulVec (w (S.orderEmbOfFin hS c)) = P.mulVec (A⁻¹.mulVec (w (S.orderEmbOfFin hS c))) from
        (Matrix.mulVec_mulVec _ P A⁻¹).symm]
      have hP_eval : ∀ v : Fin (D + 1) → F, P.mulVec v r = v r.castSucc := fun v => by
        simp only [P, dropLastMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [sum_eq_single r.castSucc (fun k _ hk => by rw [if_neg hk, zero_mul]) (fun h => absurd (mem_univ _) h)]
        simp
      rw [hP_eval]
    have hM_det : M.det = (arcCols (fun y => Q.mulVec (w y)) S hS).det := by
      rw [Matrix.det_succ_column M (Fin.last D)]
      rw [sum_eq_single (Fin.last D)]
      · rw [hM_last_col, if_pos rfl]
        have hpow : (-1 : F) ^ ((Fin.last D : ℕ) + (Fin.last D : ℕ)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hpow, mul_one, one_mul, ← hM_sub]; congr 1
        ext r c; simp [Fin.succAbove_last]
      · intro r _ hr; rw [hM_last_col, if_neg hr, mul_zero, zero_mul]
      · exact fun h => absurd (mem_univ _) h
    -- On the other hand, `M = A⁻¹ * W_Sx_perm`, so `IsUnit M.det`!
    let colS : Fin (D + 1) → X := fun c => Fin.lastCases x (fun i => S.orderEmbOfFin hS i) c
    have hM_prod : M = A⁻¹ * Matrix.of (fun r c => w (colS c) r) := by
      ext r c
      refine Fin.lastCases ?_ (fun j => ?_) c
      · simp only [M, colS, Matrix.mul_apply, Matrix.of_apply, Fin.lastCases_last]
        have := congrFun hAinv_wx r; simpa [Matrix.mulVec, dotProduct] using this.symm
      · simp only [M, colS, Matrix.mul_apply, Matrix.of_apply, Fin.lastCases_castSucc,
          Matrix.mulVec, dotProduct]
    have hW_det : IsUnit (Matrix.of (fun r c => w (colS c) r)).det := by
      have hcolS_inj : Function.Injective colS := by
        intro a b
        refine Fin.lastCases ?_ (fun i => ?_) a
        · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) b
          simp only [colS, Fin.lastCases_last, Fin.lastCases_castSucc] at h
          exact absurd (h ▸ orderEmbOfFin_mem S hS j) hxS
        · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) b
          · simp only [colS, Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact absurd (h.symm ▸ orderEmbOfFin_mem S hS i) hxS
          · simp only [colS, Fin.lastCases_castSucc] at h
            exact congrArg Fin.castSucc ((S.orderEmbOfFin hS).injective h)
      let fS := Sx.orderEmbOfFin hSx_card
      have hperm : ∀ c : Fin (D + 1), ∃ k : Fin (D + 1), fS k = colS c := fun c => by
        have hmem : colS c ∈ (Sx : Set X) := by
          refine Fin.lastCases ?_ (fun i => ?_) c
          · simp only [colS, Fin.lastCases_last, Sx]; exact mem_insert_self x S
          · simp only [colS, Fin.lastCases_castSucc, Sx]; exact mem_insert_of_mem (orderEmbOfFin_mem S hS i)
        rw [← range_orderEmbOfFin Sx hSx_card] at hmem; exact hmem
      choose τ hτ using hperm
      have hτ_inj : Function.Injective τ := fun a b h => hcolS_inj (by rw [← hτ a, ← hτ b, h])
      let eτ : Equiv.Perm (Fin (D + 1)) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
      have heq : Matrix.of (fun r c => w (colS c) r) = (arcCols w Sx hSx_card).submatrix id eτ := by
        ext r c; simp only [arcCols, Matrix.submatrix_apply, id_eq, Matrix.of_apply, eτ,
          Equiv.ofBijective_apply, fS, hτ]
      rw [heq, Matrix.det_permute']
      have hs : IsUnit ((Equiv.Perm.sign eτ : ℤ) : F) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign eτ) with h | h <;> simp [h]
      exact hs.mul (hw Sx hSx_card hSx_sub)
    rw [← hM_det, hM_prod, Matrix.det_mul]
    have hAinv_det : IsUnit A⁻¹.det := by
      have h1 : A⁻¹.det * A.det = 1 := by rw [← Matrix.det_mul, hAinvA, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
    exact hAinv_det.mul hW_det
  -- Support correspondence: `extMap Q ω ∈ extSupport w̄ I ↔ ω ∈ extSupport w (insert x I)`!
  refine ⟨Q, R, hQR, hQwx, hQarc, fun e I ω => ?_⟩
  constructor
  · intro hmem
    -- Lift via `extMap R`: `extMap Q (ω - extMap R (extMap Q ω)) = 0`!
    have hle : extSupport (e := e) (fun y => Q.mulVec (w y)) I ≤
          (extSupport (e := e) w (insert x I)).map (extMap Q) := by
        unfold extSupport
        refine iSup₂_le fun i hi => ?_
        rintro _ ⟨η, rfl⟩
        refine ⟨wedgeVec (w i) (extMap R η), ?_, ?_⟩
        · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (mem_insert_of_mem hi) ⟨extMap R η, rfl⟩)
        · simp only [wedgeVecLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [extMap_wedgeVec]
          have hQRη : extMap Q (extMap R η) = η := by
            have := congrArg (fun f => f η) (extMap_mul Q R)
            rw [hQR, extMap_one] at this; exact this.symm
          rw [hQRη]
    obtain ⟨ω₀, hω₀_supp, hω₀_eq⟩ := hle hmem
    have hdiff0 : extMap Q (ω - ω₀) = 0 := by rw [map_sub, hω₀_eq, sub_self]
    have hP0 : extMap P (extMap A⁻¹ (ω - ω₀)) = 0 := by
      have := congrArg (fun f => f (ω - ω₀)) (extMap_mul P A⁻¹)
      simpa [Q, hdiff0] using this.symm
    have hAinv_mem : extMap A⁻¹ (ω - ω₀) ∈ extSupport (stdBasis (D + 1) F) {Fin.last D} :=
      (ker_extMap_dropLastMat _).mp hP0
    have hdiff_mem : ω - ω₀ ∈ extSupport w {x} := by
      have h1 := extSupport_map_extMap A (stdBasis (D + 1) F) {Fin.last D} (Submodule.mem_map_of_mem hAinv_mem)
      have hmap : extMap A (extMap A⁻¹ (ω - ω₀)) = ω - ω₀ := by
        have := congrArg (fun f => f (ω - ω₀)) (extMap_mul A A⁻¹)
        rw [hAA, extMap_one] at this; exact this.symm
      rw [hmap] at h1
      have hsub : extSupport (e := e) (fun c => A.mulVec (stdBasis (D + 1) F c)) {Fin.last D} ≤
          extSupport (e := e) w {x} := by
        unfold extSupport; refine iSup₂_le fun c hc => ?_
        have hceq := mem_singleton.mp hc; subst hceq; dsimp only; rw [hA_last]
        exact le_iSup₂ (f := fun y (_ : y ∈ ({x} : Finset X)) => LinearMap.range (wedgeVecLin (e := e) (w y)))
          x (mem_singleton_self x)
      exact hsub h1
    have hdiff_ins : ω - ω₀ ∈ extSupport w (insert x I) := by
      have hsub : extSupport (e := e) w {x} ≤ extSupport (e := e) w (insert x I) := by
        unfold extSupport; refine iSup₂_le fun y hy => ?_
        rw [mem_singleton.mp hy]
        exact le_iSup₂ (f := fun y (_ : y ∈ insert x I) => LinearMap.range (wedgeVecLin (e := e) (w y)))
          x (mem_insert_self x I)
      exact hsub hdiff_mem
    have hadd := Submodule.add_mem _ hdiff_ins hω₀_supp
    simpa using hadd
  · intro hmem
    have h1 := extSupport_map_extMap Q w (insert x I) (Submodule.mem_map_of_mem hmem)
    have hle : extSupport (e := e) (fun y => Q.mulVec (w y)) (insert x I) ≤
        extSupport (e := e) (fun y => Q.mulVec (w y)) I := by
      unfold extSupport; refine iSup₂_le fun y hy => ?_
      rcases mem_insert.mp hy with rfl | hyI
      · rintro _ ⟨η, rfl⟩
        have h0 : wedgeVec (Q.mulVec (w y)) η = 0 := by
          rw [hQwx]; ext K; simp [wedgeVec]
        simp only [wedgeVecLin, LinearMap.coe_mk, AddHom.coe_mk, h0]
        exact Submodule.zero_mem _
      · exact le_iSup₂ (f := fun y (_ : y ∈ I) => LinearMap.range (wedgeVecLin (e := e) (Q.mulVec (w y)))) y hyI
    exact hle h1

end ArcsAndQuotients


/-! ### Part 2: Arc-Level Support Repair (Lemmas 2.5 / 3.3) and Lemma 2.6 -/

section ArcSupportRepair

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- Splitting `incOp b f (insert x J)` into subsets avoiding `x` and subsets containing `x`. -/
lemma incOp_insert_split {H : Type*} [AddCommGroup H] {b : ℕ} (hb : 1 ≤ b)
    (f : Finset X → H) {x : X} {J : Finset X} (hx : x ∉ J) :
    incOp b f (insert x J) = incOp b f J + incOp (b - 1) (fun I => f (insert x I)) J := by
  unfold incOp
  rw [← sum_filter_add_sum_filter_not ((insert x J).powersetCard b) (fun B => x ∉ B)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext B; simp only [mem_filter, mem_powersetCard, Finset.subset_insert_iff]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hxB⟩
      exact ⟨by simpa [Finset.erase_eq_of_notMem hxB] using hsub, hcard⟩
    · rintro ⟨hBJ, hcard⟩
      have hxB : x ∉ B := fun h => hx (hBJ h)
      exact ⟨⟨by simpa [Finset.erase_eq_of_notMem hxB] using hBJ, hcard⟩, hxB⟩
  · refine sum_bij (fun B _ => B.erase x)
      (fun B hB => by
        simp only [mem_filter, mem_powersetCard, not_not] at hB
        exact mem_powersetCard.mpr ⟨Finset.subset_insert_iff.mp hB.1.1, by rw [card_erase_of_mem hB.2, hB.1.2]⟩)
      (fun B₁ hB₁ B₂ hB₂ h => by
        have hx1 : x ∈ B₁ := by simpa using (mem_filter.mp hB₁).2
        have hx2 : x ∈ B₂ := by simpa using (mem_filter.mp hB₂).2
        rw [← insert_erase hx1, ← insert_erase hx2, h])
      (fun I hI => by
        obtain ⟨hIJ, hIc⟩ := mem_powersetCard.mp hI
        have hxI : x ∉ I := fun h => hx (hIJ h)
        refine ⟨insert x I, ?_, erase_insert hxI⟩
        simp only [mem_filter, mem_powersetCard, not_not, mem_insert_self, and_true]
        exact ⟨Finset.insert_subset_insert x hIJ, by rw [card_insert_of_notMem hxI, hIc]; omega⟩)
      (fun B hB => by
        have hxB : x ∈ B := by simpa using (mem_filter.mp hB).2
        rw [insert_erase hxB])

/-- In characteristic `p`, `upOp (a + 1) (incOp (a + 1 - p) q) J = 0` for `|J| = a + 1`, `p ≤ a + 1`. -/
lemma upOp_incOp_char_eq_zero {H : Type*} [AddCommGroup H] [Module F H]
    {p a : ℕ} [CharP F p] (hp : Nat.Prime p) (hpa : p ≤ a + 1)
    (q : Finset X → H) {J : Finset X} (hJ : J.card = a + 1) :
    upOp (a + 1) (incOp (a + 1 - p) q) J = 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  simp only [upOp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [incOp_comp (b := a) (c := a + 1 - p) (by omega) q J (by omega), hJ]
  have hch : ((a + 1) - (a + 1 - p)).choose (a - (a + 1 - p)) = p := by
    have h1 : (a + 1) - (a + 1 - p) = p := by omega
    have h2 : a - (a + 1 - p) = p - 1 := by omega
    rw [h1, h2, ← Nat.choose_symm (by omega), show p - (p - 1) = 1 by omega, Nat.choose_one_right]
  rw [hch, ← Nat.cast_smul_eq_nsmul F p, CharP.cast_eq_zero F p, zero_smul]

/-- In characteristic `p`, `incOp a (upOp a q) J = 0` for `|J| = a + p - 1`. -/
lemma incOp_upOp_char_eq_zero {H : Type*} [AddCommGroup H] [Module F H]
    {p a : ℕ} [CharP F p] (hp : Nat.Prime p)
    (q : Finset X → H) {J : Finset X} (hJ : J.card = a + p - 1) :
    incOp a (upOp a q) J = 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  by_cases ha0 : a = 0
  · subst ha0; simp [incOp, upOp]
  · have hup : upOp a q = incOp (a - 1) q := by funext S; simp [upOp, ha0]
    rw [hup, incOp_comp (b := a) (c := a - 1) (by omega) q J (by omega), hJ]
    have hch : ((a + p - 1) - (a - 1)).choose (a - (a - 1)) = p := by
      have h1 : (a + p - 1) - (a - 1) = p := by omega
      have h2 : a - (a - 1) = 1 := by omega
      rw [h1, h2, Nat.choose_one_right]
    rw [hch, ← Nat.cast_smul_eq_nsmul F p, CharP.cast_eq_zero F p, zero_smul]

lemma incOp_map_linear {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂] [Module F H₁] [Module F H₂]
    (L : H₁ →ₗ[F] H₂) (b : ℕ) (f : Finset X → H₁) (A : Finset X) :
    L (incOp b f A) = incOp b (fun S => L (f S)) A := by
  simp [incOp, map_sum]

lemma upOp_map_linear {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂] [Module F H₁] [Module F H₂]
    (L : H₁ →ₗ[F] H₂) (a : ℕ) (f : Finset X → H₁) (A : Finset X) :
    L (upOp a f A) = upOp a (fun S => L (f S)) A := by
  unfold upOp; split_ifs; exact map_zero L; exact incOp_map_linear L _ f A

/-- Base case `|Y| = D` of Support Repair for `upOp`: transports `support_repair_upOp_stdBasis` via `arcCols`. -/
private lemma support_repair_upOp_basis {D e a p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hD : 2 * a + e + 2 ≤ D) {Y : Finset X} (hY : Y.card = D)
    {w : X → (Fin D → F)} (hw : IsArcOn Y w)
    (c : Finset X → ExtPower D (e + 1) F)
    (hc : ∀ J, J ⊆ Y → J.card = a + 1 → upOp (a + 1) c J ∈ extSupport w J) :
    (a + 1 < p → ∀ I, I ⊆ Y → I.card = a → c I ∈ extSupport w I) ∧
    (p ≤ a + 1 → ∃ q : Finset X → ExtPower D (e + 1) F,
      ∀ I, I ⊆ Y → I.card = a → c I - incOp (a + 1 - p) q I ∈ extSupport w I) := by
  let A := arcCols w Y hY
  have hdet : IsUnit A.det := hw Y hY Subset.rfl
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  let fY := Y.orderEmbOfFin hY
  let c₀ : Finset (Fin D) → ExtPower D (e + 1) F := fun S => extMap A⁻¹ (c (S.image fY))
  have hc₀ : ∀ J : Finset (Fin D), J.card = a + 1 → upOp (a + 1) c₀ J ∈ extSupport (stdBasis D F) J := by
    intro J hJ
    have hJsub : J.image fY ⊆ Y := fun _ hz => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact orderEmbOfFin_mem Y hY i
    have hJcard : (J.image fY).card = a + 1 := by rw [card_image_of_injective _ fY.injective, hJ]
    have hup_eq : upOp (a + 1) c₀ J = extMap A⁻¹ (upOp (a + 1) c (J.image fY)) := by
      rw [upOp_map_linear]; simp only [upOp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, incOp]
      refine sum_bij (fun B _ => B.image fY)
        (fun B hB => by
          obtain ⟨hBJ, hBc⟩ := mem_powersetCard.mp hB
          exact mem_powersetCard.mpr ⟨image_subset_image hBJ, by rw [card_image_of_injective _ fY.injective, hBc]⟩)
        (fun _ _ _ _ h => image_injective fY.injective h)
        (fun B' hB' => by
          obtain ⟨hB'J, hB'c⟩ := mem_powersetCard.mp hB'
          have himg : (J.filter (fun i => fY i ∈ B')).image fY = B' := by
            ext z; simp only [mem_image, mem_filter]
            exact ⟨by rintro ⟨_, ⟨_, hi⟩, rfl⟩; exact hi,
              fun hz => by obtain ⟨i, hiJ, rfl⟩ := mem_image.mp (hB'J hz); exact ⟨i, ⟨hiJ, hz⟩, rfl⟩⟩
          exact ⟨J.filter (fun i => fY i ∈ B'), mem_powersetCard.mpr ⟨filter_subset _ _,
            by rw [← card_image_of_injective _ fY.injective, himg, hB'c]⟩, himg⟩)
        (fun _ _ => rfl)
    rw [hup_eq]
    exact (extSupport_arcCols_iff w Y hY hdet J _).mp (hc _ hJsub hJcard)
  have hbase := support_repair_upOp_stdBasis (F := F) hp hD c₀ hc₀
  have hpre : ∀ I : Finset X, I ⊆ Y → (univ.filter (fun i : Fin D => fY i ∈ I)).image fY = I := by
    intro I hIY; ext z; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hi, rfl⟩; exact hi, fun hz => ?_⟩
    have hmem : z ∈ (Y : Set X) := hIY hz
    rw [← range_orderEmbOfFin Y hY] at hmem; obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hz, rfl⟩
  constructor
  · intro hlt I hIY hI
    let I₀ := univ.filter fun i : Fin D => fY i ∈ I
    have hI₀_img : I₀.image fY = I := hpre I hIY
    have hI₀_card : I₀.card = a := by rw [← card_image_of_injective _ fY.injective, hI₀_img, hI]
    rw [← hI₀_img, extSupport_arcCols_iff w Y hY hdet]
    simpa [c₀, hI₀_img] using hbase.1 hlt I₀ hI₀_card
  · intro hge
    obtain ⟨q₀, hq₀⟩ := hbase.2 hge
    let q : Finset X → ExtPower D (e + 1) F := fun S =>
      extMap A (q₀ (univ.filter fun i : Fin D => fY i ∈ S))
    refine ⟨q, fun I hIY hI => ?_⟩
    let I₀ := univ.filter fun i : Fin D => fY i ∈ I
    have hI₀_img : I₀.image fY = I := hpre I hIY
    have hI₀_card : I₀.card = a := by rw [← card_image_of_injective _ fY.injective, hI₀_img, hI]
    rw [← hI₀_img, extSupport_arcCols_iff w Y hY hdet, map_sub, incOp_map_linear]
    have hq_pull : incOp (a + 1 - p) (fun S => extMap A⁻¹ (q S)) (I₀.image fY) =
        incOp (a + 1 - p) q₀ I₀ := by
      unfold incOp; symm
      refine sum_bij (fun B _ => B.image fY)
        (fun B hB => by
          obtain ⟨hBI, hBc⟩ := mem_powersetCard.mp hB
          exact mem_powersetCard.mpr ⟨image_subset_image hBI, by rw [card_image_of_injective _ fY.injective, hBc]⟩)
        (fun _ _ _ _ h => image_injective fY.injective h)
        (fun B' hB' => by
          obtain ⟨hB'I, hB'c⟩ := mem_powersetCard.mp hB'
          have himg : (I₀.filter (fun i => fY i ∈ B')).image fY = B' := by
            ext z; simp only [mem_image, mem_filter]
            exact ⟨by rintro ⟨_, ⟨_, hi⟩, rfl⟩; exact hi,
              fun hz => by obtain ⟨i, hiI, rfl⟩ := mem_image.mp (hB'I hz); exact ⟨i, ⟨hiI, hz⟩, rfl⟩⟩
          exact ⟨I₀.filter (fun i => fY i ∈ B'), mem_powersetCard.mpr ⟨filter_subset _ _,
            by rw [← card_image_of_injective _ fY.injective, himg, hB'c]⟩, himg⟩)
        (fun B _ => by
          dsimp only [q]
          have hflt : univ.filter (fun i : Fin D => fY i ∈ B.image fY) = B := by ext i; simp
          rw [hflt]
          have := congrArg (fun f => f (q₀ B)) (extMap_mul A⁻¹ A)
          rw [Matrix.nonsing_inv_mul A hdet, extMap_one] at this; exact this)
    rw [hq_pull]
    exact hq₀ I₀ hI₀_card

/-- **Arc-Level Support Repair for `upOp` (Lemma 2.5(1) / Lemma 3.3(1))**:
    Holds for ANY arc `w` on `Y ⊆ X` in `F^D` with `D ≤ |Y|` and `2 * a + e + 2 ≤ D`. -/
theorem support_repair_upOp_arc {p e : ℕ} [CharP F p] (hp : Nat.Prime p) :
    ∀ (M : ℕ) {D a : ℕ} {Y : Finset X} {w : X → (Fin D → F)},
      Y.card = M → D ≤ M → 2 * a + e + 2 ≤ D → IsArcOn Y w →
      ∀ (c : Finset X → ExtPower D (e + 1) F),
        (∀ J, J ⊆ Y → J.card = a + 1 → upOp (a + 1) c J ∈ extSupport w J) →
        (a + 1 < p → ∀ I, I ⊆ Y → I.card = a → c I ∈ extSupport w I) ∧
        (p ≤ a + 1 → ∃ q : Finset X → ExtPower D (e + 1) F,
          ∀ I, I ⊆ Y → I.card = a → c I - incOp (a + 1 - p) q I ∈ extSupport w I) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro D a Y w hYM hDM hD hw c hc
    by_cases hEq : M = D
    · exact support_repair_upOp_basis hp hD (hYM.trans hEq) hw c hc
    · -- `D < M`: pick `x ∈ Y`, let `Y' := Y.erase x` (`|Y'| = M - 1 < M`, `D ≤ |Y'|`)!
      have hDM_lt : D < M := lt_of_le_of_ne hDM (Ne.symm hEq)
      obtain ⟨x, hxY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      let Y' := Y.erase x
      have hY'_card : Y'.card = M - 1 := by rw [card_erase_of_mem hxY, hYM]
      have hw' : IsArcOn Y' w := fun S hS hsub => hw S hS (hsub.trans (erase_subset x Y))
      have hc' : ∀ J, J ⊆ Y' → J.card = a + 1 → upOp (a + 1) c J ∈ extSupport w J :=
        fun J hJ => hc J (hJ.trans (erase_subset x Y))
      -- Step 1: apply IH on `(Y', D, a)`!
      have hIH1 := ih (M - 1) (by omega) hY'_card (by omega) hD hw' c hc'
      -- Step 2: if `a = 0`, no `0`-subset contains `x`, so `I ⊆ Y ↔ I ⊆ Y'`!
      by_cases ha0 : a = 0
      · subst ha0
        have hp2 : 2 ≤ p := hp.two_le
        refine ⟨fun hlt I hIY hI => hIH1.1 hlt I (by rw [card_eq_zero.mp hI]; exact empty_subset Y') hI,
          fun hge => absurd hge (by omega)⟩
      · -- `a ≥ 1`, so `D = D' + 1`!
        obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
        obtain ⟨Q, R, hQR, hQwx, hQarc, hQsupp⟩ := exists_arc_quotient_proj hw (by omega) hxY
        let wBar : X → (Fin D' → F) := fun y => Q.mulVec (w y)
        constructor
        · intro hlt
          -- First repair on `Y'` gives `c I ∈ extSupport w I` for all `I ⊆ Y'` directly (since `a + 1 < p`)!
          have hc_Y' : ∀ I, I ⊆ Y' → I.card = a → c I ∈ extSupport w I := hIH1.1 hlt
          -- Now project `c_x I := extMap Q (c (insert x I))` to `(Y', D', a - 1)`!
          let cx : Finset X → ExtPower D' (e + 1) F := fun I => extMap Q (c (insert x I))
          have hcx : ∀ J, J ⊆ Y' → J.card = (a - 1) + 1 → upOp ((a - 1) + 1) cx J ∈ extSupport wBar J := by
            intro J hJ hJc
            have hxJ : x ∉ J := fun h => (mem_erase.mp (hJ h)).1 rfl
            have hJa : J.card = a := by omega
            have hJins_sub : insert x J ⊆ Y := Finset.insert_subset hxY (hJ.trans (erase_subset x Y))
            have hJins_c : (insert x J).card = a + 1 := by rw [card_insert_of_notMem hxJ, hJa]
            -- `upOp (a + 1) c (insert x J) = c J + incOp (a - 1) (fun I => c (insert x I)) J`
            have hsplit : upOp (a + 1) c (insert x J) =
                c J + incOp (a - 1) (fun I => c (insert x I)) J := by
              simp only [upOp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
              rw [incOp_insert_split (by omega) c hxJ, ← hJa, incOp_self]
            have hdiff_mem : incOp (a - 1) (fun I => c (insert x I)) J ∈ extSupport w (insert x J) := by
              have h1 := hc (insert x J) hJins_sub hJins_c
              have h2 : c J ∈ extSupport w (insert x J) := by
                have hle : extSupport (e := e) w J ≤ extSupport (e := e) w (insert x J) := by
                  unfold extSupport; exact iSup₂_le fun y hy =>
                    le_iSup₂ (f := fun y (_ : y ∈ insert x J) => LinearMap.range (wedgeVecLin (e := e) (w y)))
                      y (mem_insert_of_mem hy)
                exact hle (hc_Y' J hJ hJa)
              have h3 := Submodule.sub_mem _ h1 h2
              rwa [hsplit, add_sub_cancel_left] at h3
            have hQmem := (hQsupp e J _).mpr hdiff_mem
            rw [incOp_map_linear] at hQmem
            simpa [upOp, show (a - 1) + 1 ≠ 0 by omega, cx] using hQmem
          have hIH2 := ih (M - 1) (by omega) hY'_card (by omega) (by omega : 2 * (a - 1) + e + 2 ≤ D')
            hQarc cx hcx
          intro I hIY hI
          by_cases hxI : x ∈ I
          · have hIer_sub : I.erase x ⊆ Y' := Finset.erase_subset_erase x hIY
            have hIer_c : (I.erase x).card = a - 1 := by rw [card_erase_of_mem hxI, hI]
            have hmemQ : cx (I.erase x) ∈ extSupport wBar (I.erase x) :=
              hIH2.1 (by omega) (I.erase x) hIer_sub hIer_c
            have hmem := (hQsupp e (I.erase x) (c (insert x (I.erase x)))).mp hmemQ
            rwa [insert_erase hxI] at hmem
          · exact hc_Y' I (fun y hy => mem_erase.mpr ⟨fun h => hxI (h ▸ hy), hIY hy⟩) hI
        · intro hge
          -- First repair on `Y'` via `q₁` (zeroed on subsets containing `x`)!
          obtain ⟨q₁_raw, hq₁⟩ := hIH1.2 hge
          let q₁ : Finset X → ExtPower (D' + 1) (e + 1) F := fun S => if x ∉ S then q₁_raw S else 0
          let c₁ : Finset X → ExtPower (D' + 1) (e + 1) F := fun S => c S - incOp (a + 1 - p) q₁ S
          have hc₁_Y' : ∀ I, I ⊆ Y' → I.card = a → c₁ I ∈ extSupport w I := by
            intro I hI hIc
            have hqeq : incOp (a + 1 - p) q₁ I = incOp (a + 1 - p) q₁_raw I := by
              unfold incOp; refine sum_congr rfl fun B hB => ?_
              have hxB : x ∉ B := fun h => (mem_erase.mp (hI ((mem_powersetCard.mp hB).1 h))).1 rfl
              simp [q₁, hxB]
            simpa [c₁, hqeq] using hq₁ I hI hIc
          have hc₁_up : ∀ J, J ⊆ Y → J.card = a + 1 → upOp (a + 1) c₁ J ∈ extSupport w J := by
            intro J hJY hJc
            have hsub : upOp (a + 1) c₁ J = upOp (a + 1) c J - upOp (a + 1) (incOp (a + 1 - p) q₁) J := by
              simp only [upOp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, incOp, c₁, Finset.sum_sub_distrib]
            rw [hsub, upOp_incOp_char_eq_zero (F := F) hp hge q₁ hJc, sub_zero]
            exact hc J hJY hJc
          -- Project `cx I := extMap Q (c₁ (insert x I))` to `(Y', D', a - 1)`!
          let cx : Finset X → ExtPower D' (e + 1) F := fun I => extMap Q (c₁ (insert x I))
          have hcx : ∀ J, J ⊆ Y' → J.card = (a - 1) + 1 → upOp ((a - 1) + 1) cx J ∈ extSupport wBar J := by
            intro J hJ hJc
            have hxJ : x ∉ J := fun h => (mem_erase.mp (hJ h)).1 rfl
            have hJa : J.card = a := by omega
            have hJins_sub : insert x J ⊆ Y := Finset.insert_subset hxY (hJ.trans (erase_subset x Y))
            have hJins_c : (insert x J).card = a + 1 := by rw [card_insert_of_notMem hxJ, hJa]
            have hsplit : upOp (a + 1) c₁ (insert x J) =
                c₁ J + incOp (a - 1) (fun I => c₁ (insert x I)) J := by
              simp only [upOp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
              rw [incOp_insert_split (by omega) c₁ hxJ, ← hJa, incOp_self]
            have hdiff_mem : incOp (a - 1) (fun I => c₁ (insert x I)) J ∈ extSupport w (insert x J) := by
              have h1 := hc₁_up (insert x J) hJins_sub hJins_c
              have h2 : c₁ J ∈ extSupport w (insert x J) := by
                have hle : extSupport (e := e) w J ≤ extSupport (e := e) w (insert x J) := by
                  unfold extSupport; exact iSup₂_le fun y hy =>
                    le_iSup₂ (f := fun y (_ : y ∈ insert x J) => LinearMap.range (wedgeVecLin (e := e) (w y)))
                      y (mem_insert_of_mem hy)
                exact hle (hc₁_Y' J hJ hJa)
              have h3 := Submodule.sub_mem _ h1 h2
              rwa [hsplit, add_sub_cancel_left] at h3
            have hQmem := (hQsupp e J _).mpr hdiff_mem
            rw [incOp_map_linear] at hQmem
            simpa [upOp, show (a - 1) + 1 ≠ 0 by omega, cx] using hQmem
          have hIH2 := ih (M - 1) (by omega) hY'_card (by omega) (by omega : 2 * (a - 1) + e + 2 ≤ D')
            hQarc cx hcx
          -- If `(a - 1) + 1 < p` (i.e. `a + 1 = p`), no `q₂` needed!
          by_cases hpa_eq : a + 1 = p
          · refine ⟨q₁, fun I hIY hI => ?_⟩
            by_cases hxI : x ∈ I
            · have hIer_sub : I.erase x ⊆ Y' := Finset.erase_subset_erase x hIY
              have hIer_c : (I.erase x).card = a - 1 := by rw [card_erase_of_mem hxI, hI]
              have hmemQ : cx (I.erase x) ∈ extSupport wBar (I.erase x) :=
                hIH2.1 (by omega) (I.erase x) hIer_sub hIer_c
              have hmem := (hQsupp e (I.erase x) (c₁ (insert x (I.erase x)))).mp hmemQ
              rwa [insert_erase hxI] at hmem
            · exact hc₁_Y' I (fun y hy => mem_erase.mpr ⟨fun h => hxI (h ▸ hy), hIY hy⟩) hI
          · -- `p ≤ a`: lift `q₂_bar` from `(Y', D', a - 1)` via `extMap R`, supported ONLY on subsets containing `x`!
            obtain ⟨q₂_bar, hq₂_bar⟩ := hIH2.2 (by omega)
            let q₂ : Finset X → ExtPower (D' + 1) (e + 1) F := fun S =>
              if x ∈ S then extMap R (q₂_bar (S.erase x)) else 0
            refine ⟨fun S => q₁ S + q₂ S, fun I hIY hI => ?_⟩
            have hinc_add : incOp (a + 1 - p) (fun S => q₁ S + q₂ S) I =
                incOp (a + 1 - p) q₁ I + incOp (a + 1 - p) q₂ I := incOp_add _ q₁ q₂ I
            rw [hinc_add, ← sub_sub]
            by_cases hxI : x ∈ I
            · have hIer_sub : I.erase x ⊆ Y' := Finset.erase_subset_erase x hIY
              have hIer_c : (I.erase x).card = a - 1 := by rw [card_erase_of_mem hxI, hI]
              have hx_not : x ∉ I.erase x := notMem_erase x I
              -- Show `extMap Q (c₁ I - incOp (a + 1 - p) q₂ I) = cx (I.erase x) - incOp ((a - 1) + 1 - p) q₂_bar (I.erase x)`!
              have hq₂_split : incOp (a + 1 - p) q₂ I =
                  incOp ((a - 1) + 1 - p) (fun S => extMap R (q₂_bar S)) (I.erase x) := by
                have h1 : I = insert x (I.erase x) := (insert_erase hxI).symm
                conv_lhs => rw [h1]
                rw [incOp_insert_split (by omega) q₂ hx_not]
                have hzero : incOp (a + 1 - p) q₂ (I.erase x) = 0 := by
                  unfold incOp; refine sum_eq_zero fun B hB => ?_
                  have hxB : x ∉ B := fun h => hx_not ((mem_powersetCard.mp hB).1 h)
                  simp [q₂, hxB]
                rw [hzero, zero_add]
                have hdeg : (a + 1 - p) - 1 = (a - 1) + 1 - p := by omega
                rw [hdeg]; unfold incOp
                refine sum_congr rfl fun B hB => ?_
                have hxB : x ∉ B := fun h => hx_not ((mem_powersetCard.mp hB).1 h)
                simp [q₂, erase_insert hxB]
              have hQeq : extMap Q (c₁ I - incOp (a + 1 - p) q₂ I) =
                  cx (I.erase x) - incOp ((a - 1) + 1 - p) q₂_bar (I.erase x) := by
                rw [map_sub, hq₂_split, incOp_map_linear]
                congr 1
                · simp [cx, insert_erase hxI]
                · unfold incOp; refine sum_congr rfl fun B _ => ?_
                  have := congrArg (fun f => f (q₂_bar B)) (extMap_mul Q R)
                  rw [hQR, extMap_one] at this; exact this.symm
              have hmemQ : extMap Q (c₁ I - incOp (a + 1 - p) q₂ I) ∈ extSupport wBar (I.erase x) := by
                rw [hQeq]; exact hq₂_bar (I.erase x) hIer_sub hIer_c
              have hmem := (hQsupp e (I.erase x) _).mp hmemQ
              rwa [insert_erase hxI] at hmem
            · have hq₂_0 : incOp (a + 1 - p) q₂ I = 0 := by
                unfold incOp; refine sum_eq_zero fun B hB => ?_
                have hxB : x ∉ B := fun h => hxI ((mem_powersetCard.mp hB).1 h)
                simp [q₂, hxB]
              rw [hq₂_0, sub_zero]
              exact hc₁_Y' I (fun y hy => mem_erase.mpr ⟨fun h => hxI (h ▸ hy), hIY hy⟩) hI


/-- Base case `|Y| = D` of Support Repair for `incOp`: transports `support_repair_incOp_stdBasis` via `arcCols`. -/
private lemma support_repair_incOp_basis {D e a p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hD : 2 * a + p + e ≤ D) {Y : Finset X} (hY : Y.card = D)
    {w : X → (Fin D → F)} (hw : IsArcOn Y w)
    (c : Finset X → ExtPower D (e + 1) F)
    (hc : ∀ J, J ⊆ Y → J.card = a + p - 1 → incOp a c J ∈ extSupport w J) :
    ∃ q : Finset X → ExtPower D (e + 1) F,
      ∀ I, I ⊆ Y → I.card = a → c I - upOp a q I ∈ extSupport w I := by
  let A := arcCols w Y hY
  have hdet : IsUnit A.det := hw Y hY Subset.rfl
  let fY := Y.orderEmbOfFin hY
  let c₀ : Finset (Fin D) → ExtPower D (e + 1) F := fun S => extMap A⁻¹ (c (S.image fY))
  have hpull_inc : ∀ (b : ℕ) (f : Finset X → ExtPower D (e + 1) F) (J : Finset (Fin D)),
      incOp b (fun S => extMap A⁻¹ (f (S.image fY))) J = extMap A⁻¹ (incOp b f (J.image fY)) := by
    intro b f J
    rw [incOp_map_linear]; unfold incOp
    refine sum_bij (fun B _ => B.image fY)
      (fun B hB => by
        obtain ⟨hBJ, hBc⟩ := mem_powersetCard.mp hB
        exact mem_powersetCard.mpr ⟨image_subset_image hBJ, by rw [card_image_of_injective _ fY.injective, hBc]⟩)
      (fun _ _ _ _ h => image_injective fY.injective h)
      (fun B' hB' => by
        obtain ⟨hB'J, hB'c⟩ := mem_powersetCard.mp hB'
        have himg : (J.filter (fun i => fY i ∈ B')).image fY = B' := by
          ext z; simp only [mem_image, mem_filter]
          exact ⟨by rintro ⟨_, ⟨_, hi⟩, rfl⟩; exact hi,
            fun hz => by obtain ⟨i, hiJ, rfl⟩ := mem_image.mp (hB'J hz); exact ⟨i, ⟨hiJ, hz⟩, rfl⟩⟩
        exact ⟨J.filter (fun i => fY i ∈ B'), mem_powersetCard.mpr ⟨filter_subset _ _,
          by rw [← card_image_of_injective _ fY.injective, himg, hB'c]⟩, himg⟩)
      (fun _ _ => rfl)
  have hc₀ : ∀ J : Finset (Fin D), J.card = a + p - 1 → incOp a c₀ J ∈ extSupport (stdBasis D F) J := by
    intro J hJ
    have hJsub : J.image fY ⊆ Y := fun _ hz => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact orderEmbOfFin_mem Y hY i
    rw [hpull_inc a c J]
    exact (extSupport_arcCols_iff w Y hY hdet J _).mp
      (hc _ hJsub (by rw [card_image_of_injective _ fY.injective, hJ]))
  obtain ⟨q₀, hq₀⟩ := support_repair_incOp_stdBasis (F := F) hp hD c₀ hc₀
  let q : Finset X → ExtPower D (e + 1) F := fun S =>
    extMap A (q₀ (univ.filter fun i : Fin D => fY i ∈ S))
  refine ⟨q, fun I hIY hI => ?_⟩
  let I₀ := univ.filter fun i : Fin D => fY i ∈ I
  have hI₀_img : I₀.image fY = I := by
    ext z; simp only [I₀, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hi, rfl⟩; exact hi, fun hz => ?_⟩
    have hmem : z ∈ (Y : Set X) := hIY hz
    rw [← range_orderEmbOfFin Y hY] at hmem; obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hz, rfl⟩
  have hI₀_card : I₀.card = a := by rw [← card_image_of_injective _ fY.injective, hI₀_img, hI]
  rw [← hI₀_img, extSupport_arcCols_iff w Y hY hdet, map_sub, upOp_map_linear]
  have hq_pull : upOp a (fun S => extMap A⁻¹ (q S)) (I₀.image fY) = upOp a q₀ I₀ := by
    by_cases ha0 : a = 0
    · simp [upOp, ha0]
    · simp only [upOp, ite_eq_right_iff.mpr (fun h => absurd h ha0)]
      rw [← incOp_map_linear, ← hpull_inc (a - 1) q I₀]
      unfold incOp; refine sum_congr rfl fun B _ => ?_
      dsimp only [q]
      have hflt : univ.filter (fun i : Fin D => fY i ∈ B.image fY) = B := by ext i; simp
      rw [hflt]
      have := congrArg (fun f => f (q₀ B)) (extMap_mul A⁻¹ A)
      rw [Matrix.nonsing_inv_mul A hdet, extMap_one] at this; exact this.symm
  rw [hq_pull]
  exact hq₀ I₀ hI₀_card

/-- **Arc-Level Support Repair for `incOp` (Lemma 2.5(2) / Lemma 3.3(2))**:
    Holds for ANY arc `w` on `Y ⊆ X` in `F^D` with `D ≤ |Y|` and `2 * a + p + e ≤ D`. -/
theorem support_repair_incOp_arc {p e : ℕ} [CharP F p] (hp : Nat.Prime p) :
    ∀ (M : ℕ) {D a : ℕ} {Y : Finset X} {w : X → (Fin D → F)},
      Y.card = M → D ≤ M → 2 * a + p + e ≤ D → IsArcOn Y w →
      ∀ (c : Finset X → ExtPower D (e + 1) F),
        (∀ J, J ⊆ Y → J.card = a + p - 1 → incOp a c J ∈ extSupport w J) →
        ∃ q : Finset X → ExtPower D (e + 1) F,
          ∀ I, I ⊆ Y → I.card = a → c I - upOp a q I ∈ extSupport w I := by
  have hp1 : 1 ≤ p := hp.one_le
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro D a Y w hYM hDM hD hw c hc
    by_cases hEq : M = D
    · exact support_repair_incOp_basis hp hD (hYM.trans hEq) hw c hc
    · have hDM_lt : D < M := lt_of_le_of_ne hDM (Ne.symm hEq)
      obtain ⟨x, hxY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      let Y' := Y.erase x
      have hY'_card : Y'.card = M - 1 := by rw [card_erase_of_mem hxY, hYM]
      have hw' : IsArcOn Y' w := fun S hS hsub => hw S hS (hsub.trans (erase_subset x Y))
      have hc' : ∀ J, J ⊆ Y' → J.card = a + p - 1 → incOp a c J ∈ extSupport w J :=
        fun J hJ => hc J (hJ.trans (erase_subset x Y))
      obtain ⟨q₁_raw, hq₁⟩ := ih (M - 1) (by omega) hY'_card (by omega) hD hw' c hc'
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨fun _ => 0, fun I _ hI => ?_⟩
        have hI0 := card_eq_zero.mp hI; subst hI0
        simpa [upOp] using hq₁ ∅ (empty_subset Y') rfl
      · let q₁ : Finset X → ExtPower D (e + 1) F := fun S => if x ∉ S then q₁_raw S else 0
        let c₁ : Finset X → ExtPower D (e + 1) F := fun S => c S - upOp a q₁ S
        have hc₁_Y' : ∀ I, I ⊆ Y' → I.card = a → c₁ I ∈ extSupport w I := by
          intro I hI hIc
          have hqeq : upOp a q₁ I = upOp a q₁_raw I := by
            simp only [upOp, ha0, ↓reduceIte, incOp]
            refine sum_congr rfl fun B hB => ?_
            have hxB : x ∉ B := fun h => (mem_erase.mp (hI ((mem_powersetCard.mp hB).1 h))).1 rfl
            simp [q₁, hxB]
          simpa [c₁, hqeq] using hq₁ I hI hIc
        have hc₁_inc : ∀ J, J ⊆ Y → J.card = a + p - 1 → incOp a c₁ J ∈ extSupport w J := by
          intro J hJY hJc
          have hsub : incOp a c₁ J = incOp a c J - incOp a (upOp a q₁) J := by
            simp [incOp, c₁, Finset.sum_sub_distrib]
          rw [hsub, incOp_upOp_char_eq_zero (F := F) hp q₁ hJc, sub_zero]
          exact hc J hJY hJc
        obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
        obtain ⟨Q, R, hQR, hQwx, hQarc, hQsupp⟩ := exists_arc_quotient_proj hw (by omega) hxY
        let wBar : X → (Fin D' → F) := fun y => Q.mulVec (w y)
        let cx : Finset X → ExtPower D' (e + 1) F := fun I => extMap Q (c₁ (insert x I))
        have hcx : ∀ J, J ⊆ Y' → J.card = (a - 1) + p - 1 → incOp (a - 1) cx J ∈ extSupport wBar J := by
          intro J hJ hJc
          have hxJ : x ∉ J := fun h => (mem_erase.mp (hJ h)).1 rfl
          have hJins_sub : insert x J ⊆ Y := Finset.insert_subset hxY (hJ.trans (erase_subset x Y))
          have hJins_c : (insert x J).card = a + p - 1 := by rw [card_insert_of_notMem hxJ, hJc]; omega
          have hsplit : incOp a c₁ (insert x J) =
              incOp a c₁ J + incOp (a - 1) (fun I => c₁ (insert x I)) J :=
            incOp_insert_split (by omega) c₁ hxJ
          have h1 := hc₁_inc (insert x J) hJins_sub hJins_c
          have h2 : incOp a c₁ J ∈ extSupport w (insert x J) := by
            unfold incOp; refine Submodule.sum_mem _ fun B hB => ?_
            obtain ⟨hBJ, hBc⟩ := mem_powersetCard.mp hB
            have hle : extSupport (e := e) w B ≤ extSupport (e := e) w (insert x J) := by
              unfold extSupport; exact iSup₂_le fun y hy =>
                le_iSup₂ (f := fun y (_ : y ∈ insert x J) => LinearMap.range (wedgeVecLin (e := e) (w y)))
                  y (mem_insert_of_mem (hBJ hy))
            exact hle (hc₁_Y' B (hBJ.trans hJ) hBc)
          have hdiff := Submodule.sub_mem _ h1 h2
          rw [hsplit, add_sub_cancel_left] at hdiff
          have hQmem := (hQsupp e J _).mpr hdiff
          rwa [incOp_map_linear] at hQmem
        obtain ⟨q₂_bar, hq₂_bar⟩ := ih (M - 1) (by omega) hY'_card (by omega)
          (by omega : 2 * (a - 1) + p + e ≤ D') hQarc cx hcx
        by_cases ha1 : a = 1
        · subst ha1
          refine ⟨q₁, fun I hIY hI => ?_⟩
          by_cases hxI : x ∈ I
          · have hIer0 : I.erase x = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hxI, hI])
            have hmemQ : cx ∅ ∈ extSupport wBar ∅ := by
              simpa [upOp] using hq₂_bar ∅ (empty_subset Y') rfl
            have hmem := (hQsupp e ∅ (c₁ (insert x ∅))).mp hmemQ
            have hIeq : I = insert x ∅ := by rw [← hIer0, insert_erase hxI]
            rwa [← hIeq] at hmem
          · exact hc₁_Y' I (fun y hy => mem_erase.mpr ⟨fun h => hxI (h ▸ hy), hIY hy⟩) hI
        · let q₂ : Finset X → ExtPower (D' + 1) (e + 1) F := fun S =>
            if x ∈ S then extMap R (q₂_bar (S.erase x)) else 0
          refine ⟨fun S => q₁ S + q₂ S, fun I hIY hI => ?_⟩
          have hup_add : upOp a (fun S => q₁ S + q₂ S) I = upOp a q₁ I + upOp a q₂ I := by
            simp [upOp, ha0, incOp_add]
          rw [hup_add, ← sub_sub]
          by_cases hxI : x ∈ I
          · have hIer_sub : I.erase x ⊆ Y' := Finset.erase_subset_erase x hIY
            have hIer_c : (I.erase x).card = a - 1 := by rw [card_erase_of_mem hxI, hI]
            have hx_not : x ∉ I.erase x := notMem_erase x I
            have hq₂_split : upOp a q₂ I =
                upOp (a - 1) (fun S => extMap R (q₂_bar S)) (I.erase x) := by
              have h1 : I = insert x (I.erase x) := (insert_erase hxI).symm
              simp only [upOp, ha0, show a - 1 ≠ 0 by omega, ↓reduceIte]
              conv_lhs => rw [h1]
              rw [incOp_insert_split (by omega) q₂ hx_not]
              have hzero : incOp (a - 1) q₂ (I.erase x) = 0 := by
                unfold incOp; refine sum_eq_zero fun B hB => ?_
                have hxB : x ∉ B := fun h => hx_not ((mem_powersetCard.mp hB).1 h)
                simp [q₂, hxB]
              rw [hzero, zero_add]; unfold incOp
              refine sum_congr rfl fun B hB => ?_
              have hxB : x ∉ B := fun h => hx_not ((mem_powersetCard.mp hB).1 h)
              simp [q₂, erase_insert hxB]
            have hQeq : extMap Q (c₁ I - upOp a q₂ I) = cx (I.erase x) - upOp (a - 1) q₂_bar (I.erase x) := by
              rw [map_sub, hq₂_split, upOp_map_linear]
              congr 1
              · simp [cx, insert_erase hxI]
              · simp only [upOp, show a - 1 ≠ 0 by omega, ↓reduceIte, incOp]
                refine sum_congr rfl fun B _ => ?_
                have := congrArg (fun f => f (q₂_bar B)) (extMap_mul Q R)
                rw [hQR, extMap_one] at this; exact this.symm
            have hmemQ : extMap Q (c₁ I - upOp a q₂ I) ∈ extSupport wBar (I.erase x) := by
              rw [hQeq]; exact hq₂_bar (I.erase x) hIer_sub hIer_c
            have hmem := (hQsupp e (I.erase x) _).mp hmemQ
            rwa [insert_erase hxI] at hmem
          · have hq₂_0 : upOp a q₂ I = 0 := by
              simp only [upOp, ha0, ↓reduceIte, incOp]
              refine sum_eq_zero fun B hB => ?_
              have hxB : x ∉ B := fun h => hxI ((mem_powersetCard.mp hB).1 h)
              simp [q₂, hxB]
            rw [hq₂_0, sub_zero]
            exact hc₁_Y' I (fun y hy => mem_erase.mpr ⟨fun h => hxI (h ▸ hy), hIY hy⟩) hI

end ArcSupportRepair


/-! ### Part 3: Wedge Subspace Coordinates & Global Alternating Boundary Complex `C_e(μ, b)` -/

section AlternatingComplex

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- Exact sign function for `wedgeList (l.map (stdBasis D F))` on `K ⊇ l.toFinset`. -/
private def wedgeListSign {D : ℕ} : List (Fin D) → Finset (Fin D) → F
  | [], _ => 1
  | x :: xs, K => posSign (F := F) K x * wedgeListSign xs (K.erase x)

private lemma wedgeListSign_mul_self {D : ℕ} (l : List (Fin D)) (K : Finset (Fin D)) :
    wedgeListSign (F := F) l K * wedgeListSign (F := F) l K = 1 := by
  induction l generalizing K with
  | nil => simp [wedgeListSign]
  | cons x xs ih =>
    simp only [wedgeListSign]
    have hsq : posSign (F := F) K x * posSign (F := F) K x = 1 := by
      unfold posSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (posSign (F := F) K x * wedgeListSign (F := F) xs (K.erase x)) *
          (posSign (F := F) K x * wedgeListSign (F := F) xs (K.erase x))
        = (posSign (F := F) K x * posSign (F := F) K x) *
          (wedgeListSign (F := F) xs (K.erase x) * wedgeListSign (F := F) xs (K.erase x)) := by ring
      _ = 1 := by rw [hsq, ih, mul_one]

/-- Exact evaluation of `extEval (wedgeList (l.map (stdBasis D F)) η) K` for any nodup list `l`. -/
private lemma extEval_wedgeList_stdBasis {D : ℕ} :
    ∀ (l : List (Fin D)) {m : ℕ} (η : ExtPower D m F) (K : Finset (Fin D)),
      l.Nodup → K.card = m + l.length →
      extEval (wedgeList (l.map (stdBasis D F)) η) K =
        if l.toFinset ⊆ K then wedgeListSign (F := F) l K * extEval η (K \ l.toFinset) else 0 := by
  intro l
  induction l with
  | nil =>
    intro m η K _ hK
    simp only [List.map_nil, wedgeList, List.toFinset_nil, empty_subset, ↓reduceIte,
      wedgeListSign, Finset.sdiff_empty, one_mul]; rfl
  | cons x xs ih =>
    intro m η K hnd hK
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hK_len : K.card = m + (xs.map (stdBasis D F)).length + 1 := by
      rw [hK, List.length_cons, List.length_map]; omega
    rw [extEval_eq (wedgeList ((x :: xs).map (stdBasis D F)) η) K hK_len]
    have hw : wedgeList ((x :: xs).map (stdBasis D F)) η ⟨K, hK_len⟩ =
        if x ∈ K then posSign (F := F) K x *
          extEval (wedgeList (xs.map (stdBasis D F)) η) (K.erase x)
        else 0 :=
      wedgeVec_stdBasis (F := F) x (wedgeList (xs.map (stdBasis D F)) η) ⟨K, hK_len⟩
    rw [hw]
    by_cases hxK : x ∈ K
    · simp only [hxK, ↓reduceIte]
      have hcard : (K.erase x).card = m + xs.length := by
        rw [card_erase_of_mem hxK, hK]; simp [List.length_cons]
      rw [ih η (K.erase x) hxs_nd hcard]
      have hiff : xs.toFinset ⊆ K.erase x ↔ (x :: xs).toFinset ⊆ K := by
        constructor
        · intro h y hy; simp only [List.toFinset_cons, mem_insert] at hy
          rcases hy with rfl | hyxs; exact hxK; exact mem_of_mem_erase (h hyxs)
        · intro h y hy
          exact mem_erase.mpr ⟨fun heq => hx_not (heq ▸ List.mem_toFinset.mp hy), h (by simp [hy])⟩
      by_cases hsub : (x :: xs).toFinset ⊆ K
      · have hsub' : xs.toFinset ⊆ K.erase x := hiff.mpr hsub
        simp only [hsub, hsub', ↓reduceIte, wedgeListSign, ← mul_assoc]
        have hsdiff : (K.erase x) \ xs.toFinset = K \ (x :: xs).toFinset := by
          ext y; simp [mem_sdiff, mem_erase, List.toFinset_cons]; tauto
        rw [hsdiff]
      · have hsub' : ¬ xs.toFinset ⊆ K.erase x := fun h => hsub (hiff.mp h)
        simp only [hsub, hsub', ↓reduceIte, mul_zero]
    · have hnot : ¬ (x :: xs).toFinset ⊆ K := fun h => hxK (h (by simp))
      simp only [hxK, hnot, ↓reduceIte]

/-- **Exact Plücker-coordinate characterization of `extWedgeSubspace` on the standard basis**:
    `ω ∈ extWedgeSubspace (stdBasis D F) E e ↔ ∀ K, ¬ E ⊆ K.1 → ω K = 0`. -/
theorem mem_extWedgeSubspace_stdBasis_iff {D e : ℕ} (E : Finset (Fin D)) (ω : ExtPower D e F) :
    ω ∈ extWedgeSubspace (stdBasis D F) E e ↔
      ∀ K : {S : Finset (Fin D) // S.card = e}, ¬ E ⊆ K.1 → ω K = 0 := by
  by_cases hle : E.card ≤ e
  · simp only [extWedgeSubspace, hle, ↓reduceDIte]
    let l := E.sort (· ≤ ·)
    have hl_nd : l.Nodup := Finset.sort_nodup E (· ≤ ·)
    have hl_set : l.toFinset = E := by ext x; simp [l, Finset.mem_sort]
    have hl_len : (e - E.card) + l.length = e := by simp [l, length_sort]; omega
    have hl_map_len : (e - E.card) + (l.map (stdBasis D F)).length = e := by simpa using hl_len
    constructor
    · rintro ⟨η, hη⟩ K hnot
      rw [hη K, ← extEval_eq (wedgeList (l.map (stdBasis D F)) η) K.1 (K.2.trans hl_map_len.symm),
        extEval_wedgeList_stdBasis l η K.1 hl_nd (K.2.trans hl_len.symm), hl_set, if_neg hnot]
    · intro hzero
      refine ⟨fun J => if Disjoint J.1 E then
          wedgeListSign (F := F) l (J.1 ∪ E) * extEval ω (J.1 ∪ E)
        else 0, fun K => ?_⟩
      rw [← extEval_eq (wedgeList (l.map (stdBasis D F)) _) K.1 (K.2.trans hl_map_len.symm),
        extEval_wedgeList_stdBasis l _ K.1 hl_nd (K.2.trans hl_len.symm), hl_set]
      by_cases hEK : E ⊆ K.1
      · have hsc : (K.1 \ E).card = e - E.card := by rw [card_sdiff, Finset.inter_eq_left.mpr hEK, K.2]
        have hdisj : Disjoint (K.1 \ E) E := Finset.sdiff_disjoint
        have hunion : (K.1 \ E) ∪ E = K.1 := Finset.sdiff_union_of_subset hEK
        simp only [hEK, ↓reduceIte, extEval_eq _ (K.1 \ E) hsc, hdisj, hunion, extEval_eq ω K.1 K.2,
          ← mul_assoc, wedgeListSign_mul_self, one_mul]
      · simp only [hEK, ↓reduceIte]; exact hzero K hEK
  · simp only [extWedgeSubspace, hle, ↓reduceDIte, Submodule.mem_bot]
    constructor
    · rintro rfl K _; rfl
    · intro h0; ext K
      apply h0 K; intro hsub
      have := Finset.card_le_card hsub; rw [K.2] at this; omega

/-- Transport of `extWedgeSubspace` along an invertible matrix `A` (`A * B = 1`, `B * A = 1`). -/
lemma mem_extWedgeSubspace_map_iff {D e : ℕ} {A B : Matrix (Fin D) (Fin D) F}
    (hAB : A * B = 1) (hBA : B * A = 1) (w : X → (Fin D → F)) (E : Finset X)
    (ω : ExtPower D e F) :
    extMap A ω ∈ extWedgeSubspace (fun x => A.mulVec (w x)) E e ↔
      ω ∈ extWedgeSubspace w E e := by
  have hfwd : ∀ (M : Matrix (Fin D) (Fin D) F) (u : X → (Fin D → F)) (η : ExtPower D e F),
      η ∈ extWedgeSubspace u E e → extMap M η ∈ extWedgeSubspace (fun x => M.mulVec (u x)) E e := by
    intro M u η hη
    by_cases hle : E.card ≤ e
    · simp only [extWedgeSubspace, hle, ↓reduceDIte] at hη ⊢
      obtain ⟨ζ, hζ⟩ := hη
      refine ⟨extMap M ζ, fun K => ?_⟩
      have hlen : (e - E.card) + ((E.sort (· ≤ ·)).map u).length = e := by simp [length_sort]; omega
      have hη_eq : ∀ K' : {S : Finset (Fin D) // S.card = e},
          extEval η K'.1 = extEval (wedgeList ((E.sort (· ≤ ·)).map u) ζ) K'.1 := fun K' => by
        rw [extEval_eq η K'.1 K'.2, extEval_eq _ K'.1 (by rw [K'.2, hlen]), hζ K']
      have hM_eq : extEval (extMap M η) K.1 = extEval (extMap M (wedgeList ((E.sort (· ≤ ·)).map u) ζ)) K.1 := by
        rw [extEval_eq _ K.1 K.2, extEval_eq _ K.1 (K.2.trans hlen.symm)]
        simp only [extMap, LinearMap.coe_mk, AddHom.coe_mk]
        refine sum_bij (fun K' _ => ⟨K'.1, K'.2.trans hlen.symm⟩)
          (fun _ _ => mem_univ _) (fun K₁ _ K₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun K' _ => ⟨⟨K'.1, by rw [K'.2, hlen]⟩, mem_univ _, Subtype.ext rfl⟩)
          (fun K' _ => by
            have hdet : ∀ (e' : ℕ) (he : e' = e),
                (extSubmatrix M K K').det = (extSubmatrix M ⟨K.1, K.2.trans he.symm⟩ ⟨K'.1, K'.2.trans he.symm⟩).det := by
              rintro _ rfl; rfl
            rw [hdet _ hlen, hζ K'])
      rw [← extEval_eq (extMap M η) K.1 K.2, hM_eq, extMap_wedgeList, List.map_map]
      have hlen2 : K.1.card = (e - E.card) + ((E.sort (· ≤ ·)).map (M.mulVec ∘ u)).length := by
        rw [K.2]; simp [length_sort]; omega
      rw [extEval_eq _ K.1 hlen2]; rfl
    · simp only [extWedgeSubspace, hle, ↓reduceDIte, Submodule.mem_bot] at hη ⊢
      rw [hη, map_zero]
  refine ⟨fun h => ?_, hfwd A w ω⟩
  have h1 := hfwd B (fun x => A.mulVec (w x)) (extMap A ω) h
  have hmap : extMap B (extMap A ω) = ω := by
    have := congrArg (fun f => f ω) (extMap_mul B A)
    rw [hBA, extMap_one] at this; exact this.symm
  have hw_eq : (fun x => B.mulVec (A.mulVec (w x))) = w := by
    funext x; rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  rwa [hmap, hw_eq] at h1

/-- Alternating exterior array predicate `G ∈ C_e(μ, b)` on `Y ⊆ X`. -/
def IsAltExtArray {D : ℕ} (Y : Finset X) (w : X → (Fin D → F)) (e μ b : ℕ)
    (G : Finset X → Finset X → ExtPower D e F) : Prop :=
  ∀ E I : Finset X, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ → I.card = b →
    G E I ∈ extWedgeSubspace w E e

/-- Global boundary operator `∂ : C_e(μ + 1, b) → C_e(μ, b + 1)`. -/
def extBdry {D e : ℕ} (G : Finset X → Finset X → ExtPower D e F) (E I : Finset X) : ExtPower D e F :=
  ∑ z ∈ I, simpPosSign (F := F) E z • G (insert z E) (I.erase z)

/-- **`∂² = 0`** for the global boundary operator `extBdry` (for any disjoint `E, I`). -/
theorem extBdry_extBdry {D e : ℕ} (G : Finset X → Finset X → ExtPower D e F)
    {E I : Finset X} (hdisj : Disjoint E I) :
    extBdry (extBdry G) E I = 0 := by
  ext K
  simp only [extBdry, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have h1 : ∀ z ∈ I,
      simpPosSign (F := F) E z *
        ∑ w ∈ I.erase z, simpPosSign (F := F) (insert z E) w * G (insert w (insert z E)) ((I.erase z).erase w) K =
      ∑ w ∈ I, if z ≠ w then
        simpPosSign (F := F) E z * simpPosSign (F := F) (insert z E) w *
          G (insert w (insert z E)) ((I.erase z).erase w) K
      else 0 := by
    intro z _
    have hflt : I.erase z = I.filter (fun w => z ≠ w) := by ext w; simp [mem_erase, ne_comm, and_comm]
    rw [mul_sum, hflt, sum_filter]
    exact sum_congr rfl fun w _ => by split_ifs <;> ring
  rw [sum_congr rfl h1]
  have hanti : ∀ z ∈ I, ∀ w ∈ I, z < w →
      (simpPosSign (F := F) E z * simpPosSign (F := F) (insert z E) w *
        G (insert w (insert z E)) ((I.erase z).erase w) K) +
      (simpPosSign (F := F) E w * simpPosSign (F := F) (insert w E) z *
        G (insert z (insert w E)) ((I.erase w).erase z) K) = 0 := by
    intro z hz w hw hlt
    rw [insert_comm w z E, erase_right_comm,
      simpPosSign_swap (ne_of_lt hlt) (disjoint_right.mp hdisj hz) (disjoint_right.mp hdisj hw)]
    ring
  -- Split `I × I` off-diagonal into `z < w` and `w < z`
  let term : X → X → F := fun z w =>
    simpPosSign (F := F) E z * simpPosSign (F := F) (insert z E) w *
      G (insert w (insert z E)) ((I.erase z).erase w) K
  have hsplit : ∀ z ∈ I,
      (∑ w ∈ I, if z ≠ w then term z w else 0) =
      (∑ w ∈ I, if z < w then term z w else 0) + (∑ w ∈ I, if w < z then term z w else 0) := by
    intro z _; rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rcases lt_trichotomy z w with h | rfl | h
    · simp [ne_of_lt h, h, not_lt.mpr (le_of_lt h)]
    · simp
    · simp [ne_of_gt h, h, not_lt.mpr (le_of_lt h)]
  rw [sum_congr rfl hsplit, sum_add_distrib,
    sum_comm (s := I) (t := I) (f := fun z w => if w < z then term z w else 0),
    ← sum_add_distrib]
  refine sum_eq_zero fun z hz => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun w hw => ?_
  by_cases hlt : z < w
  · simpa [hlt, term] using hanti z hz w hw hlt
  · simp [hlt]

/-- **`∂ ∘ E_{*, b} = E_{*, b+1} ∘ ∂`**: `extBdry` commutes with `incOp` on the second index. -/
theorem extBdry_incOp {D e : ℕ} (b : ℕ) (G : Finset X → Finset X → ExtPower D e F)
    (E J : Finset X) :
    extBdry (fun E' => incOp b (G E')) E J = incOp (b + 1) (extBdry G E) J := by
  unfold extBdry incOp
  simp_rw [smul_sum]
  -- Both sides sum `simpPosSign E z • G (insert z E) B` over pairs `(z, B)` with `z ∈ J`, `B ∈ (J.erase z).powersetCard b`!
  have hL : (∑ z ∈ J, ∑ B ∈ (J.erase z).powersetCard b, simpPosSign (F := F) E z • G (insert z E) B) =
      ∑ p ∈ J.sigma (fun z => (J.erase z).powersetCard b), simpPosSign (F := F) E p.1 • G (insert p.1 E) p.2 := by
    rw [Finset.sum_sigma]
  have hR : (∑ I ∈ J.powersetCard (b + 1), ∑ z ∈ I, simpPosSign (F := F) E z • G (insert z E) (I.erase z)) =
      ∑ p ∈ (J.powersetCard (b + 1)).sigma (fun I => I), simpPosSign (F := F) E p.2 • G (insert p.2 E) (p.1.erase p.2) := by
    rw [Finset.sum_sigma]
  rw [hL, hR]
  refine sum_bij (fun p _ => ⟨insert p.1 p.2, p.1⟩)
    (fun p hp => by
      rw [mem_sigma, mem_powersetCard] at hp ⊢
      obtain ⟨hzJ, hBer, hBc⟩ := hp
      have hzB : p.1 ∉ p.2 := fun h => (mem_erase.mp (hBer h)).1 rfl
      exact ⟨⟨Finset.insert_subset hzJ (hBer.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem hzB, hBc]⟩, mem_insert_self _ _⟩)
    (fun p₁ hp₁ p₂ hp₂ h => by
      have hz1 : p₁.1 ∉ p₁.2 := fun h' => (mem_erase.mp ((mem_powersetCard.mp (mem_sigma.mp hp₁).2).1 h')).1 rfl
      have hz2 : p₂.1 ∉ p₂.2 := fun h' => (mem_erase.mp ((mem_powersetCard.mp (mem_sigma.mp hp₂).2).1 h')).1 rfl
      have h1 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
      have h2 : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := congrArg Sigma.fst h
      have h3 : p₁.2 = p₂.2 := by
        rw [← erase_insert hz1, ← erase_insert hz2, h2, h1]
      exact Sigma.ext h1 (heq_of_eq h3))
    (fun q hq => by
      rw [mem_sigma, mem_powersetCard] at hq
      obtain ⟨⟨hIJ, hIc⟩, hzI⟩ := hq
      refine ⟨⟨q.2, q.1.erase q.2⟩, ?_, ?_⟩
      · rw [mem_sigma, mem_powersetCard]
        exact ⟨hIJ hzI, Finset.erase_subset_erase q.2 hIJ, by rw [card_erase_of_mem hzI, hIc]; omega⟩
      · exact Sigma.ext (insert_erase hzI) (heq_of_eq rfl))
    (fun p hp => by
      have hzB : p.1 ∉ p.2 := fun h => (mem_erase.mp ((mem_powersetCard.mp (mem_sigma.mp hp).2).1 h)).1 rfl
      simp [erase_insert hzB])


/-- Transport of `extWedgeSubspace` from `stdBasis D F` to a `D`-subset `B` of an arc. -/
lemma extWedgeSubspace_arcCols_iff {D e : ℕ} (w : X → (Fin D → F)) (B : Finset X) (hB : B.card = D)
    (hdet : IsUnit (arcCols w B hB).det) (E₀ : Finset (Fin D)) (ω : ExtPower D e F) :
    ω ∈ extWedgeSubspace w (E₀.image (B.orderEmbOfFin hB)) e ↔
      extMap (arcCols w B hB)⁻¹ ω ∈ extWedgeSubspace (stdBasis D F) E₀ e := by
  let A := arcCols w B hB
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hmap : extMap A (extMap A⁻¹ ω) = ω := by
    have := congrArg (fun f => f ω) (extMap_mul A A⁻¹)
    rw [hAB, extMap_one] at this; exact this.symm
  -- Order-preserving `fB` maps `E₀.sort (· ≤ ·)` to `(E₀.image fB).sort (· ≤ ·)`!
  let fB := B.orderEmbOfFin hB
  have hsort_img : (E₀.image fB).sort (· ≤ ·) = (E₀.sort (· ≤ ·)).map fB := by
    have hperm : List.Perm ((E₀.image fB).sort (· ≤ ·)) ((E₀.sort (· ≤ ·)).map fB) := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        ((Finset.sort_nodup E₀ (· ≤ ·)).map fB.injective)]
      intro z; simp [Finset.mem_sort]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort _ _)
      ((Finset.pairwise_sort E₀ (· ≤ ·)).map fB (fun _ _ h => fB.monotone h))
  have hsub_eq : extWedgeSubspace w (E₀.image fB) e =
      extWedgeSubspace (fun c : Fin D => A.mulVec (stdBasis D F c)) E₀ e := by
    have hcard : (E₀.image fB).card = E₀.card := card_image_of_injective _ fB.injective
    have hlist : ((E₀.image fB).sort (· ≤ ·)).map w =
        (E₀.sort (· ≤ ·)).map (fun c => A.mulVec (stdBasis D F c)) := by
      rw [hsort_img, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      dsimp only [A]; exact (arcCols_mulVec_stdBasis w B hB c).symm
    unfold extWedgeSubspace
    by_cases hle : E₀.card ≤ e
    · have hle' : (E₀.image fB).card ≤ e := by rwa [hcard]
      simp only [hle, hle', ↓reduceDIte]
      ext η; simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
      -- Both sides use the exact same list `hlist` and same cardinality `hcard`!
      constructor
      · rintro ⟨ζ, hζ⟩
        refine ⟨fun J => ζ ⟨J.1, by rw [J.2, hcard]⟩, fun K => ?_⟩
        rw [hζ K]
        have h1 : ∀ (l₁ l₂ : List (Fin D → F)) (hl : l₁ = l₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
            (ζ₁ : ExtPower D m₁ F) (ζ₂ : ExtPower D m₂ F)
            (hζeq : ∀ J : {S : Finset (Fin D) // S.card = m₂}, ζ₁ ⟨J.1, J.2.trans hm.symm⟩ = ζ₂ J)
            (K₁ : {S : Finset (Fin D) // S.card = m₁ + l₁.length})
            (K₂ : {S : Finset (Fin D) // S.card = m₂ + l₂.length}) (hK : K₁.1 = K₂.1),
            wedgeList l₁ ζ₁ K₁ = wedgeList l₂ ζ₂ K₂ := by
          rintro l₁ _ rfl m₁ _ rfl ζ₁ ζ₂ hζeq K₁ K₂ hK
          have hζ' : ζ₁ = ζ₂ := by ext J; exact hζeq J
          subst hζ'; congr 1; exact Subtype.ext hK
        exact h1 _ _ hlist (by omega) ζ _ (fun _ => rfl) _ _ rfl
      · rintro ⟨ζ, hζ⟩
        refine ⟨fun J => ζ ⟨J.1, by rw [J.2, ← hcard]⟩, fun K => ?_⟩
        rw [hζ K]
        have h1 : ∀ (l₁ l₂ : List (Fin D → F)) (hl : l₁ = l₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
            (ζ₁ : ExtPower D m₁ F) (ζ₂ : ExtPower D m₂ F)
            (hζeq : ∀ J : {S : Finset (Fin D) // S.card = m₂}, ζ₁ ⟨J.1, J.2.trans hm.symm⟩ = ζ₂ J)
            (K₁ : {S : Finset (Fin D) // S.card = m₁ + l₁.length})
            (K₂ : {S : Finset (Fin D) // S.card = m₂ + l₂.length}) (hK : K₁.1 = K₂.1),
            wedgeList l₁ ζ₁ K₁ = wedgeList l₂ ζ₂ K₂ := by
          rintro l₁ _ rfl m₁ _ rfl ζ₁ ζ₂ hζeq K₁ K₂ hK
          have hζ' : ζ₁ = ζ₂ := by ext J; exact hζeq J
          subst hζ'; congr 1; exact Subtype.ext hK
        exact h1 _ _ hlist.symm (by omega) ζ _ (fun _ => rfl) _ _ rfl
    · have hle' : ¬ (E₀.image fB).card ≤ e := by rwa [hcard]
      simp only [hle, hle', ↓reduceDIte]
  rw [hsub_eq]; conv_lhs => rw [← hmap]
  exact mem_extWedgeSubspace_map_iff hAB hBA (stdBasis D F) E₀ (extMap A⁻¹ ω)

/-- `simpPosSign` is preserved by any strictly order-preserving embedding `f : Fin D ↪o X`. -/
private lemma simpPosSign_image_orderEmb {D : ℕ} (f : Fin D ↪o X) (E₀ : Finset (Fin D)) (z : Fin D) :
    simpPosSign (F := F) (E₀.image f) (f z) = simpPosSign (F := F) E₀ z := by
  unfold simpPosSign
  congr 1
  have hflt : (E₀.image f).filter (fun x => x < f z) = (E₀.filter (fun i => i < z)).image f := by
    ext x; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨i, hiE, rfl⟩, hlt⟩; exact ⟨i, ⟨hiE, f.lt_iff_lt.mp hlt⟩, rfl⟩
    · rintro ⟨i, ⟨hiE, hlt⟩, rfl⟩; exact ⟨⟨i, hiE, rfl⟩, f.lt_iff_lt.mpr hlt⟩
  rw [hflt, card_image_of_injective _ f.injective]

/-- **Unified Fiber Exactness on an Arc**:
    Given `Y ⊆ X` with `D ≤ Y.card`, `IsArcOn Y w`, a fiber `S ⊆ Y` with `S.card ≤ D`,
    and `G : Finset X → ExtPower D e F` (representing `E ↦ G_full E (S \ E)`) at degree `μ` such that:
    1. `∀ E ⊆ S, E.card = μ → G E ∈ extWedgeSubspace w E e`,
    2. if `μ = 0`, `∀ K : {U : Finset (Fin D) // U.card = e}, Disjoint K.1 S₀ → ...` — stated directly as:
       either `1 ≤ μ`, OR `(e ≥ 1 ∧ G ∅ ∈ extSupport w S)`,
    3. if `1 ≤ μ`, `∀ E ⊆ S, E.card = μ - 1 → ∑ z ∈ S \ E, simpPosSign E z • G (insert z E) = 0`,
    then there exists `Z : Finset X → ExtPower D e F` such that:
    - `∀ E ⊆ S, E.card = μ + 1 → Z E ∈ extWedgeSubspace w E e`, and
    - `∀ E ⊆ S, E.card = μ → G E = ∑ z ∈ S \ E, simpPosSign E z • Z (insert z E)`. -/
private lemma extBdry_exact_fiber {D e μ : ℕ} {Y S : Finset X} {w : X → (Fin D → F)}
    (hw : IsArcOn Y w) (hDY : D ≤ Y.card) (hSY : S ⊆ Y) (hSD : S.card ≤ D)
    (G : Finset X → ExtPower D e F)
    (hG_mem : ∀ E, E ⊆ S → E.card = μ → G E ∈ extWedgeSubspace w E e)
    (hG_supp0 : μ = 0 → ∃ e' : ℕ, ∃ he : e = e' + 1,
      (fun K => G ∅ ⟨K.1, K.2.trans he.symm⟩) ∈ extSupport (e := e') w S)
    (hG_closed : 1 ≤ μ → ∀ E, E ⊆ S → E.card = μ - 1 →
      (∑ z ∈ S \ E, simpPosSign (F := F) E z • G (insert z E)) = 0) :
    ∃ Z : Finset X → ExtPower D e F,
      (∀ E, E ⊆ S → E.card = μ + 1 → Z E ∈ extWedgeSubspace w E e) ∧
      (∀ E, E ⊆ S → E.card = μ →
        G E = ∑ z ∈ S \ E, simpPosSign (F := F) E z • Z (insert z E)) := by
  -- Extend `S` to a `D`-subset `B ⊆ Y`!
  have hrem : D - S.card ≤ (Y \ S).card := by
    rw [card_sdiff, Finset.inter_eq_left.mpr hSY]; omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem
  let B := S ∪ R
  have hdisjSR : Disjoint S R := disjoint_of_subset_right hRsub Finset.disjoint_sdiff
  have hBcard : B.card = D := by rw [card_union_of_disjoint hdisjSR, hRcard]; omega
  have hBsub : B ⊆ Y := Finset.union_subset hSY (hRsub.trans Finset.sdiff_subset)
  let A := arcCols w B hBcard
  have hdet : IsUnit A.det := hw B hBcard hBsub
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  let fB := B.orderEmbOfFin hBcard
  let S₀ : Finset (Fin D) := univ.filter fun i => fB i ∈ S
  have hS₀_img : S₀.image fB = S := by
    ext x; simp only [S₀, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
    have hmem : x ∈ (B : Set X) := Finset.subset_union_left hx
    rw [← range_orderEmbOfFin B hBcard] at hmem; obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hx, rfl⟩
  have hpre : ∀ E : Finset X, E ⊆ S → (univ.filter fun i : Fin D => fB i ∈ E).image fB = E := by
    intro E hES; ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
    have hmem : x ∈ (B : Set X) := Finset.subset_union_left (hES hx)
    rw [← range_orderEmbOfFin B hBcard] at hmem; obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hx, rfl⟩
  -- Pull `G` back to `g₀ E₀ := extMap A⁻¹ (G (E₀.image fB))` on `E₀ ⊆ S₀`
  let g₀ : Finset (Fin D) → ExtPower D e F := fun E₀ => extMap A⁻¹ (G (E₀.image fB))
  -- For each Plücker coordinate `K` (`|K| = e`), solve `simpBdry (K.1 ∩ S₀)`!
  have hcoord : ∀ K : {U : Finset (Fin D) // U.card = e},
      ∃ uK : Finset (Fin D) → F,
        (∀ E₁, ¬ E₁ ⊆ K.1 → uK E₁ = 0) ∧
        (∀ E₀, E₀ ⊆ S₀ → E₀.card = μ →
          g₀ E₀ K = ∑ z ∈ S₀ \ E₀, simpPosSign (F := F) E₀ z * uK (insert z E₀)) := by
    intro K
    let T := K.1 ∩ S₀
    by_cases hT : T.Nonempty
    · let fK : Finset (Fin D) → F := fun E₀ => if E₀.card = μ then g₀ E₀ K else 0
      have hclosed : ∀ E₀, E₀ ⊆ T → simpBdry T fK E₀ = 0 := by
        intro E₀ hE₀T
        unfold simpBdry
        by_cases hμ0 : μ = 0
        · subst hμ0; refine sum_eq_zero fun z hz => ?_
          have hne : (insert z E₀).card ≠ 0 := by simp
          simp [fK, hne]
        · by_cases hcard : E₀.card = μ - 1
          · have hE₀S₀ : E₀ ⊆ S₀ := hE₀T.trans Finset.inter_subset_right
            have hE₀K : E₀ ⊆ K.1 := hE₀T.trans Finset.inter_subset_left
            have hES : E₀.image fB ⊆ S := by rw [← hS₀_img]; exact image_subset_image hE₀S₀
            have hEc : (E₀.image fB).card = μ - 1 := by rw [card_image_of_injective _ fB.injective, hcard]
            have h0 := hG_closed (by omega) (E₀.image fB) hES hEc
            have h0K : (extMap A⁻¹ (∑ z ∈ S \ E₀.image fB,
                simpPosSign (F := F) (E₀.image fB) z • G (insert z (E₀.image fB)))) K = 0 := by
              rw [h0, map_zero]; rfl
            rw [map_sum, Finset.sum_apply] at h0K
            rw [← h0K]
            -- Match sum over `T \ E₀` with sum over `S \ E₀.image fB` (terms with `z ∉ K.1` vanish by `hG_mem`!)
            have hSdiff : (S₀ \ E₀).image fB = S \ E₀.image fB := by
              rw [← hS₀_img]; ext x; simp only [mem_image, mem_sdiff]
              constructor
              · rintro ⟨i, ⟨hiS, hiE⟩, rfl⟩
                exact ⟨⟨i, hiS, rfl⟩, fun ⟨j, hjE, hj⟩ => hiE (fB.injective hj ▸ hjE)⟩
              · rintro ⟨⟨i, hiS, rfl⟩, hnot⟩
                exact ⟨i, ⟨hiS, fun hiE => hnot ⟨i, hiE, rfl⟩⟩, rfl⟩
            rw [← hSdiff, sum_image (fun _ _ _ _ h => fB.injective h)]
            symm
            have hsubT : T \ E₀ ⊆ S₀ \ E₀ := Finset.sdiff_subset_sdiff Finset.inter_subset_right Subset.rfl
            rw [← sum_subset hsubT]
            · refine sum_congr rfl fun z hz => ?_
              have hz_not : z ∉ E₀ := (mem_sdiff.mp hz).2
              have hins_c : (insert z E₀).card = μ := by rw [card_insert_of_notMem hz_not, hcard]; omega
              simp only [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, simpPosSign_image_orderEmb,
                ← Finset.image_insert, fK, hins_c, ↓reduceIte, g₀]
            · intro z hzS hznotT
              have hz_not : z ∉ E₀ := (mem_sdiff.mp hzS).2
              have hzS₀ : z ∈ S₀ := (mem_sdiff.mp hzS).1
              have hzK : z ∉ K.1 := fun h => hznotT (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h, hzS₀⟩, hz_not⟩)
              simp only [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.image_insert]
              have hins_sub : (insert z E₀).image fB ⊆ S := by
                rw [← hS₀_img]; exact image_subset_image (Finset.insert_subset hzS₀ hE₀S₀)
              have hins_c : ((insert z E₀).image fB).card = μ := by
                rw [card_image_of_injective _ fB.injective, card_insert_of_notMem hz_not, hcard]; omega
              have hmem := (extWedgeSubspace_arcCols_iff w B hBcard hdet (insert z E₀) _).mp
                (hG_mem _ hins_sub hins_c)
              have hvan : extMap A⁻¹ (G ((insert z E₀).image fB)) K = 0 :=
                (mem_extWedgeSubspace_stdBasis_iff (insert z E₀) _).mp hmem K
                  (fun hsub => hzK (hsub (mem_insert_self z E₀)))
              rw [hvan, mul_zero]
          · refine sum_eq_zero fun z hz => ?_
            have hz_not : z ∉ E₀ := (mem_sdiff.mp hz).2
            have hne : (insert z E₀).card ≠ μ := by rw [card_insert_of_notMem hz_not]; omega
            simp [fK, hne]
      obtain ⟨u_raw, hu_raw⟩ := simpBdry_exact_of_nonempty hT fK hclosed
      let uK : Finset (Fin D) → F := fun E₁ => if E₁ ⊆ K.1 then u_raw E₁ else 0
      refine ⟨uK, fun E₁ hnot => by simp [uK, hnot], fun E₀ hE₀S₀ hE₀c => ?_⟩
      by_cases hE₀K : E₀ ⊆ K.1
      · have hE₀T : E₀ ⊆ T := Finset.subset_inter hE₀K hE₀S₀
        have heq := hu_raw E₀ hE₀T
        simp only [fK, hE₀c, ↓reduceIte, simpBdry] at heq
        rw [heq]; symm
        have hsubT : T \ E₀ ⊆ S₀ \ E₀ := Finset.sdiff_subset_sdiff Finset.inter_subset_right Subset.rfl
        rw [← sum_subset hsubT]
        · refine sum_congr rfl fun z hz => ?_
          have hzK : z ∈ K.1 := (mem_inter.mp (mem_sdiff.mp hz).1).1
          simp [uK, Finset.insert_subset hzK hE₀K]
        · intro z hzS hznotT
          have hz_not : z ∉ E₀ := (mem_sdiff.mp hzS).2
          have hzS₀ : z ∈ S₀ := (mem_sdiff.mp hzS).1
          have hzK : z ∉ K.1 := fun h => hznotT (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h, hzS₀⟩, hz_not⟩)
          have hnot : ¬ insert z E₀ ⊆ K.1 := fun h => hzK (h (mem_insert_self z E₀))
          simp [uK, hnot]
      · -- `¬ E₀ ⊆ K.1`: BOTH sides are `0`!
        have hES : E₀.image fB ⊆ S := by rw [← hS₀_img]; exact image_subset_image hE₀S₀
        have hEc : (E₀.image fB).card = μ := by rw [card_image_of_injective _ fB.injective, hE₀c]
        have hmem := (extWedgeSubspace_arcCols_iff w B hBcard hdet E₀ _).mp (hG_mem _ hES hEc)
        dsimp only [g₀]; rw [(mem_extWedgeSubspace_stdBasis_iff E₀ _).mp hmem K hE₀K]; symm
        refine sum_eq_zero fun z _ => ?_
        have hnot : ¬ insert z E₀ ⊆ K.1 := fun h => hE₀K ((Finset.subset_insert z E₀).trans h)
        simp [uK, hnot]
    · -- `T = K.1 ∩ S₀ = ∅`, i.e., `Disjoint K.1 S₀`!
      have hdisjKS : Disjoint K.1 S₀ :=
        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hT)
      refine ⟨fun _ => 0, fun _ _ => rfl, fun E₀ hE₀S₀ hE₀c => ?_⟩
      simp only [mul_zero, Finset.sum_const_zero]
      by_cases hμ0 : μ = 0
      · obtain ⟨e', he, hsupp⟩ := hG_supp0 hμ0
        have hE₀0 : E₀ = ∅ := card_eq_zero.mp (hE₀c.trans hμ0)
        subst hE₀0; dsimp only [g₀]; simp only [Finset.image_empty]
        have hmem := (extSupport_arcCols_iff w B hBcard hdet S₀ _).mp (by rwa [hS₀_img])
        have h0 := (mem_extSupport_stdBasis_iff S₀ _).mp hmem ⟨K.1, K.2.trans he⟩ hdisjKS
        have hcast : extMap A⁻¹ (G ∅) K = extMap A⁻¹ (fun J => G ∅ ⟨J.1, J.2.trans he.symm⟩) ⟨K.1, K.2.trans he⟩ := by
          subst he; rfl
        rw [hcast, h0]
      · have hnot : ¬ E₀ ⊆ K.1 := by
          intro hsub
          obtain ⟨x, hxE⟩ := Finset.card_pos.mp (by omega : 0 < E₀.card)
          exact disjoint_left.mp hdisjKS (hsub hxE) (hE₀S₀ hxE)
        have hES : E₀.image fB ⊆ S := by rw [← hS₀_img]; exact image_subset_image hE₀S₀
        have hEc : (E₀.image fB).card = μ := by rw [card_image_of_injective _ fB.injective, hE₀c]
        have hmem := (extWedgeSubspace_arcCols_iff w B hBcard hdet E₀ _).mp (hG_mem _ hES hEc)
        exact (mem_extWedgeSubspace_stdBasis_iff E₀ _).mp hmem K hnot
  choose uK huK_supp huK_rec using hcoord
  let Z : Finset X → ExtPower D e F := fun E =>
    extMap A (fun K => uK K (univ.filter fun i : Fin D => fB i ∈ E))
  refine ⟨Z, ?_, ?_⟩
  · intro E hES hEc
    let E₁ := univ.filter fun i : Fin D => fB i ∈ E
    have hE₁_img : E₁.image fB = E := hpre E hES
    rw [← hE₁_img, extWedgeSubspace_arcCols_iff w B hBcard hdet, mem_extWedgeSubspace_stdBasis_iff]
    intro K hnot
    dsimp only [Z]
    have hflt : univ.filter (fun i : Fin D => fB i ∈ E₁.image fB) = E₁ := by ext i; simp
    have hmap : extMap A⁻¹ (extMap A (fun K => uK K (univ.filter fun i => fB i ∈ E₁.image fB))) =
        (fun K => uK K E₁) := by
      rw [hflt]
      have := congrArg (fun f => f (fun K => uK K E₁)) (extMap_mul A⁻¹ A)
      rw [Matrix.nonsing_inv_mul A hdet, extMap_one] at this; exact this.symm
    rw [hmap]; exact huK_supp K E₁ hnot
  · intro E hES hEc
    let E₀ := univ.filter fun i : Fin D => fB i ∈ E
    have hE₀_img : E₀.image fB = E := hpre E hES
    have hE₀_sub : E₀ ⊆ S₀ := fun i hi => by
      simp only [S₀, E₀, mem_filter, mem_univ, true_and] at hi ⊢; exact hES hi
    have hE₀_c : E₀.card = μ := by rw [← card_image_of_injective _ fB.injective, hE₀_img, hEc]
    -- Apply `extMap A` to the Plücker-coordinate equality `g₀ E₀ = ∑ z ∈ S₀ \ E₀, ...`!
    have hpull_eq : g₀ E₀ = ∑ z ∈ S₀ \ E₀, simpPosSign (F := F) E₀ z • (fun K => uK K (insert z E₀)) := by
      ext K; rw [huK_rec K E₀ hE₀_sub hE₀_c, Finset.sum_apply]
      exact sum_congr rfl fun _ _ => rfl
    have hmap_lhs : extMap A (g₀ E₀) = G E := by
      dsimp only [g₀]; rw [hE₀_img]
      have := congrArg (fun f => f (G E)) (extMap_mul A A⁻¹)
      rw [hAA, extMap_one] at this; exact this.symm
    rw [← hmap_lhs, hpull_eq, map_sum]
    have hSdiff : (S₀ \ E₀).image fB = S \ E := by
      rw [← hS₀_img, ← hE₀_img]; ext x; simp only [mem_image, mem_sdiff]
      constructor
      · rintro ⟨i, ⟨hiS, hiE⟩, rfl⟩
        exact ⟨⟨i, hiS, rfl⟩, fun ⟨j, hjE, hj⟩ => hiE (fB.injective hj ▸ hjE)⟩
      · rintro ⟨⟨i, hiS, rfl⟩, hnot⟩
        exact ⟨i, ⟨hiS, fun hiE => hnot ⟨i, hiE, rfl⟩⟩, rfl⟩
    rw [← hSdiff, sum_image (fun _ _ _ _ h => fB.injective h)]
    refine sum_congr rfl fun z _ => ?_
    rw [LinearMap.map_smul, ← hE₀_img, simpPosSign_image_orderEmb]
    congr 1; dsimp only [Z]
    have hflt : univ.filter (fun i : Fin D => fB i ∈ insert (fB z) (E₀.image fB)) = insert z E₀ := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, fB.injective.eq_iff]
      exact ⟨fun h => h.elim Or.inl (fun ⟨j, hj, heq⟩ => Or.inr (heq ▸ hj)),
        fun h => h.elim Or.inl (fun hi => Or.inr ⟨i, hi, rfl⟩)⟩
    rw [hflt]

/-- **Global Exactness of `extBdry` at `μ = 0` on an Arc (`b ≤ D`)**:
    Every supported array `c : Finset X → ExtPower D (e + 1) F` (`c I ∈ extSupport w I`) on `Y`
    is a boundary `c I = extBdry G ∅ I` of an alternating array `G ∈ C_{e+1}(1, b - 1)`. -/
theorem extBdry_exact_at_zero {D e b : ℕ} {Y : Finset X} {w : X → (Fin D → F)}
    (hw : IsArcOn Y w) (hDY : D ≤ Y.card) (hb : 1 ≤ b) (hbD : b ≤ D)
    (c : Finset X → ExtPower D (e + 1) F)
    (hc : ∀ I, I ⊆ Y → I.card = b → c I ∈ extSupport w I) :
    ∃ G : Finset X → Finset X → ExtPower D (e + 1) F,
      IsAltExtArray Y w (e + 1) 1 (b - 1) G ∧
      ∀ I, I ⊆ Y → I.card = b → c I = extBdry G ∅ I := by
  have hfib : ∀ S : {S : Finset X // S ⊆ Y ∧ S.card = b},
      ∃ Z : Finset X → ExtPower D (e + 1) F,
        (∀ E, E ⊆ S.1 → E.card = 1 → Z E ∈ extWedgeSubspace w E (e + 1)) ∧
        c S.1 = ∑ z ∈ S.1, simpPosSign (F := F) ∅ z • Z {z} := by
    intro S
    obtain ⟨Z, hZ_mem, hZ_rec⟩ := extBdry_exact_fiber (μ := 0) hw hDY S.2.1 (by omega)
      (fun _ => c S.1)
      (fun E _ hEc => by
        have hE0 := card_eq_zero.mp hEc; subst hE0
        simp only [extWedgeSubspace, card_empty, zero_le, ↓reduceDIte]
        refine ⟨fun J => c S.1 ⟨J.1, by simpa using J.2⟩, fun K => ?_⟩
        have h1 : ∀ (l : List (Fin D → F)), l = [] → ∀ (K' : {U : Finset (Fin D) // U.card = (e + 1 - 0) + l.length}), K.1 = K'.1 → c S.1 K = wedgeList l (fun J => c S.1 ⟨J.1, by simpa using J.2⟩) K' := by
          rintro _ rfl K' hK; exact congrArg (c S.1) (Subtype.ext hK)
        exact h1 _ (by simp [Finset.sort_empty]) _ rfl)
      (fun _ => ⟨e, rfl, hc S.1 S.2.1 S.2.2⟩)
      (fun h => absurd h (by omega))
    refine ⟨Z, hZ_mem, ?_⟩
    simpa [Finset.sdiff_empty] using hZ_rec ∅ (empty_subset S.1) rfl
  choose Zf hZf_mem hZf_rec using hfib
  let G : Finset X → Finset X → ExtPower D (e + 1) F := fun E I =>
    if h : E ∪ I ⊆ Y ∧ (E ∪ I).card = b then Zf ⟨E ∪ I, h⟩ E else 0
  refine ⟨G, ?_, ?_⟩
  · intro E I hEY hIY hdisj hEc hIc
    have hsub : E ∪ I ⊆ Y := Finset.union_subset hEY hIY
    have hcard : (E ∪ I).card = b := by rw [card_union_of_disjoint hdisj, hEc, hIc]; omega
    simp only [G, hsub, hcard, and_self, ↓reduceDIte]
    exact hZf_mem ⟨E ∪ I, hsub, hcard⟩ E Finset.subset_union_left hEc
  · intro I hIY hIc
    rw [hZf_rec ⟨I, hIY, hIc⟩]
    unfold extBdry
    refine sum_congr rfl fun z hz => ?_
    have hunion : insert z (∅ : Finset X) ∪ I.erase z = I := by
      ext x; simp only [mem_union, mem_insert, Finset.notMem_empty, or_false, mem_erase]
      by_cases hxz : x = z; subst hxz; simp [hz]; simp [hxz]
    simp only [G, hunion, hIY, hIc, and_self, ↓reduceDIte]; rfl

/-- **Global Exactness of `extBdry` at `μ ≥ 1` on an Arc (`μ + b ≤ D`)**:
    Every `∂`-closed array `G ∈ C_e(μ, b)` on `Y` is `∂`-exact: `G = ∂ Z` for some
    `Z ∈ C_e(μ + 1, b - 1)`. -/
theorem extBdry_exact_pos {D e μ b : ℕ} {Y : Finset X} {w : X → (Fin D → F)}
    (hw : IsArcOn Y w) (hDY : D ≤ Y.card) (hμ : 1 ≤ μ) (hb : 1 ≤ b) (hμbD : μ + b ≤ D)
    (G : Finset X → Finset X → ExtPower D e F)
    (hG : IsAltExtArray Y w e μ b G)
    (hclosed : ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 1 → I.card = b + 1 →
      extBdry G E I = 0) :
    ∃ Z : Finset X → Finset X → ExtPower D e F,
      IsAltExtArray Y w e (μ + 1) (b - 1) Z ∧
      ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ → I.card = b →
        G E I = extBdry Z E I := by
  have hfib : ∀ S : {S : Finset X // S ⊆ Y ∧ S.card = μ + b},
      ∃ Z : Finset X → ExtPower D e F,
        (∀ E, E ⊆ S.1 → E.card = μ + 1 → Z E ∈ extWedgeSubspace w E e) ∧
        (∀ E, E ⊆ S.1 → E.card = μ →
          G E (S.1 \ E) = ∑ z ∈ S.1 \ E, simpPosSign (F := F) E z • Z (insert z E)) := by
    intro S
    exact extBdry_exact_fiber (μ := μ) hw hDY S.2.1 (by omega)
      (fun E => G E (S.1 \ E))
      (fun E hES hEc => hG E (S.1 \ E) (hES.trans S.2.1) (Finset.sdiff_subset.trans S.2.1)
        Finset.disjoint_sdiff hEc (by rw [card_sdiff, Finset.inter_eq_left.mpr hES, S.2.2, hEc]; omega))
      (fun h => absurd h (by omega))
      (fun _ E hES hEc => by
        have hI_c : (S.1 \ E).card = b + 1 := by
          rw [card_sdiff, Finset.inter_eq_left.mpr hES, S.2.2, hEc]; omega
        have h0 := hclosed E (S.1 \ E) (hES.trans S.2.1) (Finset.sdiff_subset.trans S.2.1)
          Finset.disjoint_sdiff hEc hI_c
        rw [← h0]; unfold extBdry
        refine sum_congr rfl fun z _ => ?_
        have hsdiff : (S.1 \ E).erase z = S.1 \ insert z E := by
          ext x; simp [mem_erase, mem_sdiff, mem_insert]; tauto
        rw [hsdiff])
  choose Zf hZf_mem hZf_rec using hfib
  let Z : Finset X → Finset X → ExtPower D e F := fun E I =>
    if h : E ∪ I ⊆ Y ∧ (E ∪ I).card = μ + b then Zf ⟨E ∪ I, h⟩ E else 0
  refine ⟨Z, ?_, ?_⟩
  · intro E I hEY hIY hdisj hEc hIc
    have hsub : E ∪ I ⊆ Y := Finset.union_subset hEY hIY
    have hcard : (E ∪ I).card = μ + b := by rw [card_union_of_disjoint hdisj, hEc, hIc]; omega
    simp only [Z, hsub, hcard, and_self, ↓reduceDIte]
    exact hZf_mem ⟨E ∪ I, hsub, hcard⟩ E Finset.subset_union_left hEc
  · intro E I hEY hIY hdisj hEc hIc
    have hsub : E ∪ I ⊆ Y := Finset.union_subset hEY hIY
    have hcard : (E ∪ I).card = μ + b := by rw [card_union_of_disjoint hdisj, hEc, hIc]
    have hsdiff : (E ∪ I) \ E = I := Finset.union_sdiff_cancel_left hdisj
    have hrec := hZf_rec ⟨E ∪ I, hsub, hcard⟩ E Finset.subset_union_left hEc
    rw [hsdiff] at hrec
    rw [hrec]; unfold extBdry
    refine sum_congr rfl fun z hz => ?_
    have hunion : insert z E ∪ I.erase z = E ∪ I := by
      ext x; simp only [mem_union, mem_insert, mem_erase]
      by_cases hxz : x = z
      · subst hxz; simp [hz]
      · simp [hxz]
    simp only [Z, hunion, hsub, hcard, and_self, ↓reduceDIte]

end AlternatingComplex

end FiniteFieldFermat.ExteriorLiftingComplex
