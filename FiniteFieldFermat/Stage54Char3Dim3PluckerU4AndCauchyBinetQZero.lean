import FiniteFieldFermat.Stage53Char3Dim3WextAndQZeroBridge

/-!
# Stage 54: Characteristic-Free Cauchy–Binet `Q_x = 0` and Universal `4`-Dim Plücker Subspace `U_4^{univ} ⊆ W_ext`

This module advances BOTH branches of the Stage 53 Link 2 (`T2`) reduction interface at `r = 3`
(`ℙ^3`) with completely characteristic-free elementary algebra (zero division by `2` or `3`):

## Main Theorems

1. `cauchy_binet_3x3` & `ver2_dep_implies_totalQuadForm_eq_zero_P3` (**Theorem 54.1 — Route 2**):
   Over ANY field `F` (including `CharP F 3`), we prove the exact `3 × 3` Cauchy–Binet identity
   and deduce that for ANY Veronese-2 linear dependence `∑ y ∈ X₀, c y * (v y i * v y j) = 0`,
   the Stage 52 `S_2`-solution `x(C) = ∏ y ∈ C, c y` unconditionally satisfies
   `totalQuadForm X₀ α x u w = 0` for all `u, w : Fin 4 → F`.

2. `plucker_five_term_identity`, `pluckerVec7_solves_S1`, & `pluckerVec7_totalLinearForm_eq_zero`
   (**Theorem 54.2 — Route 1**):
   Over ANY field `F` (characteristic-free), on any `7`-subset `Z ⊂ ℙ^3`, the explicit
   Plücker-complement vector `pluckerVec7 Z v C = shuffleSign Z C * sortedDet4 v (Z \ C)`
   unconditionally solves BOTH `StarTensorSystem 1 Z (sortedDet3 v)` (via the `5`-term
   Grassmann–Plücker identity) AND `totalLinearForm Z (sortedDet3 v) (pluckerVec7 Z v) = 0`
   (via the `(4, 4)`-block Laplace expansion of a singular `8 × 8` matrix).

3. `U4Gen_solves_S1_and_totalLinearForm_eq_zero`, `U4Gen_mem_Wext`,
   `U4Gen_rowspace_relation`, & `U4Univ_finrank_eq_four` (**Theorem 54.3 — Route 1**):
   Over ANY field `F`, on any `8`-arc `Y ⊂ ℙ^3`, lifting `pluckerVec7 (Y.erase p) v` with sign
   `(-1)^{|{y ∈ Y | y < p}|}` yields `8` explicit generators `U4Gen Y v p` lying in
   `S_1(Y) ∩ {ℓ_z = 0}` (hence in `WextSystem Y` whenever `(2 : F) ≠ 0`), satisfying the `4`
   exact rowspace relations `∑ p ∈ Y, f (v p) • U4Gen Y v p = 0` for all `f : (Fin 4 → F) →ₗ[F] F`,
   and spanning a universal subspace `U4Univ Y v` of exact dimension `4`.
-/

namespace FiniteFieldFermat.Stage54Char3Dim3PluckerU4AndCauchyBinetQZero

open Finset Matrix
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge
open FiniteFieldFermat.Stage53Char3Dim3WextAndQZeroBridge

/-! ### Section 0: Canonical Sorted-Tuple Determinants and Shuffle Signs -/

section CanonicalDets

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- Canonical sorted `3`-subset cofactor functional `u ↦ det(v_{c_0}, v_{c_1}, v_{c_2}, u)`. -/
noncomputable def sortedDet3 (v : X → (Fin 4 → F)) (C : Finset X) : (Fin 4 → F) →ₗ[F] F :=
  if hC : C.card = 3 then
    let e := C.orderEmbOfFin hC
    { toFun := fun u => Matrix.det (Matrix.of ![v (e 0), v (e 1), v (e 2), u])
      map_add' := fun u₁ u₂ => by
        have h : Matrix.of ![v (e 0), v (e 1), v (e 2), u₁ + u₂] =
            Matrix.updateRow (Matrix.of ![v (e 0), v (e 1), v (e 2), u₁]) 3 (u₁ + u₂) := by
          ext i j; fin_cases i <;> simp
        rw [h, Matrix.det_updateRow_add]
        have h1 : Matrix.updateRow (Matrix.of ![v (e 0), v (e 1), v (e 2), u₁]) 3 u₁ =
            Matrix.of ![v (e 0), v (e 1), v (e 2), u₁] := by
          ext i j; fin_cases i <;> simp
        have h2 : Matrix.updateRow (Matrix.of ![v (e 0), v (e 1), v (e 2), u₁]) 3 u₂ =
            Matrix.of ![v (e 0), v (e 1), v (e 2), u₂] := by
          ext i j; fin_cases i <;> simp
        rw [h1, h2]
      map_smul' := fun r u => by
        have h : Matrix.of ![v (e 0), v (e 1), v (e 2), r • u] =
            Matrix.updateRow (Matrix.of ![v (e 0), v (e 1), v (e 2), u]) 3 (r • u) := by
          ext i j; fin_cases i <;> simp
        rw [h, Matrix.det_updateRow_smul]
        have h1 : Matrix.updateRow (Matrix.of ![v (e 0), v (e 1), v (e 2), u]) 3 u =
            Matrix.of ![v (e 0), v (e 1), v (e 2), u] := by
          ext i j; fin_cases i <;> simp
        rw [h1, smul_eq_mul, RingHom.id_apply] }
  else 0

lemma sortedDet3_apply (v : X → (Fin 4 → F)) {C : Finset X} (hC : C.card = 3) (u : Fin 4 → F) :
    sortedDet3 v C u =
      Matrix.det (Matrix.of ![v (C.orderEmbOfFin hC 0), v (C.orderEmbOfFin hC 1),
        v (C.orderEmbOfFin hC 2), u]) := by
  simp [sortedDet3, hC]

lemma sortedDet3_vanish_mem (v : X → (Fin 4 → F)) {C : Finset X} (hC : C.card = 3)
    {c : X} (hc : c ∈ C) : sortedDet3 v C (v c) = 0 := by
  rw [sortedDet3_apply v hC]
  have hmem : c ∈ Set.range (C.orderEmbOfFin hC) := by
    rw [Finset.range_orderEmbOfFin]; exact hc
  rcases hmem with ⟨k, rfl⟩
  fin_cases k
  · exact Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl

/-- Canonical sorted `4`-subset determinant `det(v_{b_0}, v_{b_1}, v_{b_2}, v_{b_3})`. -/
noncomputable def sortedDet4 (v : X → (Fin 4 → F)) (B : Finset X) : F :=
  if hB : B.card = 4 then
    let e := B.orderEmbOfFin hB
    Matrix.det (Matrix.of ![v (e 0), v (e 1), v (e 2), v (e 3)])
  else 0

lemma sortedDet4_eq (v : X → (Fin 4 → F)) {B : Finset X} (hB : B.card = 4) :
    sortedDet4 v B =
      Matrix.det (Matrix.of ![v (B.orderEmbOfFin hB 0), v (B.orderEmbOfFin hB 1),
        v (B.orderEmbOfFin hB 2), v (B.orderEmbOfFin hB 3)]) := by
  simp [sortedDet4, hB]

lemma sortedDet4_ne_zero_of_isArcOn {S : Finset X} {v : X → (Fin 4 → F)}
    (hv : IsArcOn S v) {B : Finset X} (hBS : B ⊆ S) (hB : B.card = 4) :
    sortedDet4 v B ≠ 0 := by
  rw [sortedDet4_eq v hB]
  have hmat : Matrix.of ![v (B.orderEmbOfFin hB 0), v (B.orderEmbOfFin hB 1),
      v (B.orderEmbOfFin hB 2), v (B.orderEmbOfFin hB 3)] = (arcCols v B hB)ᵀ := by
    ext i j; fin_cases i <;> rfl
  rw [hmat, Matrix.det_transpose]
  exact (hv B hB hBS).ne_zero

/-- `3 × 3` subdeterminant of `A : Fin 3 → X → F` on a `3`-subset `C`. -/
noncomputable def detSub3 (A : Fin 3 → X → F) (C : Finset X) : F :=
  if hC : C.card = 3 then
    Matrix.det (Matrix.of (fun a b : Fin 3 => A a (C.orderEmbOfFin hC b)))
  else 0

/-- Inversion count of `C` inside `Z`: number of pairs `(c, b) ∈ C × (Z \ C)` with `b < c`. -/
def shuffleInvCount (Z C : Finset X) : ℕ :=
  ∑ c ∈ C, ((Z \ C).filter (fun b => b < c)).card

/-- Shuffle sign `(-1)^{shuffleInvCount Z C} ∈ F`. -/
def shuffleSign (Z C : Finset X) : F :=
  (-1 : F) ^ (shuffleInvCount Z C)

lemma shuffleSign_sq (Z C : Finset X) : (shuffleSign (F := F) Z C) ^ 2 = 1 := by
  unfold shuffleSign
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

end CanonicalDets

/-! ### Section 1: Theorem 54.1 — Characteristic-Free `3 × 3` Cauchy–Binet & `Ver_2 ⟹ Q_x = 0` -/

section Theorem54_1

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

omit [LinearOrder X] in
/-- Helper: for any non-injective `f : Fin 3 → X`, the alternating sum
    `∑ σ : Equiv.Perm (Fin 3), sign σ • ∏ a, B (σ a) (f a)` vanishes over ANY field. -/
private lemma alt_prod_eq_zero_of_not_injective (B : Fin 3 → X → F) {f : Fin 3 → X}
    (hni : ¬ Function.Injective f) :
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (f a) = 0 := by
  have hdet :
      Matrix.det (Matrix.of (fun a b : Fin 3 => B a (f b))) =
        ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (f a) := by
    rw [Matrix.det_apply]
    rfl
  rw [← hdet]
  simp only [Function.Injective, not_forall] at hni
  rcases hni with ⟨i, j, hfeq, hij⟩
  exact Matrix.det_zero_of_column_eq hij (fun a => by simp [hfeq])

/-- **Characteristic-Free `3 × 3` Cauchy–Binet Identity**:
    For any finite set `X₀`, weights `c : X → F`, and two `3 × X₀` matrices `A, B : Fin 3 → X → F`,
    `det (∑ y ∈ X₀, c y * A_a(y) B_b(y)) = ∑ C ∈ X₀.powersetCard 3, (∏ y ∈ C, c y) * det(A|_C) * det(B|_C)`.
    Holds over ANY field (no division by `2`, `3`, or `6`). -/
theorem cauchy_binet_3x3 (X₀ : Finset X) (c : X → F) (A B : Fin 3 → X → F) :
    Matrix.det (Matrix.of (fun a b : Fin 3 => ∑ y ∈ X₀, c y * (A a y * B b y))) =
      ∑ C ∈ X₀.powersetCard 3, (∏ y ∈ C, c y) * detSub3 A C * detSub3 B C := by
  let S3 := Fintype.piFinset (fun _ : Fin 3 => X₀)
  -- Step 1: Expand det(M) = det(Mᵀ) into a sum over `f ∈ S3` and `σ ∈ Perm (Fin 3)`.
  have hstep1 :
      Matrix.det (Matrix.of (fun a b : Fin 3 => ∑ y ∈ X₀, c y * (A a y * B b y))) =
        ∑ f ∈ S3, (∏ a : Fin 3, c (f a) * A a (f a)) *
          ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (f a) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin 3),
        ∏ a : Fin 3, (Matrix.of (fun a b : Fin 3 => ∑ y ∈ X₀, c y * (A a y * B b y)))ᵀ (σ a) a =
          ∑ f ∈ S3, (∏ a : Fin 3, c (f a) * A a (f a)) * ∏ a : Fin 3, B (σ a) (f a) := by
      intro σ
      have h1 : ∏ a : Fin 3, (Matrix.of (fun a b : Fin 3 => ∑ y ∈ X₀, c y * (A a y * B b y)))ᵀ (σ a) a =
          ∏ a : Fin 3, ∑ y ∈ X₀, c y * (A a y * B (σ a) y) := rfl
      rw [h1, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => by ring
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  rw [hstep1]
  -- Step 2: Drop non-injective `f ∈ S3` using `alt_prod_eq_zero_of_not_injective`.
  have hstep2 :
      ∑ f ∈ S3, (∏ a : Fin 3, c (f a) * A a (f a)) *
          (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (f a)) =
        ∑ f ∈ S3.filter (fun f => Function.Injective f),
          (∏ a : Fin 3, c (f a) * A a (f a)) *
            (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (f a)) := by
    symm
    refine Finset.sum_subset (filter_subset _ _) fun f hfS hfnot => ?_
    have hni : ¬ Function.Injective f := fun hinj => hfnot (mem_filter.mpr ⟨hfS, hinj⟩)
    rw [alt_prod_eq_zero_of_not_injective B hni, mul_zero]
  rw [hstep2]
  -- Step 3: Fiber injective `f ∈ S3` by their 3-element image `C = Finset.univ.image f ∈ X₀.powersetCard 3`.
  have hfiber :
      ∑ f ∈ S3.filter (fun f => Function.Injective f),
          (∏ a : Fin 3, c (f a) * A a (f a)) *
            (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (f a)) =
        ∑ C ∈ X₀.powersetCard 3,
          ∑ f ∈ (S3.filter (fun f => Function.Injective f)).filter (fun f => Finset.univ.image f = C),
            (∏ a : Fin 3, c (f a) * A a (f a)) *
              (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (f a)) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun f hf => ?_) _
    rcases mem_filter.mp hf with ⟨hfS, hinj⟩
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases mem_image.mp hx with ⟨a, _, rfl⟩
      exact (Fintype.mem_piFinset.mp hfS) a
    · rw [card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hfiber]
  -- Step 4: On each fiber over `C`, reindex `f = e ∘ τ` for `τ ∈ Perm (Fin 3)` and factor!
  refine Finset.sum_congr rfl fun C hC => ?_
  have hCsub : C ⊆ X₀ := (mem_powersetCard.mp hC).1
  have hCcard : C.card = 3 := (mem_powersetCard.mp hC).2
  let e := C.orderEmbOfFin hCcard
  have hbij :
      ∑ f ∈ (S3.filter (fun f => Function.Injective f)).filter (fun f => Finset.univ.image f = C),
          (∏ a : Fin 3, c (f a) * A a (f a)) *
            (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (f a)) =
        ∑ τ : Equiv.Perm (Fin 3),
          (∏ a : Fin 3, c (e (τ a)) * A a (e (τ a))) *
            (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (e (τ a))) := by
    symm
    refine Finset.sum_bij (fun τ _ => fun a => e (τ a)) ?_ ?_ ?_ ?_
    · intro τ _
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun a =>
        hCsub (Finset.orderEmbOfFin_mem C hCcard (τ a))), e.injective.comp τ.injective⟩, ?_⟩
      ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem C hCcard (τ a)
      · intro hx
        have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨b, rfl⟩
        exact ⟨τ.symm b, by simp⟩
    · intro τ₁ _ τ₂ _ h
      exact Equiv.ext fun a => e.injective (congr_fun h a)
    · intro f hf
      rcases mem_filter.mp hf with ⟨hf1, himg⟩
      rcases mem_filter.mp hf1 with ⟨_, hinj⟩
      have hmem_e : ∀ a : Fin 3, ∃ b : Fin 3, e b = f a := by
        intro a
        have hfa : f a ∈ C := by rw [← himg]; exact mem_image_of_mem f (mem_univ a)
        have hrg : f a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hfa
        exact hrg
      choose g hg using hmem_e
      have hginj : Function.Injective g := by
        intro a₁ a₂ h
        exact hinj (by rw [← hg a₁, ← hg a₂, h])
      let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      exact ⟨τ, mem_univ τ, funext fun a => hg a⟩
    · intro τ _; rfl
  rw [hbij]
  -- Now factor out `∏ y ∈ C, c y` and shift `σ ↦ ρ * τ`!
  have hterm : ∀ τ : Equiv.Perm (Fin 3),
      (∏ a : Fin 3, c (e (τ a)) * A a (e (τ a))) *
          (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (e (τ a))) =
        (∏ y ∈ C, c y) * ((Equiv.Perm.sign τ : ℤ) • ∏ a : Fin 3, A a (e (τ a))) * detSub3 B C := by
    intro τ
    have hcprod : ∏ a : Fin 3, c (e (τ a)) = ∏ y ∈ C, c y := by
      have h1 : ∏ a : Fin 3, c (e (τ a)) = ∏ b : Fin 3, c (e b) :=
        Fintype.prod_equiv τ _ (fun b => c (e b)) (fun _ => rfl)
      rw [h1]
      refine Finset.prod_bij (fun b _ => e b) (fun b _ => Finset.orderEmbOfFin_mem C hCcard b)
        (fun _ _ _ _ h => e.injective h) (fun y hy => ?_) (fun _ _ => rfl)
      have hrg : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
      rcases hrg with ⟨b, rfl⟩
      exact ⟨b, mem_univ b, rfl⟩
    have hBsum :
        ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (e (τ a)) =
          (Equiv.Perm.sign τ : ℤ) • detSub3 B C := by
      have hreindex :
          ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin 3, B (σ a) (e (τ a)) =
            ∑ ρ : Equiv.Perm (Fin 3),
              (Equiv.Perm.sign (ρ * τ) : ℤ) • ∏ a : Fin 3, B ((ρ * τ) a) (e (τ a)) := by
        symm
        exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
      rw [hreindex]
      have hdetB : detSub3 B C =
          ∑ ρ : Equiv.Perm (Fin 3), (Equiv.Perm.sign ρ : ℤ) • ∏ b : Fin 3, B (ρ b) (e b) := by
        simp only [detSub3, hCcard, ↓reduceDIte, Matrix.det_apply]
        rfl
      rw [hdetB, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hprodB : ∏ a : Fin 3, B ((ρ * τ) a) (e (τ a)) = ∏ b : Fin 3, B (ρ b) (e b) :=
        Fintype.prod_equiv τ _ (fun b => B (ρ b) (e b)) (fun a => by simp)
      rw [hprodB, map_mul, Units.val_mul, mul_comm, mul_smul]
    rw [Finset.prod_mul_distrib, hcprod, hBsum]
    simp only [zsmul_eq_mul]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdetA : detSub3 A C =
      ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℤ) • ∏ a : Fin 3, A a (e (τ a)) := by
    simp only [detSub3, hCcard, ↓reduceDIte]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  rw [hdetA]

/-- Helper: cofactor expansion of `det ![w₀, w₁, w₂, Pi.single r 1]` along the 4th row `Pi.single r 1`. -/
private lemma det4_last_single (w : Fin 3 → Fin 4 → F) (r : Fin 4) :
    Matrix.det (Matrix.of ![w 0, w 1, w 2, Pi.single r 1]) =
      (-1 : F) ^ (3 + (r : ℕ)) *
        Matrix.det (Matrix.of (fun a b : Fin 3 => w b (r.succAbove a))) := by
  let M : Matrix (Fin 4) (Fin 4) F := Matrix.of ![w 0, w 1, w 2, Pi.single r 1]
  rw [Matrix.det_succ_row M 3]
  rw [Finset.sum_eq_single r]
  · have hM3r : M 3 r = 1 := by simp [M]
    have hsub : M.submatrix (Fin.succAbove (3 : Fin 4)) r.succAbove =
        (Matrix.of (fun a b : Fin 3 => w b (r.succAbove a)))ᵀ := by
      ext a b
      fin_cases a <;> simp [M, Matrix.submatrix, Fin.succAbove]
    rw [hM3r, mul_one, hsub, Matrix.det_transpose]
    rfl
  · intro j _ hjr
    have hM3j : M 3 j = 0 := by simp [M, Pi.single_eq_of_ne hjr]
    simp [hM3j]
  · intro hr; exact (hr (mem_univ r)).elim

/-- **Theorem 54.1 (Characteristic-Free `Ver_2 ⟹ Q_x = 0` via Cauchy–Binet)**:
    Over ANY field `F` (including `CharP F 3`), if `c : X → F` satisfies the Veronese-2 linear
    dependence `∑ y ∈ X₀, c y * (v y i * v y j) = 0` for all `i, j : Fin 4`, and `α` agrees with
    `sortedDet3 v` up to a sign `s` (`s^2 = 1`) on every `3`-subset of `X₀`, then
    `x(C) := ∏ y ∈ C, c y` unconditionally satisfies `totalQuadForm X₀ α x u w = 0`
    for ALL `u, w : Fin 4 → F`. -/
theorem ver2_dep_implies_totalQuadForm_eq_zero_P3
    {X₀ : Finset X} {v : X → (Fin 4 → F)}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_sign : ∀ C ∈ X₀.powersetCard 3, ∃ s : F, s ^ 2 = 1 ∧ ∀ u, α C u = s * sortedDet3 v C u)
    (c : X → F)
    (hver2 : ∀ i j : Fin 4, ∑ y ∈ X₀, c y * (v y i * v y j) = 0)
    (u w : Fin 4 → F) :
    totalQuadForm X₀ α (fun C => ∏ y ∈ C, c y) u w = 0 := by
  have hbasis : ∀ r s : Fin 4,
      totalQuadForm X₀ α (fun C => ∏ y ∈ C, c y) (Pi.single r 1) (Pi.single s 1) = 0 := by
    intro r s
    unfold totalQuadForm
    let A : Fin 3 → X → F := fun a y => v y (r.succAbove a)
    let B : Fin 3 → X → F := fun b y => v y (s.succAbove b)
    have hcb := cauchy_binet_3x3 X₀ c A B
    have hM0 : Matrix.of (fun a b : Fin 3 => ∑ y ∈ X₀, c y * (A a y * B b y)) = 0 := by
      ext a b
      simp only [Matrix.of_apply, Matrix.zero_apply, A, B]
      exact hver2 (r.succAbove a) (s.succAbove b)
    rw [hM0, Matrix.det_zero] at hcb
    have hsum_eq :
        ∑ C ∈ X₀.powersetCard 3,
            (∏ y ∈ C, c y) * α C (Pi.single r 1) * α C (Pi.single s 1) =
          ((-1 : F) ^ (3 + (r : ℕ)) * (-1 : F) ^ (3 + (s : ℕ))) *
            ∑ C ∈ X₀.powersetCard 3, (∏ y ∈ C, c y) * detSub3 A C * detSub3 B C := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hCcard : C.card = 3 := (mem_powersetCard.mp hC).2
      rcases hα_sign C hC with ⟨sgn, hsgn2, hsgn⟩
      rw [hsgn (Pi.single r 1), hsgn (Pi.single s 1)]
      rw [sortedDet3_apply v hCcard, sortedDet3_apply v hCcard]
      rw [det4_last_single (fun b => v (C.orderEmbOfFin hCcard b)) r]
      rw [det4_last_single (fun b => v (C.orderEmbOfFin hCcard b)) s]
      have hA : detSub3 A C = Matrix.det (Matrix.of (fun a b : Fin 3 =>
          v (C.orderEmbOfFin hCcard b) (r.succAbove a))) := by
        simp [detSub3, hCcard, A]
      have hB : detSub3 B C = Matrix.det (Matrix.of (fun a b : Fin 3 =>
          v (C.orderEmbOfFin hCcard b) (s.succAbove a))) := by
        simp [detSub3, hCcard, B]
      rw [hA, hB]
      have hcalc :
          (∏ y ∈ C, c y) *
              (sgn * ((-1 : F) ^ (3 + (r : ℕ)) *
                Matrix.det (Matrix.of (fun a b : Fin 3 => v (C.orderEmbOfFin hCcard b) (r.succAbove a))))) *
              (sgn * ((-1 : F) ^ (3 + (s : ℕ)) *
                Matrix.det (Matrix.of (fun a b : Fin 3 => v (C.orderEmbOfFin hCcard b) (s.succAbove a))))) =
            sgn ^ 2 * (((-1 : F) ^ (3 + (r : ℕ)) * (-1 : F) ^ (3 + (s : ℕ))) *
              ((∏ y ∈ C, c y) *
                Matrix.det (Matrix.of (fun a b : Fin 3 => v (C.orderEmbOfFin hCcard b) (r.succAbove a))) *
                Matrix.det (Matrix.of (fun a b : Fin 3 => v (C.orderEmbOfFin hCcard b) (s.succAbove a))))) := by
        ring
      rw [hcalc, hsgn2, one_mul]
    rw [hsum_eq, ← hcb, mul_zero]
  have hu : u = ∑ r : Fin 4, u r • Pi.single r (1 : F) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hw : w = ∑ s : Fin 4, w s • Pi.single s (1 : F) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  unfold totalQuadForm
  conv_lhs => rw [hu, hw]
  simp only [map_sum, map_smul, smul_eq_mul]
  calc ∑ C ∈ X₀.powersetCard 3,
        (∏ y ∈ C, c y) * (∑ r : Fin 4, u r * α C (Pi.single r 1)) *
          (∑ s : Fin 4, w s * α C (Pi.single s 1))
      = ∑ C ∈ X₀.powersetCard 3, ∑ r : Fin 4, ∑ s : Fin 4,
          u r * w s * ((∏ y ∈ C, c y) * α C (Pi.single r 1) * α C (Pi.single s 1)) := by
        refine Finset.sum_congr rfl fun C _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ r : Fin 4, ∑ s : Fin 4, u r * w s *
          totalQuadForm X₀ α (fun C => ∏ y ∈ C, c y) (Pi.single r 1) (Pi.single s 1) := by
        unfold totalQuadForm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
        rw [hbasis r s, mul_zero]

end Theorem54_1

/-! ### Section 2: Theorem 54.2 — Characteristic-Free `5`-Term Plücker Identity & `7`-Set `W_ext` Solution -/

section Theorem54_2

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **5-Term Grassmann–Plücker Identity in `F^4`** (characteristic-free):
    For any `5` vectors `f : Fin 5 → (Fin 4 → F)`,
    `∑ j : Fin 5, (-1)^j * det(f_{j.succAbove 0}, ..., f_{j.succAbove 3}) • f j = 0`. -/
theorem plucker_five_term_identity (f : Fin 5 → (Fin 4 → F)) :
    ∑ j : Fin 5, ((-1 : F) ^ (j : ℕ) *
      Matrix.det (Matrix.of (fun i : Fin 4 => f (j.succAbove i)))) • f j = 0 := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  let M : Matrix (Fin 5) (Fin 5) F :=
    Matrix.of (fun j c : Fin 5 => Fin.cases (f j k) (fun i => f j i) c)
  have hdet0 : M.det = 0 :=
    Matrix.det_zero_of_column_eq (i := (0 : Fin 5)) (j := k.succ) (Fin.succ_ne_zero k).symm
      (fun j => by simp [M])
  rw [Matrix.det_succ_column_zero M] at hdet0
  have hterm : ∀ j : Fin 5,
      (-1 : F) ^ (j : ℕ) * M j 0 * (M.submatrix j.succAbove Fin.succ).det =
        (-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of (fun i : Fin 4 => f (j.succAbove i))) * f j k := by
    intro j
    have hM0 : M j 0 = f j k := by simp [M]
    have hsub : M.submatrix j.succAbove Fin.succ = Matrix.of (fun i : Fin 4 => f (j.succAbove i)) := by
      ext i c; simp [M, Matrix.submatrix]
    rw [hM0, hsub]
    ring
  simpa [hterm] using hdet0

/-- The canonical `7`-set Plücker-complement vector on `3`-subsets of `Z`:
    `pluckerVec7 Z v C := shuffleSign Z C * sortedDet4 v (Z \ C)` for `C ∈ Z.powersetCard 3`
    (and `0` otherwise). -/
noncomputable def pluckerVec7 (Z : Finset X) (v : X → (Fin 4 → F)) (C : Finset X) : F :=
  if C ∈ Z.powersetCard 3 then shuffleSign Z C * sortedDet4 v (Z \ C) else 0

/-- Helper: inserting `w ∉ A` into a `2`-element set `A` sorts `(a₀, a₁, w)` with sign
    `(-1)^{|{a ∈ A | w < a}|}`. -/
private lemma sortedDet3_insert_pair (v : X → (Fin 4 → F)) {A : Finset X} (hA : A.card = 2)
    {w : X} (hwA : w ∉ A) (u : Fin 4 → F) :
    sortedDet3 v (insert w A) u =
      (-1 : F) ^ ((A.filter (fun a => w < a)).card) *
        Matrix.det (Matrix.of ![v (A.orderEmbOfFin hA 0), v (A.orderEmbOfFin hA 1), v w, u]) := by
  have hC : (insert w A).card = 3 := by rw [card_insert_of_notMem hwA, hA]
  rw [sortedDet3_apply v hC]
  set a₀ := A.orderEmbOfFin hA 0
  set a₁ := A.orderEmbOfFin hA 1
  have ha₀₁ : a₀ < a₁ := (A.orderEmbOfFin hA).strictMono (by decide : (0 : Fin 2) < 1)
  have hA_eq : A = {a₀, a₁} := by
    ext x
    constructor
    · intro hx
      have hrg : x ∈ Set.range (A.orderEmbOfFin hA) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hrg with ⟨i, rfl⟩
      fin_cases i <;> simp [a₀, a₁]
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.orderEmbOfFin_mem A hA 0
      · exact Finset.orderEmbOfFin_mem A hA 1
  have hwa₀ : w ≠ a₀ := fun h => hwA (h ▸ Finset.orderEmbOfFin_mem A hA 0)
  have hwa₁ : w ≠ a₁ := fun h => hwA (h ▸ Finset.orderEmbOfFin_mem A hA 1)
  have he : ∀ (x₀ x₁ x₂ : X), x₀ < x₁ → x₁ < x₂ → insert w A = {x₀, x₁, x₂} →
      (insert w A).orderEmbOfFin hC 0 = x₀ ∧
      (insert w A).orderEmbOfFin hC 1 = x₁ ∧
      (insert w A).orderEmbOfFin hC 2 = x₂ := by
    intro x₀ x₁ x₂ h01 h12 hset
    let g : Fin 3 ↪o X :=
      OrderEmbedding.ofStrictMono ![x₀, x₁, x₂] (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [h01.trans h12])
    have hrg : Set.range g = ((insert w A : Finset X) : Set X) := by
      have hcoe : ((insert w A : Finset X) : Set X) = (({x₀, x₁, x₂} : Finset X) : Set X) :=
        congr_arg (fun s : Finset X => (s : Set X)) hset
      rw [hcoe]
      ext y; simp only [Set.mem_range, mem_coe, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have huniq : (insert w A).orderEmbOfFin hC = g := by
      have h1 := Finset.range_orderEmbOfFin (insert w A) hC
      exact OrderEmbedding.eq_of_range_eq (h1.trans hrg.symm)
    rw [huniq]; exact ⟨rfl, rfl, rfl⟩
  rcases lt_or_gt_of_ne hwa₀ with hlt0 | hgt0
  · -- Case 1: w < a₀ < a₁
    have hfilt : (A.filter (fun a => w < a)).card = 2 := by
      rw [hA_eq, filter_insert, filter_singleton]
      simp [hlt0, hlt0.trans ha₀₁, card_pair (ne_of_lt ha₀₁)]
    have hset : insert w A = {w, a₀, a₁} := by rw [hA_eq]
    rcases he w a₀ a₁ hlt0 ha₀₁ hset with ⟨h0, h1, h2⟩
    rw [h0, h1, h2, hfilt]
    norm_num
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2
    have hmat : Matrix.of ![v w, v a₀, v a₁, u] =
        (Matrix.of ![v a₀, v a₁, v w, u]).submatrix σ id := by
      ext i j; fin_cases i <;> simp [σ, Matrix.submatrix, Equiv.swap_apply_def]
    rw [hmat, Matrix.det_permute]
    have hsgn : Equiv.Perm.sign σ = 1 := by decide
    simp [hsgn]
  · rcases lt_or_gt_of_ne hwa₁ with hlt1 | hgt1
    · -- Case 2: a₀ < w < a₁
      have hfilt : (A.filter (fun a => w < a)).card = 1 := by
        rw [hA_eq, filter_insert, filter_singleton]
        simp [not_lt.mpr (le_of_lt hgt0), hlt1]
      have hset : insert w A = {a₀, w, a₁} := by
        rw [hA_eq]; ext x; simp only [mem_insert, mem_singleton]; tauto
      rcases he a₀ w a₁ hgt0 hlt1 hset with ⟨h0, h1, h2⟩
      rw [h0, h1, h2, hfilt]
      norm_num
      have hmat : Matrix.of ![v a₀, v w, v a₁, u] =
          (Matrix.of ![v a₀, v a₁, v w, u]).submatrix (Equiv.swap 1 2) id := by
        ext i j; fin_cases i <;> simp [Matrix.submatrix, Equiv.swap_apply_def]
      rw [hmat, Matrix.det_permute]
      have hsgn : Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2) = -1 := by decide
      simp [hsgn]
    · -- Case 3: a₀ < a₁ < w
      have hfilt : (A.filter (fun a => w < a)).card = 0 := by
        rw [hA_eq, filter_insert, filter_singleton]
        simp [not_lt.mpr (le_of_lt hgt0), not_lt.mpr (le_of_lt hgt1)]
      have hset : insert w A = {a₀, a₁, w} := by
        rw [hA_eq]; ext x; simp only [mem_insert, mem_singleton]; tauto
      rcases he a₀ a₁ w ha₀₁ hgt1 hset with ⟨h0, h1, h2⟩
      rw [h0, h1, h2, hfilt]
      norm_num

/-- Helper: exact inversion-count identity for `insert w A` inside `Z`. -/
private lemma shuffleInvCount_insert_pair {Z A : Finset X} {w : X}
    (hwZ : w ∈ Z) (hwA : w ∉ A) :
    shuffleInvCount Z (insert w A) + (A.filter (fun a => w < a)).card =
      (((Z \ A).filter (fun b => b < w)).card) + ∑ a ∈ A, ((Z \ A).filter (fun b => b < a)).card := by
  unfold shuffleInvCount
  rw [Finset.sum_insert hwA]
  have hsdiff_w : Z \ insert w A = (Z \ A).erase w := by
    ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
  rw [hsdiff_w]
  have h1 : (((Z \ A).erase w).filter (fun b => b < w)).card =
      ((Z \ A).filter (fun b => b < w)).card := by
    congr 1; ext x; simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩
  rw [h1]
  have h2 : ∑ a ∈ A, (((Z \ A).erase w).filter (fun b => b < a)).card +
      (A.filter (fun a => w < a)).card =
      ∑ a ∈ A, ((Z \ A).filter (fun b => b < a)).card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hwB : w ∈ Z \ A := mem_sdiff.mpr ⟨hwZ, hwA⟩
    by_cases hwa : w < a
    · simp only [hwa, ↓reduceIte]
      have heq : ((Z \ A).erase w).filter (fun b => b < a) =
          ((Z \ A).filter (fun b => b < a)).erase w := by
        ext x; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_add_one (mem_filter.mpr ⟨hwB, hwa⟩)]
    · simp only [hwa, ↓reduceIte, add_zero]
      congr 1; ext x; simp only [mem_filter, mem_erase]
      refine ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨?_, hx⟩, hlt⟩⟩
      rintro rfl; exact hwa hlt
  omega

/-- Helper: `orderEmbOfFin` of `B.erase (B.orderEmbOfFin hB j)` is `B.orderEmbOfFin hB ∘ j.succAbove`. -/
private lemma orderEmbOfFin_erase_eq_succAbove {B : Finset X} {n : ℕ} (hB : B.card = n + 1)
    (j : Fin (n + 1)) (hBe : (B.erase (B.orderEmbOfFin hB j)).card = n) :
    (B.erase (B.orderEmbOfFin hB j)).orderEmbOfFin hBe =
      (Fin.succAboveOrderEmb j).trans (B.orderEmbOfFin hB) := by
  apply OrderEmbedding.eq_of_range_eq
  rw [Finset.range_orderEmbOfFin]
  ext x
  simp only [mem_coe, mem_erase, Set.mem_range, RelEmbedding.trans_apply]
  constructor
  · rintro ⟨hne, hxB⟩
    have hrg : x ∈ Set.range (B.orderEmbOfFin hB) := by
      rw [Finset.range_orderEmbOfFin]; exact hxB
    rcases hrg with ⟨k, rfl⟩
    have hkj : k ≠ j := fun h => hne (congr_arg _ h)
    rcases Fin.exists_succAbove_eq hkj with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne j i ((B.orderEmbOfFin hB).injective h),
      Finset.orderEmbOfFin_mem B hB (j.succAbove i)⟩

/-- **Theorem 54.2a (`pluckerVec7` Unconditionally Solves `S_1`)**:
    Over ANY field `F` (characteristic-free), on ANY `7`-element set `Z ⊂ ℙ^3`,
    `pluckerVec7 Z v` solves `StarTensorSystem 1 Z (sortedDet3 v)`. -/
theorem pluckerVec7_solves_S1 {Z : Finset X} (hZ : Z.card = 7) (v : X → (Fin 4 → F)) :
    StarTensorSystem 1 Z (sortedDet3 v) (pluckerVec7 Z v) := by
  intro A hAZ hAcard ξ
  set B := Z \ A
  have hBcard : B.card = 5 := by
    rw [card_sdiff_of_subset hAZ, hZ, hAcard]
  let eB := B.orderEmbOfFin hBcard
  set a₀ := A.orderEmbOfFin hAcard 0
  set a₁ := A.orderEmbOfFin hAcard 1
  set cA : F := (-1 : F) ^ (∑ a ∈ A, (B.filter (fun b => b < a)).card)
  have hreindex :
      ∑ w ∈ B, pluckerVec7 Z v (insert w A) * ∏ m : Fin 1, sortedDet3 v (insert w A) (ξ m) =
        cA * ∑ j : Fin 5,
          ((-1 : F) ^ (j : ℕ) *
            Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i))))) *
            Matrix.det (Matrix.of ![v a₀, v a₁, v (eB j), ξ 0]) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j _ => eB j) (fun j _ => Finset.orderEmbOfFin_mem B hBcard j)
      (fun _ _ _ _ h => eB.injective h) (fun w hw => ?_) (fun j _ => ?_)
    · have hrg : w ∈ Set.range eB := by rw [Finset.range_orderEmbOfFin]; exact hw
      rcases hrg with ⟨j, rfl⟩
      exact ⟨j, mem_univ j, rfl⟩
    · set w := eB j with hw_def
      have hwB : w ∈ B := Finset.orderEmbOfFin_mem B hBcard j
      have hwZ : w ∈ Z := (mem_sdiff.mp hwB).1
      have hwA : w ∉ A := (mem_sdiff.mp hwB).2
      have hCmem : insert w A ∈ Z.powersetCard 3 :=
        mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hwZ, hAZ⟩, by rw [card_insert_of_notMem hwA, hAcard]⟩
      have hsdiff : Z \ insert w A = B.erase w := by
        ext x; simp only [B, mem_sdiff, mem_insert, mem_erase]; tauto
      have hBe_card : (B.erase w).card = 4 := by rw [card_erase_of_mem hwB, hBcard]
      have hrank : (B.filter (fun b => b < w)).card = (j : ℕ) := by
        have hbij : (B.filter (fun b => b < w)).card = (Finset.univ.filter (fun k : Fin 5 => k < j)).card := by
          refine Finset.card_bij (fun b hb => (B.orderIsoOfFin hBcard).symm ⟨b, (mem_filter.mp hb).1⟩)
            ?_ ?_ ?_
          · intro b hb
            rcases mem_filter.mp hb with ⟨hbB, hlt⟩
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have : eB ((B.orderIsoOfFin hBcard).symm ⟨b, hbB⟩) = b := by
              change ((B.orderIsoOfFin hBcard) ((B.orderIsoOfFin hBcard).symm ⟨b, hbB⟩)).1 = b
              simp
            exact eB.lt_iff_lt.mp (by rw [this]; exact hlt)
          · intro b₁ hb₁ b₂ hb₂ h
            have h1 := congr_arg (fun k => (B.orderIsoOfFin hBcard k).1) h
            simpa using h1
          · intro k hk
            have hkj : k < j := (mem_filter.mp hk).2
            refine ⟨eB k, mem_filter.mpr ⟨Finset.orderEmbOfFin_mem B hBcard k, eB.strictMono hkj⟩, ?_⟩
            apply (B.orderIsoOfFin hBcard).injective
            ext; simp [eB]
        rw [hbij]
        fin_cases j <;> decide
      have hdet4 : sortedDet4 v (Z \ insert w A) =
          Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))) := by
        rw [hsdiff, sortedDet4_eq v hBe_card]
        have heq := orderEmbOfFin_erase_eq_succAbove hBcard j hBe_card
        congr 1; ext i m
        have hi : ∀ k : Fin 4, (B.erase w).orderEmbOfFin hBe_card k = eB (j.succAbove k) := by
          intro k
          have := congr_arg (fun emb => emb k) heq
          simpa [hw_def, eB] using this
        fin_cases i <;> simp [hi]
      have hinv := shuffleInvCount_insert_pair hwZ hwA
      rw [hrank] at hinv
      simp only [pluckerVec7, hCmem, ↓reduceIte, Fin.prod_univ_one]
      rw [hdet4, sortedDet3_insert_pair v hAcard hwA (ξ 0)]
      unfold shuffleSign
      have hpow : (-1 : F) ^ shuffleInvCount Z (insert w A) *
          (-1 : F) ^ (A.filter (fun a => w < a)).card =
          cA * (-1 : F) ^ (j : ℕ) := by
        rw [← pow_add, hinv, pow_add, mul_comm]
      calc cA * ((-1 : F) ^ (j : ℕ) *
              Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))) *
              Matrix.det (Matrix.of ![v a₀, v a₁, v w, ξ 0]))
          = (cA * (-1 : F) ^ (j : ℕ)) *
              (Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))) *
              Matrix.det (Matrix.of ![v a₀, v a₁, v w, ξ 0])) := by ring
        _ = ((-1 : F) ^ shuffleInvCount Z (insert w A) *
              (-1 : F) ^ (A.filter (fun a => w < a)).card) *
              (Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))) *
              Matrix.det (Matrix.of ![v a₀, v a₁, v w, ξ 0])) := by rw [hpow]
        _ = (-1 : F) ^ shuffleInvCount Z (insert w A) *
              Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))) *
              ((-1 : F) ^ (A.filter (fun a => w < a)).card *
              Matrix.det (Matrix.of ![v a₀, v a₁, v w, ξ 0])) := by ring
  rw [hreindex]
  let L : (Fin 4 → F) →ₗ[F] F :=
    { toFun := fun u => Matrix.det (Matrix.of ![v a₀, v a₁, u, ξ 0])
      map_add' := fun u₁ u₂ => by
        have h : Matrix.of ![v a₀, v a₁, u₁ + u₂, ξ 0] =
            Matrix.updateRow (Matrix.of ![v a₀, v a₁, u₁, ξ 0]) 2 (u₁ + u₂) := by
          ext i j; fin_cases i <;> simp
        rw [h, Matrix.det_updateRow_add]
        have h1 : Matrix.updateRow (Matrix.of ![v a₀, v a₁, u₁, ξ 0]) 2 u₁ =
            Matrix.of ![v a₀, v a₁, u₁, ξ 0] := by ext i j; fin_cases i <;> simp
        have h2 : Matrix.updateRow (Matrix.of ![v a₀, v a₁, u₁, ξ 0]) 2 u₂ =
            Matrix.of ![v a₀, v a₁, u₂, ξ 0] := by ext i j; fin_cases i <;> simp
        rw [h1, h2]
      map_smul' := fun r u => by
        have h : Matrix.of ![v a₀, v a₁, r • u, ξ 0] =
            Matrix.updateRow (Matrix.of ![v a₀, v a₁, u, ξ 0]) 2 (r • u) := by
          ext i j; fin_cases i <;> simp
        rw [h, Matrix.det_updateRow_smul]
        have h1 : Matrix.updateRow (Matrix.of ![v a₀, v a₁, u, ξ 0]) 2 u =
            Matrix.of ![v a₀, v a₁, u, ξ 0] := by ext i j; fin_cases i <;> simp
        rw [h1, smul_eq_mul, RingHom.id_apply] }
  have hsumL :
      ∑ j : Fin 5,
          ((-1 : F) ^ (j : ℕ) *
            Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i))))) *
            Matrix.det (Matrix.of ![v a₀, v a₁, v (eB j), ξ 0]) =
        L (∑ j : Fin 5,
          ((-1 : F) ^ (j : ℕ) *
            Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i))))) • v (eB j)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hsumL, plucker_five_term_identity (fun j => v (eB j)), map_zero, mul_zero]

/-- Helper: parity of the `(4, 4)`-shuffle permutation on `Fin 8` mapping `0..3 ↦ B` and `4..6 ↦ C`, `7 ↦ 7`. -/
private lemma sign_block_shuffle_fin8 (B : Finset (Fin 7)) (hB : B.card = 4)
    (hC : (Finset.univ \ B).card = 3) :
    let eB := B.orderEmbOfFin hB
    let eC := (Finset.univ \ B).orderEmbOfFin hC
    let π : Equiv.Perm (Fin 8) :=
      Equiv.ofBijective
        (fun k : Fin 8 =>
          if hk : (k : ℕ) < 4 then (eB ⟨k, hk⟩).castSucc
          else if hk7 : (k : ℕ) < 7 then (eC ⟨k - 4, by omega⟩).castSucc
          else 7)
        (by
          refine Finite.injective_iff_bijective.mp ?_
          intro k₁ k₂ heq
          have hdisj : ∀ (a : Fin 4) (b : Fin 3), eB a ≠ eC b := by
            intro a b h
            have hm1 : eB a ∈ B := Finset.orderEmbOfFin_mem B hB a
            have hm2 : eC b ∈ Finset.univ \ B := Finset.orderEmbOfFin_mem _ hC b
            rw [← h] at hm2; exact (mem_sdiff.mp hm2).2 hm1
          by_cases h1 : (k₁ : ℕ) < 4 <;> by_cases h2 : (k₂ : ℕ) < 4
          · simp only [h1, h2, ↓reduceDIte] at heq
            have := eB.injective (Fin.castSucc_injective 7 heq)
            exact Fin.ext (by simpa using congr_arg Fin.val this)
          · by_cases h2' : (k₂ : ℕ) < 7
            · simp only [h1, h2, h2', ↓reduceDIte] at heq
              exact (hdisj _ _ (Fin.castSucc_injective 7 heq)).elim
            · simp only [h1, h2, h2', ↓reduceDIte] at heq
              exact (Fin.castSucc_ne_last _ heq).elim
          · by_cases h1' : (k₁ : ℕ) < 7
            · simp only [h1, h2, h1', ↓reduceDIte] at heq
              exact (hdisj _ _ (Fin.castSucc_injective 7 heq.symm)).elim
            · simp only [h1, h2, h1', ↓reduceDIte] at heq
              exact (Fin.castSucc_ne_last _ heq.symm).elim
          · by_cases h1' : (k₁ : ℕ) < 7 <;> by_cases h2' : (k₂ : ℕ) < 7
            · simp only [h1, h2, h1', h2', ↓reduceDIte] at heq
              have := eC.injective (Fin.castSucc_injective 7 heq)
              have hv : (k₁ : ℕ) - 4 = (k₂ : ℕ) - 4 := congr_arg Fin.val this
              exact Fin.ext (by omega)
            · simp only [h1, h2, h1', h2', ↓reduceDIte] at heq
              exact (Fin.castSucc_ne_last _ heq).elim
            · simp only [h1, h2, h1', h2', ↓reduceDIte] at heq
              exact (Fin.castSucc_ne_last _ heq.symm).elim
            · exact Fin.ext (by omega))
    (Equiv.Perm.sign π : F) = shuffleSign (Finset.univ : Finset (Fin 7)) (Finset.univ \ B) := by
  intro eB eC π
  have hparity : (Equiv.Perm.sign π : F) = (-1 : F) ^ (∑ c ∈ Finset.univ \ B, (B.filter (fun b => c < b)).card) := by
    have hz : (Equiv.Perm.sign π : ℤ) =
        (-1 : ℤ) ^ (∑ c ∈ Finset.univ \ B, (B.filter (fun b => c < b)).card) := by
      have hvand : ∀ (σ : Equiv.Perm (Fin 8)),
          (Equiv.Perm.sign σ : ℤ) * ∏ p ∈ (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => p.1 < p.2),
            ((p.2 : ℤ) - (p.1 : ℤ)) =
          ∏ p ∈ (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => p.1 < p.2),
            ((σ p.2 : ℤ) - (σ p.1 : ℤ)) := by
        intro σ
        let V : Matrix (Fin 8) (Fin 8) ℤ := Matrix.vandermonde (fun i : Fin 8 => (i : ℤ))
        have h1 : (V.submatrix σ id).det = (Equiv.Perm.sign σ : ℤ) * V.det := by
          rw [Matrix.det_permute]; simp
        have h2 : V.submatrix σ id = Matrix.vandermonde (fun i : Fin 8 => (σ i : ℤ)) := by
          ext i j; simp [V, Matrix.vandermonde]
        rw [h2, Matrix.det_vandermonde, Matrix.det_vandermonde] at h1
        have hprod_eq : ∀ (g : Fin 8 → ℤ),
            ∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (g j - g i) =
              ∏ p ∈ (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => p.1 < p.2), (g p.2 - g p.1) := by
          intro g
          rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_filter]
          congr 1; ext j; simp
        rw [hprod_eq, hprod_eq] at h1
        exact h1.symm
      have hV := hvand π
      set P := (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => p.1 < p.2)
      have hPnz : ∏ p ∈ P, ((p.2 : ℤ) - (p.1 : ℤ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
        have hlt : p.1 < p.2 := (mem_filter.mp hp).2
        omega
      have hflip :
          ∏ p ∈ P, ((π p.2 : ℤ) - (π p.1 : ℤ)) =
            (-1 : ℤ) ^ (P.filter (fun p => π p.2 < π p.1)).card *
              ∏ p ∈ P, ((p.2 : ℤ) - (p.1 : ℤ)) := by
        have habs :
            ∏ p ∈ P, ((π p.2 : ℤ) - (π p.1 : ℤ)) =
              ∏ p ∈ P, ((if π p.2 < π p.1 then (-1 : ℤ) else 1) *
                (((max (π p.1) (π p.2) : Fin 8) : ℤ) - ((min (π p.1) (π p.2) : Fin 8) : ℤ))) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hlt : p.1 < p.2 := (mem_filter.mp hp).2
          have hne : π p.1 ≠ π p.2 := fun h => ne_of_lt hlt (π.injective h)
          by_cases hinv : π p.2 < π p.1
          · simp only [hinv, ↓reduceIte, max_eq_left (le_of_lt hinv), min_eq_right (le_of_lt hinv)]; ring
          · have hgt : π p.1 < π p.2 := lt_of_le_of_ne (not_lt.mp hinv) hne
            simp only [hinv, ↓reduceIte, max_eq_right (le_of_lt hgt), min_eq_left (le_of_lt hgt)]; ring
        rw [habs, Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        · refine Finset.prod_bij (fun p _ => (min (π p.1) (π p.2), max (π p.1) (π p.2))) ?_ ?_ ?_ ?_
          · intro p hp
            have hne : π p.1 ≠ π p.2 := fun h => ne_of_lt (mem_filter.mp hp).2 (π.injective h)
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases lt_or_gt_of_ne hne with h | h
            · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
            · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2
            have h2 : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2
            have hmin : min (π p₁.1) (π p₁.2) = min (π p₂.1) (π p₂.2) := congr_arg Prod.fst heq
            have hmax : max (π p₁.1) (π p₁.2) = max (π p₂.1) (π p₂.2) := congr_arg Prod.snd heq
            rcases le_total (π p₁.1) (π p₁.2) with hle1 | hle1 <;>
              rcases le_total (π p₂.1) (π p₂.2) with hle2 | hle2
            · rw [min_eq_left hle1, min_eq_left hle2] at hmin
              rw [max_eq_right hle1, max_eq_right hle2] at hmax
              exact Prod.ext (π.injective hmin) (π.injective hmax)
            · rw [min_eq_left hle1, min_eq_right hle2] at hmin
              rw [max_eq_right hle1, max_eq_left hle2] at hmax
              have := π.injective hmin; have := π.injective hmax; omega
            · rw [min_eq_right hle1, min_eq_left hle2] at hmin
              rw [max_eq_left hle1, max_eq_right hle2] at hmax
              have := π.injective hmin; have := π.injective hmax; omega
            · rw [min_eq_right hle1, min_eq_right hle2] at hmin
              rw [max_eq_left hle1, max_eq_left hle2] at hmax
              exact Prod.ext (π.injective hmax) (π.injective hmin)
          · intro q hq
            have hlt : q.1 < q.2 := (mem_filter.mp hq).2
            let a := π.symm q.1
            let b := π.symm q.2
            have hab : a ≠ b := fun h => ne_of_lt hlt (by simpa [a, b] using congr_arg π h)
            rcases lt_or_gt_of_ne hab with h | h
            · refine ⟨(a, b), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
              simp [a, b, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
            · refine ⟨(b, a), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
              simp [a, b, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
          · intro p _; rfl
      rw [hflip] at hV
      have hsign_eq := mul_right_cancel₀ hPnz hV
      have hcard_inv :
          (P.filter (fun p => π p.2 < π p.1)).card =
            ∑ c ∈ Finset.univ \ B, (B.filter (fun b => c < b)).card := by
        have hsum_eq :
            ∑ c ∈ Finset.univ \ B, (B.filter (fun b => c < b)).card =
              (((Finset.univ \ B) ×ˢ B).filter (fun q => q.1 < q.2)).card := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.card_filter]
        rw [hsum_eq]
        refine Finset.card_bij
          (fun p hp => (eC ⟨p.2 - 4, by
              have hinv : π p.2 < π p.1 := (mem_filter.mp hp).2
              by_contra hge; push Not at hge
              have h7 : p.2 = 7 := Fin.ext (by omega)
              have hπ7 : π p.2 = 7 := by simp [π, h7]
              rw [hπ7] at hinv; exact not_lt.mpr (Fin.le_last _) hinv⟩,
            eB ⟨p.1, by
              have hlt : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
              have hinv : π p.2 < π p.1 := (mem_filter.mp hp).2
              by_contra hge; push Not at hge
              by_cases h27 : (p.2 : ℕ) < 7
              · have h17 : (p.1 : ℕ) < 7 := by omega
                have hπ1 : π p.1 = (eC ⟨p.1 - 4, by omega⟩).castSucc := by
                  simp [π, not_lt.mpr hge, h17]
                have hπ2 : π p.2 = (eC ⟨p.2 - 4, by omega⟩).castSucc := by
                  have h2ge : ¬ (p.2 : ℕ) < 4 := by omega
                  simp [π, h2ge, h27]
                rw [hπ1, hπ2] at hinv
                have := eC.lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp hinv)
                simp only [Fin.mk_lt_mk] at this; omega
              · have h7 : p.2 = 7 := Fin.ext (by omega)
                have hπ7 : π p.2 = 7 := by simp [π, h7]
                rw [hπ7] at hinv; exact not_lt.mpr (Fin.le_last _) hinv⟩)) ?_ ?_ ?_
        · intro p hp
          have hlt : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
          have hinv : π p.2 < π p.1 := (mem_filter.mp hp).2
          have hp2_lt7 : (p.2 : ℕ) < 7 := by
            by_contra hge
            have h7 : p.2 = 7 := Fin.ext (by omega)
            have hπ7 : π p.2 = 7 := by simp [π, h7]
            rw [hπ7] at hinv; exact not_lt.mpr (Fin.le_last _) hinv
          have hp1_lt4 : (p.1 : ℕ) < 4 := by
            by_contra hge; push Not at hge
            have h17 : (p.1 : ℕ) < 7 := by omega
            have h2ge : ¬ (p.2 : ℕ) < 4 := by omega
            have hπ1 : π p.1 = (eC ⟨p.1 - 4, by omega⟩).castSucc := by simp [π, not_lt.mpr hge, h17]
            have hπ2 : π p.2 = (eC ⟨p.2 - 4, by omega⟩).castSucc := by simp [π, h2ge, hp2_lt7]
            rw [hπ1, hπ2] at hinv
            have := eC.lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp hinv)
            simp only [Fin.mk_lt_mk] at this; omega
          have hp2_ge4 : ¬ (p.2 : ℕ) < 4 := by
            intro h24
            have hπ1 : π p.1 = (eB ⟨p.1, hp1_lt4⟩).castSucc := by simp [π, hp1_lt4]
            have hπ2 : π p.2 = (eB ⟨p.2, h24⟩).castSucc := by simp [π, h24]
            rw [hπ1, hπ2] at hinv
            have := eB.lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp hinv)
            simp only [Fin.mk_lt_mk] at this; omega
          refine mem_filter.mpr ⟨mem_product.mpr ⟨Finset.orderEmbOfFin_mem _ hC _,
            Finset.orderEmbOfFin_mem _ hB _⟩, ?_⟩
          have hπ1 : π p.1 = (eB ⟨p.1, hp1_lt4⟩).castSucc := by simp [π, hp1_lt4]
          have hπ2 : π p.2 = (eC ⟨p.2 - 4, by omega⟩).castSucc := by simp [π, hp2_ge4, hp2_lt7]
          rw [hπ1, hπ2] at hinv
          exact Fin.castSucc_lt_castSucc_iff.mp hinv
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := eC.injective (congr_arg Prod.fst heq)
          have h2 := eB.injective (congr_arg Prod.snd heq)
          have hv1 : (p₁.2 : ℕ) - 4 = (p₂.2 : ℕ) - 4 := congr_arg Fin.val h1
          have hv2 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := congr_arg (Fin.val : Fin 4 → ℕ) h2
          have hge4 : ∀ p ∈ P.filter (fun p => π p.2 < π p.1), 4 ≤ (p.2 : ℕ) := by
            intro p hp
            have hlt : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
            have hinv : π p.2 < π p.1 := (mem_filter.mp hp).2
            by_contra h24; push Not at h24
            have h14 : (p.1 : ℕ) < 4 := by omega
            have hπ1 : π p.1 = (eB ⟨p.1, h14⟩).castSucc := by simp [π, h14]
            have hπ2 : π p.2 = (eB ⟨p.2, h24⟩).castSucc := by simp [π, h24]
            rw [hπ1, hπ2] at hinv
            have := eB.lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp hinv)
            simp only [Fin.mk_lt_mk] at this; omega
          have h1g := hge4 p₁ hp₁
          have h2g := hge4 p₂ hp₂
          exact Prod.ext (Fin.ext hv2) (Fin.ext (by omega))
        · rintro ⟨q1, q2⟩ hq
          rcases mem_filter.mp hq with ⟨hqP, hqlt⟩
          rcases mem_product.mp hqP with ⟨hq1, hq2⟩
          have hr1 : q1 ∈ Set.range eC := by rw [Finset.range_orderEmbOfFin]; exact hq1
          have hr2 : q2 ∈ Set.range eB := by rw [Finset.range_orderEmbOfFin]; exact hq2
          rcases hr1 with ⟨j, rfl⟩
          rcases hr2 with ⟨i, rfl⟩
          let p : Fin 8 × Fin 8 := (⟨i, by omega⟩, ⟨j + 4, by omega⟩)
          refine ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [p]; omega⟩, ?_⟩, ?_⟩
          · have hπ1 : π p.1 = (eB i).castSucc := by simp [π, p]
            have hπ2 : π p.2 = (eC j).castSucc := by
              have h1 : ¬ ((p.2 : ℕ) < 4) := by simp [p]
              have h2 : (p.2 : ℕ) < 7 := by simp [p]; omega
              simp [π, p, h1, h2]
            rw [hπ1, hπ2]
            exact Fin.castSucc_lt_castSucc_iff.mpr hqlt
          · ext <;> simp [p]
      rw [hsign_eq, hcard_inv]
    have hF := congr_arg (Int.cast : ℤ → F) hz
    simpa using hF
  rw [hparity]
  unfold shuffleSign shuffleInvCount
  have hsum :
      ∑ c ∈ Finset.univ \ B, (B.filter (fun b => c < b)).card +
        ∑ c ∈ Finset.univ \ B, ((Finset.univ \ (Finset.univ \ B)).filter (fun b => b < c)).card = 12 := by
    have hss : (Finset.univ : Finset (Fin 7)) \ (Finset.univ \ B) = B := by ext x; simp
    rw [hss, ← Finset.sum_add_distrib]
    have h4 : ∀ c ∈ Finset.univ \ B,
        (B.filter (fun b => c < b)).card + (B.filter (fun b => b < c)).card = 4 := by
      intro c hc
      have hcB : c ∉ B := (mem_sdiff.mp hc).2
      rw [← Finset.card_union_of_disjoint]
      · convert hB
        ext b
        simp only [mem_union, mem_filter]
        refine ⟨fun h => by rcases h with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb, fun hb => ?_⟩
        rcases lt_or_gt_of_ne (fun (h : c = b) => hcB (h ▸ hb)) with h | h
        · exact Or.inl ⟨hb, h⟩
        · exact Or.inr ⟨hb, h⟩
      · rw [Finset.disjoint_left]
        intro b hb1 hb2
        exact not_lt.mpr (le_of_lt (mem_filter.mp hb1).2) (mem_filter.mp hb2).2
    rw [Finset.sum_congr rfl h4, Finset.sum_const, hC]
    norm_num
  set a := ∑ c ∈ Finset.univ \ B, (B.filter (fun b => c < b)).card
  set b := ∑ c ∈ Finset.univ \ B, ((Finset.univ \ (Finset.univ \ B)).filter (fun b => b < c)).card
  have hmul : (-1 : F) ^ a * (-1 : F) ^ b = 1 := by
    rw [← pow_add, hsum]; norm_num
  calc (-1 : F) ^ a = (-1 : F) ^ a * ((-1 : F) ^ b * (-1 : F) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = ((-1 : F) ^ a * (-1 : F) ^ b) * (-1 : F) ^ b := by ring
    _ = (-1 : F) ^ b := by rw [hmul, one_mul]

/-- **Theorem 54.2b (`pluckerVec7` Unconditionally Has Zero Total Linear Form `ℓ_z = 0`)**:
    Over ANY field `F` (characteristic-free, including `CharP F 2` and `CharP F 3`),
    on ANY `7`-element set `Z ⊂ ℙ^3`, `totalLinearForm Z (sortedDet3 v) (pluckerVec7 Z v) = 0`. -/
theorem pluckerVec7_totalLinearForm_eq_zero {Z : Finset X} (hZ : Z.card = 7)
    (v : X → (Fin 4 → F)) :
    totalLinearForm Z (sortedDet3 v) (pluckerVec7 Z v) = 0 := by
  apply LinearMap.ext; intro u
  rw [totalLinearForm_apply, LinearMap.zero_apply]
  let eZ := Z.orderEmbOfFin hZ
  let M : Matrix (Fin 8) (Fin 8) F :=
    Matrix.of (fun r c : Fin 8 =>
      if hr : (r : ℕ) < 7 then
        if hc : (c : ℕ) < 4 then v (eZ ⟨r, hr⟩) ⟨c, hc⟩
        else v (eZ ⟨r, hr⟩) ⟨c - 4, by omega⟩
      else
        if hc : (c : ℕ) < 4 then 0
        else u ⟨c - 4, by omega⟩)
  have hdetM : M.det = 0 := by
    by_cases hu0 : u 0 = 0
    · exact Matrix.det_zero_of_column_eq (i := (0 : Fin 8)) (j := (4 : Fin 8)) (by decide)
        (fun r => by fin_cases r <;> simp [M, hu0])
    · have hdep : ¬ LinearIndependent F (fun c : Fin 8 => fun r : Fin 8 => M r c) := by
        intro hli
        let w : Fin 8 → F := ![-(u 1), u 0, 0, 0, u 1, -(u 0), 0, 0]
        have hsum0 : ∑ c : Fin 8, w c • (fun r : Fin 8 => M r c) = 0 := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [Fin.sum_univ_eight]
          fin_cases r <;> simp [M, w]
          ring
        have hw1 : w 1 = 0 := Fintype.linearIndependent_iff.mp hli w hsum0 1
        exact hu0 hw1
      have hnu : ¬ IsUnit M.det := by
        intro hu
        exact hdep ((Matrix.linearIndependent_col_iff_isUnit (A := M)).mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hu))
      exact of_not_not fun hne => hnu (isUnit_iff_ne_zero.mpr hne)
  have hexp :
      M.det = ∑ B ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
        let C := Finset.univ \ B
        shuffleSign (Finset.univ : Finset (Fin 7)) C *
          sortedDet4 (fun i : Fin 7 => v (eZ i)) B *
          sortedDet3 (fun i : Fin 7 => v (eZ i)) C u := by
    rw [Matrix.det_apply]
    simp_rw [Units.smul_def]
    have hdrop :
        ∑ σ : Equiv.Perm (Fin 8), (Equiv.Perm.sign σ : ℤ) • ∏ c : Fin 8, M (σ c) c =
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).filter
              (fun σ => ∀ c : Fin 4, (σ ⟨c, by omega⟩ : ℕ) < 7),
            (Equiv.Perm.sign σ : ℤ) • ∏ c : Fin 8, M (σ c) c := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun σ _ hnot => ?_
      have hex : ∃ c : Fin 4, ¬ ((σ ⟨c, by omega⟩ : ℕ) < 7) := by
        by_contra h; push Not at h; exact hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
      rcases hex with ⟨c, hc⟩
      have hM0 : M (σ ⟨c, by omega⟩) ⟨c, by omega⟩ = 0 := by simp [M, hc, c.isLt]
      have hprod0 : ∏ k : Fin 8, M (σ k) k = 0 :=
        Finset.prod_eq_zero (mem_univ (⟨c, by omega⟩ : Fin 8)) hM0
      rw [hprod0, smul_zero]
    rw [hdrop]
    let imgB : Equiv.Perm (Fin 8) → Finset (Fin 7) := fun σ =>
      (Finset.univ : Finset (Fin 4)).image (fun (c : Fin 4) =>
        if h : (σ ⟨(c : ℕ), by omega⟩ : ℕ) < 7 then ⟨(σ ⟨(c : ℕ), by omega⟩ : ℕ), h⟩ else 0)
    have hfiber :
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).filter
            (fun σ => ∀ c : Fin 4, (σ ⟨c, by omega⟩ : ℕ) < 7),
            (Equiv.Perm.sign σ : ℤ) • ∏ c : Fin 8, M (σ c) c =
          ∑ B ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
            ∑ σ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter
              (fun σ => ∀ c : Fin 4, (σ ⟨c, by omega⟩ : ℕ) < 7)).filter (fun σ => imgB σ = B),
              (Equiv.Perm.sign σ : ℤ) • ∏ c : Fin 8, M (σ c) c := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun σ hσ => ?_) _
      have hlt := (mem_filter.mp hσ).2
      refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [card_image_of_injective]
      · rw [Finset.card_univ, Fintype.card_fin]
      · intro c₁ c₂ heq
        have h1 := hlt c₁; have h2 := hlt c₂
        simp only [h1, h2, ↓reduceDIte] at heq
        have hval : (σ ⟨(c₁ : ℕ), by omega⟩ : ℕ) = (σ ⟨(c₂ : ℕ), by omega⟩ : ℕ) :=
          congr_arg (Fin.val : Fin 7 → ℕ) heq
        exact Fin.ext (congr_arg (Fin.val : Fin 8 → ℕ) (σ.injective (Fin.ext hval)))
    rw [hfiber]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBcard : B.card = 4 := (mem_powersetCard.mp hB).2
    have hCcard : (Finset.univ \ B).card = 3 := by
      rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hBcard]
    let eB := B.orderEmbOfFin hBcard
    let eC := (Finset.univ \ B).orderEmbOfFin hCcard
    let π : Equiv.Perm (Fin 8) :=
      Equiv.ofBijective
        (fun k : Fin 8 =>
          if hk : (k : ℕ) < 4 then (eB ⟨k, hk⟩).castSucc
          else if hk7 : (k : ℕ) < 7 then (eC ⟨k - 4, by omega⟩).castSucc
          else 7)
        (by
          refine Finite.injective_iff_bijective.mp ?_
          intro k₁ k₂ heq
          have hdisj : ∀ (a : Fin 4) (b : Fin 3), eB a ≠ eC b := by
            intro a b h
            have hm1 : eB a ∈ B := Finset.orderEmbOfFin_mem B hBcard a
            have hm2 : eC b ∈ Finset.univ \ B := Finset.orderEmbOfFin_mem _ hCcard b
            rw [← h] at hm2; exact (mem_sdiff.mp hm2).2 hm1
          by_cases h1 : (k₁ : ℕ) < 4 <;> by_cases h2 : (k₂ : ℕ) < 4
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact Fin.ext (by simpa using congr_arg Fin.val (eB.injective (Fin.castSucc_injective 7 heq)))
          · by_cases h2' : (k₂ : ℕ) < 7
            · simp only [h1, h2, h2', ↓reduceDIte] at heq
              exact (hdisj _ _ (Fin.castSucc_injective 7 heq)).elim
            · simp only [h1, h2, h2', ↓reduceDIte] at heq
              exact (Fin.castSucc_ne_last _ heq).elim
          · by_cases h1' : (k₁ : ℕ) < 7
            · simp only [h1, h2, h1', ↓reduceDIte] at heq
              exact (hdisj _ _ (Fin.castSucc_injective 7 heq.symm)).elim
            · simp only [h1, h2, h1', ↓reduceDIte] at heq
              exact (Fin.castSucc_ne_last _ heq.symm).elim
          · by_cases h1' : (k₁ : ℕ) < 7 <;> by_cases h2' : (k₂ : ℕ) < 7
            · simp only [h1, h2, h1', h2', ↓reduceDIte] at heq
              have hv := congr_arg (Fin.val : Fin 3 → ℕ) (eC.injective (Fin.castSucc_injective 7 heq))
              dsimp only at hv
              exact Fin.ext (by omega)
            · simp only [h1, h2, h1', h2', ↓reduceDIte] at heq
              exact (Fin.castSucc_ne_last _ heq).elim
            · simp only [h1, h2, h1', h2', ↓reduceDIte] at heq
              exact (Fin.castSucc_ne_last _ heq.symm).elim
            · exact Fin.ext (by omega))
    let blk : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) → Equiv.Perm (Fin 8) := fun p =>
      π * Equiv.ofBijective
        (fun k : Fin 8 =>
          if hk : (k : ℕ) < 4 then (⟨(p.1 ⟨(k : ℕ), hk⟩ : ℕ), by omega⟩ : Fin 8)
          else (⟨(p.2 ⟨(k : ℕ) - 4, by omega⟩ : ℕ) + 4, by omega⟩ : Fin 8))
        (by
          refine Finite.injective_iff_bijective.mp ?_
          intro k₁ k₂ heq
          by_cases h1 : (k₁ : ℕ) < 4 <;> by_cases h2 : (k₂ : ℕ) < 4
          · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
            have h1' := p.1.injective (Fin.ext heq)
            exact Fin.ext (congr_arg (Fin.val : Fin 4 → ℕ) h1')
          · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
            omega
          · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
            omega
          · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
            have heq' : p.2 ⟨(k₁ : ℕ) - 4, by omega⟩ = p.2 ⟨(k₂ : ℕ) - 4, by omega⟩ := Fin.ext (by omega)
            have h2' := p.2.injective heq'
            have hv2 : (k₁ : ℕ) - 4 = (k₂ : ℕ) - 4 := congr_arg (Fin.val : Fin 4 → ℕ) h2'
            exact Fin.ext (by omega))
    have hsign_blk : ∀ τ₁ τ₂ : Equiv.Perm (Fin 4),
        Equiv.Perm.sign (blk (τ₁, τ₂)) =
          Equiv.Perm.sign π * Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
      intro τ₁ τ₂
      let eL : Fin 4 ↪ Fin 8 :=
        ⟨fun i => ⟨i, by omega⟩, fun a b h => Fin.ext (congr_arg (Fin.val : Fin 8 → ℕ) h)⟩
      let eR : Fin 4 ↪ Fin 8 :=
        ⟨fun i => ⟨i + 4, by omega⟩, fun a b h => Fin.ext (by
          have hv := congr_arg (Fin.val : Fin 8 → ℕ) h; dsimp only at hv; omega)⟩
      have hfac : blk (τ₁, τ₂) = π * (Equiv.Perm.extendDomain τ₁ (Equiv.ofInjective eL eL.injective) *
          Equiv.Perm.extendDomain τ₂ (Equiv.ofInjective eR eR.injective)) := by
        ext k
        simp only [blk, Equiv.Perm.coe_mul, Function.comp_apply]
        congr 1
        by_cases hk : (k : ℕ) < 4
        · have hnotR : k ∉ Set.range eR := by
            rintro ⟨i, hi⟩
            have hv : (i : ℕ) + 4 = (k : ℕ) := congr_arg (Fin.val : Fin 8 → ℕ) hi
            omega
          rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnotR]
          have hk' : eL ⟨(k : ℕ), hk⟩ = k := Fin.ext rfl
          have h1 := Equiv.Perm.extendDomain_apply_image τ₁ (Equiv.ofInjective eL eL.injective) ⟨(k : ℕ), hk⟩
          have hL : Equiv.Perm.extendDomain τ₁ (Equiv.ofInjective eL eL.injective) (eL ⟨(k : ℕ), hk⟩) =
              eL (τ₁ ⟨(k : ℕ), hk⟩) := by simpa using h1
          simp only [Equiv.ofBijective_apply, hk, ↓reduceDIte]
          conv_rhs => rw [← hk', hL]
          rfl
        · have h1 := Equiv.Perm.extendDomain_apply_image τ₂ (Equiv.ofInjective eR eR.injective) ⟨k - 4, by omega⟩
          have hnotL : eR (τ₂ ⟨k - 4, by omega⟩) ∉ Set.range eL := by
            rintro ⟨i, hi⟩
            have hv : (i : ℕ) = (τ₂ ⟨(k : ℕ) - 4, by omega⟩ : ℕ) + 4 := congr_arg (Fin.val : Fin 8 → ℕ) hi
            omega
          have hk' : eR ⟨k - 4, by omega⟩ = k := by
            apply Fin.ext
            change (k : ℕ) - 4 + 4 = (k : ℕ)
            omega
          have hR : Equiv.Perm.extendDomain τ₂ (Equiv.ofInjective eR eR.injective) (eR ⟨k - 4, by omega⟩) =
              eR (τ₂ ⟨k - 4, by omega⟩) := by simpa using h1
          simp only [Equiv.ofBijective_apply, hk, ↓reduceDIte]
          conv_rhs => rw [← hk', hR, Equiv.Perm.extendDomain_apply_not_subtype _ _ hnotL]
          rfl
      rw [hfac, map_mul, map_mul, Equiv.Perm.sign_extendDomain, Equiv.Perm.sign_extendDomain, mul_assoc]
    have hbij :
        ∑ σ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter
            (fun σ => ∀ c : Fin 4, (σ ⟨c, by omega⟩ : ℕ) < 7)).filter (fun σ => imgB σ = B),
            (Equiv.Perm.sign σ : ℤ) • ∏ c : Fin 8, M (σ c) c =
          ∑ p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4),
            (Equiv.Perm.sign (blk p) : ℤ) • ∏ c : Fin 8, M (blk p c) c := by
      symm
      refine Finset.sum_bij (fun p _ => blk p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p _
        have hlt4 : ∀ c : Fin 4, (blk p ⟨c, by omega⟩ : ℕ) < 7 := by
          intro c; simp [blk, π, c.isLt]
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt4⟩, ?_⟩
        ext x
        simp only [imgB, mem_image]
        constructor
        · rintro ⟨c, _, rfl⟩
          simp only [hlt4 c, ↓reduceDIte]
          have hval : blk p ⟨c, by omega⟩ = (eB (p.1 c)).castSucc := by simp [blk, π, c.isLt]
          have : (⟨(blk p ⟨c, by omega⟩ : ℕ), hlt4 c⟩ : Fin 7) = eB (p.1 c) := by ext; simp [hval]
          rw [this]; exact Finset.orderEmbOfFin_mem B hBcard (p.1 c)
        · intro hx
          have hrg : x ∈ Set.range eB := by rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hrg with ⟨a, rfl⟩
          refine ⟨p.1.symm a, mem_univ _, ?_⟩
          simp only [hlt4 (p.1.symm a), ↓reduceDIte]
          have hval : blk p ⟨p.1.symm a, by omega⟩ = (eB a).castSucc := by simp [blk, π]
          ext; simp [hval]
      · intro p₁ _ p₂ _ heq
        have hinner : ∀ k : Fin 8, (π⁻¹ * blk p₁) k = (π⁻¹ * blk p₂) k := by intro k; simp [heq]
        have hp1 : p₁.1 = p₂.1 := Equiv.ext fun c => Fin.ext (by
          have h := congr_arg Fin.val (hinner ⟨c, by omega⟩)
          simpa [blk, c.isLt] using h)
        have hp2 : p₁.2 = p₂.2 := Equiv.ext fun c => Fin.ext (by
          have h := hinner ⟨(c : ℕ) + 4, by omega⟩
          have h4 : ¬ ((c : ℕ) + 4 < 4) := by omega
          simp only [blk, inv_mul_cancel_left, Equiv.ofBijective_apply, h4, ↓reduceDIte] at h
          have hv : (p₁.2 ⟨(c : ℕ) + 4 - 4, by omega⟩ : ℕ) + 4 = (p₂.2 ⟨(c : ℕ) + 4 - 4, by omega⟩ : ℕ) + 4 :=
            congr_arg (Fin.val : Fin 8 → ℕ) h
          have hc : (⟨(c : ℕ) + 4 - 4, by omega⟩ : Fin 4) = c := Fin.ext (by dsimp; omega)
          rw [hc] at hv; omega)
        exact Prod.ext hp1 hp2
      · intro σ hσ
        rcases mem_filter.mp hσ with ⟨hσ1, himg⟩
        have hlt := (mem_filter.mp hσ1).2
        let ρ : Equiv.Perm (Fin 8) := π⁻¹ * σ
        have hρ_lt4 : ∀ c : Fin 4, (ρ ⟨c, by omega⟩ : ℕ) < 4 := by
          intro c
          have hmemB : (⟨σ ⟨c, by omega⟩, hlt c⟩ : Fin 7) ∈ B := by
            rw [← himg]; exact mem_image.mpr ⟨c, mem_univ _, by simp [hlt c]⟩
          have hrg : (⟨σ ⟨c, by omega⟩, hlt c⟩ : Fin 7) ∈ Set.range eB := by
            rw [Finset.range_orderEmbOfFin]; exact hmemB
          rcases hrg with ⟨a, ha⟩
          have hπa : π ⟨a, by omega⟩ = σ ⟨c, by omega⟩ := by
            simp only [π, Equiv.ofBijective_apply, a.isLt, ↓reduceDIte]
            exact Fin.ext (congr_arg (Fin.val : Fin 7 → ℕ) ha)
          have hρc : ρ ⟨c, by omega⟩ = ⟨a, by omega⟩ := by simp [ρ, ← hπa]
          rw [hρc]; exact a.isLt
        have hρ_ge4 : ∀ c : Fin 4, 4 ≤ (ρ ⟨c + 4, by omega⟩ : ℕ) := by
          intro c
          by_contra hlt4; push Not at hlt4
          let f4 : Fin 4 → Fin 4 := fun x => ⟨ρ ⟨x, by omega⟩, hρ_lt4 x⟩
          have hf4_inj : Function.Injective f4 := fun x y h =>
            Fin.ext (congr_arg (Fin.val : Fin 8 → ℕ) (ρ.injective (Fin.ext (congr_arg (Fin.val : Fin 4 → ℕ) h))))
          rcases (Finite.injective_iff_surjective.mp hf4_inj) ⟨ρ ⟨c + 4, by omega⟩, hlt4⟩ with ⟨x, hx⟩
          have hv := congr_arg (Fin.val : Fin 8 → ℕ) (ρ.injective (Fin.ext (congr_arg (Fin.val : Fin 4 → ℕ) hx)))
          dsimp only at hv; omega
        let τ₁ : Equiv.Perm (Fin 4) :=
          Equiv.ofBijective (fun c => ⟨ρ ⟨c, by omega⟩, hρ_lt4 c⟩)
            (Finite.injective_iff_bijective.mp fun a b h =>
              Fin.ext (congr_arg (Fin.val : Fin 8 → ℕ) (ρ.injective (Fin.ext (congr_arg (Fin.val : Fin 4 → ℕ) h)))))
        let τ₂ : Equiv.Perm (Fin 4) :=
          Equiv.ofBijective (fun c => ⟨(ρ ⟨c + 4, by omega⟩ : ℕ) - 4, by omega⟩)
            (Finite.injective_iff_bijective.mp fun a b h => by
              have hv : (ρ ⟨a + 4, by omega⟩ : ℕ) - 4 = (ρ ⟨b + 4, by omega⟩ : ℕ) - 4 :=
                congr_arg (Fin.val : Fin 4 → ℕ) h
              have ha := hρ_ge4 a; have hb := hρ_ge4 b
              have hρeq : ρ ⟨a + 4, by omega⟩ = ρ ⟨b + 4, by omega⟩ := Fin.ext (by omega)
              have hv2 : (a : ℕ) + 4 = (b : ℕ) + 4 :=
                congr_arg (Fin.val : Fin 8 → ℕ) (ρ.injective hρeq)
              exact Fin.ext (by omega))
        refine ⟨(τ₁, τ₂), mem_univ _, ?_⟩
        ext k
        have hσeq : σ k = π (ρ k) := by simp [ρ]
        rw [hσeq]
        simp only [blk, Equiv.Perm.coe_mul, Function.comp_apply]
        congr 1
        by_cases hk : (k : ℕ) < 4
        · simp [τ₁, hk]
        · have hge := hρ_ge4 ⟨(k : ℕ) - 4, by omega⟩
          have hk' : (⟨(k : ℕ) - 4 + 4, by omega⟩ : Fin 8) = k := Fin.ext (by change (k : ℕ) - 4 + 4 = (k : ℕ); omega)
          simp only [hk, ↓reduceDIte, Equiv.ofBijective_apply, τ₂]
          congr 1
          apply Fin.ext
          change (ρ ⟨(k : ℕ) - 4 + 4, by omega⟩ : ℕ) - 4 + 4 = (ρ k : ℕ)
          have hge' : 4 ≤ (ρ ⟨(k : ℕ) - 4 + 4, by omega⟩ : ℕ) := hge
          rw [hk'] at hge' ⊢; omega
    rw [hbij]
    have hprod_split : ∀ (τ₁ τ₂ : Equiv.Perm (Fin 4)),
        ∏ c : Fin 8, M (blk (τ₁, τ₂) c) c =
          (∏ c : Fin 4, v (eZ (eB (τ₁ c))) c) *
            (∏ c : Fin 4, (Matrix.of ![v (eZ (eC 0)), v (eZ (eC 1)), v (eZ (eC 2)), u]) (τ₂ c) c) := by
      intro τ₁ τ₂
      rw [Fin.prod_univ_eight, Fin.prod_univ_four, Fin.prod_univ_four]
      have hL : ∀ c : Fin 4, M (blk (τ₁, τ₂) ⟨c, by omega⟩) ⟨c, by omega⟩ = v (eZ (eB (τ₁ c))) c := by
        intro c; simp [M, blk, π, c.isLt]
      have hR : ∀ c : Fin 4, M (blk (τ₁, τ₂) ⟨c + 4, by omega⟩) ⟨c + 4, by omega⟩ =
          (Matrix.of ![v (eZ (eC 0)), v (eZ (eC 1)), v (eZ (eC 2)), u]) (τ₂ c) c := by
        intro c
        have h1 : ¬ ((c : ℕ) + 4 < 4) := by omega
        have hval : blk (τ₁, τ₂) ⟨c + 4, by omega⟩ = π ⟨(τ₂ c : ℕ) + 4, by omega⟩ := by simp [blk, h1]
        rw [hval]
        by_cases h3 : (τ₂ c : ℕ) < 3
        · have hπ : π ⟨(τ₂ c : ℕ) + 4, by omega⟩ = (eC ⟨τ₂ c, h3⟩).castSucc := by
            simp [π, show ¬ ((τ₂ c : ℕ) + 4 < 4) by omega, show (τ₂ c : ℕ) + 4 < 7 by omega]
          rw [hπ]; clear hπ
          simp only [M, Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, h1, add_tsub_cancel_right]
          generalize hx : τ₂ c = x at h3 ⊢
          fin_cases x
          all_goals first | exact absurd h3 (by decide) | simp_all [Fin.eta]
        · have hlast : τ₂ c = 3 := Fin.ext (by omega)
          have h3eq : (τ₂ c : ℕ) = 3 := by rw [hlast]; rfl
          have hπ : π ⟨(τ₂ c : ℕ) + 4, by omega⟩ = 7 := by simp [π, h3eq]
          rw [hπ, hlast]; simp [M, h1]
      have h0 : M (blk (τ₁, τ₂) 0) 0 = v (eZ (eB (τ₁ 0))) 0 := hL 0
      have h1 : M (blk (τ₁, τ₂) 1) 1 = v (eZ (eB (τ₁ 1))) 1 := hL 1
      have h2 : M (blk (τ₁, τ₂) 2) 2 = v (eZ (eB (τ₁ 2))) 2 := hL 2
      have h3 : M (blk (τ₁, τ₂) 3) 3 = v (eZ (eB (τ₁ 3))) 3 := hL 3
      have h4 : M (blk (τ₁, τ₂) 4) 4 = (Matrix.of ![v (eZ (eC 0)), v (eZ (eC 1)), v (eZ (eC 2)), u]) (τ₂ 0) 0 := hR 0
      have h5 : M (blk (τ₁, τ₂) 5) 5 = (Matrix.of ![v (eZ (eC 0)), v (eZ (eC 1)), v (eZ (eC 2)), u]) (τ₂ 1) 1 := hR 1
      have h6 : M (blk (τ₁, τ₂) 6) 6 = (Matrix.of ![v (eZ (eC 0)), v (eZ (eC 1)), v (eZ (eC 2)), u]) (τ₂ 2) 2 := hR 2
      have h7 : M (blk (τ₁, τ₂) 7) 7 = (Matrix.of ![v (eZ (eC 0)), v (eZ (eC 1)), v (eZ (eC 2)), u]) (τ₂ 3) 3 := hR 3
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; ring
    simp_rw [Fintype.sum_prod_type, hsign_blk, hprod_split]
    have hdetB : sortedDet4 (fun i : Fin 7 => v (eZ i)) B =
        ∑ τ₁ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ₁ : ℤ) • ∏ c : Fin 4, v (eZ (eB (τ₁ c))) c := by
      rw [sortedDet4_eq _ hBcard, Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ₁ _ => ?_
      rw [Units.smul_def]
      congr 1; refine Finset.prod_congr rfl fun c _ => ?_
      generalize hx : τ₁ c = x; fin_cases x <;> rfl
    have hdetC : sortedDet3 (fun i : Fin 7 => v (eZ i)) (Finset.univ \ B) u =
        ∑ τ₂ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ₂ : ℤ) •
          ∏ c : Fin 4, (Matrix.of ![v (eZ (eC 0)), v (eZ (eC 1)), v (eZ (eC 2)), u]) (τ₂ c) c := by
      rw [sortedDet3_apply _ hCcard, Matrix.det_apply]; rfl
    have hsgnπ := sign_block_shuffle_fin8 (F := F) B hBcard hCcard
    rw [hdetB, hdetC, ← hsgnπ]
    conv_rhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
    simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul]; ring
  rw [hdetM] at hexp
  have hreindex :
      ∑ C ∈ Z.powersetCard 3, pluckerVec7 Z v C * sortedDet3 v C u =
        ∑ B ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
          shuffleSign (Finset.univ : Finset (Fin 7)) (Finset.univ \ B) *
            sortedDet4 (fun i : Fin 7 => v (eZ i)) B *
            sortedDet3 (fun i : Fin 7 => v (eZ i)) (Finset.univ \ B) u := by
    symm
    refine Finset.sum_bij (fun B _ => (Finset.univ \ B).image eZ) ?_ ?_ ?_ ?_
    · intro B hB
      have hBcard : B.card = 4 := (mem_powersetCard.mp hB).2
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.orderEmbOfFin_mem Z hZ i
      · rw [card_image_of_injective _ eZ.injective, card_sdiff_of_subset (subset_univ B),
          card_univ, Fintype.card_fin, hBcard]
    · intro B₁ _ B₂ _ heq
      have h1 := Finset.image_injective eZ.injective heq
      ext i; have := Finset.ext_iff.mp h1 i; simp only [mem_sdiff, mem_univ, true_and] at this; tauto
    · intro C hC
      rcases mem_powersetCard.mp hC with ⟨hCZ, hCcard⟩
      let C' : Finset (Fin 7) := Finset.univ.filter (fun i => eZ i ∈ C)
      have hC'img : C'.image eZ = C := by
        ext x; simp only [C', mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hrg : x ∈ Set.range eZ := by rw [Finset.range_orderEmbOfFin]; exact hCZ hx
          rcases hrg with ⟨i, rfl⟩; exact ⟨i, hx, rfl⟩
      have hC'card : C'.card = 3 := by
        have := card_image_of_injective C' eZ.injective; rw [hC'img, hCcard] at this; exact this.symm
      let B : Finset (Fin 7) := Finset.univ \ C'
      refine ⟨B, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset (subset_univ C'), card_univ, Fintype.card_fin, hC'card]
      · have hss : Finset.univ \ B = C' := by ext i; simp [B]
        rw [hss, hC'img]
    · intro B hB
      have hBcard : B.card = 4 := (mem_powersetCard.mp hB).2
      set C' := (Finset.univ : Finset (Fin 7)) \ B
      have hC'card : C'.card = 3 := by
        rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hBcard]
      set C := C'.image eZ
      have hCcard : C.card = 3 := by rw [card_image_of_injective _ eZ.injective, hC'card]
      have hCZ : C ⊆ Z := by
        intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem Z hZ i
      have hCmem : C ∈ Z.powersetCard 3 := mem_powersetCard.mpr ⟨hCZ, hCcard⟩
      have hBimg : Z \ C = B.image eZ := by
        ext x; simp only [mem_sdiff, mem_image, C, C']
        constructor
        · rintro ⟨hxZ, hxC⟩
          have hrg : x ∈ Set.range eZ := by rw [Finset.range_orderEmbOfFin]; exact hxZ
          rcases hrg with ⟨i, rfl⟩
          refine ⟨i, ?_, rfl⟩
          by_contra hiB; exact hxC ⟨i, ⟨mem_univ _, hiB⟩, rfl⟩
        · rintro ⟨i, hiB, rfl⟩
          refine ⟨Finset.orderEmbOfFin_mem Z hZ i, ?_⟩
          rintro ⟨j, hj, heq⟩; have := eZ.injective heq; subst this; exact hj.2 hiB
      have hBimg_card : (B.image eZ).card = 4 := by rw [card_image_of_injective _ eZ.injective, hBcard]
      have heB_eq : (B.image eZ).orderEmbOfFin hBimg_card = (B.orderEmbOfFin hBcard).trans eZ := by
        apply OrderEmbedding.eq_of_range_eq
        rw [Finset.range_orderEmbOfFin]
        ext x; simp only [mem_coe, mem_image, Set.mem_range, RelEmbedding.trans_apply]
        constructor
        · rintro ⟨i, hiB, rfl⟩
          have hrg : i ∈ Set.range (B.orderEmbOfFin hBcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hiB
          rcases hrg with ⟨k, rfl⟩; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨B.orderEmbOfFin hBcard k, Finset.orderEmbOfFin_mem B hBcard k, rfl⟩
      have heC_eq : C.orderEmbOfFin hCcard = (C'.orderEmbOfFin hC'card).trans eZ := by
        apply OrderEmbedding.eq_of_range_eq
        rw [Finset.range_orderEmbOfFin]
        ext x; simp only [mem_coe, C, mem_image, Set.mem_range, RelEmbedding.trans_apply]
        constructor
        · rintro ⟨i, hiC, rfl⟩
          have hrg : i ∈ Set.range (C'.orderEmbOfFin hC'card) := by
            rw [Finset.range_orderEmbOfFin]; exact hiC
          rcases hrg with ⟨k, rfl⟩; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨C'.orderEmbOfFin hC'card k, Finset.orderEmbOfFin_mem C' hC'card k, rfl⟩
      have hinv_eq : shuffleInvCount (Finset.univ : Finset (Fin 7)) C' = shuffleInvCount Z C := by
        unfold shuffleInvCount
        rw [hBimg, Finset.sum_image (fun _ _ _ _ h => eZ.injective h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hss : (Finset.univ : Finset (Fin 7)) \ C' = B := by ext j; simp [C']
        rw [hss]
        refine Finset.card_bij (fun j _ => eZ j) ?_ (fun _ _ _ _ h => eZ.injective h) ?_
        · intro j hj
          rcases mem_filter.mp hj with ⟨hjB, hlt⟩
          exact mem_filter.mpr ⟨mem_image_of_mem eZ hjB, eZ.strictMono hlt⟩
        · intro x hx
          rcases mem_filter.mp hx with ⟨hxB, hlt⟩
          rcases mem_image.mp hxB with ⟨j, hjB, rfl⟩
          exact ⟨j, mem_filter.mpr ⟨hjB, eZ.lt_iff_lt.mp hlt⟩, rfl⟩
      simp only [pluckerVec7, hCmem, ↓reduceIte, shuffleSign, hinv_eq]
      rw [hBimg, sortedDet4_eq _ hBcard, sortedDet4_eq _ hBimg_card,
        sortedDet3_apply _ hC'card, sortedDet3_apply _ hCcard, heB_eq, heC_eq]
      rfl
  rw [hreindex]
  exact hexp.symm

end Theorem54_2

/-! ### Section 3: Theorem 54.3 — Universal `4`-Dim Plücker Subspace `U_4^{univ}(Y) ⊆ W_ext(Y)` on `8`-Arcs -/

section Theorem54_3

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- The `8` canonical Plücker generators `U4Gen Y v p` on an `8`-subset `Y ⊂ ℙ^3`:
    for `p ∈ Y`, `U4Gen Y v p` is `(-1)^{|{y ∈ Y | y < p}|} * pluckerVec7 (Y.erase p) v`
    (supported on `3`-subsets of `Y` avoiding `p`). -/
noncomputable def U4Gen (Y : Finset X) (v : X → (Fin 4 → F)) (p : X) : Finset X → F :=
  fun C => (-1 : F) ^ ((Y.filter (fun y => y < p)).card) * pluckerVec7 (Y.erase p) v C

/-- The universal `4`-dimensional subspace `U_4^{univ}(Y) ⊆ F^{\binom{Y}{3}}`. -/
noncomputable def U4Univ (Y : Finset X) (v : X → (Fin 4 → F)) : Submodule F (Finset X → F) :=
  Submodule.span F (Set.range (fun p : Y => U4Gen Y v p.1))

/-- **Theorem 54.3a (`U4Gen` Solves `S_1(Y)` and Has Zero Total Linear Form `ℓ = 0`)**:
    Over ANY field `F` (characteristic-free), for any `8`-element set `Y ⊂ ℙ^3` and any `p ∈ Y`,
    `U4Gen Y v p` solves `StarTensorSystem 1 Y (sortedDet3 v)` and satisfies
    `totalLinearForm Y (sortedDet3 v) (U4Gen Y v p) = 0`. -/
theorem U4Gen_solves_S1_and_totalLinearForm_eq_zero {Y : Finset X} (hY : Y.card = 8)
    (v : X → (Fin 4 → F)) {p : X} (hp : p ∈ Y) :
    StarTensorSystem 1 Y (sortedDet3 v) (U4Gen Y v p) ∧
    totalLinearForm Y (sortedDet3 v) (U4Gen Y v p) = 0 := by
  have hYp : (Y.erase p).card = 7 := by rw [card_erase_of_mem hp, hY]
  set sp : F := (-1 : F) ^ ((Y.filter (fun y => y < p)).card)
  constructor
  · intro A hAY hAcard ξ
    by_cases hpA : p ∈ A
    · refine Finset.sum_eq_zero fun w _ => ?_
      have hnot : insert w A ∉ (Y.erase p).powersetCard 3 := by
        intro hmem
        exact (mem_erase.mp ((mem_powersetCard.mp hmem).1 (mem_insert_of_mem hpA))).1 rfl
      simp [U4Gen, pluckerVec7, hnot]
    · have hAsub : A ⊆ Y.erase p := fun a ha =>
        mem_erase.mpr ⟨fun h => hpA (h ▸ ha), hAY ha⟩
      have hsdiff : Y \ A = insert p ((Y.erase p) \ A) := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨hxY, hxA⟩
          by_cases hxp : x = p
          · exact Or.inl hxp
          · exact Or.inr ⟨⟨hxp, hxY⟩, hxA⟩
        · rintro (rfl | ⟨⟨_, hxY⟩, hxA⟩)
          · exact ⟨hp, hpA⟩
          · exact ⟨hxY, hxA⟩
      have hp_not : p ∉ (Y.erase p) \ A := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
      rw [hsdiff, Finset.sum_insert hp_not]
      have hp_zero : U4Gen Y v p (insert p A) * ∏ m : Fin 1, sortedDet3 v (insert p A) (ξ m) = 0 := by
        have hnot : insert p A ∉ (Y.erase p).powersetCard 3 := fun hmem =>
          (mem_erase.mp ((mem_powersetCard.mp hmem).1 (mem_insert_self p A))).1 rfl
        simp [U4Gen, pluckerVec7, hnot]
      rw [hp_zero, zero_add]
      have hfac :
          ∑ w ∈ (Y.erase p) \ A, U4Gen Y v p (insert w A) * ∏ m : Fin 1, sortedDet3 v (insert w A) (ξ m) =
            sp * ∑ w ∈ (Y.erase p) \ A,
              pluckerVec7 (Y.erase p) v (insert w A) * ∏ m : Fin 1, sortedDet3 v (insert w A) (ξ m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by simp only [U4Gen, sp]; ring
      rw [hfac, pluckerVec7_solves_S1 hYp v A hAsub hAcard ξ, mul_zero]
  · apply LinearMap.ext; intro u
    rw [totalLinearForm_apply, LinearMap.zero_apply]
    have hsub : (Y.erase p).powersetCard 3 ⊆ Y.powersetCard 3 :=
      powersetCard_mono (erase_subset p Y)
    have hrestrict :
        ∑ C ∈ Y.powersetCard 3, U4Gen Y v p C * sortedDet3 v C u =
          sp * ∑ C ∈ (Y.erase p).powersetCard 3, pluckerVec7 (Y.erase p) v C * sortedDet3 v C u := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_subset_zero_on_sdiff hsub (fun C hC => ?_) (fun C _ => ?_)
      · have hnot : C ∉ (Y.erase p).powersetCard 3 := (mem_sdiff.mp hC).2
        simp [U4Gen, pluckerVec7, hnot]
      · simp only [U4Gen, sp]; ring
    rw [hrestrict]
    have h0 := congr_arg (fun L => L u) (pluckerVec7_totalLinearForm_eq_zero hYp v)
    rw [totalLinearForm_apply, LinearMap.zero_apply] at h0
    rw [h0, mul_zero]

/-- **Theorem 54.3b (`U4Gen` Lies in `WextSystem` Whenever `(2 : F) ≠ 0`)**:
    Over ANY field `F` with `(2 : F) ≠ 0`, on any `8`-arc `Y ⊂ ℙ^3`, every `U4Gen Y v p`
    lies in `WextSystem Y (sortedDet3 v) v`. -/
theorem U4Gen_mem_Wext (h2 : (2 : F) ≠ 0) {Y : Finset X} {v : X → (Fin 4 → F)}
    (hv : IsArcOn Y v) (hY : Y.card = 8) {p : X} (hp : p ∈ Y) :
    WextSystem Y (sortedDet3 v) v (U4Gen Y v p) := by
  have hS1 := (U4Gen_solves_S1_and_totalLinearForm_eq_zero hY v hp).1
  have hell := (U4Gen_solves_S1_and_totalLinearForm_eq_zero hY v hp).2
  exact (starTensor1_Wext_iff_totalLinearForm_eq_zero h2 hv (by omega)
    (sortedDet3 v) (fun C _ hCc c hc => sortedDet3_vanish_mem v hCc hc)
    (U4Gen Y v p) hS1).mpr hell

/-- **Theorem 54.3c (`U4Gen` Satisfies All `4` Rowspace Relations)**:
    Over ANY field `F` (characteristic-free), on ANY `8`-element set `Y ⊂ ℙ^3`,
    for EVERY linear functional `f : (Fin 4 → F) →ₗ[F] F`,
    `∑ p ∈ Y, f (v p) • U4Gen Y v p = 0`. -/
theorem U4Gen_rowspace_relation {Y : Finset X} (hY : Y.card = 8) (v : X → (Fin 4 → F))
    (f : (Fin 4 → F) →ₗ[F] F) :
    ∑ p ∈ Y, f (v p) • U4Gen Y v p = 0 := by
  ext C
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hC : C ∈ Y.powersetCard 3
  · rcases mem_powersetCard.mp hC with ⟨hCY, hCcard⟩
    set B := Y \ C
    have hBcard : B.card = 5 := by rw [card_sdiff_of_subset hCY, hY, hCcard]
    let eB := B.orderEmbOfFin hBcard
    have hrest : ∑ p ∈ Y, f (v p) * U4Gen Y v p C = ∑ p ∈ B, f (v p) * U4Gen Y v p C := by
      symm
      refine Finset.sum_subset sdiff_subset fun p hpY hpB => ?_
      have hpC : p ∈ C := by
        by_contra h; exact hpB (mem_sdiff.mpr ⟨hpY, h⟩)
      have hnot : C ∉ (Y.erase p).powersetCard 3 := fun hm =>
        (mem_erase.mp ((mem_powersetCard.mp hm).1 hpC)).1 rfl
      simp [U4Gen, pluckerVec7, hnot]
    rw [hrest]
    set sC : F := (-1 : F) ^ (shuffleInvCount Y C + 3)
    have hreindex :
        ∑ p ∈ B, f (v p) * U4Gen Y v p C =
          sC * ∑ j : Fin 5,
            ((-1 : F) ^ (j : ℕ) *
              Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i))))) * f (v (eB j)) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun j _ => eB j) (fun j _ => Finset.orderEmbOfFin_mem B hBcard j)
        (fun _ _ _ _ h => eB.injective h) (fun p hp => ?_) (fun j _ => ?_)
      · have hrg : p ∈ Set.range eB := by rw [Finset.range_orderEmbOfFin]; exact hp
        rcases hrg with ⟨j, rfl⟩; exact ⟨j, mem_univ j, rfl⟩
      · set p := eB j with hp_def
        have hpB : p ∈ B := Finset.orderEmbOfFin_mem B hBcard j
        have hpY : p ∈ Y := (mem_sdiff.mp hpB).1
        have hpC : p ∉ C := (mem_sdiff.mp hpB).2
        have hCmem : C ∈ (Y.erase p).powersetCard 3 :=
          mem_powersetCard.mpr ⟨fun c hc => mem_erase.mpr ⟨fun h => hpC (h ▸ hc), hCY hc⟩, hCcard⟩
        have hsdiff : (Y.erase p) \ C = B.erase p := by
          ext x; simp only [B, mem_sdiff, mem_erase]; tauto
        have hBe_card : (B.erase p).card = 4 := by rw [card_erase_of_mem hpB, hBcard]
        have hdet4 : sortedDet4 v ((Y.erase p) \ C) =
            Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))) := by
          rw [hsdiff, sortedDet4_eq v hBe_card]
          have heq := orderEmbOfFin_erase_eq_succAbove hBcard j hBe_card
          congr 1; ext i m
          have hi : ∀ k : Fin 4, (B.erase p).orderEmbOfFin hBe_card k = eB (j.succAbove k) := by
            intro k
            have := congr_arg (fun emb => emb k) heq
            simpa [hp_def, eB] using this
          fin_cases i <;> simp [hi]
        have hrankB : (B.filter (fun b => b < p)).card = (j : ℕ) := by
          have hbij : (B.filter (fun b => b < p)).card =
              (Finset.univ.filter (fun k : Fin 5 => k < j)).card := by
            refine Finset.card_bij (fun b hb => (B.orderIsoOfFin hBcard).symm ⟨b, (mem_filter.mp hb).1⟩)
              ?_ ?_ ?_
            · intro b hb
              rcases mem_filter.mp hb with ⟨hbB, hlt⟩
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              have : eB ((B.orderIsoOfFin hBcard).symm ⟨b, hbB⟩) = b := by
                change ((B.orderIsoOfFin hBcard) ((B.orderIsoOfFin hBcard).symm ⟨b, hbB⟩)).1 = b
                simp
              exact eB.lt_iff_lt.mp (by rw [this]; exact hlt)
            · intro b₁ hb₁ b₂ hb₂ h
              have h1 := congr_arg (fun k => (B.orderIsoOfFin hBcard k).1) h
              simpa using h1
            · intro k hk
              refine ⟨eB k, mem_filter.mpr ⟨Finset.orderEmbOfFin_mem B hBcard k,
                eB.strictMono (mem_filter.mp hk).2⟩, ?_⟩
              apply (B.orderIsoOfFin hBcard).injective; ext; simp [eB]
          rw [hbij]
          fin_cases j <;> decide
        have hYlt : (Y.filter (fun y => y < p)).card =
            (C.filter (fun c => c < p)).card + (j : ℕ) := by
          rw [← hrankB, ← Finset.card_union_of_disjoint]
          · congr 1; ext x; simp only [B, mem_union, mem_filter, mem_sdiff]
            constructor
            · rintro ⟨hxY, hlt⟩
              by_cases hxC : x ∈ C
              · exact Or.inl ⟨hxC, hlt⟩
              · exact Or.inr ⟨⟨hxY, hxC⟩, hlt⟩
            · rintro (⟨hxC, hlt⟩ | ⟨⟨hxY, _⟩, hlt⟩)
              · exact ⟨hCY hxC, hlt⟩
              · exact ⟨hxY, hlt⟩
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            exact (mem_sdiff.mp (mem_filter.mp hx2).1).2 (mem_filter.mp hx1).1
        have hinv_diff :
            shuffleInvCount (Y.erase p) C + (C.filter (fun c => p < c)).card = shuffleInvCount Y C := by
          unfold shuffleInvCount
          rw [hsdiff, Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hpc : p < c
          · simp only [hpc, ↓reduceIte]
            have heq : (B.erase p).filter (fun b => b < c) = (B.filter (fun b => b < c)).erase p := by
              ext x; simp only [mem_filter, mem_erase]; tauto
            rw [heq, card_erase_add_one (mem_filter.mpr ⟨hpB, hpc⟩)]
          · simp only [hpc, ↓reduceIte, add_zero]
            congr 1; ext x; simp only [mem_filter, mem_erase]
            refine ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨?_, hx⟩, hlt⟩⟩
            rintro rfl; exact hpc hlt
        have hCsplit : (C.filter (fun c => c < p)).card + (C.filter (fun c => p < c)).card = 3 := by
          rw [← Finset.card_union_of_disjoint]
          · convert hCcard
            ext c; simp only [mem_union, mem_filter]
            refine ⟨fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc, fun hc => ?_⟩
            rcases lt_or_gt_of_ne (fun (h : c = p) => hpC (h ▸ hc)) with h | h
            · exact Or.inl ⟨hc, h⟩
            · exact Or.inr ⟨hc, h⟩
          · rw [Finset.disjoint_left]; intro c hc1 hc2
            exact not_lt.mpr (le_of_lt (mem_filter.mp hc1).2) (mem_filter.mp hc2).2
        have hpow_eq :
            (-1 : F) ^ (Y.filter (fun y => y < p)).card *
              (-1 : F) ^ shuffleInvCount (Y.erase p) C =
            sC * (-1 : F) ^ (j : ℕ) := by
          rw [← pow_add, hYlt]
          have hpar : (C.filter (fun c => c < p)).card + (j : ℕ) + shuffleInvCount (Y.erase p) C +
              2 * (C.filter (fun c => p < c)).card =
              shuffleInvCount Y C + 3 + (j : ℕ) := by omega
          calc (-1 : F) ^ ((C.filter (fun c => c < p)).card + (j : ℕ) + shuffleInvCount (Y.erase p) C)
              = (-1 : F) ^ ((C.filter (fun c => c < p)).card + (j : ℕ) + shuffleInvCount (Y.erase p) C) *
                  ((-1 : F) ^ 2) ^ (C.filter (fun c => p < c)).card := by norm_num
            _ = (-1 : F) ^ ((C.filter (fun c => c < p)).card + (j : ℕ) + shuffleInvCount (Y.erase p) C +
                  2 * (C.filter (fun c => p < c)).card) := by rw [← pow_mul, ← pow_add]
            _ = (-1 : F) ^ (shuffleInvCount Y C + 3 + (j : ℕ)) := by rw [hpar]
            _ = sC * (-1 : F) ^ (j : ℕ) := by rw [pow_add]
        simp only [U4Gen, pluckerVec7, hCmem, ↓reduceIte, shuffleSign, hdet4]
        calc sC * (((-1 : F) ^ (j : ℕ) *
                Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i))))) * f (v p))
            = (sC * (-1 : F) ^ (j : ℕ)) *
                (Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))) * f (v p)) := by ring
          _ = ((-1 : F) ^ (Y.filter (fun y => y < p)).card *
                (-1 : F) ^ shuffleInvCount (Y.erase p) C) *
                (Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))) * f (v p)) := by
              rw [hpow_eq]
          _ = f (v p) * ((-1 : F) ^ (Y.filter (fun y => y < p)).card *
                ((-1 : F) ^ shuffleInvCount (Y.erase p) C *
                Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i)))))) := by ring
    rw [hreindex]
    have hsumf :
        ∑ j : Fin 5,
            ((-1 : F) ^ (j : ℕ) *
              Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i))))) * f (v (eB j)) =
          f (∑ j : Fin 5,
            ((-1 : F) ^ (j : ℕ) *
              Matrix.det (Matrix.of (fun i : Fin 4 => v (eB (j.succAbove i))))) • v (eB j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    rw [hsumf, plucker_five_term_identity (fun j => v (eB j)), map_zero, mul_zero]
  · refine Finset.sum_eq_zero fun p _ => ?_
    have hnot : C ∉ (Y.erase p).powersetCard 3 := fun hm =>
      hC (powersetCard_mono (erase_subset p Y) hm)
    simp [U4Gen, pluckerVec7, hnot]

/-- **Theorem 54.3d (`U_4^{univ}(Y)` Has Exact Dimension `4` on Every `8`-Arc)**:
    Over ANY field `F` (characteristic-free), on ANY `8`-arc `Y ⊂ ℙ^3`,
    `Module.finrank F (U4Univ Y v) = 4`. -/
theorem U4Univ_finrank_eq_four {Y : Finset X} {v : X → (Fin 4 → F)}
    (hv : IsArcOn Y v) (hY : Y.card = 8) :
    Module.finrank F (U4Univ Y v) = 4 := by
  let Φ₀ : (Y → F) →ₗ[F] (Finset X → F) :=
    { toFun := fun c => ∑ p : Y, c p • U4Gen Y v p.1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hrange : LinearMap.range Φ₀ = U4Univ Y v := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨p, rfl⟩
    · rw [U4Univ, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      simp [Φ₀, Pi.single_apply]
  rw [← hrange]
  obtain ⟨S, hSY, hScard⟩ := Finset.exists_subset_card_eq (show 4 ≤ Y.card by omega)
  let T := Y \ S
  have hTcard : T.card = 4 := by rw [card_sdiff_of_subset hSY, hY, hScard]
  have hge4 : 4 ≤ Module.finrank F (LinearMap.range Φ₀) := by
    let g : S → LinearMap.range Φ₀ := fun p =>
      ⟨U4Gen Y v p.1, ⟨Pi.single ⟨p.1, hSY p.2⟩ 1, by simp [Φ₀, Pi.single_apply]⟩⟩
    have hli : LinearIndependent F g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc q
      have hval := congr_fun (congr_arg Subtype.val hc) (S.erase q.1)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, g] at hval
      rw [Finset.sum_eq_single q] at hval
      · have hCmem : S.erase q.1 ∈ (Y.erase q.1).powersetCard 3 :=
          mem_powersetCard.mpr ⟨erase_subset_erase q.1 hSY, by rw [card_erase_of_mem q.2, hScard]⟩
        have hsdiff : (Y.erase q.1) \ (S.erase q.1) = T := by
          ext x; simp only [T, mem_sdiff, mem_erase]
          constructor
          · rintro ⟨⟨hxq, hxY⟩, hnot⟩
            exact ⟨hxY, fun hxS => hnot ⟨hxq, hxS⟩⟩
          · rintro ⟨hxY, hxS⟩
            exact ⟨⟨fun h => hxS (h ▸ q.2), hxY⟩, fun h => hxS h.2⟩
        have hnz : U4Gen Y v q.1 (S.erase q.1) ≠ 0 := by
          simp only [U4Gen, pluckerVec7, hCmem, ↓reduceIte, hsdiff]
          refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero ?_ ?_)
          · exact pow_ne_zero _ (by norm_num)
          · exact sortedDet4_ne_zero_of_isArcOn hv sdiff_subset hTcard
        exact (mul_eq_zero.mp hval).resolve_right hnz
      · intro p _ hpq
        have hp_in : p.1 ∈ S.erase q.1 := mem_erase.mpr ⟨fun h => hpq (Subtype.ext h), p.2⟩
        have hnot : S.erase q.1 ∉ (Y.erase p.1).powersetCard 3 := fun hm =>
          (mem_erase.mp ((mem_powersetCard.mp hm).1 hp_in)).1 rfl
        simp [U4Gen, pluckerVec7, hnot]
      · intro hq; exact (hq (mem_univ q)).elim
    have hcardS : Fintype.card S = 4 := by simp [hScard]
    rw [← hcardS]
    exact hli.fintype_card_le_finrank
  have hle4 : Module.finrank F (LinearMap.range Φ₀) ≤ 4 := by
    let Ψ : ((Fin 4 → F) →ₗ[F] F) →ₗ[F] (Y → F) :=
      { toFun := fun f p => f (v p.1)
        map_add' := fun f₁ f₂ => by ext p; simp
        map_smul' := fun r f => by ext p; simp }
    have hsub_ker : LinearMap.range Ψ ≤ LinearMap.ker Φ₀ := by
      rintro _ ⟨f, rfl⟩
      rw [LinearMap.mem_ker]
      have hrel := U4Gen_rowspace_relation hY v f
      have hcoe : (∑ p : Y, f (v p.1) • U4Gen Y v p.1) = ∑ p ∈ Y, f (v p) • U4Gen Y v p :=
        Finset.sum_coe_sort Y (fun p => f (v p) • U4Gen Y v p)
      exact hcoe.trans hrel
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hli_col : LinearIndependent F (fun i : Fin 4 => v (S.orderEmbOfFin hScard i)) :=
        (Matrix.linearIndependent_col_iff_isUnit (A := arcCols v S hScard)).mpr
          ((Matrix.isUnit_iff_isUnit_det (arcCols v S hScard)).mpr (hv S hScard hSY))
      have hli : LinearIndependent F (fun s : S => v s.1) := by
        have hcomp : (fun s : S => v s.1) =
            (fun i : Fin 4 => v (S.orderEmbOfFin hScard i)) ∘ (S.orderIsoOfFin hScard).symm := by
          ext s
          simp only [Function.comp_apply]
          congr 1
          change s.1 = ((S.orderIsoOfFin hScard) ((S.orderIsoOfFin hScard).symm s)).1
          simp
        rw [hcomp]
        exact hli_col.comp (S.orderIsoOfFin hScard).symm (S.orderIsoOfFin hScard).symm.injective
      have hspan : Submodule.span F (Set.range (fun s : S => v s.1)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_coe, hScard, Module.finrank_fin_fun]
      apply LinearMap.ext; intro u
      have hu : u ∈ Submodule.span F (Set.range (fun s : S => v s.1)) := by
        rw [hspan]; trivial
      refine Submodule.span_induction (fun x hx => ?_) (by simp)
        (fun x y _ _ hx hy => by simp [hx, hy]) (fun a x _ hx => by simp [hx]) hu
      rcases hx with ⟨s, rfl⟩
      exact congr_fun hf ⟨s.1, hSY s.2⟩
    have hker_ge : 4 ≤ Module.finrank F (LinearMap.ker Φ₀) := by
      have h1 : Module.finrank F (LinearMap.range Ψ) = 4 := by
        rw [LinearMap.finrank_range_of_inj hΨ_inj, Module.finrank_linearMap,
          Module.finrank_fin_fun, Module.finrank_self, mul_one]
      rw [← h1]
      exact Submodule.finrank_mono hsub_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ₀
    have hdom : Module.finrank F (Y → F) = 8 := by
      rw [Module.finrank_pi, Fintype.card_coe, hY]
    omega
  omega

end Theorem54_3

end FiniteFieldFermat.Stage54Char3Dim3PluckerU4AndCauchyBinetQZero
