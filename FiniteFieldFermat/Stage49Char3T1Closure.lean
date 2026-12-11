import FiniteFieldFermat.Stage4StarTensorReduction
import FiniteFieldFermat.ExteriorLiftingTheorems

/-!
# Stage 49: Characteristic-3 `T1` Closure (`r = 3`), Universal Disjointness `S_1` Theorem, and `ker D_3^{(2)} ⊆ S_2`

Pure-kernel Lean 4 formalization of the Stage 4 Link 2 (`T1`) closure at `r = 3` together with
its all-dimension characteristic-3 structural companions (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Universal Char-3 Disjointness `S_1` Theorem (`All r ≥ 1`, `|Y| = 2r + 2`)**:
   - `char3_W_exterior_disjoint_factor_and_S1`: If `x` satisfies the `W`-exterior system on a
     `(2r + 2)`-arc `Y ⊂ ℙ^r` in characteristic `3`, then for every `r`-subset `B ⊆ Y` there is
     a unique scalar `λ B` with `∑ C ∈ (Y \ B).powersetCard r, x C • α C = λ B • α B`, AND
     `λ` unconditionally satisfies `StarTensorSystem 1 Y α λ` (via the exact multiplicity
     `|(Y \ A) \ C| = (r + 3) - r = 3 ≡ 0 (mod 3)`).

2. **Universal Kneser-Square Grade Identity (`All fields`, `All r ≥ 2`, `|Y| = 2r + 2`)**:
   - `kneser_square_grade_identity`: For any `x` with `∑_{C ∩ B = ∅} x C • α C = λ B • α B`,
     `∑_{B ∩ D = ∅} λ B • α B = ∑_{T ∈ D.powersetCard (r-2)} S_T + 2 • ∑_{A ∈ D.powersetCard (r-1)} S_A + x D • α D`.

3. **Affine-Constant `W`-System Implies `S_1` at `r = 3` (`All fields`, `|Y| = 8`)**:
   - `affine_W_system_implies_S1_dim3`: Over ANY field `F` and ANY `8`-arc `Y ⊂ ℙ^3`, if
     `∑_{C ∈ (Y \ B).powersetCard 3} x C * α C (v u) = c u` for all `|B| = 3` and `u ∈ B`
     (allowing an arbitrary point-dependent constant `c u`), then `StarTensorSystem 1 Y α x` holds.
   - `W_exterior_system_implies_S1_and_neg_lambda_dim3`: When `c ≡ 0`, in addition `λ B = -x B`
     for every `3`-subset `B ⊆ Y`.

4. **Unconditional Closure of `T1` at `r = 3` & Boundary Lift `ker D_3^{(2)} ⊆ S_2` (`CharP F 3`)**:
   - `char3_matching_kernel_powersetCard3_const_sum`: Via `ExteriorLiftingTheorems.inMatchingKernel_decomp_submodule`,
     any function `f` in the `3`-matching kernel on a `7`-set `Z` in characteristic `3` has a
     constant sum `∑_{C ∈ W.powersetCard 3} f C = c` across all `5`-subsets `W ⊆ Z`
     (since `C(3, 1) = 3 ≡ 0`, `C(4, 2) = 6 ≡ 0`, `C(5, 3) = 10 ≡ 1 (mod 3)`).
   - `char3_ker_D3_1_implies_S1`: Unconditional `T1` closure at `r = 3` (`ker D_3^{(1)}(Y) ⊆ S_1(Y)`
     for every `8`-arc `Y ⊂ ℙ^3` in characteristic `3`).
   - `char3_ker_D3_2_implies_S2`: Direct composition with `Stage4StarTensorReduction.peeling_S1_lifts_to_Se`
     proving `ker D_3^{(2)}(X₀) ⊆ S_2(X₀)` for every `9`-arc `X₀ ⊂ ℙ^3` in characteristic `3`.
-/

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.ExteriorLiftingTheorems FiniteFieldFermat.LocalMatchingTheorem
  FiniteFieldFermat.BallMDSConjecture FiniteFieldFermat.BallDeBeuleMDS
  FiniteFieldFermat.MDSDualAndBallLemma FiniteFieldFermat.Stage4FanBoundary
  FiniteFieldFermat.Stage4PeelingAndDuality FiniteFieldFermat.Stage4StarTensorReduction

namespace FiniteFieldFermat.Stage49Char3T1Closure

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-! ### Section 1: Arc-Span Vanishing, Star Forms & Universal Char-3 Disjointness `S_1` Theorem -/

/-- A linear form on `F^(r+1)` vanishing on an `(r + 1)`-subset of an arc is identically zero. -/
lemma linearForm_eq_zero_of_arc_vanish {r : ℕ} {Y S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn Y v) (hSY : S ⊆ Y) (hScard : S.card = r + 1)
    (φ : (Fin (r + 1) → F) →ₗ[F] F) (hvan : ∀ s ∈ S, φ (v s) = 0) :
    φ = 0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨c, hc⟩ := exists_arc_span (fun T hTc hTS => hv T hTc (hTS.trans hSY)) (by omega) z
  rw [hc, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun s hs => by rw [hvan s hs, mul_zero]

/-- If a linear form `φ` on `F^(r+1)` vanishes on all `r` points of `B ⊆ Y` (with `|Y| ≥ r + 1`),
    then `φ` is a unique scalar multiple of `α B`. -/
lemma linearForm_eq_smul_alpha_of_vanish {r : ℕ} {Y B : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn Y v) (hBY : B ⊆ Y) (hBcard : B.card = r) (hYcard : r + 1 ≤ Y.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, α C (v u) ≠ 0)
    (φ : (Fin (r + 1) → F) →ₗ[F] F) (hvan : ∀ b ∈ B, φ (v b) = 0) :
    ∃! lam : F, φ = lam • α B := by
  have hsdiff_pos : 0 < (Y \ B).card := by
    rw [card_sdiff_of_subset hBY, hBcard]; omega
  obtain ⟨u₀, hu₀⟩ := card_pos.mp hsdiff_pos
  have hu₀Y : u₀ ∈ Y := (mem_sdiff.mp hu₀).1
  have hu₀B : u₀ ∉ B := (mem_sdiff.mp hu₀).2
  have hne : α B (v u₀) ≠ 0 := hα_ne B hBY hBcard u₀ hu₀
  refine ⟨φ (v u₀) / α B (v u₀), ?_, ?_⟩
  · have hSsub : insert u₀ B ⊆ Y := insert_subset hu₀Y hBY
    have hScard : (insert u₀ B).card = r + 1 := by rw [card_insert_of_notMem hu₀B, hBcard]
    have hdiff : φ - (φ (v u₀) / α B (v u₀)) • α B = 0 := by
      apply linearForm_eq_zero_of_arc_vanish hv hSsub hScard
      intro s hs
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hs with rfl | hsB
      · rw [div_mul_cancel₀ _ hne, sub_self]
      · rw [hvan s hsB, hα_van B hBY hBcard s hsB, mul_zero, sub_zero]
    exact sub_eq_zero.mp hdiff
  · intro lam hlam
    have hval := congrArg (fun f : (Fin (r + 1) → F) →ₗ[F] F => f (v u₀)) hlam
    simp only [LinearMap.smul_apply, smul_eq_mul] at hval
    exact (eq_div_iff hne).mpr hval.symm

/-- Linear-form star sum `S_T(Y, x) := ∑_{C ∈ Y.powersetCard r, T ⊆ C} x C • α C`. -/
def starForm {r : ℕ} (Y : Finset X) (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (T : Finset X) : (Fin (r + 1) → F) →ₗ[F] F :=
  ∑ C ∈ (Y.powersetCard r).filter (fun C => T ⊆ C), x C • α C

/-- Disjoint-complement linear form `Φ_{Y \ B}(x) := ∑_{C ∈ (Y \ B).powersetCard r} x C • α C`. -/
def disjForm {r : ℕ} (Y : Finset X) (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (B : Finset X) : (Fin (r + 1) → F) →ₗ[F] F :=
  ∑ C ∈ (Y \ B).powersetCard r, x C • α C

lemma starForm_apply {r : ℕ} (Y : Finset X) (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (T : Finset X) (z : Fin (r + 1) → F) :
    starForm Y α x T z = ∑ C ∈ (Y.powersetCard r).filter (fun C => T ⊆ C), x C * α C z := by
  simp [starForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

lemma disjForm_apply {r : ℕ} (Y : Finset X) (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (B : Finset X) (z : Fin (r + 1) → F) :
    disjForm Y α x B z = ∑ C ∈ (Y \ B).powersetCard r, x C * α C z := by
  simp [disjForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

lemma starForm_vanish {r : ℕ} {Y T : Finset X} {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F) {t : X} (ht : t ∈ T) :
    starForm Y α x T (v t) = 0 := by
  rw [starForm_apply]
  refine Finset.sum_eq_zero fun C hC => ?_
  rcases mem_filter.mp hC with ⟨hCpc, hTC⟩
  rcases mem_powersetCard.mp hCpc with ⟨hCY, hCcard⟩
  rw [hα_van C hCY hCcard t (hTC ht), mul_zero]

lemma starForm_card_r_sub_one_eq_sum {r : ℕ} (hr1 : 1 ≤ r) {Y A : Finset X}
    (hAY : A ⊆ Y) (hAcard : A.card = r - 1)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) (x : Finset X → F) :
    starForm Y α x A = ∑ w ∈ Y \ A, x (insert w A) • α (insert w A) := by
  unfold starForm
  symm
  refine Finset.sum_nbij (fun w => insert w A) ?_ ?_ ?_ ?_
  · intro w hw
    rcases mem_sdiff.mp hw with ⟨hwY, hwA⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hwY hAY, ?_⟩, subset_insert w A⟩
    rw [card_insert_of_notMem hwA, hAcard]; omega
  · intro w₁ hw₁ w₂ _ heq
    have hw₁A : w₁ ∉ A := (mem_sdiff.mp hw₁).2
    have hmem : w₁ ∈ insert w₂ A := by
      change insert w₁ A = insert w₂ A at heq
      rw [← heq]
      exact mem_insert_self w₁ A
    rcases mem_insert.mp hmem with rfl | hA
    · rfl
    · exact absurd hA hw₁A
  · intro C hC
    rcases mem_filter.mp hC with ⟨hCpc, hAC⟩
    rcases mem_powersetCard.mp hCpc with ⟨hCY, hCcard⟩
    have hdiff_card : (C \ A).card = 1 := by
      rw [card_sdiff_of_subset hAC, hCcard, hAcard]; omega
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hdiff_card
    have hwCA : w ∈ C \ A := hw_eq ▸ mem_singleton_self w
    refine ⟨w, mem_sdiff.mpr ⟨hCY (mem_sdiff.mp hwCA).1, (mem_sdiff.mp hwCA).2⟩, ?_⟩
    ext z
    simp only [mem_insert]
    constructor
    · rintro (rfl | hzA)
      · exact (mem_sdiff.mp hwCA).1
      · exact hAC hzA
    · intro hzC
      by_cases hzA : z ∈ A
      · exact Or.inr hzA
      · have : z ∈ C \ A := mem_sdiff.mpr ⟨hzC, hzA⟩
        rw [hw_eq, mem_singleton] at this
        exact Or.inl this
  · intro _ _; rfl

/-- Characterization of `StarTensorSystem 1 Y α x` as `starForm Y α x A = 0` for all `(r-1)`-subsets `A ⊆ Y`. -/
lemma starTensorSystem_one_iff_starForm_zero {r : ℕ} (hr1 : 1 ≤ r) {Y : Finset X}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) (x : Finset X → F) :
    StarTensorSystem 1 Y α x ↔ ∀ A, A ⊆ Y → A.card = r - 1 → starForm Y α x A = 0 := by
  constructor
  · intro hS A hAY hAcard
    rw [starForm_card_r_sub_one_eq_sum hr1 hAY hAcard]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    simpa using hS A hAY hAcard (fun _ => z)
  · intro hzero A hAY hAcard ξ
    have h0 := congrArg (fun f : (Fin (r + 1) → F) →ₗ[F] F => f (ξ 0)) (hzero A hAY hAcard)
    rw [starForm_card_r_sub_one_eq_sum hr1 hAY hAcard] at h0
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h0

/-- **Theorem 49.1 (Universal Char-3 Disjointness `S_1` Theorem, All `r ≥ 1`)**:
    Over any field `F` of characteristic `3`, for ANY `r ≥ 1`, ANY `(2r + 2)`-arc `Y ⊂ ℙ^r`,
    and ANY `x : Finset X → F` satisfying the `W`-exterior system on `Y`, there exists `λ : Finset X → F`
    such that:
    1. `disjForm Y α x B = λ B • α B` for every `r`-subset `B ⊆ Y`, AND
    2. `StarTensorSystem 1 Y α λ` holds unconditionally! -/
theorem char3_W_exterior_disjoint_factor_and_S1 [CharP F 3] {r : ℕ} (hr1 : 1 ≤ r)
    {Y : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn Y v)
    (hYcard : Y.card = 2 * r + 2)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hW : ∀ W, W ⊆ Y → W.card = r + 2 → ∀ u ∈ Y \ W,
      ∑ C ∈ W.powersetCard r, x C * α C (v u) = 0) :
    ∃ lam : Finset X → F,
      (∀ B, B ⊆ Y → B.card = r → disjForm Y α x B = lam B • α B) ∧
      StarTensorSystem 1 Y α lam := by
  have hex : ∀ B, B ⊆ Y → B.card = r → ∃ lam : F, disjForm Y α x B = lam • α B := by
    intro B hBY hBcard
    have hWsub : Y \ B ⊆ Y := sdiff_subset
    have hWcard : (Y \ B).card = r + 2 := by rw [card_sdiff_of_subset hBY, hYcard, hBcard]; omega
    obtain ⟨lam, hlam, _⟩ := linearForm_eq_smul_alpha_of_vanish hv hBY hBcard (by omega)
      α hα_van hα_ne (disjForm Y α x B) fun u huB => by
        rw [disjForm_apply]
        have huW : u ∈ Y \ (Y \ B) := mem_sdiff.mpr ⟨hBY huB, fun h => (mem_sdiff.mp h).2 huB⟩
        exact hW (Y \ B) hWsub hWcard u huW
    exact ⟨lam, hlam⟩
  classical
  let lam : Finset X → F := fun B =>
    if h : B ⊆ Y ∧ B.card = r then (hex B h.1 h.2).choose else 0
  have hlam_eq : ∀ B, B ⊆ Y → B.card = r → disjForm Y α x B = lam B • α B := by
    intro B hBY hBcard
    simp only [lam, hBY, hBcard, and_self, ↓reduceDIte]
    exact (hex B hBY hBcard).choose_spec
  refine ⟨lam, hlam_eq, ?_⟩
  rw [starTensorSystem_one_iff_starForm_zero hr1]
  intro A hAY hAcard
  rw [starForm_card_r_sub_one_eq_sum hr1 hAY hAcard]
  have hrew : ∑ w ∈ Y \ A, lam (insert w A) • α (insert w A) =
      ∑ w ∈ Y \ A, disjForm Y α x (insert w A) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases mem_sdiff.mp hw with ⟨hwY, hwA⟩
    exact (hlam_eq (insert w A) (insert_subset hwY hAY)
      (by rw [card_insert_of_notMem hwA, hAcard]; omega)).symm
  rw [hrew]
  -- Swap sums: each C ∈ (Y \ A).powersetCard r appears |(Y \ A) \ C| = 3 times
  have hswap : ∑ w ∈ Y \ A, disjForm Y α x (insert w A) =
      ∑ C ∈ (Y \ A).powersetCard r, (((Y \ A) \ C).card : ℕ) • (x C • α C) := by
    unfold disjForm
    have hsplit : ∀ w ∈ Y \ A,
        ∑ C ∈ (Y \ insert w A).powersetCard r, x C • α C =
        ∑ C ∈ (Y \ A).powersetCard r, if w ∉ C then x C • α C else 0 := by
      intro w _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext C
      simp only [mem_powersetCard, mem_filter]
      constructor
      · rintro ⟨hCsub, hCcard⟩
        refine ⟨⟨fun z hz => ?_, hCcard⟩, fun hwC => ?_⟩
        · have hz' := mem_sdiff.mp (hCsub hz)
          exact mem_sdiff.mpr ⟨hz'.1, fun hzA => hz'.2 (mem_insert_of_mem hzA)⟩
        · exact (mem_sdiff.mp (hCsub hwC)).2 (mem_insert_self w A)
      · rintro ⟨⟨hCsub, hCcard⟩, hwC⟩
        refine ⟨fun z hz => ?_, hCcard⟩
        have hz' := mem_sdiff.mp (hCsub hz)
        refine mem_sdiff.mpr ⟨hz'.1, fun hzins => ?_⟩
        rcases mem_insert.mp hzins with rfl | hzA
        · exact hwC hz
        · exact hz'.2 hzA
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    have hflt : (Y \ A).filter (fun w => w ∉ C) = (Y \ A) \ C := by
      ext w; simp [mem_filter, mem_sdiff]
    rw [hflt]
  rw [hswap]
  refine Finset.sum_eq_zero fun C hC => ?_
  rcases mem_powersetCard.mp hC with ⟨hCYA, hCcard⟩
  have hcard3 : ((Y \ A) \ C).card = 3 := by
    rw [card_sdiff_of_subset hCYA, card_sdiff_of_subset hAY, hYcard, hAcard, hCcard]; omega
  rw [hcard3, show (3 : ℕ) • (x C • α C) = ((3 : ℕ) : F) • (x C • α C) by
    rw [Nat.cast_smul_eq_nsmul]]
  rw [CharP.cast_eq_zero F 3, zero_smul]

/-! ### Section 2: Universal Kneser-Square Grade Identity (`All Fields`, `All r ≥ 2`) -/

/-- **Theorem 49.2 (Universal Kneser-Square Grade Identity)**:
    Over ANY field `F`, for ANY `r ≥ 2`, ANY `(2r + 2)`-set `Y`, and ANY `x, λ : Finset X → F`
    satisfying `disjForm Y α x B = λ B • α B` for all `r`-subsets `B ⊆ Y`,
    for every `r`-subset `D ⊆ Y`:
    `disjForm Y α λ D = ∑_{T ∈ D.powersetCard (r - 2)} S_T + 2 • ∑_{A ∈ D.powersetCard (r - 1)} S_A + x D • α D`. -/
theorem kneser_square_grade_identity {r : ℕ} (hr2 : 2 ≤ r) {Y D : Finset X}
    (hYcard : Y.card = 2 * r + 2) (hDY : D ⊆ Y) (hDcard : D.card = r)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) (x lam : Finset X → F)
    (hlam : ∀ B, B ⊆ Y → B.card = r → disjForm Y α x B = lam B • α B) :
    disjForm Y α lam D =
      (∑ T ∈ D.powersetCard (r - 2), starForm Y α x T) +
      (2 : ℕ) • (∑ A ∈ D.powersetCard (r - 1), starForm Y α x A) +
      x D • α D := by
  have hlhs : disjForm Y α lam D =
      ∑ C ∈ Y.powersetCard r, (Nat.choose (Y \ (C ∪ D)).card r) • (x C • α C) := by
    unfold disjForm
    have h1 : ∑ B ∈ (Y \ D).powersetCard r, lam B • α B =
        ∑ B ∈ (Y \ D).powersetCard r, ∑ C ∈ (Y \ B).powersetCard r, x C • α C := by
      refine Finset.sum_congr rfl fun B hB => ?_
      rcases mem_powersetCard.mp hB with ⟨hBYD, hBcard⟩
      exact (hlam B (hBYD.trans sdiff_subset) hBcard).symm
    rw [h1]
    have h2 : ∀ B ∈ (Y \ D).powersetCard r,
        ∑ C ∈ (Y \ B).powersetCard r, x C • α C =
        ∑ C ∈ Y.powersetCard r, if Disjoint B C then x C • α C else 0 := by
      intro B _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext C
      simp only [mem_powersetCard, mem_filter, Finset.disjoint_left]
      constructor
      · rintro ⟨hCsub, hCcard⟩
        refine ⟨⟨hCsub.trans sdiff_subset, hCcard⟩, fun z hzB hzC => (mem_sdiff.mp (hCsub hzC)).2 hzB⟩
      · rintro ⟨⟨hCY, hCcard⟩, hdisj⟩
        exact ⟨fun z hzC => mem_sdiff.mpr ⟨hCY hzC, fun hzB => hdisj hzB hzC⟩, hCcard⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    have hflt : ((Y \ D).powersetCard r).filter (fun B => Disjoint B C) =
        (Y \ (C ∪ D)).powersetCard r := by
      ext B
      simp only [mem_filter, mem_powersetCard, Finset.disjoint_left]
      constructor
      · rintro ⟨⟨hBYD, hBcard⟩, hdisj⟩
        refine ⟨fun z hzB => mem_sdiff.mpr ⟨(mem_sdiff.mp (hBYD hzB)).1, fun hzCD => ?_⟩, hBcard⟩
        rcases mem_union.mp hzCD with hzC | hzD
        · exact hdisj hzB hzC
        · exact (mem_sdiff.mp (hBYD hzB)).2 hzD
      · rintro ⟨hBsub, hBcard⟩
        refine ⟨⟨fun z hzB => mem_sdiff.mpr ⟨(mem_sdiff.mp (hBsub hzB)).1,
          fun hzD => (mem_sdiff.mp (hBsub hzB)).2 (mem_union_right C hzD)⟩, hBcard⟩,
          fun z hzB hzC => (mem_sdiff.mp (hBsub hzB)).2 (mem_union_left D hzC)⟩
    rw [hflt, card_powersetCard]
  have hstar_sum : ∀ k : ℕ,
      ∑ T ∈ D.powersetCard k, starForm Y α x T =
      ∑ C ∈ Y.powersetCard r, (Nat.choose (C ∩ D).card k) • (x C • α C) := by
    intro k
    unfold starForm
    have h1 : ∀ T ∈ D.powersetCard k,
        ∑ C ∈ (Y.powersetCard r).filter (fun C => T ⊆ C), x C • α C =
        ∑ C ∈ Y.powersetCard r, if T ⊆ C then x C • α C else 0 := by
      intro T _; rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    have hflt : (D.powersetCard k).filter (fun T => T ⊆ C) = (C ∩ D).powersetCard k := by
      ext T
      simp only [mem_filter, mem_powersetCard, subset_inter_iff]
      tauto
    rw [hflt, card_powersetCard]
  have hdiag : x D • α D = ∑ C ∈ Y.powersetCard r, (if C = D then (1 : ℕ) else 0) • (x C • α C) := by
    have hcongr : ∑ C ∈ Y.powersetCard r, (if C = D then (1 : ℕ) else 0) • (x C • α C) =
        ∑ C ∈ Y.powersetCard r, if C = D then x C • α C else 0 :=
      Finset.sum_congr rfl fun C _ => by split_ifs <;> simp
    rw [hcongr, Finset.sum_ite_eq']
    simp [mem_powersetCard.mpr ⟨hDY, hDcard⟩]
  rw [hlhs, hstar_sum (r - 2), hstar_sum (r - 1), hdiag,
      Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  rcases mem_powersetCard.mp hC with ⟨hCY, hCcard⟩
  rw [smul_smul, ← add_smul, ← add_smul]
  congr 1
  set m := (C ∩ D).card
  have hm_le : m ≤ r := by
    calc m ≤ D.card := card_le_card inter_subset_right
      _ = r := hDcard
  have hunion_card : (C ∪ D).card = 2 * r - m := by
    have h := card_union_add_card_inter C D
    rw [hCcard, hDcard] at h; omega
  have hsdiff_card : (Y \ (C ∪ D)).card = m + 2 := by
    rw [card_sdiff_of_subset (union_subset hCY hDY), hYcard, hunion_card]; omega
  rw [hsdiff_card]
  by_cases hCD : C = D
  · subst hCD
    have hm_eq : m = r := by simp [m, hDcard]
    simp only [↓reduceIte, hm_eq]
    have h1 : Nat.choose (r + 2) r = Nat.choose (r + 2) 2 := by
      rw [← Nat.choose_symm (by omega : r ≤ r + 2)]; simp
    have h2 : Nat.choose r (r - 2) = Nat.choose r 2 := by
      rw [← Nat.choose_symm (by omega : r - 2 ≤ r)]
      congr 1; omega
    have h3 : Nat.choose r (r - 1) = r := by
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r), show r - (r - 1) = 1 by omega, Nat.choose_one_right]
    rw [h1, h2, h3, Nat.choose_two_right, Nat.choose_two_right]
    have hmul : (r + 2) * (r + 2 - 1) = r * (r - 1) + 4 * r + 2 := by
      have hsub : r + 2 - 1 = r + 1 := by omega
      rw [hsub]
      cases r with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hev : 2 ∣ r * (r - 1) := (Nat.even_mul_pred_self r).two_dvd
    have hev2 : 2 ∣ (r + 2) * (r + 2 - 1) := (Nat.even_mul_pred_self (r + 2)).two_dvd
    omega
  · simp only [hCD, ↓reduceIte]
    have hm_lt : m < r := by
      refine lt_of_le_of_ne hm_le fun hmr => hCD ?_
      have h1 : C ∩ D = D := eq_of_subset_of_card_le inter_subset_right (by omega)
      have h2 : C ∩ D = C := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact h2.symm.trans h1
    by_cases hm1 : m = r - 1
    · rw [hm1, show r - 1 + 2 = r + 1 by omega, Nat.choose_succ_self_right,
          Nat.choose_self, show Nat.choose (r - 1) (r - 2) = r - 1 by
            rw [← Nat.choose_symm (by omega : r - 2 ≤ r - 1),
                show r - 1 - (r - 2) = 1 by omega, Nat.choose_one_right]]
      omega
    · by_cases hm2 : m = r - 2
      · rw [hm2, show r - 2 + 2 = r by omega, Nat.choose_self, Nat.choose_self,
            Nat.choose_eq_zero_of_lt (by omega : r - 2 < r - 1)]
        omega
      · rw [Nat.choose_eq_zero_of_lt (by omega : m + 2 < r),
            Nat.choose_eq_zero_of_lt (by omega : m < r - 2),
            Nat.choose_eq_zero_of_lt (by omega : m < r - 1)]
        omega

/-! ### Section 3: Affine-Constant `W`-System Implies `S_1` at `r = 3` (`All Fields`, `|Y| = 8`) -/

/-- Exact inclusion-exclusion identity for `disjForm` on a `3`-subset `{a, b, c}` in terms of `starForm`. -/
lemma disjForm_triple_inclusion_exclusion {Y : Finset X}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F) (x : Finset X → F)
    {a b c : X} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    disjForm Y α x {a, b, c} =
      starForm Y α x ∅
      - (starForm Y α x {a} + starForm Y α x {b} + starForm Y α x {c})
      + (starForm Y α x {a, b} + starForm Y α x {a, c} + starForm Y α x {b, c})
      - x {a, b, c} • α {a, b, c} := by
  have hdisj_ind : disjForm Y α x {a, b, c} =
      ∑ C ∈ Y.powersetCard 3, if (a ∉ C ∧ b ∉ C ∧ c ∉ C) then x C • α C else 0 := by
    unfold disjForm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨hCsub, hCcard⟩
      refine ⟨⟨hCsub.trans sdiff_subset, hCcard⟩,
        fun haC => (mem_sdiff.mp (hCsub haC)).2 (by simp),
        fun hbC => (mem_sdiff.mp (hCsub hbC)).2 (by simp),
        fun hcC => (mem_sdiff.mp (hCsub hcC)).2 (by simp)⟩
    · rintro ⟨⟨hCY, hCcard⟩, haC, hbC, hcC⟩
      refine ⟨fun z hzC => mem_sdiff.mpr ⟨hCY hzC, fun hz => ?_⟩, hCcard⟩
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> contradiction
  have hstar_ind : ∀ T : Finset X, starForm Y α x T =
      ∑ C ∈ Y.powersetCard 3, if T ⊆ C then x C • α C else 0 := fun T => by
    unfold starForm; rw [Finset.sum_filter]
  have htriple_ind : x {a, b, c} • α {a, b, c} =
      ∑ C ∈ Y.powersetCard 3, if ({a, b, c} : Finset X) ⊆ C then x C • α C else 0 := by
    have hmem : ({a, b, c} : Finset X) ∈ Y.powersetCard 3 := by
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
            card_singleton]
    have hiff : ∀ C ∈ Y.powersetCard 3, (({a, b, c} : Finset X) ⊆ C ↔ C = {a, b, c}) := by
      intro C hC
      have hCc : C.card = 3 := (mem_powersetCard.mp hC).2
      have htc : ({a, b, c} : Finset X).card = 3 := (mem_powersetCard.mp hmem).2
      exact ⟨fun h => (eq_of_subset_of_card_le h (by omega)).symm, fun h => h ▸ subset_refl _⟩
    have hsum_eq : ∑ C ∈ Y.powersetCard 3, (if ({a, b, c} : Finset X) ⊆ C then x C • α C else 0) =
        ∑ C ∈ Y.powersetCard 3, if C = {a, b, c} then x C • α C else 0 :=
      Finset.sum_congr rfl fun C hC => by simp only [hiff C hC]
    rw [hsum_eq, Finset.sum_ite_eq']
    simp [hmem]
  rw [hdisj_ind, hstar_ind ∅, hstar_ind {a}, hstar_ind {b}, hstar_ind {c},
      hstar_ind {a, b}, hstar_ind {a, c}, hstar_ind {b, c}, htriple_ind]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C <;> by_cases hcC : c ∈ C <;>
    simp [haC, hbC, hcC, Finset.insert_subset_iff]
  abel

/-- **Theorem 49.3 (Affine-Constant `W`-System Implies `S_1` at `r = 3`, All Fields)**:
    Over ANY field `F`, for ANY `8`-arc `Y ⊂ ℙ^3`, if there exists `c : X → F` such that
    `∑_{C ∈ (Y \ B).powersetCard 3} x C * α C (v u) = c u` for every `3`-subset `B ⊆ Y`
    and every `u ∈ B`, then `StarTensorSystem 1 Y α x` holds! -/
theorem affine_W_system_implies_S1_dim3 {Y : Finset X} {v : X → (Fin 4 → F)}
    (hv : IsArcOn Y v) (hYcard : Y.card = 8)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F) (c : X → F)
    (hWaff : ∀ B, B ⊆ Y → B.card = 3 → ∀ u ∈ B, disjForm Y α x B (v u) = c u) :
    StarTensorSystem 1 Y α x := by
  have hL_zero : ∀ {b₁ b₂ c₁ c₂ : X},
      b₁ ∈ Y → b₂ ∈ Y → c₁ ∈ Y → c₂ ∈ Y →
      b₁ ≠ b₂ → b₁ ≠ c₁ → b₁ ≠ c₂ → b₂ ≠ c₁ → b₂ ≠ c₂ → c₁ ≠ c₂ →
      starForm Y α x {b₁, c₁} - starForm Y α x {b₁, c₂} -
        starForm Y α x {b₂, c₁} + starForm Y α x {b₂, c₂} = 0 := by
    intro b₁ b₂ c₁ c₂ hb₁ hb₂ hc₁ hc₂ hb₁₂ hb₁c₁ hb₁c₂ hb₂c₁ hb₂c₂ hc₁₂
    let Q : Finset X := {b₁, b₂, c₁, c₂}
    have hQY : Q ⊆ Y := by
      intro z hz; simp only [Q, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hQcard : Q.card = 4 := by
      simp only [Q]
      rw [card_insert_of_notMem (by simp [hb₁₂, hb₁c₁, hb₁c₂]),
          card_insert_of_notMem (by simp [hb₂c₁, hb₂c₂]),
          card_insert_of_notMem (by simp [hc₁₂]), card_singleton]
    have hScard : (Y \ Q).card = 4 := by rw [card_sdiff_of_subset hQY, hYcard, hQcard]
    apply linearForm_eq_zero_of_arc_vanish hv sdiff_subset hScard
    intro a ha
    rcases mem_sdiff.mp ha with ⟨haY, haQ⟩
    have hab₁ : a ≠ b₁ := fun h => haQ (h ▸ by simp [Q])
    have hab₂ : a ≠ b₂ := fun h => haQ (h ▸ by simp [Q])
    have hac₁ : a ≠ c₁ := fun h => haQ (h ▸ by simp [Q])
    have hac₂ : a ≠ c₂ := fun h => haQ (h ▸ by simp [Q])
    have hie := fun {b d : X} (hbY : b ∈ Y) (hdY : d ∈ Y) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) => by
      have h := congrArg (fun f : (Fin 4 → F) →ₗ[F] F => f (v a))
        (disjForm_triple_inclusion_exclusion α x haY hbY hdY hab had hbd)
      have hBsub : ({a, b, d} : Finset X) ⊆ Y := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hBcard : ({a, b, d} : Finset X).card = 3 := by
        rw [card_insert_of_notMem (by simp [hab, had]), card_insert_of_notMem (by simp [hbd]),
            card_singleton]
      rw [hWaff {a, b, d} hBsub hBcard a (by simp)] at h
      have hα0 : α {a, b, d} (v a) = 0 := hα_van {a, b, d} hBsub hBcard a (by simp)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hα0, mul_zero, sub_zero] at h
      exact h
    have h11 := hie hb₁ hc₁ hab₁ hac₁ hb₁c₁
    have h12 := hie hb₁ hc₂ hab₁ hac₂ hb₁c₂
    have h21 := hie hb₂ hc₁ hab₂ hac₁ hb₂c₁
    have h22 := hie hb₂ hc₂ hab₂ hac₂ hb₂c₂
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    linear_combination -h11 + h12 + h21 - h22
  have hS_indep : ∀ {b₂ c₁ c₂ : X},
      b₂ ∈ Y → c₁ ∈ Y → c₂ ∈ Y → b₂ ≠ c₁ → b₂ ≠ c₂ → c₁ ≠ c₂ →
      starForm Y α x {b₂, c₁} = starForm Y α x {b₂, c₂} := by
    intro b₂ c₁ c₂ hb₂ hc₁ hc₂ hb₂c₁ hb₂c₂ hc₁₂
    let T : Finset X := {b₂, c₁, c₂}
    have hTY : T ⊆ Y := by
      intro z hz; simp only [T, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hTcard : T.card = 3 := by
      simp only [T]
      rw [card_insert_of_notMem (by simp [hb₂c₁, hb₂c₂]), card_insert_of_notMem (by simp [hc₁₂]),
          card_singleton]
    have hrem : 4 ≤ (Y \ T).card := by rw [card_sdiff_of_subset hTY, hYcard, hTcard]; omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hrem
    have hdiff : starForm Y α x {b₂, c₁} - starForm Y α x {b₂, c₂} = 0 := by
      apply linearForm_eq_zero_of_arc_vanish hv (hSsub.trans sdiff_subset) hScard
      intro b₁ hb₁S
      rcases mem_sdiff.mp (hSsub hb₁S) with ⟨hb₁Y, hb₁T⟩
      have hb₁₂ : b₁ ≠ b₂ := fun h => hb₁T (h ▸ by simp [T])
      have hb₁c₁ : b₁ ≠ c₁ := fun h => hb₁T (h ▸ by simp [T])
      have hb₁c₂ : b₁ ≠ c₂ := fun h => hb₁T (h ▸ by simp [T])
      have h0 := congrArg (fun f : (Fin 4 → F) →ₗ[F] F => f (v b₁))
        (hL_zero hb₁Y hb₂ hc₁ hc₂ hb₁₂ hb₁c₁ hb₁c₂ hb₂c₁ hb₂c₂ hc₁₂)
      have hv1 : starForm Y α x {b₁, c₁} (v b₁) = 0 := starForm_vanish α hα_van x (by simp)
      have hv2 : starForm Y α x {b₁, c₂} (v b₁) = 0 := starForm_vanish α hα_van x (by simp)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply, hv1, hv2] at h0
      simp only [LinearMap.sub_apply]
      linear_combination -h0
    exact sub_eq_zero.mp hdiff
  rw [starTensorSystem_one_iff_starForm_zero (by omega)]
  intro A hAY hAcard
  obtain ⟨b, c₀, hbc₀, rfl⟩ := card_eq_two.mp hAcard
  have hbY : b ∈ Y := hAY (by simp)
  have hc₀Y : c₀ ∈ Y := hAY (by simp)
  have her_card : 4 ≤ (Y.erase b).card := by rw [card_erase_of_mem hbY, hYcard]; omega
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq her_card
  apply linearForm_eq_zero_of_arc_vanish hv (hSsub.trans (erase_subset b Y)) hScard
  intro d hdS
  rcases mem_erase.mp (hSsub hdS) with ⟨hdb, hdY⟩
  by_cases hdc₀ : d = c₀
  · subst hdc₀; exact starForm_vanish α hα_van x (by simp)
  · rw [hS_indep hbY hc₀Y hdY hbc₀ (Ne.symm hdb) (Ne.symm hdc₀)]
    exact starForm_vanish α hα_van x (by simp)

/-- **Corollary 49.3b (`W`-Exterior System Implies `S_1` and `λ = -x` at `r = 3`, All Fields)**:
    When `c ≡ 0` on an `8`-arc `Y ⊂ ℙ^3`, every `W`-exterior solution satisfies both
    `StarTensorSystem 1 Y α x` and `disjForm Y α x B = (-x B) • α B` for all `3`-subsets `B ⊆ Y`. -/
theorem W_exterior_system_implies_S1_and_neg_lambda_dim3 {Y : Finset X} {v : X → (Fin 4 → F)}
    (hv : IsArcOn Y v) (hYcard : Y.card = 8)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F)
    (hW : ∀ W, W ⊆ Y → W.card = 5 → ∀ u ∈ Y \ W,
      ∑ C ∈ W.powersetCard 3, x C * α C (v u) = 0) :
    StarTensorSystem 1 Y α x ∧
      ∀ B, B ⊆ Y → B.card = 3 → disjForm Y α x B = (-x B) • α B := by
  have hS1 : StarTensorSystem 1 Y α x :=
    affine_W_system_implies_S1_dim3 hv hYcard α hα_van x (fun _ => 0) fun B hBY hBcard u huB => by
      rw [disjForm_apply]
      have hWcard : (Y \ B).card = 5 := by rw [card_sdiff_of_subset hBY, hYcard, hBcard]
      exact hW (Y \ B) sdiff_subset hWcard u (mem_sdiff.mpr ⟨hBY huB, fun h => (mem_sdiff.mp h).2 huB⟩)
  refine ⟨hS1, ?_⟩
  have hS2_zero : ∀ A, A ⊆ Y → A.card = 2 → starForm Y α x A = 0 :=
    (starTensorSystem_one_iff_starForm_zero (r := 3) (by omega) α x).mp hS1
  have hS1_eq : ∀ {c₁ c₂ : X}, c₁ ∈ Y → c₂ ∈ Y → c₁ ≠ c₂ →
      starForm Y α x {c₁} = starForm Y α x {c₂} := by
    intro c₁ c₂ hc₁ hc₂ hc₁₂
    have hrem : 4 ≤ (Y \ {c₁, c₂}).card := by
      rw [card_sdiff_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
          hYcard, card_insert_of_notMem (by simp [hc₁₂]), card_singleton]; omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hrem
    have hdiff : starForm Y α x {c₁} - starForm Y α x {c₂} = 0 := by
      apply linearForm_eq_zero_of_arc_vanish hv (hSsub.trans sdiff_subset) hScard
      intro a haS
      rcases mem_sdiff.mp (hSsub haS) with ⟨haY, ha12⟩
      have hac₁ : a ≠ c₁ := fun h => ha12 (h ▸ by simp)
      have hac₂ : a ≠ c₂ := fun h => ha12 (h ▸ by simp)
      have hrem2 : 0 < (Y \ {a, c₁, c₂}).card := by
        rw [card_sdiff_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption),
            hYcard, card_insert_of_notMem (by simp [hac₁, hac₂]),
            card_insert_of_notMem (by simp [hc₁₂]), card_singleton]; omega
      obtain ⟨b, hb⟩ := card_pos.mp hrem2
      rcases mem_sdiff.mp hb with ⟨hbY, hb_not⟩
      have hab : a ≠ b := fun h => hb_not (h ▸ by simp)
      have hbc₁ : b ≠ c₁ := fun h => hb_not (h ▸ by simp)
      have hbc₂ : b ≠ c₂ := fun h => hb_not (h ▸ by simp)
      have heval := fun {d : X} (hdY : d ∈ Y) (had : a ≠ d) (hbd : b ≠ d) => by
        have h := congrArg (fun f : (Fin 4 → F) →ₗ[F] F => f (v a))
          (disjForm_triple_inclusion_exclusion α x haY hbY hdY hab had hbd)
        have hBsub : ({a, b, d} : Finset X) ⊆ Y := by
          intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have hBcard : ({a, b, d} : Finset X).card = 3 := by
          rw [card_insert_of_notMem (by simp [hab, had]), card_insert_of_notMem (by simp [hbd]),
              card_singleton]
        have hW0 : disjForm Y α x {a, b, d} (v a) = 0 := by
          rw [disjForm_apply]
          have hWcard : (Y \ {a, b, d}).card = 5 := by rw [card_sdiff_of_subset hBsub, hYcard, hBcard]
          exact hW (Y \ {a, b, d}) sdiff_subset hWcard a
            (mem_sdiff.mpr ⟨haY, fun h => (mem_sdiff.mp h).2 (by simp)⟩)
        have hα0 : α {a, b, d} (v a) = 0 := hα_van {a, b, d} hBsub hBcard a (by simp)
        have hp1 : starForm Y α x {a, b} = 0 := hS2_zero {a, b}
          (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hab]), card_singleton])
        have hp2 : starForm Y α x {a, d} = 0 := hS2_zero {a, d}
          (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [had]), card_singleton])
        have hp3 : starForm Y α x {b, d} = 0 := hS2_zero {b, d}
          (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hbd]), card_singleton])
        rw [hW0, hp1, hp2, hp3] at h
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hα0, mul_zero, add_zero, sub_zero] at h
        exact h
      have h1 := heval hc₁ hac₁ hbc₁
      have h2 := heval hc₂ hac₂ hbc₂
      simp only [LinearMap.sub_apply]
      linear_combination h1 - h2
    exact sub_eq_zero.mp hdiff
  have hS1_zero : ∀ a ∈ Y, starForm Y α x {a} = 0 := by
    intro a haY
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by rw [hYcard]; omega : 4 ≤ Y.card)
    apply linearForm_eq_zero_of_arc_vanish hv hSsub hScard
    intro d hdS
    by_cases hda : d = a
    · subst hda; exact starForm_vanish α hα_van x (by simp)
    · rw [hS1_eq haY (hSsub hdS) (Ne.symm hda)]
      exact starForm_vanish α hα_van x (by simp)
  have hS0_zero : starForm Y α x ∅ = 0 := by
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by rw [hYcard]; omega : 4 ≤ Y.card)
    apply linearForm_eq_zero_of_arc_vanish hv hSsub hScard
    intro a haS
    have haY : a ∈ Y := hSsub haS
    have hrem : 2 ≤ (Y.erase a).card := by rw [card_erase_of_mem haY, hYcard]; omega
    obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq hrem
    obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hPcard
    have hbY : b ∈ Y := (mem_erase.mp (hPsub (by simp))).2
    have hcY : c ∈ Y := (mem_erase.mp (hPsub (by simp))).2
    have hab : a ≠ b := Ne.symm (mem_erase.mp (hPsub (by simp))).1
    have hac : a ≠ c := Ne.symm (mem_erase.mp (hPsub (by simp))).1
    have h := congrArg (fun f : (Fin 4 → F) →ₗ[F] F => f (v a))
      (disjForm_triple_inclusion_exclusion α x haY hbY hcY hab hac hbc)
    have hBsub : ({a, b, c} : Finset X) ⊆ Y := by
      intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hBcard : ({a, b, c} : Finset X).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
          card_singleton]
    have hW0 : disjForm Y α x {a, b, c} (v a) = 0 := by
      rw [disjForm_apply]
      have hWcard : (Y \ {a, b, c}).card = 5 := by rw [card_sdiff_of_subset hBsub, hYcard, hBcard]
      exact hW (Y \ {a, b, c}) sdiff_subset hWcard a
        (mem_sdiff.mpr ⟨haY, fun h => (mem_sdiff.mp h).2 (by simp)⟩)
    have hα0 : α {a, b, c} (v a) = 0 := hα_van {a, b, c} hBsub hBcard a (by simp)
    rw [hW0, hS1_zero a haY, hS1_zero b hbY, hS1_zero c hcY,
        hS2_zero {a, b} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hab]), card_singleton]),
        hS2_zero {a, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hac]), card_singleton]),
        hS2_zero {b, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hbc]), card_singleton])] at h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hα0, mul_zero, add_zero, sub_zero] at h
    exact h.symm
  intro B hBY hBcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hBcard
  have haY : a ∈ Y := hBY (by simp)
  have hbY : b ∈ Y := hBY (by simp)
  have hcY : c ∈ Y := hBY (by simp)
  rw [disjForm_triple_inclusion_exclusion α x haY hbY hcY hab hac hbc,
      hS0_zero, hS1_zero a haY, hS1_zero b hbY, hS1_zero c hcY,
      hS2_zero {a, b} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [card_insert_of_notMem (by simp [hab]), card_singleton]),
      hS2_zero {a, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [card_insert_of_notMem (by simp [hac]), card_singleton]),
      hS2_zero {b, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [card_insert_of_notMem (by simp [hbc]), card_singleton])]
  simp only [add_zero, sub_zero, zero_sub]
  exact (neg_smul _ _).symm

/-! ### Section 4: Unconditional Closure of `T1` at `r = 3` & Boundary Lift `ker D_3^{(2)} ⊆ S_2` (`CharP F 3`) -/

/-- **Char-3 Constant-Sum Lemma on `5`-Subsets of a `7`-Set**:
    Over any field `F` of characteristic `3`, if `f : Finset X → F` lies in the `3`-matching kernel
    on a `7`-element set `Z`, then there exists `c : F` such that `∑ C ∈ W.powersetCard 3, f C = c`
    for EVERY `5`-subset `W ⊆ Z`. -/
theorem char3_matching_kernel_powersetCard3_const_sum [CharP F 3] {Z : Finset X}
    (hZcard : 6 ≤ Z.card) (f : Finset X → F)
    (hker : ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ Z →
      matchingDiff P f = 0) :
    ∃ c : F, ∀ W, W ⊆ Z → W.card = 5 → ∑ C ∈ W.powersetCard 3, f C = c := by
  obtain ⟨g, _, hdecomp⟩ :=
    inMatchingKernel_decomp_submodule (F := F) (M := F) (t := 3) (by omega : 2 * 3 ≤ Z.card)
      (⊤ : Submodule F F) f (fun _ _ _ => trivial) hker
  refine ⟨g 0 ∅, fun W hWZ hWcard => ?_⟩
  have hcongr : ∑ C ∈ W.powersetCard 3, f C =
      ∑ C ∈ W.powersetCard 3, ∑ i : Fin 3, incOp i.1 (g i) C := by
    refine Finset.sum_congr rfl fun C hC => ?_
    rcases mem_powersetCard.mp hC with ⟨hCW, hCcard⟩
    exact hdecomp C (hCW.trans hWZ) hCcard
  rw [hcongr, Finset.sum_comm, Fin.sum_univ_three]
  have hinc_sum : ∀ (k : ℕ) (hk : k ≤ 3) (h : Finset X → F),
      ∑ C ∈ W.powersetCard 3, incOp k h C =
      ∑ S ∈ W.powersetCard k, ((Nat.choose (5 - k) (3 - k) : ℕ) : F) * h S := by
    intro k hk h
    unfold incOp
    have hsplit : ∀ C ∈ W.powersetCard 3,
        ∑ S ∈ C.powersetCard k, h S = ∑ S ∈ W.powersetCard k, if S ⊆ C then h S else 0 := by
      intro C hC
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hSC, hSk⟩ => ⟨⟨hSC.trans (mem_powersetCard.mp hC).1, hSk⟩, hSC⟩,
        fun ⟨⟨_, hSk⟩, hSC⟩ => ⟨hSC, hSk⟩⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rcases mem_powersetCard.mp hS with ⟨hSW, hSk⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have hcard_eq : ((W.powersetCard 3).filter (fun C => S ⊆ C)).card =
        ((W \ S).powersetCard (3 - k)).card := by
      refine Finset.card_bij (fun C _ => C \ S) ?_ ?_ ?_
      · intro C hC
        rcases mem_filter.mp hC with ⟨hCpc, hSC⟩
        rcases mem_powersetCard.mp hCpc with ⟨hCW, hC3⟩
        refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff hCW (subset_refl S), ?_⟩
        rw [card_sdiff_of_subset hSC, hC3, hSk]
      · intro C₁ hC₁ C₂ hC₂ heq
        have h1 : S ⊆ C₁ := (mem_filter.mp hC₁).2
        have h2 : S ⊆ C₂ := (mem_filter.mp hC₂).2
        rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
      · intro T hT
        rcases mem_powersetCard.mp hT with ⟨hTWS, hTcard⟩
        have hdisj : Disjoint T S := disjoint_sdiff_self_left.mono_left hTWS
        refine ⟨T ∪ S, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset (hTWS.trans sdiff_subset) hSW, ?_⟩, subset_union_right⟩,
          union_sdiff_cancel_right hdisj⟩
        rw [card_union_of_disjoint hdisj, hTcard, hSk]; omega
    rw [hcard_eq, card_powersetCard, card_sdiff_of_subset hSW, hWcard, hSk]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hinc_sum 0 (by omega) (g 0),
      hinc_sum 1 (by omega) (g 1),
      hinc_sum 2 (by omega) (g 2)]
  have h10 : ((Nat.choose 5 3 : ℕ) : F) = 1 := by
    have : Nat.choose 5 3 = 3 * 3 + 1 := by decide
    rw [this, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 3, zero_mul, zero_add, Nat.cast_one]
  have h6 : ((Nat.choose 4 2 : ℕ) : F) = 0 := by
    have : Nat.choose 4 2 = 3 * 2 := by decide
    rw [this, Nat.cast_mul, CharP.cast_eq_zero F 3, zero_mul]
  have h3 : ((Nat.choose 3 1 : ℕ) : F) = 0 := by
    have : Nat.choose 3 1 = 3 := by decide
    rw [this, CharP.cast_eq_zero F 3]
  simp only [Nat.sub_zero, show 5 - 1 = 4 by rfl, show 3 - 1 = 2 by rfl,
    show 5 - 2 = 3 by rfl, show 3 - 2 = 1 by rfl, h10, h6, h3, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, powersetCard_zero, Finset.sum_singleton]

/-- **Theorem 49.4 (Unconditional Closure of `T1` at `r = 3` in Characteristic `3`)**:
    Over ANY field `F` of characteristic `3`, for ANY `8`-arc `Y ⊂ ℙ^3`, every `x ∈ ker D_3^{(1)}(Y)`
    unconditionally satisfies `StarTensorSystem 1 Y α x` (`S_1(Y)`). -/
theorem char3_ker_D3_1_implies_S1 [CharP F 3] {Y : Finset X} {v : X → (Fin 4 → F)}
    (hv : IsArcOn Y v) (hYcard : Y.card = 8)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F)
    (hker : ∀ u ∈ Y, ∀ P_m : Fin 3 → X × X, IsPresentedMatching P_m →
      matchingSupport P_m ⊆ Y.erase u →
      matchingDiff P_m (fun C => x C * α C (v u)) = 0) :
    StarTensorSystem 1 Y α x := by
  have hex : ∀ u ∈ Y, ∃ c : F, ∀ W, W ⊆ Y.erase u → W.card = 5 →
      ∑ C ∈ W.powersetCard 3, x C * α C (v u) = c := fun u hu =>
    char3_matching_kernel_powersetCard3_const_sum
      (by rw [card_erase_of_mem hu, hYcard]; omega)
      (fun C => x C * α C (v u)) (hker u hu)
  classical
  let c : X → F := fun u => if hu : u ∈ Y then (hex u hu).choose else 0
  refine affine_W_system_implies_S1_dim3 hv hYcard α hα_van x c fun B hBY hBcard u huB => ?_
  have huY : u ∈ Y := hBY huB
  have hWsub : Y \ B ⊆ Y.erase u := fun z hz =>
    mem_erase.mpr ⟨fun hzu => (mem_sdiff.mp hz).2 (hzu ▸ huB), (mem_sdiff.mp hz).1⟩
  have hWcard : (Y \ B).card = 5 := by rw [card_sdiff_of_subset hBY, hYcard, hBcard]
  rw [disjForm_apply]
  simp only [c, huY, ↓reduceDIte]
  exact (hex u huY).choose_spec (Y \ B) hWsub hWcard

/-- **Theorem 49.5 (Unconditional Boundary Lift `ker D_3^{(2)}(X₀) ⊆ S_2(X₀)` in Characteristic `3`)**:
    Over ANY field `F` of characteristic `3`, for ANY `9`-arc `X₀ ⊂ ℙ^3`, every `x ∈ ker D_3^{(2)}(X₀)`
    unconditionally satisfies the degree-`2` Star-Tensor System `StarTensorSystem 2 X₀ α x` (`S_2(X₀)`). -/
theorem char3_ker_D3_2_implies_S2 [CharP F 3] {X₀ : Finset X} {v : X → (Fin 4 → F)}
    (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) :
    StarTensorSystem 2 X₀ α x := by
  refine peeling_S1_lifts_to_Se (r := 3) (e := 2) (by omega) (by omega) hv (by omega) α
    hα_van hα_ne x hker ?_
  intro P hPX₀ hPcard z hz_ker
  have hYcard : (X₀ \ P).card = 8 := by rw [card_sdiff_of_subset hPX₀, hX₀card, hPcard]
  have hv' : IsArcOn (X₀ \ P) v := fun S hSc hSsub => hv S hSc (hSsub.trans sdiff_subset)
  have hα_van' : ∀ C, C ⊆ X₀ \ P → C.card = 3 → ∀ c ∈ C, α C (v c) = 0 :=
    fun C hC => hα_van C (hC.trans sdiff_subset)
  exact char3_ker_D3_1_implies_S1 hv' hYcard α hα_van' z hz_ker

end FiniteFieldFermat.Stage49Char3T1Closure
