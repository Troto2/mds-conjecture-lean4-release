import FiniteFieldFermat.ExteriorLiftingComplex

/-!
# Exterior Lifting (Lemma 3.2), Subset-Degree Descent (Lemma 3.3), and Local Matching (Theorem 3.4)

Module 4 of the pure-kernel formalization of linear-in-`q` extension-field MDS bounds
(Sections 3.3–3.4 of Fan 2026):

1. **Submodule-valued Lemma 2.3** (`ker_upOp_submodule`, `ker_incOp_char_submodule`):
   lifts `ker_upLin_eq_range_incLin` and `ker_incLin_char_eq_range_upLin` from scalar functions
   to functions taking values in any finite-dimensional `F`-submodule `V₀`.
2. **Lemma 3.2 (`exterior_lifting`)**: alternating exterior lifting ladder on an arc `Y` in `F^D`
   for `1 ≤ μ ≤ e`, `2 ≤ t`, `e < D`, `t + μ - 1 ≤ D`, `2 * t + e - 1 ≤ D + (μ - 1) * (p - 2)`,
   `max D (2 * t + μ - 1) ≤ |Y|`.
3. **Lemma 3.3 (`exterior_descent`)** and **Theorem 3.4 (`local_matching_theorem`)**.
-/

namespace FiniteFieldFermat.ExteriorLiftingTheorems

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex

section SubmoduleLemma23

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- Pullback of `incOp` along `Z.orderEmbOfFin` for scalar functions. -/
private lemma incLin_pullback_finset {N a b : ℕ} {Z : Finset X} (hZ : Z.card = N)
    (c : Finset X → F) (B : {S : Finset (Fin N) // S.card = a}) :
    incLin N a b F (fun A => c (A.1.image (Z.orderEmbOfFin hZ))) B =
      incOp b c (B.1.image (Z.orderEmbOfFin hZ)) := by
  let fZ := Z.orderEmbOfFin hZ
  simp only [incLin, LinearMap.coe_mk, AddHom.coe_mk, incOp]
  refine sum_bij (fun A _ => A.image fZ)
    (fun A hA => by
      obtain ⟨hAB, hAc⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨image_subset_image hAB, by rw [card_image_of_injective _ fZ.injective, hAc]⟩)
    (fun _ _ _ _ h => image_injective fZ.injective h)
    (fun A' hA' => by
      obtain ⟨hA'B, hA'c⟩ := mem_powersetCard.mp hA'
      have himg : (B.1.filter (fun i => fZ i ∈ A')).image fZ = A' := by
        ext z; simp only [mem_image, mem_filter]
        exact ⟨by rintro ⟨_, ⟨_, hi⟩, rfl⟩; exact hi,
          fun hz => by obtain ⟨i, hiB, rfl⟩ := mem_image.mp (hA'B hz); exact ⟨i, ⟨hiB, hz⟩, rfl⟩⟩
      exact ⟨B.1.filter (fun i => fZ i ∈ A'), mem_powersetCard.mpr ⟨filter_subset _ _,
        by rw [← card_image_of_injective _ fZ.injective, himg, hA'c]⟩, himg⟩)
    (fun A hA => by rw [dif_pos (mem_powersetCard.mp hA).2])

/-- **Submodule-valued Lemma 2.3 (Part 1)**:
    In prime characteristic `p`, for any `Z : Finset X` with `2 * j - 1 ≤ Z.card` (`1 ≤ j`)
    and any finite-dimensional `F`-submodule `V₀ ≤ M`, if `f : Finset X → M` takes values in `V₀`
    on `(j - 1)`-subsets of `Z` and `upOp j f J = 0` on all `j`-subsets `J ⊆ Z`, then:
    - if `j < p`, `f I = 0` for all `(j - 1)`-subsets `I ⊆ Z`;
    - if `p ≤ j`, `∃ g : Finset X → M` taking values in `V₀` with `f I = incOp (j - p) g I` on `Z`. -/
theorem ker_upOp_submodule {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    {Z : Finset X} {j p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hj : 1 ≤ j) (hZ : 2 * j - 1 ≤ Z.card) (V₀ : Submodule F M)
    (f : Finset X → M)
    (hfV : ∀ I, I ⊆ Z → I.card = j - 1 → f I ∈ V₀)
    (hf0 : ∀ J, J ⊆ Z → J.card = j → upOp j f J = 0) :
    (j < p → ∀ I, I ⊆ Z → I.card = j - 1 → f I = 0) ∧
    (p ≤ j → ∃ g : Finset X → M,
      (∀ S, S ⊆ Z → S.card = j - p → g S ∈ V₀) ∧
      ∀ I, I ⊆ Z → I.card = j - 1 → f I = incOp (j - p) g I) := by
  let N := Z.card
  let fZ := Z.orderEmbOfFin (rfl : Z.card = N)
  let B := Module.finBasis F V₀
  -- Coordinate functions `coord ι S : F` for `S ⊆ Z` with `|S| = j - 1`
  classical
  let coord : Fin (Module.finrank F V₀) → Finset X → F := fun ι S =>
    if h : S ⊆ Z ∧ S.card = j - 1 then B.repr ⟨f S, hfV S h.1 h.2⟩ ι else 0
  have hf_rec : ∀ I, I ⊆ Z → I.card = j - 1 → f I = ∑ ι, coord ι I • (B ι : M) := by
    intro I hIZ hIc
    have hsum := B.sum_repr ⟨f I, hfV I hIZ hIc⟩
    have hval := congrArg (Subtype.val : V₀ → M) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul] at hval
    rw [← hval]; refine sum_congr rfl fun ι _ => ?_
    simp [coord, hIZ, hIc]
  have hcoord_ker : ∀ ι : Fin (Module.finrank F V₀),
      upLin N j F (fun A => coord ι (A.1.image fZ)) = 0 := by
    intro ι; ext J
    have hj0 : j ≠ 0 := by omega
    simp only [upLin, hj0, ↓reduceIte, Pi.zero_apply]
    rw [incLin_pullback_finset (rfl : Z.card = N) (coord ι) J]
    have hJZ : J.1.image fZ ⊆ Z := fun _ hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact orderEmbOfFin_mem Z rfl i
    have hJc : (J.1.image fZ).card = j := by rw [card_image_of_injective _ fZ.injective, J.2]
    have h0 : upOp j f (J.1.image fZ) = 0 := hf0 _ hJZ hJc
    have hup_exp : upOp j f (J.1.image fZ) =
        ∑ ι', incOp (j - 1) (coord ι') (J.1.image fZ) • (B ι' : M) := by
      simp only [upOp, hj0, ↓reduceIte, incOp]
      have h1 : ∀ A ∈ (J.1.image fZ).powersetCard (j - 1),
          f A = ∑ ι', coord ι' A • (B ι' : M) := fun A hA =>
        hf_rec A ((mem_powersetCard.mp hA).1.trans hJZ) (mem_powersetCard.mp hA).2
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun ι' _ => by rw [← Finset.sum_smul]
    rw [hup_exp] at h0
    have hli : LinearIndependent F (fun ι' => (B ι' : M)) :=
      B.linearIndependent.map' V₀.subtype V₀.ker_subtype
    exact (Fintype.linearIndependent_iff.mp hli _ h0) ι
  have hpre : ∀ I : Finset X, I ⊆ Z → (univ.filter fun i : Fin N => fZ i ∈ I).image fZ = I := by
    intro I hIZ; ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
    have hmem : x ∈ (Z : Set X) := hIZ hx
    rw [← range_orderEmbOfFin Z (rfl : Z.card = N)] at hmem
    obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hx, rfl⟩
  constructor
  · intro hlt I hIZ hIc
    rw [hf_rec I hIZ hIc]
    refine sum_eq_zero fun ι _ => ?_
    have hker := (ker_upLin_eq_range_incLin (F := F) hp hj hZ _ (hcoord_ker ι)).1 hlt
    let I₀ := univ.filter fun i : Fin N => fZ i ∈ I
    have hI₀_img : I₀.image fZ = I := hpre I hIZ
    have hI₀_c : I₀.card = j - 1 := by rw [← card_image_of_injective _ fZ.injective, hI₀_img, hIc]
    have h0 : coord ι (I₀.image fZ) = 0 := congrFun hker ⟨I₀, hI₀_c⟩
    rw [hI₀_img] at h0; rw [h0, zero_smul]
  · intro hge
    have hex : ∀ ι : Fin (Module.finrank F V₀),
        ∃ gι : SubsetSpace N (j - p) F,
          (fun A : {S : Finset (Fin N) // S.card = j - 1} => coord ι (A.1.image fZ)) =
            incLin N (j - 1) (j - p) F gι :=
      fun ι => (ker_upLin_eq_range_incLin (F := F) hp hj hZ _ (hcoord_ker ι)).2 hge
    choose gι hgι using hex
    let g : Finset X → M := fun S =>
      if h : S ⊆ Z ∧ S.card = j - p then
        ∑ ι, gι ι ⟨univ.filter fun i : Fin N => fZ i ∈ S, by
          rw [← card_image_of_injective _ fZ.injective, hpre S h.1, h.2]⟩ • (B ι : M)
      else 0
    refine ⟨g, fun S hSZ hSc => by
      simp only [g, hSZ, hSc, and_self, ↓reduceDIte]
      exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (B ι).2,
      fun I hIZ hIc => ?_⟩
    rw [hf_rec I hIZ hIc]
    -- Simpler direct coordinate match using `I₀`!
    let I₀ := univ.filter fun i : Fin N => fZ i ∈ I
    have hI₀_img : I₀.image fZ = I := hpre I hIZ
    have hI₀_c : I₀.card = j - 1 := by rw [← card_image_of_injective _ fZ.injective, hI₀_img, hIc]
    have hinc_g : incOp (j - p) g I =
        ∑ ι, incLin N (j - 1) (j - p) F (gι ι) ⟨I₀, hI₀_c⟩ • (B ι : M) := by
      unfold incOp
      have h1 : ∀ S ∈ I.powersetCard (j - p),
          g S = ∑ ι, (if h : S ⊆ Z ∧ S.card = j - p then
            gι ι ⟨univ.filter fun i : Fin N => fZ i ∈ S, by
              rw [← card_image_of_injective _ fZ.injective, hpre S h.1, h.2]⟩ else 0) • (B ι : M) := by
        intro S hS; have hSZ := (mem_powersetCard.mp hS).1.trans hIZ; have hSc := (mem_powersetCard.mp hS).2
        simp only [g, hSZ, hSc, and_self, ↓reduceDIte]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun ι _ => ?_
      rw [← Finset.sum_smul]; congr 1
      simp only [incLin, LinearMap.coe_mk, AddHom.coe_mk]
      symm
      refine sum_bij (fun A _ => A.image fZ)
        (fun A hA => by
          obtain ⟨hAI, hAc⟩ := mem_powersetCard.mp hA
          exact mem_powersetCard.mpr ⟨(image_subset_image hAI).trans (by rw [hI₀_img]),
            by rw [card_image_of_injective _ fZ.injective, hAc]⟩)
        (fun _ _ _ _ h => image_injective fZ.injective h)
        (fun S hS => by
          obtain ⟨hSI, hSc⟩ := mem_powersetCard.mp hS
          refine ⟨univ.filter fun i : Fin N => fZ i ∈ S, mem_powersetCard.mpr ⟨fun i hi => by
            simp only [I₀, mem_filter, mem_univ, true_and] at hi ⊢; exact hSI hi, ?_⟩, hpre S (hSI.trans hIZ)⟩
          rw [← card_image_of_injective _ fZ.injective, hpre S (hSI.trans hIZ), hSc])
        (fun A hA => by
          obtain ⟨hAI, hAc⟩ := mem_powersetCard.mp hA
          have hAZ : A.image fZ ⊆ Z := (image_subset_image hAI).trans (by rw [hI₀_img]; exact hIZ)
          have hAic : (A.image fZ).card = j - p := by rw [card_image_of_injective _ fZ.injective, hAc]
          rw [dif_pos hAc, dif_pos ⟨hAZ, hAic⟩]
          congr 1; exact Subtype.ext (by ext i; simp))
    rw [hinc_g]
    refine sum_congr rfl fun ι _ => ?_
    have h1 : coord ι (I₀.image fZ) = incLin N (j - 1) (j - p) F (gι ι) ⟨I₀, hI₀_c⟩ :=
      congrFun (hgι ι) ⟨I₀, hI₀_c⟩
    rw [hI₀_img] at h1; rw [h1]

/-- **Submodule-valued Lemma 2.3 (Part 2)**:
    In prime characteristic `p`, for any `Z : Finset X` with `2 * a + p - 1 ≤ Z.card`
    and any finite-dimensional `F`-submodule `V₀ ≤ M`, if `f : Finset X → M` takes values in `V₀`
    on `a`-subsets of `Z` and `incOp a f J = 0` on all `(a + p - 1)`-subsets `J ⊆ Z`, then
    `∃ g : Finset X → M` taking values in `V₀` with `f I = upOp a g I` on all `a`-subsets `I ⊆ Z`. -/
theorem ker_incOp_char_submodule {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    {Z : Finset X} {a p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hZ : 2 * a + p - 1 ≤ Z.card) (V₀ : Submodule F M)
    (f : Finset X → M)
    (hfV : ∀ I, I ⊆ Z → I.card = a → f I ∈ V₀)
    (hf0 : ∀ J, J ⊆ Z → J.card = a + p - 1 → incOp a f J = 0) :
    ∃ g : Finset X → M,
      (∀ S, S ⊆ Z → S.card = a - 1 → g S ∈ V₀) ∧
      ∀ I, I ⊆ Z → I.card = a → f I = upOp a g I := by
  let N := Z.card
  let fZ := Z.orderEmbOfFin (rfl : Z.card = N)
  let B := Module.finBasis F V₀
  classical
  let coord : Fin (Module.finrank F V₀) → Finset X → F := fun ι S =>
    if h : S ⊆ Z ∧ S.card = a then B.repr ⟨f S, hfV S h.1 h.2⟩ ι else 0
  have hf_rec : ∀ I, I ⊆ Z → I.card = a → f I = ∑ ι, coord ι I • (B ι : M) := by
    intro I hIZ hIc
    have hval := congrArg (Subtype.val : V₀ → M) (B.sum_repr ⟨f I, hfV I hIZ hIc⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hval
    rw [← hval]; refine sum_congr rfl fun ι _ => by simp [coord, hIZ, hIc]
  have hcoord_ker : ∀ ι : Fin (Module.finrank F V₀),
      incLin N (a + p - 1) a F (fun A => coord ι (A.1.image fZ)) = 0 := by
    intro ι; ext J
    rw [Pi.zero_apply, incLin_pullback_finset (rfl : Z.card = N) (coord ι) J]
    have hJZ : J.1.image fZ ⊆ Z := fun _ hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact orderEmbOfFin_mem Z rfl i
    have hJc : (J.1.image fZ).card = a + p - 1 := by rw [card_image_of_injective _ fZ.injective, J.2]
    have h0 : incOp a f (J.1.image fZ) = 0 := hf0 _ hJZ hJc
    have hinc_exp : incOp a f (J.1.image fZ) =
        ∑ ι', incOp a (coord ι') (J.1.image fZ) • (B ι' : M) := by
      unfold incOp
      have h1 : ∀ A ∈ (J.1.image fZ).powersetCard a, f A = ∑ ι', coord ι' A • (B ι' : M) :=
        fun A hA => hf_rec A ((mem_powersetCard.mp hA).1.trans hJZ) (mem_powersetCard.mp hA).2
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun ι' _ => by rw [← Finset.sum_smul]
    rw [hinc_exp] at h0
    have hli : LinearIndependent F (fun ι' => (B ι' : M)) :=
      B.linearIndependent.map' V₀.subtype V₀.ker_subtype
    exact (Fintype.linearIndependent_iff.mp hli _ h0) ι
  have hpre : ∀ I : Finset X, I ⊆ Z → (univ.filter fun i : Fin N => fZ i ∈ I).image fZ = I := by
    intro I hIZ; ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
    have hmem : x ∈ (Z : Set X) := hIZ hx
    rw [← range_orderEmbOfFin Z (rfl : Z.card = N)] at hmem
    obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hx, rfl⟩
  have hex : ∀ ι : Fin (Module.finrank F V₀),
      ∃ gι : SubsetSpace N (a - 1) F,
        (fun A : {S : Finset (Fin N) // S.card = a} => coord ι (A.1.image fZ)) =
          upLin N a F gι :=
    fun ι => ker_incLin_char_eq_range_upLin (F := F) hp hZ _ (hcoord_ker ι)
  choose gι hgι using hex
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨fun _ => 0, fun _ _ _ => Submodule.zero_mem _, fun I hIZ hIc => ?_⟩
    have hI0 := card_eq_zero.mp hIc; subst hI0
    rw [hf_rec ∅ hIZ rfl, upOp, if_pos rfl]
    refine sum_eq_zero fun ι _ => ?_
    have h1 : coord ι ∅ = 0 := by simpa [upLin] using congrFun (hgι ι) ⟨∅, rfl⟩
    rw [h1, zero_smul]
  · let g : Finset X → M := fun S =>
      if h : S ⊆ Z ∧ S.card = a - 1 then
        ∑ ι, gι ι ⟨univ.filter fun i : Fin N => fZ i ∈ S, by
          rw [← card_image_of_injective _ fZ.injective, hpre S h.1, h.2]⟩ • (B ι : M)
      else 0
    refine ⟨g, fun S hSZ hSc => by
      simp only [g, hSZ, hSc, and_self, ↓reduceDIte]
      exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (B ι).2,
      fun I hIZ hIc => ?_⟩
    rw [hf_rec I hIZ hIc]
    let I₀ := univ.filter fun i : Fin N => fZ i ∈ I
    have hI₀_img : I₀.image fZ = I := hpre I hIZ
    have hI₀_c : I₀.card = a := by rw [← card_image_of_injective _ fZ.injective, hI₀_img, hIc]
    have hup_g : upOp a g I = ∑ ι, upLin N a F (gι ι) ⟨I₀, hI₀_c⟩ • (B ι : M) := by
      simp only [upOp, upLin, ha0, ↓reduceIte, incOp]
      have h1 : ∀ S ∈ I.powersetCard (a - 1),
          g S = ∑ ι, (if h : S ⊆ Z ∧ S.card = a - 1 then
            gι ι ⟨univ.filter fun i : Fin N => fZ i ∈ S, by
              rw [← card_image_of_injective _ fZ.injective, hpre S h.1, h.2]⟩ else 0) • (B ι : M) := by
        intro S hS; have hSZ := (mem_powersetCard.mp hS).1.trans hIZ; have hSc := (mem_powersetCard.mp hS).2
        simp only [g, hSZ, hSc, and_self, ↓reduceDIte]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun ι _ => ?_
      rw [← Finset.sum_smul]; congr 1
      simp only [incLin, LinearMap.coe_mk, AddHom.coe_mk]
      symm
      refine sum_bij (fun A _ => A.image fZ)
        (fun A hA => by
          obtain ⟨hAI, hAc⟩ := mem_powersetCard.mp hA
          exact mem_powersetCard.mpr ⟨(image_subset_image hAI).trans (by rw [hI₀_img]),
            by rw [card_image_of_injective _ fZ.injective, hAc]⟩)
        (fun _ _ _ _ h => image_injective fZ.injective h)
        (fun S hS => by
          obtain ⟨hSI, hSc⟩ := mem_powersetCard.mp hS
          refine ⟨univ.filter fun i : Fin N => fZ i ∈ S, mem_powersetCard.mpr ⟨fun i hi => by
            simp only [I₀, mem_filter, mem_univ, true_and] at hi ⊢; exact hSI hi, ?_⟩, hpre S (hSI.trans hIZ)⟩
          rw [← card_image_of_injective _ fZ.injective, hpre S (hSI.trans hIZ), hSc])
        (fun A hA => by
          obtain ⟨hAI, hAc⟩ := mem_powersetCard.mp hA
          have hAZ : A.image fZ ⊆ Z := (image_subset_image hAI).trans (by rw [hI₀_img]; exact hIZ)
          have hAic : (A.image fZ).card = a - 1 := by rw [card_image_of_injective _ fZ.injective, hAc]
          rw [dif_pos hAc, dif_pos ⟨hAZ, hAic⟩]
          congr 1; exact Subtype.ext (by ext i; simp))
    rw [hup_g]
    refine sum_congr rfl fun ι _ => ?_
    have h1 : coord ι (I₀.image fZ) = upLin N a F (gι ι) ⟨I₀, hI₀_c⟩ :=
      congrFun (hgι ι) ⟨I₀, hI₀_c⟩
    rw [hI₀_img] at h1; rw [h1]

/-- On an arc `w` on `Y` (`D ≤ |Y|`), if `E₁ ⊆ E₂ ⊆ Y` and `E₂.card ≤ D`,
    then `extWedgeSubspace w E₂ e ≤ extWedgeSubspace w E₁ e`. -/
lemma extWedgeSubspace_anti_arc {D e : ℕ} {Y E₁ E₂ : Finset X} {w : X → (Fin D → F)}
    (hw : IsArcOn Y w) (hDY : D ≤ Y.card) (h12 : E₁ ⊆ E₂) (h2Y : E₂ ⊆ Y) (h2D : E₂.card ≤ D) :
    extWedgeSubspace w E₂ e ≤ extWedgeSubspace w E₁ e := by
  have hrem : D - E₂.card ≤ (Y \ E₂).card := by rw [card_sdiff, Finset.inter_eq_left.mpr h2Y]; omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem
  let B := E₂ ∪ R
  have hdisj : Disjoint E₂ R := disjoint_of_subset_right hRsub Finset.disjoint_sdiff
  have hBcard : B.card = D := by rw [card_union_of_disjoint hdisj, hRcard]; omega
  have hBsub : B ⊆ Y := Finset.union_subset h2Y (hRsub.trans Finset.sdiff_subset)
  have hdet : IsUnit (arcCols w B hBcard).det := hw B hBcard hBsub
  let fB := B.orderEmbOfFin hBcard
  have hpre : ∀ E : Finset X, E ⊆ B → (univ.filter fun i : Fin D => fB i ∈ E).image fB = E := by
    intro E hEB; ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
    have hmem : x ∈ (B : Set X) := hEB hx
    rw [← range_orderEmbOfFin B hBcard] at hmem; obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hx, rfl⟩
  let E₁₀ := univ.filter fun i : Fin D => fB i ∈ E₁
  let E₂₀ := univ.filter fun i : Fin D => fB i ∈ E₂
  have h1_img : E₁₀.image fB = E₁ := hpre E₁ (h12.trans Finset.subset_union_left)
  have h2_img : E₂₀.image fB = E₂ := hpre E₂ Finset.subset_union_left
  have h12₀ : E₁₀ ⊆ E₂₀ := fun i hi => by simp only [E₁₀, E₂₀, mem_filter, mem_univ, true_and] at hi ⊢; exact h12 hi
  intro ω hω
  rw [← h1_img, extWedgeSubspace_arcCols_iff w B hBcard hdet, mem_extWedgeSubspace_stdBasis_iff]
  rw [← h2_img, extWedgeSubspace_arcCols_iff w B hBcard hdet, mem_extWedgeSubspace_stdBasis_iff] at hω
  exact fun K hnot => hω K (fun hsub => hnot (h12₀.trans hsub))

/-- `extBdry` maps `IsAltExtArray Y w e (μ + 1) b` into `IsAltExtArray Y w e μ (b + 1)` when `μ + 1 ≤ D`. -/
lemma extBdry_isAltExtArray {D e μ b : ℕ} {Y : Finset X} {w : X → (Fin D → F)}
    (hw : IsArcOn Y w) (hDY : D ≤ Y.card) (hμD : μ + 1 ≤ D)
    {G : Finset X → Finset X → ExtPower D e F}
    (hG : IsAltExtArray Y w e (μ + 1) b G) :
    IsAltExtArray Y w e μ (b + 1) (extBdry G) := by
  intro E I hEY hIY hdisj hEc hIc
  unfold extBdry
  refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ ?_
  have hzE : z ∉ E := disjoint_right.mp hdisj hz
  have hins_sub : insert z E ⊆ Y := Finset.insert_subset (hIY hz) hEY
  have hins_c : (insert z E).card = μ + 1 := by rw [card_insert_of_notMem hzE, hEc]
  have her_sub : I.erase z ⊆ Y := (erase_subset z I).trans hIY
  have her_disj : Disjoint (insert z E) (I.erase z) :=
    Finset.disjoint_insert_left.mpr ⟨notMem_erase z I, disjoint_of_subset_right (erase_subset z I) hdisj⟩
  have her_c : (I.erase z).card = b := by rw [card_erase_of_mem hz, hIc]; omega
  exact extWedgeSubspace_anti_arc hw hDY (Finset.subset_insert z E) hins_sub (by omega)
    (hG (insert z E) (I.erase z) hins_sub her_sub her_disj hins_c her_c)

/-- Edge-case vanishing (`t = p - 1` in Lemma 3.2):
    If `e < D`, `E ⊆ Y` (`|E| ≤ D`), and `ω ∈ extWedgeSubspace w (insert z E) e` for EVERY `z ∈ Y \ E`,
    then `ω = 0`. -/
lemma eq_zero_of_mem_extWedgeSubspace_all_insert {D e : ℕ} {Y E : Finset X} {w : X → (Fin D → F)}
    (hw : IsArcOn Y w) (hDY : D ≤ Y.card) (heD : e < D) (hEY : E ⊆ Y) (hED : E.card < D)
    {ω : ExtPower D e F}
    (hmem : ∀ z ∈ Y \ E, ω ∈ extWedgeSubspace w (insert z E) e) :
    ω = 0 := by
  have hrem : D - E.card ≤ (Y \ E).card := by rw [card_sdiff, Finset.inter_eq_left.mpr hEY]; omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem
  let B := E ∪ R
  have hdisj : Disjoint E R := disjoint_of_subset_right hRsub Finset.disjoint_sdiff
  have hBcard : B.card = D := by rw [card_union_of_disjoint hdisj, hRcard]; omega
  have hBsub : B ⊆ Y := Finset.union_subset hEY (hRsub.trans Finset.sdiff_subset)
  let A := arcCols w B hBcard
  have hdet : IsUnit A.det := hw B hBcard hBsub
  let fB := B.orderEmbOfFin hBcard
  have hAinv_zero : extMap A⁻¹ ω = 0 := by
    ext K
    -- Since `K.card = e < D`, there exists `i : Fin D` with `i ∉ K.1`!
    have hex : ∃ i : Fin D, i ∉ K.1 := by
      by_contra hall; push Not at hall
      have huniv : K.1 = univ := eq_univ_iff_forall.mpr hall
      have := K.2; rw [huniv, card_univ, Fintype.card_fin] at this; omega
    obtain ⟨i, hiK⟩ := hex
    let z := fB i
    have hzB : z ∈ B := orderEmbOfFin_mem B hBcard i
    by_cases hzE : z ∈ E
    · -- `z ∈ E`, pick any `r ∈ R` (Wait: `R` might be empty if `E.card = D`, then `E = B` and `ω ∈ A_E`? No, if `E.card = D > e` then `extWedgeSubspace w E e = ⊥`!)
      obtain ⟨r, hrR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have hrYE : r ∈ Y \ E := hRsub hrR
      have hEr : insert r E ⊆ B := Finset.insert_subset (Finset.subset_union_right hrR) Finset.subset_union_left
      let E₀ := univ.filter fun j : Fin D => fB j ∈ insert r E
      have hE₀_img : E₀.image fB = insert r E := by
        ext x; simp only [E₀, mem_image, mem_filter, mem_univ, true_and]
        refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
        have hmemB : x ∈ (B : Set X) := hEr hx
        rw [← range_orderEmbOfFin B hBcard] at hmemB; obtain ⟨j, rfl⟩ := hmemB; exact ⟨j, hx, rfl⟩
      have hm := (extWedgeSubspace_arcCols_iff w B hBcard hdet E₀ ω).mp (by rw [hE₀_img]; exact hmem r hrYE)
      exact (mem_extWedgeSubspace_stdBasis_iff E₀ _).mp hm K
        (fun hsub => hiK (hsub (by simp [E₀, z, hzE])))
    · -- `z ∈ R ⊆ Y \ E`!
      have hzR : z ∈ R := (mem_union.mp hzB).resolve_left hzE
      have hzYE : z ∈ Y \ E := hRsub hzR
      have hEz : insert z E ⊆ B := Finset.insert_subset hzB Finset.subset_union_left
      let E₀ := univ.filter fun j : Fin D => fB j ∈ insert z E
      have hE₀_img : E₀.image fB = insert z E := by
        ext x; simp only [E₀, mem_image, mem_filter, mem_univ, true_and]
        refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
        have hmemB : x ∈ (B : Set X) := hEz hx
        rw [← range_orderEmbOfFin B hBcard] at hmemB; obtain ⟨j, rfl⟩ := hmemB; exact ⟨j, hx, rfl⟩
      have hm := (extWedgeSubspace_arcCols_iff w B hBcard hdet E₀ ω).mp (by rw [hE₀_img]; exact hmem z hzYE)
      exact (mem_extWedgeSubspace_stdBasis_iff E₀ _).mp hm K
        (fun hsub => hiK (hsub (by simp [E₀, z])))
  have hmap := congrArg (fun f => f ω) (extMap_mul A A⁻¹)
  rw [Matrix.mul_nonsing_inv A hdet, extMap_one] at hmap
  rw [← LinearMap.id_apply (R := F) ω, hmap, LinearMap.comp_apply, hAinv_zero, map_zero]

end SubmoduleLemma23


/-! ### Part 2: Exterior Lifting (Lemma 3.2) -/

section ExteriorLifting

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- `extBdry` commutes with `upOp` for `1 ≤ b`. -/
lemma extBdry_upOp {D e b : ℕ} (hb : 1 ≤ b) (G : Finset X → Finset X → ExtPower D e F)
    (E J : Finset X) :
    extBdry (fun E' => upOp b (G E')) E J = upOp (b + 1) (extBdry G E) J := by
  have hb0 : b ≠ 0 := by omega
  have hb1 : b + 1 ≠ 0 := by omega
  have h1 : (fun E' => upOp b (G E')) = (fun E' => incOp (b - 1) (G E')) := by
    funext E' S; simp [upOp, hb0]
  rw [h1, extBdry_incOp]
  simp [upOp, hb1, show b - 1 + 1 = b by omega]

/-- At `E = ∅`, `extBdry G ∅ J ∈ extSupport w J` whenever `G ∈ C_{e+1}(1, b)`. -/
lemma extBdry_empty_mem_extSupport {D e b : ℕ} {Y : Finset X} {w : X → (Fin D → F)}
    {G : Finset X → Finset X → ExtPower D (e + 1) F}
    (hG : IsAltExtArray Y w (e + 1) 1 b G)
    {J : Finset X} (hJY : J ⊆ Y) (hJc : J.card = b + 1) :
    extBdry G ∅ J ∈ extSupport w J := by
  unfold extBdry
  refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ ?_
  have hmem := hG {z} (J.erase z) (Finset.singleton_subset_iff.mpr (hJY hz))
    ((erase_subset z J).trans hJY) (Finset.disjoint_singleton_left.mpr (notMem_erase z J))
    (Finset.card_singleton z) (by rw [card_erase_of_mem hz, hJc]; omega)
  -- `extWedgeSubspace w {z} (e + 1) ≤ range (wedgeVecLin (w z)) ≤ extSupport w J`
  simp only [extWedgeSubspace, Finset.card_singleton, Nat.le_add_left, ↓reduceDIte,
    Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at hmem
  obtain ⟨η, hη⟩ := hmem
  have hsort : ({z} : Finset X).sort (· ≤ ·) = [z] := Finset.sort_singleton (· ≤ ·) z
  have hEq : G (insert z ∅) (J.erase z) = wedgeVec (w z) η := by
    ext K
    have h1 := hη K
    have h2 : ∀ (l : List (Fin D → F)) (hl : l = [w z])
        (K' : {S : Finset (Fin D) // S.card = (e + 1 - 1) + l.length}),
        K.1 = K'.1 → wedgeList l η K' = wedgeVec (w z) η K := by
      rintro _ rfl K' hK
      have hKeq : K' = K := Subtype.ext hK.symm
      subst hKeq; rfl
    rw [show insert z (∅ : Finset X) = {z} from rfl, h1]
    exact h2 _ (by rw [hsort]; rfl) _ rfl
  rw [hEq]
  exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz ⟨η, rfl⟩)

/-- `IsAltExtArray` is closed under subtraction. -/
private lemma isAltExtArray_sub {D e μ b : ℕ} {Y : Finset X} {w : X → (Fin D → F)}
    {G₁ G₂ : Finset X → Finset X → ExtPower D e F}
    (h1 : IsAltExtArray Y w e μ b G₁) (h2 : IsAltExtArray Y w e μ b G₂) :
    IsAltExtArray Y w e μ b (fun E I => G₁ E I - G₂ E I) :=
  fun E I hE hI hd hEc hIc => Submodule.sub_mem _ (h1 E I hE hI hd hEc hIc) (h2 E I hE hI hd hEc hIc)

/-- `IsAltExtArray` is closed under `incOp` on the second index. -/
private lemma isAltExtArray_incOp {D e μ b c : ℕ} {Y : Finset X} {w : X → (Fin D → F)}
    {Q : Finset X → Finset X → ExtPower D e F}
    (hQ : IsAltExtArray Y w e μ c Q) :
    IsAltExtArray Y w e μ b (fun E => incOp c (Q E)) :=
  fun E I hE hI hd hEc _ => Submodule.sum_mem _ fun B hB =>
    hQ E B hE ((mem_powersetCard.mp hB).1.trans hI)
      (disjoint_of_subset_right (mem_powersetCard.mp hB).1 hd) hEc (mem_powersetCard.mp hB).2

/-- `IsAltExtArray` is closed under `upOp` on the second index. -/
private lemma isAltExtArray_upOp {D e μ b : ℕ} {Y : Finset X} {w : X → (Fin D → F)}
    {Q : Finset X → Finset X → ExtPower D e F}
    (hQ : IsAltExtArray Y w e μ (b - 1) Q) :
    IsAltExtArray Y w e μ b (fun E => upOp b (Q E)) := by
  by_cases hb0 : b = 0
  · subst hb0; intro E I _ _ _ _ _; simp [upOp]
  · intro E I hE hI hd hEc hIc
    simp only [upOp, hb0, ↓reduceIte]
    exact isAltExtArray_incOp hQ E I hE hI hd hEc hIc

/-- **Lemma 3.2 (Exterior Lifting)** on an arc `w` on `Y` in `F^D`:
    In prime characteristic `p`, let `1 ≤ μ ≤ e + 1`, `2 ≤ t`, `e + 2 ≤ D`,
    `t + μ - 1 ≤ D`, `2 * t + e ≤ D + (μ - 1) * (p - 2)`, `D ≤ |Y|`, `2 * t + μ - 1 ≤ |Y|`.
    If `G ∈ C_{e+1}(μ, t - 1)` and `R ∈ C_{e+1}(μ - 1, t - 1)` satisfy `∂ G = U_t R`, then
    there exist `Z ∈ C_{e+1}(μ + 1, t - 2)` and `Q ∈ C_{e+1}(μ, t - 2)` such that
    `G = ∂ Z + U_{t - 1} Q`. -/
theorem exterior_lifting {D e p : ℕ} [CharP F p] (hp : Nat.Prime p)
    {Y : Finset X} {w : X → (Fin D → F)} (hw : IsArcOn Y w) (hDY : D ≤ Y.card)
    (heD : e + 2 ≤ D) :
    ∀ (μ : ℕ), 1 ≤ μ → μ ≤ e + 1 →
      ∀ (t : ℕ), 2 ≤ t → t + μ - 1 ≤ D → 2 * t + e ≤ D + (μ - 1) * (p - 2) →
        2 * t + μ - 1 ≤ Y.card →
        ∀ (G R : Finset X → Finset X → ExtPower D (e + 1) F),
          IsAltExtArray Y w (e + 1) μ (t - 1) G →
          IsAltExtArray Y w (e + 1) (μ - 1) (t - 1) R →
          (∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 1 → I.card = t →
            extBdry G E I = upOp t (R E) I) →
          ∃ Z Q : Finset X → Finset X → ExtPower D (e + 1) F,
            IsAltExtArray Y w (e + 1) (μ + 1) (t - 2) Z ∧
            IsAltExtArray Y w (e + 1) μ (t - 2) Q ∧
            ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ → I.card = t - 1 →
              G E I = extBdry Z E I + upOp (t - 1) (Q E) I := by
  have hp2 : 2 ≤ p := hp.two_le
  intro μ
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    intro hμ1 hμe t ht2 htμD hbound hYM G R hG hR hGR
    -- Helper: once we have `Q ∈ C(μ, t-2)` with `extBdry G = upOp t (extBdry Q)` (i.e. `extBdry (G - upOp (t-1) Q) = 0`),
    -- `extBdry_exact_pos` immediately yields `Z`!
    have hfinish : ∀ Q : Finset X → Finset X → ExtPower D (e + 1) F,
        IsAltExtArray Y w (e + 1) μ (t - 2) Q →
        (∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 1 → I.card = t →
          extBdry G E I = upOp t (extBdry Q E) I) →
        ∃ Z Q' : Finset X → Finset X → ExtPower D (e + 1) F,
          IsAltExtArray Y w (e + 1) (μ + 1) (t - 2) Z ∧
          IsAltExtArray Y w (e + 1) μ (t - 2) Q' ∧
          ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ → I.card = t - 1 →
            G E I = extBdry Z E I + upOp (t - 1) (Q' E) I := by
      intro Q hQ hGQ
      let G' : Finset X → Finset X → ExtPower D (e + 1) F := fun E I => G E I - upOp (t - 1) (Q E) I
      have hG' : IsAltExtArray Y w (e + 1) μ (t - 1) G' :=
        isAltExtArray_sub hG (isAltExtArray_upOp (by simpa [show t - 1 - 1 = t - 2 by omega] using hQ))
      have hG'_closed : ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 1 → I.card = (t - 1) + 1 →
          extBdry G' E I = 0 := by
        intro E I hEY hIY hdisj hEc hIc
        have hIc' : I.card = t := by omega
        have hsub : extBdry G' E I = extBdry G E I - extBdry (fun E' => upOp (t - 1) (Q E')) E I := by
          simp [extBdry, G', smul_sub, Finset.sum_sub_distrib]
        rw [hsub, extBdry_upOp (by omega), show t - 1 + 1 = t by omega, hGQ E I hEY hIY hdisj hEc hIc', sub_self]
      obtain ⟨Z, hZ, hZ_rec⟩ := extBdry_exact_pos hw hDY hμ1 (by omega) (by omega) G' hG' hG'_closed
      refine ⟨Z, Q, by simpa [show t - 1 - 1 = t - 2 by omega] using hZ, hQ, fun E I hEY hIY hdisj hEc hIc => ?_⟩
      have h1 := hZ_rec E I hEY hIY hdisj hEc hIc
      dsimp only [G'] at h1
      exact eq_add_of_sub_eq h1
    -- Case split: `μ = 1` vs `μ ≥ 2`!
    by_cases hμ_eq1 : μ = 1
    · subst hμ_eq1
      -- `upOp t (R ∅) J = extBdry G ∅ J ∈ extSupport w J` for all `J ⊆ Y` (`|J| = t`)!
      have hR_up : ∀ J, J ⊆ Y → J.card = (t - 1) + 1 → upOp ((t - 1) + 1) (R ∅) J ∈ extSupport w J := by
        intro J hJY hJc
        have hJc' : J.card = t := by omega
        rw [show t - 1 + 1 = t by omega, ← hGR ∅ J (empty_subset Y) hJY (Finset.disjoint_empty_left J) rfl hJc']
        exact extBdry_empty_mem_extSupport hG hJY (by omega)
      have hrep := support_repair_upOp_arc (F := F) hp Y.card rfl hDY
        (by omega : 2 * (t - 1) + e + 2 ≤ D) hw (R ∅) hR_up
      -- Obtain repaired `R' : Finset X → ExtPower D (e + 1) F` with `R' I ∈ extSupport w I` and `upOp t R' = extBdry G ∅`!
      have hR' : ∃ R' : Finset X → ExtPower D (e + 1) F,
          (∀ I, I ⊆ Y → I.card = t - 1 → R' I ∈ extSupport w I) ∧
          (∀ J, J ⊆ Y → J.card = t → extBdry G ∅ J = upOp t R' J) := by
        by_cases htp : t < p
        · exact ⟨R ∅, hrep.1 (by omega), fun J hJY hJc => hGR ∅ J (empty_subset Y) hJY (Finset.disjoint_empty_left J) rfl hJc⟩
        · obtain ⟨q, hq⟩ := hrep.2 (by omega)
          refine ⟨fun I => R ∅ I - incOp (t - p) q I,
            fun I hIY hIc => by simpa [show (t - 1) + 1 - p = t - p by omega] using hq I hIY hIc,
            fun J hJY hJc => ?_⟩
          have hsub : upOp t (fun I => R ∅ I - incOp (t - p) q I) J =
              upOp t (R ∅) J - upOp t (incOp (t - p) q) J := by
            simp only [upOp, show t ≠ 0 by omega, ↓reduceIte, incOp, Finset.sum_sub_distrib]
          have h0 : upOp t (incOp (t - p) q) J = 0 := by
            simpa [show (t - 1) + 1 = t by omega] using
              upOp_incOp_char_eq_zero (F := F) hp (a := t - 1) (by omega) q (by omega : J.card = (t - 1) + 1)
          rw [hsub, h0, sub_zero]
          exact hGR ∅ J (empty_subset Y) hJY (Finset.disjoint_empty_left J) rfl hJc
      obtain ⟨R', hR'_supp, hR'_up⟩ := hR'
      obtain ⟨Q, hQ, hQ_rec⟩ := extBdry_exact_at_zero hw hDY (by omega) (by omega : t - 1 ≤ D) R' hR'_supp
      refine hfinish Q (by simpa [show t - 1 - 1 = t - 2 by omega] using hQ) fun E I hEY hIY hdisj hEc hIc => ?_
      have hE0 := card_eq_zero.mp hEc; subst hE0
      rw [hR'_up I hIY hIc]
      simp only [upOp, show t ≠ 0 by omega, ↓reduceIte, incOp]
      exact sum_congr rfl fun B hB => hQ_rec B ((mem_powersetCard.mp hB).1.trans hIY) (mem_powersetCard.mp hB).2
    · -- Case `μ ≥ 2`: `upOp (t + 1) (extBdry R E) J = extBdry (extBdry G) E J = 0`!
      have hμ2 : 2 ≤ μ := by omega
      have hdR_mem : IsAltExtArray Y w (e + 1) (μ - 2) t (extBdry R) := by
        have hR' : IsAltExtArray Y w (e + 1) ((μ - 2) + 1) (t - 1) R := by
          rwa [show μ - 2 + 1 = μ - 1 by omega]
        have h1 := extBdry_isAltExtArray hw hDY (by omega : (μ - 2) + 1 ≤ D) hR'
        rwa [show t - 1 + 1 = t by omega] at h1
      have hdR_ker : ∀ E, E ⊆ Y → E.card = μ - 2 →
          ∀ J, J ⊆ Y \ E → J.card = t + 1 → upOp (t + 1) (extBdry R E) J = 0 := by
        intro E hEY hEc J hJsub hJc
        have hdisj : Disjoint E J := disjoint_of_subset_right hJsub Finset.disjoint_sdiff
        have hJY : J ⊆ Y := hJsub.trans Finset.sdiff_subset
        rw [← extBdry_upOp (by omega)]
        have h1 : extBdry (fun E' => upOp t (R E')) E J = extBdry (extBdry G) E J := by
          unfold extBdry; refine sum_congr rfl fun z hz => congrArg (simpPosSign (F := F) E z • ·) ?_
          have hzE : z ∉ E := disjoint_right.mp hdisj hz
          exact (hGR (insert z E) (J.erase z) (Finset.insert_subset (hJY hz) hEY)
            ((erase_subset z J).trans hJY)
            (Finset.disjoint_insert_left.mpr ⟨notMem_erase z J, disjoint_of_subset_right (erase_subset z J) hdisj⟩)
            (by rw [card_insert_of_notMem hzE, hEc]; omega) (by rw [card_erase_of_mem hz, hJc]; omega)).symm
        rw [h1, extBdry_extBdry G hdisj]
      -- Helper: once we have `R' ∈ C(μ-1, t-1)` that is `∂`-closed and `upOp t (R' E) = extBdry G E`, finish!
      have hfinish_R' : ∀ R' : Finset X → Finset X → ExtPower D (e + 1) F,
          IsAltExtArray Y w (e + 1) (μ - 1) (t - 1) R' →
          (∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 2 → I.card = t → extBdry R' E I = 0) →
          (∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 1 → I.card = t → extBdry G E I = upOp t (R' E) I) →
          ∃ Z Q : Finset X → Finset X → ExtPower D (e + 1) F,
            IsAltExtArray Y w (e + 1) (μ + 1) (t - 2) Z ∧
            IsAltExtArray Y w (e + 1) μ (t - 2) Q ∧
            ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ → I.card = t - 1 →
              G E I = extBdry Z E I + upOp (t - 1) (Q E) I := by
        intro R' hR'_mem hR'_cl hR'_up
        obtain ⟨Q, hQ, hQ_rec⟩ := extBdry_exact_pos hw hDY (by omega : 1 ≤ μ - 1) (by omega)
          (by omega : (μ - 1) + (t - 1) ≤ D) R' hR'_mem
          (by simpa [show μ - 1 - 1 = μ - 2 by omega, show t - 1 + 1 = t by omega] using hR'_cl)
        refine hfinish Q (by simpa [show μ - 1 + 1 = μ by omega, show t - 1 - 1 = t - 2 by omega] using hQ)
          fun E I hEY hIY hdisj hEc hIc => ?_
        rw [hR'_up E I hEY hIY hdisj hEc hIc]
        simp only [upOp, show t ≠ 0 by omega, ↓reduceIte, incOp]
        exact sum_congr rfl fun B hB =>
          hQ_rec E B hEY ((mem_powersetCard.mp hB).1.trans hIY)
            (disjoint_of_subset_right (mem_powersetCard.mp hB).1 hdisj) hEc (mem_powersetCard.mp hB).2
      -- Apply `ker_upOp_submodule` on each fiber `E` (`|E| = μ - 2`) with `j = t + 1`!
      by_cases htp : t + 1 < p
      · refine hfinish_R' R hR (fun E I hEY hIY hdisj hEc hIc => ?_) hGR
        have hZE_c : 2 * (t + 1) - 1 ≤ (Y \ E).card := by
          rw [card_sdiff, Finset.inter_eq_left.mpr hEY, hEc]; omega
        have hker := ker_upOp_submodule (F := F) hp (Z := Y \ E) (j := t + 1) (by omega) hZE_c
          (extWedgeSubspace w E (e + 1)) (extBdry R E)
          (fun I' hI' hI'c => hdR_mem E I' hEY (hI'.trans Finset.sdiff_subset)
            (disjoint_of_subset_right hI' Finset.disjoint_sdiff) hEc hI'c)
          (hdR_ker E hEY hEc)
        exact hker.1 htp I (Finset.subset_sdiff.mpr ⟨hIY, hdisj.symm⟩) hIc
      · -- `p ≤ t + 1`: get `S ∈ C(μ - 2, t + 1 - p)` with `extBdry R E I = incOp (t + 1 - p) (S E) I`!
        have hpt1 : p ≤ t + 1 := by omega
        have hS_ex : ∀ E : {E : Finset X // E ⊆ Y ∧ E.card = μ - 2},
            ∃ sE : Finset X → ExtPower D (e + 1) F,
              (∀ I, I ⊆ Y \ E.1 → I.card = t + 1 - p → sE I ∈ extWedgeSubspace w E.1 (e + 1)) ∧
              (∀ I, I ⊆ Y \ E.1 → I.card = t → extBdry R E.1 I = incOp (t + 1 - p) sE I) := by
          intro E
          have hZE_c : 2 * (t + 1) - 1 ≤ (Y \ E.1).card := by
            rw [card_sdiff, Finset.inter_eq_left.mpr E.2.1, E.2.2]; omega
          exact (ker_upOp_submodule (F := F) hp (Z := Y \ E.1) (j := t + 1) (by omega) hZE_c
            (extWedgeSubspace w E.1 (e + 1)) (extBdry R E.1)
            (fun I' hI' hI'c => hdR_mem E.1 I' E.2.1 (hI'.trans Finset.sdiff_subset)
              (disjoint_of_subset_right hI' Finset.disjoint_sdiff) E.2.2 hI'c)
            (hdR_ker E.1 E.2.1 E.2.2)).2 hpt1
        choose sE hsE_mem hsE_rec using hS_ex
        let S : Finset X → Finset X → ExtPower D (e + 1) F := fun E I =>
          if h : E ⊆ Y ∧ E.card = μ - 2 then sE ⟨E, h⟩ I else 0
        have hS_alt : IsAltExtArray Y w (e + 1) (μ - 2) (t + 1 - p) S := fun E I hEY hIY hdisj hEc hIc => by
          simp only [S, hEY, hEc, and_self, ↓reduceDIte]
          exact hsE_mem ⟨E, hEY, hEc⟩ I (Finset.subset_sdiff.mpr ⟨hIY, hdisj.symm⟩) hIc
        have hS_rec : ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 2 → I.card = t →
            extBdry R E I = incOp (t + 1 - p) (S E) I := by
          intro E I hEY hIY hdisj hEc hIc
          rw [hsE_rec ⟨E, hEY, hEc⟩ I (Finset.subset_sdiff.mpr ⟨hIY, hdisj.symm⟩) hIc]
          unfold incOp; refine sum_congr rfl fun B _ => by simp [S, hEY, hEc]
        -- Helper: once we have `W ∈ C(μ - 1, t - p)` with `extBdry R = incOp (t + 1 - p) (extBdry W)`, finish!
        have hfinish_W : p ≤ t → ∀ W : Finset X → Finset X → ExtPower D (e + 1) F,
            IsAltExtArray Y w (e + 1) (μ - 1) (t - p) W →
            (∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 2 → I.card = t →
              extBdry R E I = incOp (t + 1 - p) (extBdry W E) I) →
            ∃ Z Q : Finset X → Finset X → ExtPower D (e + 1) F,
              IsAltExtArray Y w (e + 1) (μ + 1) (t - 2) Z ∧
              IsAltExtArray Y w (e + 1) μ (t - 2) Q ∧
              ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ → I.card = t - 1 →
                G E I = extBdry Z E I + upOp (t - 1) (Q E) I := by
          intro hpt W hW hRW
          let R' : Finset X → Finset X → ExtPower D (e + 1) F := fun E I => R E I - incOp (t - p) (W E) I
          refine hfinish_R' R' (isAltExtArray_sub hR (isAltExtArray_incOp hW)) ?_ ?_
          · intro E I hEY hIY hdisj hEc hIc
            have hsub : extBdry R' E I = extBdry R E I - extBdry (fun E' => incOp (t - p) (W E')) E I := by
              simp [extBdry, R', smul_sub, Finset.sum_sub_distrib]
            rw [hsub, extBdry_incOp, show t - p + 1 = t + 1 - p by omega,
              hRW E I hEY hIY hdisj hEc hIc, sub_self]
          · intro E I hEY hIY hdisj hEc hIc
            have hsub : upOp t (R' E) I = upOp t (R E) I - upOp t (incOp (t - p) (W E)) I := by
              simp only [upOp, show t ≠ 0 by omega, ↓reduceIte, incOp, R', Finset.sum_sub_distrib]
            have h0 : upOp t (incOp (t - p) (W E)) I = 0 := by
              simpa [show (t - 1) + 1 = t by omega] using
                upOp_incOp_char_eq_zero (F := F) hp (a := t - 1) (by omega) (W E) (by omega : I.card = (t - 1) + 1)
            rw [hsub, h0, sub_zero]
            exact hGR E I hEY hIY hdisj hEc hIc
        -- Split `μ = 2` vs `μ ≥ 3`!
        by_cases hμ_eq2 : μ = 2
        · subst hμ_eq2
          have hS_inc : ∀ J, J ⊆ Y → J.card = (t + 1 - p) + p - 1 →
              incOp (t + 1 - p) (S ∅) J ∈ extSupport w J := by
            intro J hJY hJc
            have hJc' : J.card = t := by omega
            rw [← hS_rec ∅ J (empty_subset Y) hJY (Finset.disjoint_empty_left J) rfl hJc']
            exact extBdry_empty_mem_extSupport hR hJY (by omega)
          obtain ⟨q, hq⟩ := support_repair_incOp_arc (F := F) hp Y.card rfl hDY
            (by omega : 2 * (t + 1 - p) + p + e ≤ D) hw (S ∅) hS_inc
          let S' : Finset X → ExtPower D (e + 1) F := fun I => S ∅ I - upOp (t + 1 - p) q I
          have hS'_inc : ∀ J, J ⊆ Y → J.card = t → extBdry R ∅ J = incOp (t + 1 - p) S' J := by
            intro J hJY hJc
            have hsub : incOp (t + 1 - p) S' J =
                incOp (t + 1 - p) (S ∅) J - incOp (t + 1 - p) (upOp (t + 1 - p) q) J := by
              simp [incOp, S', Finset.sum_sub_distrib]
            rw [hsub, incOp_upOp_char_eq_zero (F := F) hp q (by omega : J.card = (t + 1 - p) + p - 1),
              sub_zero, ← hS_rec ∅ J (empty_subset Y) hJY (Finset.disjoint_empty_left J) rfl hJc]
          by_cases htp_eq : t = p - 1
          · -- `t + 1 - p = 0`: `S' ∅ ∈ extSupport w ∅ = ⊥`, so `S' ∅ = 0`, hence `extBdry R = 0`!
            refine hfinish_R' R hR (fun E I hEY hIY hdisj hEc hIc => ?_) hGR
            have hE0 := card_eq_zero.mp hEc; subst hE0
            have h0 : S' ∅ = 0 := by
              have hm := hq ∅ (empty_subset Y) (by omega)
              have hbot : extSupport (e := e) w ∅ = ⊥ := by unfold extSupport; simp
              rw [hbot, Submodule.mem_bot] at hm; exact hm
            rw [hS'_inc I hIY hIc, show t + 1 - p = 0 by omega, incOp_zero, h0]
          · obtain ⟨W, hW, hW_rec⟩ := extBdry_exact_at_zero hw hDY (by omega : 1 ≤ t + 1 - p)
              (by omega : t + 1 - p ≤ D) S' hq
            refine hfinish_W (by omega) W (by simpa [show t + 1 - p - 1 = t - p by omega] using hW)
              fun E I hEY hIY hdisj hEc hIc => ?_
            have hE0 := card_eq_zero.mp hEc; subst hE0
            rw [hS'_inc I hIY hIc]
            unfold incOp; refine sum_congr rfl fun B hB =>
              hW_rec B ((mem_powersetCard.mp hB).1.trans hIY) (mem_powersetCard.mp hB).2
        · -- Case `μ ≥ 3`: apply `ker_incOp_char_submodule` to `extBdry S ∈ C(μ - 3, t + 2 - p)`!
          have hμ3 : 3 ≤ μ := by omega
          have hdS_mem : IsAltExtArray Y w (e + 1) (μ - 3) (t + 2 - p) (extBdry S) := by
            have hS' : IsAltExtArray Y w (e + 1) ((μ - 3) + 1) (t + 1 - p) S := by
              rwa [show μ - 3 + 1 = μ - 2 by omega]
            have h1 := extBdry_isAltExtArray hw hDY (by omega : (μ - 3) + 1 ≤ D) hS'
            rwa [show t + 1 - p + 1 = t + 2 - p by omega] at h1
          have hdS_ker : ∀ E, E ⊆ Y → E.card = μ - 3 →
              ∀ J, J ⊆ Y \ E → J.card = (t + 2 - p) + p - 1 → incOp (t + 2 - p) (extBdry S E) J = 0 := by
            intro E hEY hEc J hJsub hJc
            have hdisj : Disjoint E J := disjoint_of_subset_right hJsub Finset.disjoint_sdiff
            have hJY : J ⊆ Y := hJsub.trans Finset.sdiff_subset
            have hJc' : J.card = t + 1 := by omega
            rw [show t + 2 - p = (t + 1 - p) + 1 by omega, ← extBdry_incOp]
            have h1 : extBdry (fun E' => incOp (t + 1 - p) (S E')) E J = extBdry (extBdry R) E J := by
              unfold extBdry; refine sum_congr rfl fun z hz => congrArg (simpPosSign (F := F) E z • ·) ?_
              have hzE : z ∉ E := disjoint_right.mp hdisj hz
              exact (hS_rec (insert z E) (J.erase z) (Finset.insert_subset (hJY hz) hEY)
                ((erase_subset z J).trans hJY)
                (Finset.disjoint_insert_left.mpr ⟨notMem_erase z J, disjoint_of_subset_right (erase_subset z J) hdisj⟩)
                (by rw [card_insert_of_notMem hzE, hEc]; omega) (by rw [card_erase_of_mem hz, hJc']; omega)).symm
            rw [h1, extBdry_extBdry R hdisj]
          have hT_ex : ∀ E : {E : Finset X // E ⊆ Y ∧ E.card = μ - 3},
              ∃ tE : Finset X → ExtPower D (e + 1) F,
                (∀ I, I ⊆ Y \ E.1 → I.card = t + 1 - p → tE I ∈ extWedgeSubspace w E.1 (e + 1)) ∧
                (∀ I, I ⊆ Y \ E.1 → I.card = t + 2 - p → extBdry S E.1 I = upOp (t + 2 - p) tE I) := by
            intro E
            have hZE_c : 2 * (t + 2 - p) + p - 1 ≤ (Y \ E.1).card := by
              rw [card_sdiff, Finset.inter_eq_left.mpr E.2.1, E.2.2]; omega
            simpa [show t + 2 - p - 1 = t + 1 - p by omega] using
              ker_incOp_char_submodule (F := F) hp (Z := Y \ E.1) (a := t + 2 - p) hZE_c
                (extWedgeSubspace w E.1 (e + 1)) (extBdry S E.1)
                (fun I' hI' hI'c => hdS_mem E.1 I' E.2.1 (hI'.trans Finset.sdiff_subset)
                  (disjoint_of_subset_right hI' Finset.disjoint_sdiff) E.2.2 hI'c)
                (hdS_ker E.1 E.2.1 E.2.2)
          choose tE htE_mem htE_rec using hT_ex
          let T : Finset X → Finset X → ExtPower D (e + 1) F := fun E I =>
            if h : E ⊆ Y ∧ E.card = μ - 3 then tE ⟨E, h⟩ I else 0
          have hT_alt : IsAltExtArray Y w (e + 1) (μ - 3) (t + 1 - p) T := fun E I hEY hIY hdisj hEc hIc => by
            simp only [T, hEY, hEc, and_self, ↓reduceDIte]
            exact htE_mem ⟨E, hEY, hEc⟩ I (Finset.subset_sdiff.mpr ⟨hIY, hdisj.symm⟩) hIc
          have hST : ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 3 → I.card = t + 2 - p →
              extBdry S E I = upOp (t + 2 - p) (T E) I := by
            intro E I hEY hIY hdisj hEc hIc
            rw [htE_rec ⟨E, hEY, hEc⟩ I (Finset.subset_sdiff.mpr ⟨hIY, hdisj.symm⟩) hIc]
            simp only [upOp, show t + 2 - p ≠ 0 by omega, ↓reduceIte, incOp]
            exact sum_congr rfl fun B _ => by simp [T, hEY, hEc]
          -- Split `t = p - 1` vs `p ≤ t`!
          by_cases htp_eq : t = p - 1
          · -- `t = p - 1`: `T E ∅ = 0` by `eq_zero_of_mem_extWedgeSubspace_all_insert`, so `S = 0` and `extBdry R = 0`!
            refine hfinish_R' R hR (fun E I hEY hIY hdisj hEc hIc => ?_) hGR
            rw [hS_rec E I hEY hIY hdisj hEc hIc, show t + 1 - p = 0 by omega, incOp_zero]
            -- Pick `z ∈ E` (since `|E| = μ - 2 ≥ 1`) and let `E' := E.erase z` (`|E'| = μ - 3`)!
            obtain ⟨z, hzE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
            let E' := E.erase z
            have hE'Y : E' ⊆ Y := (erase_subset z E).trans hEY
            have hE'c : E'.card = μ - 3 := by rw [card_erase_of_mem hzE, hEc]; omega
            have hT0 : T E' ∅ = 0 := by
              refine eq_zero_of_mem_extWedgeSubspace_all_insert hw hDY (by omega : e + 1 < D)
                hE'Y (by omega : E'.card < D) fun z' hz' => ?_
              have hz'Y : z' ∈ Y := (mem_sdiff.mp hz').1
              have hz'E' : z' ∉ E' := (mem_sdiff.mp hz').2
              have h1 := hST E' {z'} hE'Y (Finset.singleton_subset_iff.mpr hz'Y)
                (Finset.disjoint_singleton_right.mpr hz'E') hE'c (by rw [Finset.card_singleton]; omega)
              have hup1 : upOp (t + 2 - p) (T E') {z'} = T E' ∅ := by
                rw [show t + 2 - p = 1 by omega]; simp [upOp, incOp]
              rw [hup1] at h1
              rw [← h1]; unfold extBdry; rw [Finset.sum_singleton, Finset.erase_singleton]
              exact Submodule.smul_mem _ _ (hS_alt (insert z' E') ∅ (Finset.insert_subset hz'Y hE'Y)
                (empty_subset Y) (Finset.disjoint_empty_right _)
                (by rw [card_insert_of_notMem hz'E', hE'c]; omega) (by rw [card_empty]; omega))
            have h1 := hST E' {z} hE'Y (Finset.singleton_subset_iff.mpr (hEY hzE))
              (Finset.disjoint_singleton_right.mpr (notMem_erase z E)) hE'c (by rw [Finset.card_singleton]; omega)
            have hup1 : upOp (t + 2 - p) (T E') {z} = T E' ∅ := by
              rw [show t + 2 - p = 1 by omega]; simp [upOp, incOp]
            rw [hup1, hT0] at h1
            unfold extBdry at h1; rw [Finset.sum_singleton, Finset.erase_singleton, insert_erase hzE] at h1
            have hs_ne : simpPosSign (F := F) E' z ≠ 0 := by
              unfold simpPosSign; exact pow_ne_zero _ (by norm_num)
            exact (smul_eq_zero.mp h1).resolve_left hs_ne
          · -- `p ≤ t`: apply IH of Lemma 3.2 at `(μ - 2, t + 2 - p)`!
            have hpt : p ≤ t := by omega
            let t' := t + 2 - p
            have hμ'_lt : μ - 2 < μ := by omega
            have hbound' : 2 * t' + e ≤ D + (μ - 2 - 1) * (p - 2) := by
              have : (μ - 1) * (p - 2) = (μ - 2 - 1) * (p - 2) + 2 * (p - 2) := by
                rw [← add_mul]; congr 1; omega
              omega
            obtain ⟨W, V, hW, hV, hSV⟩ := ih (μ - 2) hμ'_lt (by omega) (by omega) t'
              (by omega) (by omega) hbound' (by omega) S T
              (by simpa [t', show t' - 1 = t + 1 - p by omega] using hS_alt)
              (by simpa [t', show μ - 2 - 1 = μ - 3 by omega, show t' - 1 = t + 1 - p by omega] using hT_alt)
              (by simpa [t', show μ - 2 - 1 = μ - 3 by omega] using hST)
            refine hfinish_W (by omega) W (by simpa [t', show μ - 2 + 1 = μ - 1 by omega, show t' - 2 = t - p by omega] using hW)
              fun E I hEY hIY hdisj hEc hIc => ?_
            rw [hS_rec E I hEY hIY hdisj hEc hIc]
            have hsum_eq : incOp (t + 1 - p) (S E) I =
                incOp (t + 1 - p) (extBdry W E) I + incOp (t + 1 - p) (upOp (t + 1 - p) (V E)) I := by
              unfold incOp; rw [← sum_add_distrib]
              refine sum_congr rfl fun B hB => ?_
              have h1 := hSV E B hEY ((mem_powersetCard.mp hB).1.trans hIY)
                (disjoint_of_subset_right (mem_powersetCard.mp hB).1 hdisj) hEc
                (by simpa [t', show t' - 1 = t + 1 - p by omega] using (mem_powersetCard.mp hB).2)
              simpa [t', show t' - 1 = t + 1 - p by omega] using h1
            rw [hsum_eq, incOp_upOp_char_eq_zero (F := F) hp (V E) (by omega : I.card = (t + 1 - p) + p - 1), add_zero]

end ExteriorLifting


/-! ### Part 3: Submodule-Valued Matching Decomposition & Arc-Level Lemma 2.6 -/

section MatchingDecomp

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- **Submodule-valued Proposition 2.2**:
    If `f : Finset X → M` takes values in a finite-dimensional submodule `V₀ ≤ M` on `t`-subsets
    of `Z` (`2 * t ≤ Z.card`) and satisfies `matchingDiff P f = 0` for every presented `t`-matching `P`
    in `Z`, then `f = ∑ i : Fin t, incOp i.1 (g i)` on `t`-subsets of `Z`, where each `g i` takes
    values in `V₀`. -/
theorem inMatchingKernel_decomp_submodule {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {Z : Finset X} {t : ℕ} (hZ : 2 * t ≤ Z.card)
    (V₀ : Submodule F M) (f : Finset X → M)
    (hfV : ∀ A, A ⊆ Z → A.card = t → f A ∈ V₀)
    (hfL : ∀ P : Fin t → X × X, IsPresentedMatching P → matchingSupport P ⊆ Z → matchingDiff P f = 0) :
    ∃ g : Fin t → (Finset X → M),
      (∀ (i : Fin t) (S : Finset X), S ⊆ Z → S.card = i.1 → g i S ∈ V₀) ∧
      (∀ A, A ⊆ Z → A.card = t → f A = ∑ i : Fin t, incOp i.1 (g i) A) := by
  let N := Z.card
  let fZ := Z.orderEmbOfFin (rfl : Z.card = N)
  let B := Module.finBasis F V₀
  classical
  let coord : Fin (Module.finrank F V₀) → Finset X → F := fun ι S =>
    if h : S ⊆ Z ∧ S.card = t then B.repr ⟨f S, hfV S h.1 h.2⟩ ι else 0
  have hf_rec : ∀ A, A ⊆ Z → A.card = t → f A = ∑ ι, coord ι A • (B ι : M) := by
    intro A hAZ hAc
    have hval := congrArg (Subtype.val : V₀ → M) (B.sum_repr ⟨f A, hfV A hAZ hAc⟩)
    simp only [Submodule.coe_sum] at hval
    rw [← hval]; exact sum_congr rfl fun ι _ => by simp [coord, hAZ, hAc]
  have hpre : ∀ A : Finset X, A ⊆ Z → (univ.filter fun i : Fin N => fZ i ∈ A).image fZ = A := by
    intro A hAZ; ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
    have hmem : x ∈ (Z : Set X) := hAZ hx
    rw [← range_orderEmbOfFin Z (rfl : Z.card = N)] at hmem; obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hx, rfl⟩
  let Bbal := ballotBasis N t (by omega) F
  have hcoord_top0 : ∀ (ι : Fin (Module.finrank F V₀)) (I : BallotIdx N t),
      I.1.card = t → Bbal.repr (fun A => coord ι (A.1.image fZ)) I = 0 := by
    intro ι
    rw [← inMatchingKernel_iff_ballot_top_zero hZ]
    intro P hP
    let P' : Fin t → X × X := fun i => (fZ (P i).1, fZ (P i).2)
    have hP' : IsPresentedMatching P' := fun {a b} hab => hP <| fZ.injective <| by
      cases ha : a.2 <;> cases hb : b.2 <;> simp [P', ha, hb] at hab ⊢ <;> exact hab
    have hP'sub : matchingSupport P' ⊆ Z := by
      intro x hx; obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hx
      cases b <;> exact orderEmbOfFin_mem Z rfl _
    have h0 : matchingDiff P' f = 0 := hfL P' hP' hP'sub
    have htr : ∀ ε : Fin t → Bool, transversal P' ε = (transversal P ε).image fZ := fun ε => by
      ext x; simp only [transversal, mem_image, mem_univ, true_and]
      exact ⟨by rintro ⟨i, rfl⟩; exact ⟨if ε i then (P i).2 else (P i).1, ⟨i, rfl⟩, by cases h : ε i <;> simp [P']⟩,
        by rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by cases h : ε i <;> simp [P']⟩⟩
    have hmd_exp : matchingDiff P' f = ∑ ι', matchingDiff P (extendZero (fun A : {S : Finset (Fin N) // S.card = t} => coord ι' (A.1.image fZ))) • (B ι' : M) := by
      unfold matchingDiff
      have h1 : ∀ ε : Fin t → Bool,
          matchingSign ε • f (transversal P' ε) =
          ∑ ι', (matchingSign ε • extendZero (fun A : {S : Finset (Fin N) // S.card = t} => coord ι' (A.1.image fZ)) (transversal P ε)) • (B ι' : M) := by
        intro ε
        have htrZ : transversal P' ε ⊆ Z := (transversal_subset_support P' ε).trans hP'sub
        have htrc : (transversal P' ε).card = t := transversal_card hP' ε
        rw [hf_rec _ htrZ htrc, smul_sum]
        refine sum_congr rfl fun ι' _ => ?_
        rw [extendZero, dif_pos (transversal_card hP ε), ← htr ε, ← smul_assoc]
      rw [sum_congr rfl (fun ε _ => h1 ε), sum_comm]
      exact sum_congr rfl fun ι' _ => by rw [← Finset.sum_smul]
    rw [hmd_exp] at h0
    have hli : LinearIndependent F (fun ι' => (B ι' : M)) :=
      B.linearIndependent.map' V₀.subtype V₀.ker_subtype
    exact (Fintype.linearIndependent_iff.mp hli _ h0) ι
  -- Build `g i S` from the ballot coefficients of `coord ι`!
  let g : Fin t → (Finset X → M) := fun i S =>
    if hSZ : S ⊆ Z then
      let I0 := univ.filter fun k : Fin N => fZ k ∈ S
      if hI : IsBallot I0 ∧ I0.card ≤ min t (N - t) then
        if I0.card = i.1 then
          ∑ ι, Bbal.repr (fun A => coord ι (A.1.image fZ)) ⟨I0, hI⟩ • (B ι : M)
        else 0
      else 0
    else 0
  refine ⟨g, fun i S hSZ _ => by
    dsimp only [g]; split_ifs
    · exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (B ι).2
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _,
    fun A hAZ hAc => ?_⟩
  rw [hf_rec A hAZ hAc]
  let A0 := univ.filter fun k : Fin N => fZ k ∈ A
  have hA0_img : A0.image fZ = A := hpre A hAZ
  have hA0_c : A0.card = t := by rw [← card_image_of_injective _ fZ.injective, hA0_img, hAc]
  -- Expand each `coord ι A` in `Bbal` and swap sums!
  let c_fun : Fin (Module.finrank F V₀) → Fin t → Finset X → F := fun ι i S =>
    if hSZ : S ⊆ Z then
      let I0 := univ.filter fun k : Fin N => fZ k ∈ S
      if hI : IsBallot I0 ∧ I0.card ≤ min t (N - t) then
        if I0.card = i.1 then Bbal.repr (fun A' => coord ι (A'.1.image fZ)) ⟨I0, hI⟩ else 0
      else 0
    else 0
  have hcoord_eq : ∀ ι, coord ι A = ∑ i : Fin t, ∑ S ∈ A.powersetCard i.1, c_fun ι i S := by
    intro ι
    have hexp : (fun A' : {S : Finset (Fin N) // S.card = t} => coord ι (A'.1.image fZ)) =
        ∑ I : BallotIdx N t, Bbal.repr (fun A' => coord ι (A'.1.image fZ)) I • ballotVec I := by
      simpa [Bbal, ballotBasis] using (Bbal.sum_repr _).symm
    have hA := congrFun hexp ⟨A0, hA0_c⟩
    dsimp only at hA; rw [hA0_img] at hA; rw [hA]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hL : (∑ I : BallotIdx N t, Bbal.repr (fun A' => coord ι (A'.1.image fZ)) I * ballotVec I ⟨A0, hA0_c⟩) =
        ∑ I ∈ univ.filter (fun I : BallotIdx N t => I.1.card < t ∧ I.1 ⊆ A0),
          Bbal.repr (fun A' => coord ι (A'.1.image fZ)) I := by
      rw [sum_filter]; refine sum_congr rfl fun I _ => ?_
      by_cases hlt : I.1.card < t
      · by_cases hsub : I.1 ⊆ A0 <;> simp [ballotVec, hlt, hsub]
      · simp [hlt, hcoord_top0 ι I (by have := I.2.2; omega)]
    have hR : (∑ i : Fin t, ∑ S ∈ A.powersetCard i.1, c_fun ι i S) =
        ∑ p ∈ ((univ : Finset (Fin t)).sigma (fun i => A.powersetCard i.1)).filter
          (fun p => IsBallot (univ.filter fun k : Fin N => fZ k ∈ p.2) ∧
            (univ.filter fun k : Fin N => fZ k ∈ p.2).card ≤ min t (N - t)),
          c_fun ι p.1 p.2 := by
      conv_rhs => rw [sum_filter, Finset.sum_sigma]
      exact sum_congr rfl fun i _ => sum_congr rfl fun S hS => by
        have hSZ : S ⊆ Z := (mem_powersetCard.mp hS).1.trans hAZ
        dsimp only [c_fun]; rw [dif_pos hSZ]; split_ifs <;> rfl
    rw [hL, hR]
    refine sum_bij (fun I hI => ⟨⟨I.1.card, (mem_filter.mp hI).2.1⟩, I.1.image fZ⟩)
      (fun I hI => by
        obtain ⟨hlt, hIA0⟩ := (mem_filter.mp hI).2
        have hflt : univ.filter (fun k : Fin N => fZ k ∈ I.1.image fZ) = I.1 := by ext k; simp
        rw [mem_filter, mem_sigma, mem_powersetCard]
        exact ⟨⟨mem_univ _, (by rw [← hA0_img]; exact image_subset_image hIA0),
          card_image_of_injective _ fZ.injective⟩, by rw [hflt]; exact I.2⟩)
      (fun I₁ _ I₂ _ h => Subtype.ext (image_injective fZ.injective (by simpa using congrArg Sigma.snd h)))
      (fun p hp => by
        rw [mem_filter, mem_sigma, mem_powersetCard] at hp
        obtain ⟨⟨_, hSA, hSc⟩, hball, hle⟩ := hp
        let I0 := univ.filter fun k : Fin N => fZ k ∈ p.2
        have hI0_img : I0.image fZ = p.2 := hpre p.2 (hSA.trans hAZ)
        have hI0_c : I0.card = p.1.1 := by rw [← card_image_of_injective _ fZ.injective, hI0_img, hSc]
        refine ⟨⟨I0, hball, hle⟩, ?_, ?_⟩
        · rw [mem_filter]
          exact ⟨mem_univ _, by rw [hI0_c]; exact p.1.2, fun k hk => by
            simp only [A0, I0, mem_filter, mem_univ, true_and] at hk ⊢; exact hSA hk⟩
        · refine Sigma.ext (Fin.ext ?_) (heq_of_eq hI0_img)
          exact hI0_c)
      (fun I hI => by
        have hflt : univ.filter (fun k : Fin N => fZ k ∈ I.1.image fZ) = I.1 := by ext k; simp
        have hSZ : I.1.image fZ ⊆ Z := fun _ hx => by
          obtain ⟨k, _, rfl⟩ := mem_image.mp hx; exact orderEmbOfFin_mem Z rfl k
        dsimp only [c_fun]
        have hI2 : IsBallot (univ.filter fun k : Fin N => fZ k ∈ I.1.image fZ) ∧
            (univ.filter fun k : Fin N => fZ k ∈ I.1.image fZ).card ≤ min t (N - t) := by
          rw [hflt]; exact I.2
        rw [dif_pos hSZ, dif_pos hI2, if_pos (by rw [hflt])]
        congr 1; exact Subtype.ext hflt.symm)
  have hg_exp : ∀ (i : Fin t) (S : Finset X), g i S = ∑ ι, c_fun ι i S • (B ι : M) := by
    intro i S; dsimp only [g, c_fun]; split_ifs <;> simp
  simp_rw [hcoord_eq, Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold incOp
  simp_rw [hg_exp]
  rw [sum_comm]


private lemma sum_incOp_shift_insert {H : Type*} [AddCommGroup H] {t : ℕ} (ht : 1 ≤ t)
    (x : X) (u : Fin (t - 1) → Finset X → H) {I : Finset X} (hxI : x ∉ I) :
    (∑ j : Fin t, incOp j.1
        (fun S => if h : x ∈ S ∧ 1 ≤ j.1 then u ⟨j.1 - 1, by omega⟩ (S.erase x) else 0) (insert x I)) =
      ∑ j' : Fin (t - 1), incOp j'.1 (u j') I := by
  have hflt : (∑ j : Fin t, incOp j.1
      (fun S => if h : x ∈ S ∧ 1 ≤ j.1 then u ⟨j.1 - 1, by omega⟩ (S.erase x) else 0) (insert x I)) =
      ∑ j ∈ univ.filter (fun j : Fin t => 1 ≤ j.1), incOp j.1
        (fun S => if h : x ∈ S ∧ 1 ≤ j.1 then u ⟨j.1 - 1, by omega⟩ (S.erase x) else 0) (insert x I) := by
    symm; refine sum_subset (subset_univ _) fun j _ hnot => ?_
    have hj0 : j.1 = 0 := by simp only [mem_filter, mem_univ, true_and, not_le] at hnot; omega
    simp [incOp, hj0]
  rw [hflt]
  refine sum_bij (fun j hj => ⟨j.1 - 1, by have := (mem_filter.mp hj).2; have := j.2; omega⟩)
    (fun _ _ => mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
      have h1 := (mem_filter.mp hj₁).2; have h2 := (mem_filter.mp hj₂).2
      have h3 := congrArg Fin.val h; dsimp only at h3; omega))
    (fun j' _ => ⟨⟨j'.1 + 1, by have := j'.2; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩)
    (fun j hj => by
      have hj1 : 1 ≤ j.1 := (mem_filter.mp hj).2
      rw [incOp_insert_split hj1 _ hxI]
      have hz : incOp j.1
          (fun S => if h : x ∈ S ∧ 1 ≤ j.1 then u ⟨j.1 - 1, by omega⟩ (S.erase x) else 0) I = 0 := by
        unfold incOp; refine sum_eq_zero fun B hB => ?_
        have hxB : x ∉ B := fun h => hxI ((mem_powersetCard.mp hB).1 h)
        simp [hxB]
      rw [hz, zero_add]; unfold incOp
      refine sum_congr rfl fun B hB => ?_
      have hxB : x ∉ B := fun h => hxI ((mem_powersetCard.mp hB).1 h)
      simp [hj1, erase_insert hxB])

/-- Base case `|Y| = D` of Lemma 2.6: transports `supported_lower_decomp_stdBasis` via `arcCols`. -/
private lemma supported_lower_decomp_basis {D e t : ℕ} (hD : 2 * t + e ≤ D)
    {Y : Finset X} (hY : Y.card = D) {w : X → (Fin D → F)} (hw : IsArcOn Y w)
    (f : Finset X → ExtPower D (e + 1) F)
    (hf_supp : ∀ A, A ⊆ Y → A.card = t → f A ∈ extSupport w A)
    (hf_ker : ∀ P : Fin t → X × X, IsPresentedMatching P → matchingSupport P ⊆ Y → matchingDiff P f = 0) :
    ∃ g : Fin t → (Finset X → ExtPower D (e + 1) F),
      (∀ (j : Fin t) (B : Finset X), B ⊆ Y → B.card = j.1 → g j B ∈ extSupport w B) ∧
      (∀ A, A ⊆ Y → A.card = t → f A = ∑ j : Fin t, incOp j.1 (g j) A) := by
  let A := arcCols w Y hY
  have hdet : IsUnit A.det := hw Y hY Subset.rfl
  let fY := Y.orderEmbOfFin hY
  let f₀ : Finset (Fin D) → ExtPower D (e + 1) F := fun S => extMap A⁻¹ (f (S.image fY))
  have hf₀_supp : ∀ S : Finset (Fin D), S.card = t → f₀ S ∈ extSupport (stdBasis D F) S := fun S hS =>
    (extSupport_arcCols_iff w Y hY hdet S _).mp
      (hf_supp _ (fun _ hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact orderEmbOfFin_mem Y hY i)
        (by rw [card_image_of_injective _ fY.injective, hS]))
  have hf₀_ker : InMatchingKernel t f₀ := fun P hP => by
    let P' : Fin t → X × X := fun i => (fY (P i).1, fY (P i).2)
    have hP' : IsPresentedMatching P' := fun {a b} hab => hP <| fY.injective <| by
      cases ha : a.2 <;> cases hb : b.2 <;> simp [P', ha, hb] at hab ⊢ <;> exact hab
    have hP'sub : matchingSupport P' ⊆ Y := fun _ hx => by
      obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hx; cases b <;> exact orderEmbOfFin_mem Y hY _
    have h0 : extMap A⁻¹ (matchingDiff P' f) = 0 := by rw [hf_ker P' hP' hP'sub, map_zero]
    rw [← h0]; unfold matchingDiff; rw [map_sum]
    refine sum_congr rfl fun ε _ => ?_
    rw [map_zsmul]; congr 1
    have htr : transversal P' ε = (transversal P ε).image fY := by
      ext x; simp only [transversal, mem_image, mem_univ, true_and]
      exact ⟨by rintro ⟨i, rfl⟩; exact ⟨if ε i then (P i).2 else (P i).1, ⟨i, rfl⟩, by cases h : ε i <;> simp [P']⟩,
        by rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by cases h : ε i <;> simp [P']⟩⟩
    simp [f₀, htr]
  obtain ⟨g₀, hg₀_supp, hg₀_rec⟩ := supported_lower_decomp_stdBasis (F := F) hD f₀ hf₀_supp hf₀_ker
  have hpre : ∀ S : Finset X, S ⊆ Y → (univ.filter fun i : Fin D => fY i ∈ S).image fY = S := by
    intro S hSY; ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ?_⟩
    have hmem : x ∈ (Y : Set X) := hSY hx
    rw [← range_orderEmbOfFin Y hY] at hmem; obtain ⟨i, rfl⟩ := hmem; exact ⟨i, hx, rfl⟩
  let g : Fin t → (Finset X → ExtPower D (e + 1) F) := fun j S =>
    extMap A (g₀ j (univ.filter fun i : Fin D => fY i ∈ S))
  refine ⟨g, fun j B hBY hBc => ?_, fun S hSY hSc => ?_⟩
  · let B₀ := univ.filter fun i : Fin D => fY i ∈ B
    have hB₀_img : B₀.image fY = B := hpre B hBY
    have hB₀_c : B₀.card = j.1 := by rw [← card_image_of_injective _ fY.injective, hB₀_img, hBc]
    rw [← hB₀_img, extSupport_arcCols_iff w Y hY hdet]
    dsimp only [g]
    have hflt : univ.filter (fun i : Fin D => fY i ∈ B₀.image fY) = B₀ := by ext i; simp
    rw [hflt]
    have hmap := congrArg (fun fn => fn (g₀ j B₀)) (extMap_mul A⁻¹ A)
    rw [Matrix.nonsing_inv_mul A hdet, extMap_one] at hmap
    rw [← LinearMap.comp_apply, ← hmap, LinearMap.id_apply]
    exact hg₀_supp j B₀ hB₀_c
  · let S₀ := univ.filter fun i : Fin D => fY i ∈ S
    have hS₀_img : S₀.image fY = S := hpre S hSY
    have hS₀_c : S₀.card = t := by rw [← card_image_of_injective _ fY.injective, hS₀_img, hSc]
    have hrec := congrArg (extMap A) (hg₀_rec S₀ hS₀_c)
    have hmap : extMap A (f₀ S₀) = f S := by
      dsimp only [f₀]; rw [hS₀_img]
      have := congrArg (fun fn => fn (f S)) (extMap_mul A A⁻¹)
      rw [Matrix.mul_nonsing_inv A hdet, extMap_one] at this; exact this.symm
    rw [hmap, map_sum] at hrec; rw [hrec]
    refine sum_congr rfl fun j _ => ?_
    rw [incOp_map_linear]; unfold incOp
    refine sum_bij (fun B _ => B.image fY)
      (fun B hB => by
        obtain ⟨hBS, hBc⟩ := mem_powersetCard.mp hB
        exact mem_powersetCard.mpr ⟨(image_subset_image hBS).trans (by rw [hS₀_img]),
          by rw [card_image_of_injective _ fY.injective, hBc]⟩)
      (fun _ _ _ _ h => image_injective fY.injective h)
      (fun B' hB' => by
        obtain ⟨hB'S, hB'c⟩ := mem_powersetCard.mp hB'
        refine ⟨univ.filter fun i : Fin D => fY i ∈ B', mem_powersetCard.mpr ⟨fun i hi => by
          simp only [S₀, mem_filter, mem_univ, true_and] at hi ⊢; exact hB'S hi, ?_⟩, hpre B' (hB'S.trans hSY)⟩
        rw [← card_image_of_injective _ fY.injective, hpre B' (hB'S.trans hSY), hB'c])
      (fun B _ => by dsimp only [g]; have hflt : univ.filter (fun i : Fin D => fY i ∈ B.image fY) = B := by ext i; simp
                     rw [hflt])

/-- **Arc-Level Lemma 2.6 (Supported Lower-Inclusion Decomposition)**:
    Holds for ANY arc `w` on `Y ⊆ X` in `F^D` with `D ≤ |Y|` and `2 * t + e ≤ D`. -/
theorem supported_lower_decomp_arc {e : ℕ} :
    ∀ (M : ℕ) {D t : ℕ} {Y : Finset X} {w : X → (Fin D → F)},
      Y.card = M → D ≤ M → 2 * t + e ≤ D → IsArcOn Y w →
      ∀ (f : Finset X → ExtPower D (e + 1) F),
        (∀ A, A ⊆ Y → A.card = t → f A ∈ extSupport w A) →
        (∀ P : Fin t → X × X, IsPresentedMatching P → matchingSupport P ⊆ Y → matchingDiff P f = 0) →
        ∃ g : Fin t → (Finset X → ExtPower D (e + 1) F),
          (∀ (j : Fin t) (B : Finset X), B ⊆ Y → B.card = j.1 → g j B ∈ extSupport w B) ∧
          (∀ A, A ⊆ Y → A.card = t → f A = ∑ j : Fin t, incOp j.1 (g j) A) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro D t Y w hYM hDM hD hw f hf_supp hf_ker
    by_cases hEq : M = D
    · exact supported_lower_decomp_basis hD (hYM.trans hEq) hw f hf_supp hf_ker
    · have hDM_lt : D < M := lt_of_le_of_ne hDM (Ne.symm hEq)
      obtain ⟨x, hxY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      let Y' := Y.erase x
      have hY'_card : Y'.card = M - 1 := by rw [card_erase_of_mem hxY, hYM]
      have hw' : IsArcOn Y' w := fun S hS hsub => hw S hS (hsub.trans (erase_subset x Y))
      obtain ⟨g₁_raw, hg₁_supp, hg₁_rec⟩ := ih (M - 1) (by omega) hY'_card (by omega) hD hw' f
        (fun A hA => hf_supp A (hA.trans (erase_subset x Y)))
        (fun P hP hPsub => hf_ker P hP (hPsub.trans (erase_subset x Y)))
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun A _ hAc => ?_⟩
        have hA0 := card_eq_zero.mp hAc; subst hA0
        simpa using hg₁_rec ∅ (empty_subset Y') rfl
      · -- Zero `g₁` on subsets containing `x`!
        let g₁ : Fin t → (Finset X → ExtPower D (e + 1) F) := fun j S => if x ∉ S then g₁_raw j S else 0
        let f₁ : Finset X → ExtPower D (e + 1) F := fun A => f A - ∑ j : Fin t, incOp j.1 (g₁ j) A
        have hf₁_Y' : ∀ A, A ⊆ Y' → A.card = t → f₁ A = 0 := by
          intro A hA hAc
          have hgeq : ∀ j : Fin t, incOp j.1 (g₁ j) A = incOp j.1 (g₁_raw j) A := fun j => by
            unfold incOp; refine sum_congr rfl fun B hB => ?_
            have hxB : x ∉ B := fun h => (mem_erase.mp (hA ((mem_powersetCard.mp hB).1 h))).1 rfl
            simp [g₁, hxB]
          simp only [f₁, hgeq, ← hg₁_rec A hA hAc, sub_self]
        have hf₁_supp : ∀ A, A ⊆ Y → A.card = t → f₁ A ∈ extSupport w A := by
          intro A hAY hAc
          refine Submodule.sub_mem _ (hf_supp A hAY hAc) (Submodule.sum_mem _ fun j _ => ?_)
          unfold incOp; refine Submodule.sum_mem _ fun B hB => ?_
          obtain ⟨hBA, hBc⟩ := mem_powersetCard.mp hB
          by_cases hxB : x ∉ B
          · simp only [g₁, hxB, ↓reduceIte]
            have hBY' : B ⊆ Y' := fun y hy => mem_erase.mpr ⟨fun h => hxB (h ▸ hy), hAY (hBA hy)⟩
            have hle : extSupport (e := e) w B ≤ extSupport (e := e) w A := by
              unfold extSupport; exact iSup₂_le fun y hy =>
                le_iSup₂ (f := fun y (_ : y ∈ A) => LinearMap.range (wedgeVecLin (e := e) (w y))) y (hBA hy)
            exact hle (hg₁_supp j B hBY' hBc)
          · simp only [g₁, hxB, ↓reduceIte]; exact Submodule.zero_mem _
        have hf₁_ker : ∀ P : Fin t → X × X, IsPresentedMatching P → matchingSupport P ⊆ Y → matchingDiff P f₁ = 0 := by
          intro P hP hPsub
          have hsub : matchingDiff P f₁ = matchingDiff P f - ∑ j : Fin t, matchingDiff P (incOp j.1 (g₁ j)) := by
            unfold matchingDiff
            simp only [f₁, smul_sub, Finset.sum_sub_distrib, smul_sum]
            rw [sum_comm]
          rw [hsub, hf_ker P hP hPsub]
          have h0 : ∑ j : Fin t, matchingDiff P (incOp j.1 (g₁ j)) = 0 :=
            sum_eq_zero fun j _ => matchingDiff_incOp_eq_zero j.2 P hP (g₁ j)
          rw [h0, sub_zero]
        -- Project `fx I := extMap Q (f₁ (insert x I))` to `(Y', D', t - 1)`!
        obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
        obtain ⟨Q, R, hQR, hQwx, hQarc, hQsupp⟩ := exists_arc_quotient_proj hw (by omega) hxY
        let wBar : X → (Fin D' → F) := fun y => Q.mulVec (w y)
        -- Key: `I ↦ f₁ (insert x I)` is in `L_{t - 1}(Y')` (adjoin `(x, z)` for any unused `z ∈ Y'`)!
        have hf₁x_ker : ∀ P' : Fin (t - 1) → X × X, IsPresentedMatching P' → matchingSupport P' ⊆ Y' →
            matchingDiff P' (fun I => f₁ (insert x I)) = 0 := by
          intro P' hP' hP'sub
          have hrem : 0 < (Y' \ matchingSupport P').card := by
            rw [card_sdiff, Finset.inter_eq_left.mpr hP'sub, matchingSupport_card hP']; omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem
          have hzY' : z ∈ Y' := (mem_sdiff.mp hz).1
          have hzP' : z ∉ matchingSupport P' := (mem_sdiff.mp hz).2
          have hxz : x ≠ z := (mem_erase.mp hzY').1.symm
          have hxP' : x ∉ matchingSupport P' := fun h => (mem_erase.mp (hP'sub h)).1 rfl
          -- Adjoin `(x, z)` as index `t - 1` of a `t`-matching `P` on `Y`!
          let ilast : Fin t := ⟨t - 1, by omega⟩
          let P : Fin t → X × X := fun i => if h : i.1 < t - 1 then P' ⟨i.1, h⟩ else (x, z)
          have hP_lt : ∀ (i : Fin t) (h : i.1 < t - 1), P i = P' ⟨i.1, h⟩ := fun i h => by simp [P, h]
          have hP_last : P ilast = (x, z) := by simp [P, ilast]
          have hP : IsPresentedMatching P := by
            rintro ⟨i, ba⟩ ⟨j, bb⟩ hab
            dsimp only at hab
            by_cases ha : i.1 < t - 1 <;> by_cases hb : j.1 < t - 1
            · rw [hP_lt i ha, hP_lt j hb] at hab
              have h2 : ((⟨i.1, ha⟩ : Fin (t - 1)), ba) = ((⟨j.1, hb⟩ : Fin (t - 1)), bb) := hP' hab
              exact Prod.ext (Fin.ext (congrArg (Fin.val : Fin (t - 1) → ℕ) (Prod.mk.inj h2).1)) (Prod.mk.inj h2).2
            · exfalso
              have hbl : j = ilast := Fin.ext (by dsimp only [ilast]; have := j.2; omega)
              have hmem : (if ba then (P' ⟨i.1, ha⟩).2 else (P' ⟨i.1, ha⟩).1) ∈ matchingSupport P' :=
                mem_image.mpr ⟨(⟨i.1, ha⟩, ba), mem_univ _, rfl⟩
              rw [hP_lt i ha, hbl, hP_last] at hab
              cases bb <;> simp at hab
              · exact hxP' (hab ▸ hmem)
              · exact hzP' (hab ▸ hmem)
            · exfalso
              have hal : i = ilast := Fin.ext (by dsimp only [ilast]; have := i.2; omega)
              have hmem : (if bb then (P' ⟨j.1, hb⟩).2 else (P' ⟨j.1, hb⟩).1) ∈ matchingSupport P' :=
                mem_image.mpr ⟨(⟨j.1, hb⟩, bb), mem_univ _, rfl⟩
              rw [hal, hP_last, hP_lt j hb] at hab
              cases ba <;> simp at hab
              · exact hxP' (hab.symm ▸ hmem)
              · exact hzP' (hab.symm ▸ hmem)
            · have hal : i = ilast := Fin.ext (by dsimp only [ilast]; have := i.2; omega)
              have hbl : j = ilast := Fin.ext (by dsimp only [ilast]; have := j.2; omega)
              rw [hal, hbl, hP_last] at hab
              cases ba <;> cases bb <;> simp at hab
              · exact Prod.ext (hal.trans hbl.symm) rfl
              · exact absurd hab hxz
              · exact absurd hab.symm hxz
              · exact Prod.ext (hal.trans hbl.symm) rfl
          have hPsub : matchingSupport P ⊆ Y := by
            intro y hy; obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hy
            by_cases hi : i.1 < t - 1
            · rw [hP_lt i hi]
              exact (erase_subset x Y) (hP'sub (mem_image.mpr ⟨(⟨i.1, hi⟩, b), mem_univ _, rfl⟩))
            · have hil : i = ilast := Fin.ext (by dsimp only [ilast]; have := i.2; omega)
              rw [hil, hP_last]; cases b <;> simp [hxY, (erase_subset x Y) hzY']
          have hP0 := hf₁_ker P hP hPsub
          unfold matchingDiff at hP0
          rw [← sum_filter_add_sum_filter_not univ (fun ε : Fin t → Bool => ε ilast = false)] at hP0
          have htrue0 : ∑ ε ∈ univ.filter (fun ε : Fin t → Bool => ¬ ε ilast = false),
              matchingSign ε • f₁ (transversal P ε) = 0 := by
            refine sum_eq_zero fun ε hε => ?_
            have hεt : ε ilast = true := by
              have := (mem_filter.mp hε).2; cases h : ε ilast <;> simp [h] at this ⊢
            have hsubY' : transversal P ε ⊆ Y' := by
              intro y hy; obtain ⟨i, _, rfl⟩ := mem_image.mp hy
              by_cases hi : i.1 < t - 1
              · rw [hP_lt i hi]; exact hP'sub (mem_image.mpr ⟨(⟨i.1, hi⟩, ε i), mem_univ _, rfl⟩)
              · have hil : i = ilast := Fin.ext (by dsimp only [ilast]; have := i.2; omega)
                rw [hil, hP_last, hεt]; exact hzY'
            rw [hf₁_Y' _ hsubY' (transversal_card hP ε), smul_zero]
          rw [htrue0, add_zero] at hP0
          rw [← hP0]; unfold matchingDiff
          refine sum_bij (fun ε' _ => fun i : Fin t => if h : i.1 < t - 1 then ε' ⟨i.1, h⟩ else false)
            (fun ε' _ => by simp [ilast])
            (fun ε₁ _ ε₂ _ h => by
              ext j; have := congrFun h ⟨j.1, by omega⟩; simpa [j.2] using this)
            (fun ε hε => by
              have hεf : ε ilast = false := (mem_filter.mp hε).2
              refine ⟨fun j => ε ⟨j.1, by omega⟩, mem_univ _, ?_⟩
              ext i; by_cases hi : i.1 < t - 1
              · simp [hi]
              · have hil : i = ilast := Fin.ext (by dsimp only [ilast]; have := i.2; omega)
                simp [hi, hil, hεf])
            (fun ε' _ => by
              congr 1
              · unfold matchingSign; congr 1
                refine card_bij (fun j _ => (⟨j.1, by omega⟩ : Fin t))
                  (fun j hj => by simp [(mem_filter.mp hj).2, j.2])
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun i hi => by
                    have htrue := (mem_filter.mp hi).2
                    have hi_lt : i.1 < t - 1 := by
                      by_contra hnot; simp [hnot] at htrue
                    exact ⟨⟨i.1, hi_lt⟩, mem_filter.mpr ⟨mem_univ _, by simpa [hi_lt] using htrue⟩, rfl⟩)
              · congr 1; dsimp only; congr 1; ext y; simp only [transversal, mem_insert, mem_image, mem_univ, true_and]
                constructor
                · rintro (rfl | ⟨j, rfl⟩)
                  · exact ⟨ilast, by simp [hP_last, ilast]⟩
                  · exact ⟨⟨j.1, by omega⟩, by simp [hP_lt ⟨j.1, by omega⟩ j.2, j.2]⟩
                · rintro ⟨i, rfl⟩
                  by_cases hi : i.1 < t - 1
                  · right; exact ⟨⟨i.1, hi⟩, by simp [hP_lt i hi, hi]⟩
                  · left; have hil : i = ilast := Fin.ext (by dsimp only [ilast]; have := i.2; omega)
                    simp [hil, hP_last, ilast])
        -- Apply IH to `fx I := extMap Q (f₁ (insert x I))` on `(Y', D', t - 1)`!
        let fx : Finset X → ExtPower D' (e + 1) F := fun I => extMap Q (f₁ (insert x I))
        obtain ⟨g₂_bar, hg₂_supp, hg₂_rec⟩ := ih (M - 1) (by omega) hY'_card (by omega)
          (by omega : 2 * (t - 1) + e ≤ D') hQarc fx
          (fun I hIY' hIc => (hQsupp e I _).mpr (hf₁_supp (insert x I)
            (Finset.insert_subset hxY (hIY'.trans (erase_subset x Y)))
            (by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hIY' h)).1 rfl), hIc]; omega)))
          (fun P' hP' hP'sub => by
            have h0 : extMap Q (matchingDiff P' (fun I => f₁ (insert x I))) = 0 := by
              rw [hf₁x_ker P' hP' hP'sub, map_zero]
            rw [← h0]; unfold matchingDiff; rw [map_sum]
            exact sum_congr rfl fun ε _ => by rw [map_zsmul])
        -- Lift `g₂_bar` via `extMap R` (degree shifted by +1, supported on `x ∈ S`)!
        let g₂ : Fin t → (Finset X → ExtPower (D' + 1) (e + 1) F) := fun j S =>
          if h : x ∈ S ∧ 1 ≤ j.1 then extMap R (g₂_bar ⟨j.1 - 1, by omega⟩ (S.erase x)) else 0
        -- The residual `rem I := f₁ (insert x I) - ∑ j, incOp j.1 (g₂ j) (insert x I)` lies in `ker (extMap Q) = extSupport w {x}`!
        let rem : Finset X → ExtPower (D' + 1) (e + 1) F := fun I =>
          f₁ (insert x I) - ∑ j : Fin t, incOp j.1 (g₂ j) (insert x I)
        have hrem_mem : ∀ I, I ⊆ Y' → I.card = t - 1 → rem I ∈ extSupport w {x} := by
          intro I hIY' hIc
          have hxI : x ∉ I := fun h => (mem_erase.mp (hIY' h)).1 rfl
          have hQ0 : extMap Q (rem I) = 0 := by
            rw [map_sub, map_sum, show extMap Q (f₁ (insert x I)) = fx I from rfl, hg₂_rec I hIY' hIc]
            -- Match `∑ j : Fin t, extMap Q (incOp j.1 (g₂ j) (insert x I))` with `∑ j' : Fin (t - 1), incOp j'.1 (g₂_bar j') I`!
            have hsum_eq : (∑ j : Fin t, extMap Q (incOp j.1 (g₂ j) (insert x I))) =
                ∑ j' : Fin (t - 1), incOp j'.1 (g₂_bar j') I := by
              rw [← map_sum, sum_incOp_shift_insert (by omega) x (fun j' S => extMap R (g₂_bar j' S)) hxI, map_sum]
              refine sum_congr rfl fun j' _ => ?_
              rw [incOp_map_linear]; unfold incOp
              refine sum_congr rfl fun B _ => ?_
              have := congrArg (fun fn => fn (g₂_bar j' B)) (extMap_mul Q R)
              rw [hQR, extMap_one] at this; exact this.symm
            rw [hsum_eq, sub_self]
          have hmem := (hQsupp e ∅ (rem I)).mp (by rw [hQ0]; exact Submodule.zero_mem _); simpa using hmem
        -- Since `rem` takes values in `V₀ = extSupport w {x}` and `rem ∈ L_{t-1}(Y')`, decompose via `inMatchingKernel_decomp_submodule`!
        have hrem_ker : ∀ P' : Fin (t - 1) → X × X, IsPresentedMatching P' → matchingSupport P' ⊆ Y' →
            matchingDiff P' rem = 0 := by
          intro P' hP' hP'sub
          have hsub : matchingDiff P' rem = matchingDiff P' (fun I => f₁ (insert x I)) -
              ∑ j : Fin t, matchingDiff P' (fun I => incOp j.1 (g₂ j) (insert x I)) := by
            unfold matchingDiff; simp only [rem, smul_sub, Finset.sum_sub_distrib, smul_sum]; rw [sum_comm]
          rw [hsub, hf₁x_ker P' hP' hP'sub]
          have h0 : ∑ j : Fin t, matchingDiff P' (fun I => incOp j.1 (g₂ j) (insert x I)) = 0 := by
            refine sum_eq_zero fun j _ => ?_
            by_cases hj0 : j.1 = 0
            · unfold matchingDiff; refine sum_eq_zero fun ε _ => ?_
              simp [incOp, hj0, g₂]
            · have hsplit : ∀ ε : Fin (t - 1) → Bool,
                  incOp j.1 (g₂ j) (insert x (transversal P' ε)) =
                  incOp (j.1 - 1) (fun S => extMap R (g₂_bar ⟨j.1 - 1, by omega⟩ S)) (transversal P' ε) := by
                intro ε
                have hxtr : x ∉ transversal P' ε := fun h =>
                  (mem_erase.mp (hP'sub (transversal_subset_support P' ε h))).1 rfl
                rw [incOp_insert_split (by omega) (g₂ j) hxtr]
                have hz : incOp j.1 (g₂ j) (transversal P' ε) = 0 := by
                  unfold incOp; refine sum_eq_zero fun B hB => ?_
                  have hxB : x ∉ B := fun h => hxtr ((mem_powersetCard.mp hB).1 h)
                  simp [g₂, hxB]
                rw [hz, zero_add]; unfold incOp
                refine sum_congr rfl fun B hB => ?_
                have hxB : x ∉ B := fun h => hxtr ((mem_powersetCard.mp hB).1 h)
                simp [g₂, show 1 ≤ j.1 by omega, erase_insert hxB]
              have hmd : matchingDiff P' (fun I => incOp j.1 (g₂ j) (insert x I)) =
                  matchingDiff P' (incOp (j.1 - 1) (fun S => extMap R (g₂_bar ⟨j.1 - 1, by omega⟩ S))) := by
                unfold matchingDiff; exact sum_congr rfl fun ε _ => by dsimp only; rw [hsplit ε]
              rw [hmd]; exact matchingDiff_incOp_eq_zero (by omega) P' hP' _
          rw [h0, sub_zero]
        obtain ⟨g₃_raw, hg₃_mem, hg₃_rec⟩ := inMatchingKernel_decomp_submodule (F := F)
          (by omega : 2 * (t - 1) ≤ Y'.card) (extSupport w {x}) rem hrem_mem hrem_ker
        let g₃ : Fin t → (Finset X → ExtPower (D' + 1) (e + 1) F) := fun j S =>
          if h : x ∈ S ∧ 1 ≤ j.1 then g₃_raw ⟨j.1 - 1, by omega⟩ (S.erase x) else 0
        refine ⟨fun j S => g₁ j S + g₂ j S + g₃ j S, ?_, ?_⟩
        · -- Support of `g₁ + g₂ + g₃`:
          intro j B hBY hBc
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · by_cases hxB : x ∉ B
            · simp only [g₁, hxB, ↓reduceIte]
              exact hg₁_supp j B (fun y hy => mem_erase.mpr ⟨fun h => hxB (h ▸ hy), hBY hy⟩) hBc
            · simp only [g₁, hxB, ↓reduceIte]; exact Submodule.zero_mem _
          · by_cases h : x ∈ B ∧ 1 ≤ j.1
            · simp only [g₂, h, and_self, ↓reduceDIte]
              have hBerY' : B.erase x ⊆ Y' := Finset.erase_subset_erase x hBY
              have hBer_c : (B.erase x).card = j.1 - 1 := by rw [card_erase_of_mem h.1, hBc]
              have hQRg : extMap Q (extMap R (g₂_bar ⟨j.1 - 1, by omega⟩ (B.erase x))) =
                  g₂_bar ⟨j.1 - 1, by omega⟩ (B.erase x) := by
                have := congrArg (fun fn => fn (g₂_bar ⟨j.1 - 1, by omega⟩ (B.erase x))) (extMap_mul Q R)
                rw [hQR, extMap_one] at this; exact this.symm
              have hmem := (hQsupp e (B.erase x) _).mp (by rw [hQRg]; exact hg₂_supp ⟨j.1 - 1, by omega⟩ (B.erase x) hBerY' hBer_c)
              rwa [insert_erase h.1] at hmem
            · simp only [g₂, h, ↓reduceDIte]; exact Submodule.zero_mem _
          · by_cases h : x ∈ B ∧ 1 ≤ j.1
            · simp only [g₃, h, and_self, ↓reduceDIte]
              have hBerY' : B.erase x ⊆ Y' := Finset.erase_subset_erase x hBY
              have hBer_c : (B.erase x).card = j.1 - 1 := by rw [card_erase_of_mem h.1, hBc]
              have hle : extSupport (e := e) w {x} ≤ extSupport (e := e) w B := by
                unfold extSupport; refine iSup₂_le fun y hy => ?_
                rw [mem_singleton.mp hy]
                exact le_iSup₂ (f := fun y (_ : y ∈ B) => LinearMap.range (wedgeVecLin (e := e) (w y))) x h.1
              exact hle (hg₃_mem ⟨j.1 - 1, by omega⟩ (B.erase x) hBerY' hBer_c)
            · simp only [g₃, h, ↓reduceDIte]; exact Submodule.zero_mem _
        · -- Reconstruction of `f A`:
          intro A hAY hAc
          have hsum_add : (∑ j : Fin t, incOp j.1 (fun S => g₁ j S + g₂ j S + g₃ j S) A) =
              (∑ j : Fin t, incOp j.1 (g₁ j) A) + (∑ j : Fin t, incOp j.1 (g₂ j) A) +
              (∑ j : Fin t, incOp j.1 (g₃ j) A) := by
            simp_rw [incOp_add, sum_add_distrib]
          rw [hsum_add]
          by_cases hxA : x ∈ A
          · have hAerY' : A.erase x ⊆ Y' := Finset.erase_subset_erase x hAY
            have hAer_c : (A.erase x).card = t - 1 := by rw [card_erase_of_mem hxA, hAc]
            have h3_eq : (∑ j : Fin t, incOp j.1 (g₃ j) A) = rem (A.erase x) := by
              rw [hg₃_rec (A.erase x) hAerY' hAer_c]
              conv_lhs => rw [← insert_erase hxA]
              exact sum_incOp_shift_insert (by omega) x g₃_raw (notMem_erase x A)
            rw [h3_eq]; dsimp only [rem, f₁]; rw [insert_erase hxA]; abel
          · have hAY' : A ⊆ Y' := fun y hy => mem_erase.mpr ⟨fun h => hxA (h ▸ hy), hAY hy⟩
            have h2_0 : ∑ j : Fin t, incOp j.1 (g₂ j) A = 0 := sum_eq_zero fun j _ => by
              unfold incOp; refine sum_eq_zero fun B hB => ?_
              have hxB : x ∉ B := fun h => hxA ((mem_powersetCard.mp hB).1 h); simp [g₂, hxB]
            have h3_0 : ∑ j : Fin t, incOp j.1 (g₃ j) A = 0 := sum_eq_zero fun j _ => by
              unfold incOp; refine sum_eq_zero fun B hB => ?_
              have hxB : x ∉ B := fun h => hxA ((mem_powersetCard.mp hB).1 h); simp [g₃, hxB]
            rw [h2_0, h3_0, add_zero, add_zero]
            have h1 := hf₁_Y' A hAY' hAc; dsimp only [f₁] at h1
            exact eq_of_sub_eq_zero h1

end MatchingDecomp

end FiniteFieldFermat.ExteriorLiftingTheorems
