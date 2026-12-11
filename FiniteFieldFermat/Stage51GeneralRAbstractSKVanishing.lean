import FiniteFieldFermat.Stage50Char3GeneralRT1Closure

/-!
# Stage 51: All-Dimension Abstract `T₂` Vanishing, Char-Free `r = 3`, and `r = 5` `S_K` Closure

Building on Stage 50 (`char3_ker_Dr_1_implies_starForm_matching_kernel`, `arc_unique_dep_all_nonzero`,
and `abstract_SK_vanishing_dim4`), this module establishes general-dimension matching-kernel
vanishing theorems for `S_K ∈ K^⊥` and the reduced `2`-subset system `T_A ∈ A^⊥`:

1. **`matchingDiff_snoc_pair_gen` & `isPresentedMatching_snoc`**: General-`t` appending of a
   disjoint pair `(a, b)` to any `t`-matching `P' : Fin t → X × X`.
2. **Theorem 51.1 (`pairwise_agree_vanish_self_eq_zero_no_char`)**: Over ANY field `F` (zero
   characteristic assumption), for ANY `r ≥ 1` and ANY `(r + 3)`-arc `Q ⊂ ℙ^r`, any family
   `T : X → ((Fin (r + 1) → F) →ₗ[F] F)` with `T a (v a) = 0` and pairwise agreement
   `T a (v u) = T b (v u)` vanishes identically (`T a = 0`).
3. **Corollary 51.2 (`abstract_SK_vanishing_dim3_all_char`)**: Over ANY field `F` (zero
   characteristic assumption), on ANY `8`-arc `Y ⊂ ℙ^3`, every family `S_K ∈ K^⊥` (`|K| = 2`)
   in the `2`-matching kernel at every `a ∈ Y` vanishes identically (`S_K = 0`).
4. **Theorem 51.3 (`abstract_T2_symm_const_and_vanishing`)**: Over ANY field `F` and ANY `r ≥ 3`,
   on ANY `(r + 3)`-arc `W ⊂ ℙ^r`, for any family `T_A ∈ A^⊥` (`|A| = 2`) in the `2`-matching
   kernel at every `u ∈ W`, the canonical difference function `g a b c = (T {a, d} - T {b, d}) (v c)`
   satisfies the linear-dependence symmetry law `μ_c g(a, b, c) + μ_b g(a, c, b) = K_a` with
   `((r + 1) * r : ℕ) • K_a = 0`.
5. **Theorem 51.4 (`abstract_T2_vanishing`)**: Whenever `(((r + 1) * r : ℕ) : F) ≠ 0` (i.e.
   `2 ≠ 0` and `C(r + 1, 2) ≠ 0` in `F`; in characteristic `3` this covers ALL `r ≡ 1 (mod 3)`,
   i.e., `r = 4, 7, 10, ...`), every such `T_A ∈ A^⊥` on a `(r + 3)`-arc vanishes identically.
6. **Theorem 51.5 (`abstract_SK_vanishing_dim5`)**: Over ANY field `F` with `(30 : F) ≠ 0`
   (i.e. `char(F) ∉ {2, 3, 5}`), on ANY `12`-arc `Y ⊂ ℙ^5`, every family `S_K ∈ K^⊥` (`|K| = 4`)
   in the `4`-matching kernel at every `a ∈ Y` vanishes identically (`S_K = 0`).
-/

namespace FiniteFieldFermat.Stage51GeneralRAbstractSKVanishing

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.ExteriorLiftingTheorems FiniteFieldFermat.LocalMatchingTheorem
  FiniteFieldFermat.BallMDSConjecture FiniteFieldFermat.BallDeBeuleMDS
  FiniteFieldFermat.MDSDualAndBallLemma FiniteFieldFermat.Stage4FanBoundary
  FiniteFieldFermat.Stage4PeelingAndDuality FiniteFieldFermat.Stage4StarTensorReduction
  FiniteFieldFermat.Stage49Char3T1Closure FiniteFieldFermat.Stage50Char3GeneralRT1Closure

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-! ### Part 1: General-`t` Matching Snoc & Hyperplane Existence -/

/-- Appending a disjoint pair `(a, b)` to a `t`-matching `P'` produces a `(t + 1)`-matching `P`
    whose `matchingDiff` is `matchingDiff P' (f ∘ insert a) - matchingDiff P' (f ∘ insert b)`. -/
lemma matchingDiff_snoc_pair_gen {H : Type*} [AddCommGroup H] {t : ℕ}
    (P' : Fin t → X × X) (a b : X) (f : Finset X → H) :
    matchingDiff (Fin.snoc (α := fun _ : Fin (t + 1) => X × X) P' (a, b)) f =
      matchingDiff P' (fun K' => f (insert a K')) -
      matchingDiff P' (fun K' => f (insert b K')) := by
  let P : Fin (t + 1) → X × X := Fin.snoc (α := fun _ : Fin (t + 1) => X × X) P' (a, b)
  have hsnoc_last_bool : ∀ (ε' : Fin t → Bool) (c : Bool),
      Fin.snoc (α := fun _ : Fin (t + 1) => Bool) ε' c (Fin.last t) = c :=
    fun ε' c => Fin.snoc_last (α := fun _ : Fin (t + 1) => Bool) c ε'
  have hsnoc_cast_bool : ∀ (ε' : Fin t → Bool) (c : Bool) (j : Fin t),
      Fin.snoc (α := fun _ : Fin (t + 1) => Bool) ε' c j.castSucc = ε' j :=
    fun ε' c j => Fin.snoc_castSucc (α := fun _ : Fin (t + 1) => Bool) c ε' j
  have hP_last : P (Fin.last t) = (a, b) :=
    Fin.snoc_last (α := fun _ : Fin (t + 1) => X × X) (a, b) P'
  have hP_cast : ∀ j : Fin t, P j.castSucc = P' j :=
    fun j => Fin.snoc_castSucc (α := fun _ : Fin (t + 1) => X × X) (a, b) P' j
  unfold matchingDiff
  let equiv : (Fin (t + 1) → Bool) ≃ (Fin t → Bool) × Bool :=
    { toFun := fun ε => (fun i => ε i.castSucc, ε (Fin.last t))
      invFun := fun p => Fin.snoc (α := fun _ : Fin (t + 1) => Bool) p.1 p.2
      left_inv := fun ε => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact hsnoc_last_bool _ _
        · intro j; exact hsnoc_cast_bool _ _ j
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · ext j; exact hsnoc_cast_bool p.1 p.2 j
        · exact hsnoc_last_bool p.1 p.2 }
  rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type_right, Fintype.sum_bool,
      sub_eq_add_neg, add_comm]
  have hsign_false : ∀ ε' : Fin t → Bool,
      matchingSign (Fin.snoc (α := fun _ : Fin (t + 1) => Bool) ε' false) = matchingSign ε' := by
    intro ε'
    unfold matchingSign
    congr 1
    symm
    refine Finset.card_bij (fun (i : Fin t) _ => (i.castSucc : Fin (t + 1))) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [hsnoc_cast_bool]; exact hi
    · intro i _ j _ hij
      exact Fin.castSucc_injective t hij
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · intro hk
        simp only [mem_filter, mem_univ, true_and] at hk
        rw [hsnoc_last_bool] at hk
        cases hk
      · intro j hk
        refine ⟨j, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        rw [hsnoc_cast_bool] at hk
        exact hk
  have hsign_true : ∀ ε' : Fin t → Bool,
      matchingSign (Fin.snoc (α := fun _ : Fin (t + 1) => Bool) ε' true) = - matchingSign ε' := by
    intro ε'
    have hupd : Function.update (Fin.snoc (α := fun _ : Fin (t + 1) => Bool) ε' false) (Fin.last t)
        (!(Fin.snoc (α := fun _ : Fin (t + 1) => Bool) ε' false (Fin.last t))) =
        Fin.snoc (α := fun _ : Fin (t + 1) => Bool) ε' true := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Function.update_self, hsnoc_last_bool, hsnoc_last_bool]; rfl
      · intro j
        rw [Function.update_of_ne (Fin.castSucc_ne_last j), hsnoc_cast_bool, hsnoc_cast_bool]
    rw [← hupd, matchingSign_update_not, hsign_false]
  have htrans : ∀ (ε' : Fin t → Bool) (c : Bool),
      transversal P (Fin.snoc (α := fun _ : Fin (t + 1) => Bool) ε' c) =
      insert (if c then b else a) (transversal P' ε') := by
    intro ε' c
    ext z
    simp only [transversal, mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · left; rw [hsnoc_last_bool, hP_last]
      · intro j; right; exact ⟨j, by rw [hsnoc_cast_bool, hP_cast]⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last t, by rw [hsnoc_last_bool, hP_last]⟩
      · exact ⟨j.castSucc, by rw [hsnoc_cast_bool, hP_cast]⟩
  congr 1
  · refine Finset.sum_congr rfl fun ε' _ => ?_
    have htr : transversal P (equiv.symm (ε', false)) = insert a (transversal P' ε') := by
      simpa [equiv] using htrans ε' false
    have hsg : matchingSign (equiv.symm (ε', false)) = matchingSign ε' := by
      simpa [equiv] using hsign_false ε'
    rw [htr, hsg]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ε' _ => ?_
    have htr : transversal P (equiv.symm (ε', true)) = insert b (transversal P' ε') := by
      simpa [equiv] using htrans ε' true
    have hsg : matchingSign (equiv.symm (ε', true)) = - matchingSign ε' := by
      simpa [equiv] using hsign_true ε'
    rw [htr, hsg, neg_smul]

/-- Appending a distinct pair `(a, b)` disjoint from `matchingSupport P'` preserves
    `IsPresentedMatching`. -/
lemma isPresentedMatching_snoc {t : ℕ} {P' : Fin t → X × X} (hP' : IsPresentedMatching P')
    {a b : X} (hab : a ≠ b) (ha : a ∉ matchingSupport P') (hb : b ∉ matchingSupport P') :
    IsPresentedMatching (Fin.snoc (α := fun _ : Fin (t + 1) => X × X) P' (a, b)) := by
  let P : Fin (t + 1) → X × X := Fin.snoc (α := fun _ : Fin (t + 1) => X × X) P' (a, b)
  have hnot_a : ∀ (j : Fin t) (c : Bool), (if c then (P' j).2 else (P' j).1) ≠ a :=
    fun j c h => ha (h ▸ Finset.mem_image.mpr ⟨(j, c), Finset.mem_univ _, rfl⟩)
  have hnot_b : ∀ (j : Fin t) (c : Bool), (if c then (P' j).2 else (P' j).1) ≠ b :=
    fun j c h => hb (h ▸ Finset.mem_image.mpr ⟨(j, c), Finset.mem_univ _, rfl⟩)
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
  revert heq
  refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
  · intro heq
    cases b₁ <;> cases b₂ <;> simp at heq ⊢
    · exact absurd heq hab
    · exact absurd heq.symm hab
  · intro j₂ heq
    cases b₁ <;> simp [Fin.snoc_castSucc] at heq
    · exact absurd heq.symm (hnot_a j₂ b₂)
    · exact absurd heq.symm (hnot_b j₂ b₂)
  · intro j₁ heq
    cases b₂ <;> simp [Fin.snoc_castSucc] at heq
    · exact absurd heq (hnot_a j₁ b₁)
    · exact absurd heq (hnot_b j₁ b₁)
  · intro j₂ j₁ heq
    simp only [Fin.snoc_castSucc] at heq
    have h := hP' (a₁ := (j₁, b₁)) (a₂ := (j₂, b₂)) heq
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl

/-- Support inclusion for `Fin.snoc P' (a, b)`. -/
lemma matchingSupport_snoc_subset {t : ℕ} {P' : Fin t → X × X} {S : Finset X}
    {a b : X} (hP' : matchingSupport P' ⊆ S) (ha : a ∈ S) (hb : b ∈ S) :
    matchingSupport (Fin.snoc (α := fun _ : Fin (t + 1) => X × X) P' (a, b)) ⊆ S := by
  intro z hz
  obtain ⟨⟨i, c⟩, _, rfl⟩ := Finset.mem_image.mp hz
  refine Fin.lastCases ?_ ?_ i
  · cases c <;> simp [ha, hb]
  · intro j
    have hj : (if c then (P' j).2 else (P' j).1) ∈ matchingSupport P' :=
      Finset.mem_image.mpr ⟨(j, c), Finset.mem_univ _, rfl⟩
    simpa [Fin.snoc_castSucc] using hP' hj

/-- On any arc `Y ⊂ ℙ^r`, every `r`-subset `R ⊆ Y` with a point `a ∈ Y \ R` admits a linear form
    `α_R : (Fin (r + 1) → F) →ₗ[F] F` vanishing on `R` and nonzero at every `u ∈ Y \ R`. -/
lemma exists_hyperplane_vanishing_on_arc {r : ℕ} {Y R : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn Y v) (hRY : R ⊆ Y) (hRcard : R.card = r) {a : X} (haY : a ∈ Y) (haR : a ∉ R) :
    ∃ α : (Fin (r + 1) → F) →ₗ[F] F,
      (∀ x ∈ R, α (v x) = 0) ∧ (∀ u ∈ Y, u ∉ R → α (v u) ≠ 0) := by
  let S := insert a R
  have hSsub : S ⊆ Y := insert_subset haY hRY
  have hScard : S.card = r + 1 := by rw [card_insert_of_notMem haR, hRcard]
  have hdet : IsUnit (arcCols v S hScard).det := hv S hScard hSsub
  let M := arcCols v S hScard
  have hinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have ha_mem : a ∈ Set.range (S.orderEmbOfFin hScard) := by
    rw [Finset.range_orderEmbOfFin]; exact mem_insert_self a R
  obtain ⟨ia, hia⟩ := ha_mem
  let α : (Fin (r + 1) → F) →ₗ[F] F :=
    { toFun := fun w => M⁻¹.mulVec w ia
      map_add' := fun w₁ w₂ => by simp [Matrix.mulVec_add]
      map_smul' := fun c w => by simp [Matrix.mulVec_smul] }
  have hα_at : ∀ c : Fin (r + 1), α (v (S.orderEmbOfFin hScard c)) = if ia = c then 1 else 0 := by
    intro c
    change M⁻¹.mulVec (v (S.orderEmbOfFin hScard c)) ia = _
    rw [← arcCols_mulVec_stdBasis v S hScard c, Matrix.mulVec_mulVec, hinvM, Matrix.one_mulVec]
    simp [stdBasis, Pi.single_apply]
  have hαa : α (v a) = 1 := by
    simp [← hia, hα_at ia]
  have hαR : ∀ x ∈ R, α (v x) = 0 := by
    intro x hxR
    have hx_mem : x ∈ Set.range (S.orderEmbOfFin hScard) := by
      rw [Finset.range_orderEmbOfFin]; exact mem_insert_of_mem hxR
    obtain ⟨ix, hix⟩ := hx_mem
    have hne : ia ≠ ix := fun h => haR ((hia.symm.trans (congrArg _ h) |>.trans hix) ▸ hxR)
    simp [← hix, hα_at ix, hne]
  refine ⟨α, hαR, fun u huY huR hαu => ?_⟩
  have hUsub : insert u R ⊆ Y := insert_subset huY hRY
  have hUcard : (insert u R).card = r + 1 := by rw [card_insert_of_notMem huR, hRcard]
  have hα0 : α = 0 := linearForm_eq_zero_of_arc_vanish hv hUsub hUcard α fun z hz => by
    rcases mem_insert.mp hz with rfl | hzR
    · exact hαu
    · exact hαR z hzR
  have : (1 : F) = 0 := by rw [← hαa, hα0]; simp
  exact one_ne_zero this

/-! ### Part 2: Characteristic-Free `(r + 3)`-Point Lemma & `r = 3` Closure -/

/-- **Theorem 51.1 (Characteristic-Free `(r + 3)`-Point Linear-Form Vanishing)**:
    Over ANY field `F` (no characteristic assumption), on any `(r + 3)`-arc `Q ⊂ Y ⊂ ℙ^r`,
    if `T : X → ((Fin (r + 1) → F) →ₗ[F] F)` satisfies `T a (v a) = 0` for all `a ∈ Q` and
    `T a (v u) = T b (v u)` for all distinct `a, b, u ∈ Q`, then `T a = 0` for all `a ∈ Q`. -/
theorem pairwise_agree_vanish_self_eq_zero_no_char {r : ℕ} {Y Q : Finset X}
    {v : X → (Fin (r + 1) → F)} (hv : IsArcOn Y v) (hQsub : Q ⊆ Y) (hQcard : Q.card = r + 3)
    (T : X → ((Fin (r + 1) → F) →ₗ[F] F))
    (hself : ∀ a ∈ Q, T a (v a) = 0)
    (hagree : ∀ a ∈ Q, ∀ b ∈ Q, ∀ u ∈ Q, u ≠ a → u ≠ b → T a (v u) = T b (v u)) :
    ∀ a ∈ Q, T a = 0 := by
  have hval0 : ∀ b ∈ Q, ∀ a ∈ Q, T b (v a) = 0 := by
    intro b hbQ a haQ
    by_cases hab : b = a
    · subst hab; exact hself b hbQ
    · set Q₁ := Q.erase b
      have hQ₁sub : Q₁ ⊆ Y := (erase_subset b Q).trans hQsub
      have hQ₁card : Q₁.card = r + 2 := by rw [card_erase_of_mem hbQ, hQcard]; omega
      have haQ₁ : a ∈ Q₁ := mem_erase.mpr ⟨Ne.symm hab, haQ⟩
      obtain ⟨c, hcne, hsum0⟩ := arc_unique_dep_all_nonzero hv hQ₁sub hQ₁card
      have hTb0 : ∑ q ∈ Q₁, c q * T b (v q) = 0 := by
        have := congrArg (T b) hsum0
        simpa [map_sum, map_smul, smul_eq_mul] using this
      have hTa0 : ∑ q ∈ Q₁, c q * T a (v q) = 0 := by
        have := congrArg (T a) hsum0
        simpa [map_sum, map_smul, smul_eq_mul] using this
      have hdiff0 : ∑ q ∈ Q₁, c q * (T b (v q) - T a (v q)) = 0 := by
        have : ∑ q ∈ Q₁, c q * (T b (v q) - T a (v q)) =
            (∑ q ∈ Q₁, c q * T b (v q)) - (∑ q ∈ Q₁, c q * T a (v q)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [this, hTb0, hTa0, sub_self]
      have hsplit : ∑ q ∈ Q₁, c q * (T b (v q) - T a (v q)) =
          c a * (T b (v a) - T a (v a)) +
          ∑ q ∈ Q₁.erase a, c q * (T b (v q) - T a (v q)) := by
        conv_lhs => rw [← Finset.insert_erase haQ₁]
        rw [Finset.sum_insert (notMem_erase a Q₁)]
      have hrest0 : ∑ q ∈ Q₁.erase a, c q * (T b (v q) - T a (v q)) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hqa : q ≠ a := (mem_erase.mp hq).1
        have hqQ₁ : q ∈ Q₁ := (mem_erase.mp hq).2
        have hqb : q ≠ b := (mem_erase.mp hqQ₁).1
        have hqQ : q ∈ Q := (mem_erase.mp hqQ₁).2
        rw [hagree b hbQ a haQ q hqQ hqb hqa, sub_self, mul_zero]
      rw [hsplit, hrest0, add_zero, hself a haQ, sub_zero] at hdiff0
      exact (mul_eq_zero.mp hdiff0).resolve_left (hcne a haQ₁)
  intro a haQ
  obtain ⟨U, hUQ, hUcard⟩ := Finset.exists_subset_card_eq (by omega : r + 1 ≤ Q.card)
  exact linearForm_eq_zero_of_arc_vanish hv (hUQ.trans hQsub) hUcard (T a) fun u huU =>
    hval0 a haQ u (hUQ huU)

/-- **Corollary 51.2 (Characteristic-Free Abstract `S_K` Vanishing at `r = 3`)**:
    Over ANY field `F` (zero characteristic assumption), on ANY `8`-arc `Y ⊂ ℙ^3`, every family
    `S_K ∈ K^⊥` (`|K| = 2`) in the `2`-matching kernel at every `a ∈ Y` vanishes identically. -/
theorem abstract_SK_vanishing_dim3_all_char
    {Y : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn Y v) (hYcard : Y.card = 8)
    (S : Finset X → ((Fin 4 → F) →ₗ[F] F))
    (hS_van : ∀ K, K ⊆ Y → K.card = 2 → ∀ k ∈ K, S K (v k) = 0)
    (hS_ker : ∀ a ∈ Y, ∀ P : Fin 2 → X × X, IsPresentedMatching P →
      matchingSupport P ⊆ Y.erase a →
      matchingDiff P (fun K => S K (v a)) = 0) :
    ∀ K, K ⊆ Y → K.card = 2 → S K = 0 := by
  classical
  have h1match : ∀ (a x y : X), a ∈ Y → x ∈ Y → y ∈ Y → x ≠ a → y ≠ a → x ≠ y →
      S {a, x} = S {a, y} := by
    intro a x y haY hxY hyY hxa hya hxy
    let P' : Fin 1 → X × X := fun _ => (x, y)
    have hP' : IsPresentedMatching P' := by
      intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
      have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      cases b₁ <;> cases b₂ <;> simp [P'] at heq ⊢
      · exact absurd heq hxy
      · exact absurd heq.symm hxy
    have hP'supp : matchingSupport P' = {x, y} := by
      ext z
      simp only [matchingSupport, mem_image, mem_univ, true_and, mem_insert, mem_singleton, P']
      constructor
      · rintro ⟨⟨_, b⟩, rfl⟩; cases b <;> simp
      · rintro (rfl | rfl)
        · exact ⟨(0, false), rfl⟩
        · exact ⟨(0, true), rfl⟩
    have hP'Y : matchingSupport P' ⊆ Y := by
      rw [hP'supp]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    set Q := Y \ matchingSupport P'
    have hQcard : Q.card = 3 + 3 := by
      rw [card_sdiff_of_subset hP'Y, hYcard, matchingSupport_card hP']
    have haQ : a ∈ Q := mem_sdiff.mpr ⟨haY, by rw [hP'supp]; simp [hxa.symm, hya.symm]⟩
    let T : X → ((Fin 4 → F) →ₗ[F] F) := fun c => matchingDiff P' (fun K' => S (insert c K'))
    have hT0 : T a = 0 := by
      refine pairwise_agree_vanish_self_eq_zero_no_char hv sdiff_subset hQcard T ?_ ?_ a haQ
      · intro c hcQ
        rw [matchingDiff_linear_eval]
        unfold matchingDiff
        refine Finset.sum_eq_zero fun ε _ => ?_
        set K' := transversal P' ε
        have hK'supp : K' ⊆ matchingSupport P' := transversal_subset_support P' ε
        have hcK' : c ∉ K' := fun h => (mem_sdiff.mp hcQ).2 (hK'supp h)
        have hsub : insert c K' ⊆ Y := insert_subset (sdiff_subset hcQ) (hK'supp.trans hP'Y)
        have hcard : (insert c K').card = 2 := by
          rw [card_insert_of_notMem hcK', transversal_card hP' ε]
        dsimp only
        rw [hS_van (insert c K') hsub hcard c (mem_insert_self c K'), smul_zero]
      · intro c₁ hc₁Q c₂ hc₂Q u huQ huc₁ huc₂
        by_cases hc12 : c₁ = c₂
        · subst hc12; rfl
        · let P : Fin 2 → X × X := Fin.snoc (α := fun _ : Fin 2 => X × X) P' (c₁, c₂)
          have hP : IsPresentedMatching P :=
            isPresentedMatching_snoc hP' hc12 (mem_sdiff.mp hc₁Q).2 (mem_sdiff.mp hc₂Q).2
          have hPsub : matchingSupport P ⊆ Y.erase u :=
            matchingSupport_snoc_subset
              (fun z hz => mem_erase.mpr ⟨fun h => (mem_sdiff.mp huQ).2 (h ▸ hz), hP'Y hz⟩)
              (mem_erase.mpr ⟨huc₁.symm, sdiff_subset hc₁Q⟩)
              (mem_erase.mpr ⟨huc₂.symm, sdiff_subset hc₂Q⟩)
          have hdiff0 := hS_ker u (sdiff_subset huQ) P hP hPsub
          have hsnoc := matchingDiff_snoc_pair_gen P' c₁ c₂ (fun K => S K (v u))
          rw [hsnoc] at hdiff0
          exact sub_eq_zero.mp (by simpa [T, matchingDiff_linear_eval] using hdiff0)
    have hTa_eq : T a = S {a, x} - S {a, y} := by
      dsimp only [T]
      unfold matchingDiff
      let e1 : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun ε => ε 0
          invFun := fun b _ => b
          left_inv := fun ε => by ext i; rw [Subsingleton.elim i 0]
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool, sub_eq_add_neg, add_comm]
      have hs0 : matchingSign (e1.symm false) = 1 := by
        unfold matchingSign
        have : (Finset.univ.filter fun i : Fin 1 => e1.symm false i = true) = ∅ := by
          ext i; simp [e1]
        rw [this, card_empty]; rfl
      have hs1 : matchingSign (e1.symm true) = -1 := by
        unfold matchingSign
        have : (Finset.univ.filter fun i : Fin 1 => e1.symm true i = true) = Finset.univ := by
          ext i; simp [e1]
        rw [this, card_univ, Fintype.card_fin]; rfl
      have ht0 : transversal P' (e1.symm false) = {x} := by
        ext z; simp [transversal, P', e1, eq_comm]
      have ht1 : transversal P' (e1.symm true) = {y} := by
        ext z; simp [transversal, P', e1, eq_comm]
      rw [hs0, hs1, ht0, ht1, one_smul, neg_smul, one_smul]
    exact sub_eq_zero.mp (hTa_eq.symm.trans hT0)
  intro K hKY hKcard
  obtain ⟨a, x, hax, rfl⟩ := Finset.card_eq_two.mp hKcard
  have haY : a ∈ Y := hKY (by simp)
  have hxY : x ∈ Y := hKY (by simp)
  have hZcard : (Y.erase a).card = 7 := by rw [card_erase_of_mem haY, hYcard]
  obtain ⟨U, hUZ, hUcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ (Y.erase a).card)
  refine linearForm_eq_zero_of_arc_vanish hv (hUZ.trans (erase_subset a Y)) hUcard (S {a, x})
    fun u huU => ?_
  have huZ : u ∈ Y.erase a := hUZ huU
  have hua : u ≠ a := (mem_erase.mp huZ).1
  have huY : u ∈ Y := (mem_erase.mp huZ).2
  by_cases hux : u = x
  · subst hux; exact hS_van {a, u} hKY (by rw [card_insert_of_notMem (by simp [hax]), card_singleton]) u (by simp)
  · rw [h1match a x u haY hxY huY hax.symm hua (Ne.symm hux)]
    have hsub : ({a, u} : Finset X) ⊆ Y := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hcard : ({a, u} : Finset X).card = 2 := by
      rw [card_insert_of_notMem (by simp [hua.symm]), card_singleton]
    exact hS_van {a, u} hsub hcard u (by simp)

/-! ### Part 3: All-Dimension Abstract `T₂` Vanishing (`|W| = r + 3`, `m = 2`) -/

/-- **Theorem 51.3 & 51.4 (All-Dimension Abstract `T₂` Vanishing)**:
    For ANY `r ≥ 3` and ANY field `F` with `(((r + 1) * r : ℕ) : F) ≠ 0` (i.e. `2 ≠ 0` and
    `C(r + 1, 2) ≠ 0` in `F`), on ANY `(r + 3)`-arc `W ⊂ ℙ^r`, if a family of linear forms
    `T : Finset X → ((Fin (r + 1) → F) →ₗ[F] F)` satisfies `T A (v a) = 0` for all `a ∈ A`
    (`|A| = 2`) and lies in the `2`-matching kernel at every `u ∈ W`, then `T A = 0` for every
    `2`-subset `A ⊆ W`. -/
theorem abstract_T2_vanishing {r : ℕ} (hr3 : 3 ≤ r)
    (hchar : (((r + 1) * r : ℕ) : F) ≠ 0)
    {W : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn W v) (hWcard : W.card = r + 3)
    (T : Finset X → ((Fin (r + 1) → F) →ₗ[F] F))
    (hT_van : ∀ A, A ⊆ W → A.card = 2 → ∀ a ∈ A, T A (v a) = 0)
    (hT_ker : ∀ u ∈ W, ∀ P : Fin 2 → X × X, IsPresentedMatching P →
      matchingSupport P ⊆ W.erase u →
      matchingDiff P (fun A => T A (v u)) = 0) :
    ∀ A, A ⊆ W → A.card = 2 → T A = 0 := by
  classical
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have hdiv : 2 ∣ (r + 1) * r := by simpa using (even_iff_two_dvd.mp (Nat.even_mul_pred_self (r + 1)))
    obtain ⟨m, hm⟩ := hdiv
    have : (((r + 1) * r : ℕ) : F) = 0 := by rw [hm, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
    exact hchar this
  -- Helper: evaluation of a 2-matching `{(a, b), (d₁, d₂)}` at `u`.
  have h2m_eval : ∀ (u a b d₁ d₂ : X),
      u ∈ W → a ∈ W → b ∈ W → d₁ ∈ W → d₂ ∈ W →
      a ≠ u → b ≠ u → d₁ ≠ u → d₂ ≠ u →
      a ≠ b → d₁ ≠ d₂ → a ≠ d₁ → a ≠ d₂ → b ≠ d₁ → b ≠ d₂ →
      T {a, d₁} (v u) - T {b, d₁} (v u) = T {a, d₂} (v u) - T {b, d₂} (v u) := by
    intro u a b d₁ d₂ huW haW hbW hd₁W hd₂W hau hbu hd₁u hd₂u hab hd₁₂ had₁ had₂ hbd₁ hbd₂
    let P1 : Fin 1 → X × X := fun _ => (a, b)
    have hP1 : IsPresentedMatching P1 := by
      intro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ heq
      have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      cases c₁ <;> cases c₂ <;> simp [P1] at heq ⊢
      · exact absurd heq hab
      · exact absurd heq.symm hab
    have hP1supp : matchingSupport P1 = {a, b} := by
      ext z
      simp only [matchingSupport, mem_image, mem_univ, true_and, mem_insert, mem_singleton, P1]
      constructor
      · rintro ⟨⟨_, c⟩, rfl⟩; cases c <;> simp
      · rintro (rfl | rfl)
        · exact ⟨(0, false), rfl⟩
        · exact ⟨(0, true), rfl⟩
    let P : Fin 2 → X × X := Fin.snoc (α := fun _ : Fin 2 => X × X) P1 (d₁, d₂)
    have hP : IsPresentedMatching P :=
      isPresentedMatching_snoc hP1 hd₁₂
        (by rw [hP1supp]; simp [had₁.symm, hbd₁.symm])
        (by rw [hP1supp]; simp [had₂.symm, hbd₂.symm])
    have hPsub : matchingSupport P ⊆ W.erase u :=
      matchingSupport_snoc_subset
        (by rw [hP1supp]; intro z hz; simp at hz; rcases hz with rfl | rfl <;>
              exact mem_erase.mpr ⟨by assumption, by assumption⟩)
        (mem_erase.mpr ⟨hd₁u, hd₁W⟩) (mem_erase.mpr ⟨hd₂u, hd₂W⟩)
    have hdiff0 := hT_ker u huW P hP hPsub
    rw [matchingDiff_snoc_pair_gen P1 d₁ d₂ (fun A => T A (v u))] at hdiff0
    have heval_P1 : ∀ d : X, matchingDiff P1 (fun K' => T (insert d K') (v u)) =
        T {a, d} (v u) - T {b, d} (v u) := by
      intro d
      unfold matchingDiff
      let e1 : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun ε => ε 0
          invFun := fun c _ => c
          left_inv := fun ε => by ext i; rw [Subsingleton.elim i 0]
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool, sub_eq_add_neg, add_comm]
      have hs0 : matchingSign (e1.symm false) = 1 := by
        unfold matchingSign
        have : (Finset.univ.filter fun i : Fin 1 => e1.symm false i = true) = ∅ := by
          ext i; simp [e1]
        rw [this, card_empty]; rfl
      have hs1 : matchingSign (e1.symm true) = -1 := by
        unfold matchingSign
        have : (Finset.univ.filter fun i : Fin 1 => e1.symm true i = true) = Finset.univ := by
          ext i; simp [e1]
        rw [this, card_univ, Fintype.card_fin]; rfl
      have ht0 : transversal P1 (e1.symm false) = {a} := by
        ext z; simp [transversal, P1, e1, eq_comm]
      have ht1 : transversal P1 (e1.symm true) = {b} := by
        ext z; simp [transversal, P1, e1, eq_comm]
      rw [hs0, hs1, ht0, ht1, one_smul, neg_smul, one_smul]
      dsimp only
      rw [pair_comm d a, pair_comm d b]
    rw [heval_P1 d₁, heval_P1 d₂] at hdiff0
    exact sub_eq_zero.mp hdiff0
  -- Step 1: Canonical `g a b c := (T {a, d} - T {b, d}) (v c)` for distinct `a, b, c ∈ W`.
  let g : X → X → X → F := fun a b c =>
    if h : (((W.erase a).erase b).erase c).Nonempty then
      T {a, h.choose} (v c) - T {b, h.choose} (v c)
    else 0
  have hg_eq : ∀ (a b c d : X), a ∈ W → b ∈ W → c ∈ W → d ∈ W →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      g a b c = T {a, d} (v c) - T {b, d} (v c) := by
    intro a b c d haW hbW hcW hdW hab hac had hbc hbd hcd
    have hd_mem : d ∈ ((W.erase a).erase b).erase c :=
      mem_erase.mpr ⟨Ne.symm hcd, mem_erase.mpr ⟨Ne.symm hbd, mem_erase.mpr ⟨Ne.symm had, hdW⟩⟩⟩
    have hne : (((W.erase a).erase b).erase c).Nonempty := ⟨d, hd_mem⟩
    dsimp only [g]
    simp only [hne, ↓reduceDIte]
    set d₀ := hne.choose
    have hd₀_mem : d₀ ∈ ((W.erase a).erase b).erase c := hne.choose_spec
    have hd₀c : d₀ ≠ c := (mem_erase.mp hd₀_mem).1
    have hd₀b : d₀ ≠ b := (mem_erase.mp (mem_erase.mp hd₀_mem).2).1
    have hd₀a : d₀ ≠ a := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd₀_mem).2).2).1
    have hd₀W : d₀ ∈ W := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd₀_mem).2).2).2
    by_cases hdd : d₀ = d
    · rw [hdd]
    · exact h2m_eval c a b d₀ d hcW haW hbW hd₀W hdW hac hbc hd₀c (Ne.symm hcd)
        hab hdd hd₀a.symm had hd₀b.symm hbd
  have hg_antisymm : ∀ (a b c : X), a ∈ W → b ∈ W → c ∈ W →
      a ≠ b → a ≠ c → b ≠ c → g a b c = - g b a c := by
    intro a b c haW hbW hcW hab hac hbc
    have hcard3 : (((W.erase a).erase b).erase c).card = r := by
      have h1 : (W.erase a).card = r + 2 := by rw [card_erase_of_mem haW, hWcard]; omega
      have h2 : ((W.erase a).erase b).card = r + 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hab, hbW⟩), h1]; omega
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hbc, mem_erase.mpr ⟨Ne.symm hac, hcW⟩⟩), h2]; omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((W.erase a).erase b).erase c).card)
    have hdc : d ≠ c := (mem_erase.mp hd).1
    have hdb : d ≠ b := (mem_erase.mp (mem_erase.mp hd).2).1
    have hda : d ≠ a := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
    have hdW : d ∈ W := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).2
    rw [hg_eq a b c d haW hbW hcW hdW hab hac hda.symm hbc hdb.symm hdc.symm,
        hg_eq b a c d hbW haW hcW hdW hab.symm hbc hdb.symm hac hda.symm hdc.symm]
    ring
  have hg_cocycle : ∀ (a b e c : X), a ∈ W → b ∈ W → e ∈ W → c ∈ W →
      a ≠ b → a ≠ e → a ≠ c → b ≠ e → b ≠ c → e ≠ c →
      g a b c + g b e c + g e a c = 0 := by
    intro a b e c haW hbW heW hcW hab hae hac hbe hbc hec
    have hcard4 : ((((W.erase a).erase b).erase e).erase c).card = r - 1 := by
      have h1 : (W.erase a).card = r + 2 := by rw [card_erase_of_mem haW, hWcard]; omega
      have h2 : ((W.erase a).erase b).card = r + 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbW⟩), h1]; omega
      have h3 : (((W.erase a).erase b).erase e).card = r := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hbe.symm, mem_erase.mpr ⟨hae.symm, heW⟩⟩), h2]; omega
      rw [card_erase_of_mem (mem_erase.mpr ⟨hec.symm,
        mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, hcW⟩⟩⟩), h3]
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < ((((W.erase a).erase b).erase e).erase c).card)
    have hdc : d ≠ c := (mem_erase.mp hd).1
    have hde : d ≠ e := (mem_erase.mp (mem_erase.mp hd).2).1
    have hdb : d ≠ b := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
    have hda : d ≠ a := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).2).1
    have hdW : d ∈ W := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hd).2).2).2).2
    rw [hg_eq a b c d haW hbW hcW hdW hab hac hda.symm hbc hdb.symm hdc.symm,
        hg_eq b e c d hbW heW hcW hdW hbe hbc hdb.symm hec hde.symm hdc.symm,
        hg_eq e a c d heW haW hcW hdW hae.symm hec hde.symm hac hda.symm hdc.symm]
    ring
  -- Step 2 & 3: For each fixed `a ∈ W`, linear dependence `μ` on `W.erase a` gives
  -- `μ c * g a b c + μ b * g a c b = 0`.
  have hweighted_antisymm : ∀ (a : X), a ∈ W →
      ∃ μ : X → F, (∑ q ∈ W.erase a, μ q • v q = 0) ∧ (∀ q ∈ W.erase a, μ q ≠ 0) ∧
        (∀ b ∈ W.erase a, ∀ c ∈ W.erase a, b ≠ c → μ c * g a b c + μ b * g a c b = 0) := by
    intro a haW
    set Wa := W.erase a
    have hWa_sub : Wa ⊆ W := erase_subset a W
    have hWa_card : Wa.card = r + 2 := by rw [card_erase_of_mem haW, hWcard]; omega
    obtain ⟨μ, hμne, hμsum⟩ := arc_unique_dep_all_nonzero hv hWa_sub hWa_card
    let Fa : X → X → F := fun b q => μ q * g a b q
    -- Evaluate `T {a, c} - T {b, c}` on `∑ q ∈ Wa, μ q • v q = 0`.
    have hTac_vb : ∀ b ∈ Wa, ∀ c ∈ Wa, b ≠ c →
        μ b * T {a, c} (v b) = - ∑ q ∈ (Wa.erase c).erase b, Fa b q := by
      intro b hbWa c hcWa hbc
      have hbW : b ∈ W := hWa_sub hbWa
      have hcW : c ∈ W := hWa_sub hcWa
      have hba : b ≠ a := (mem_erase.mp hbWa).1
      have hca : c ≠ a := (mem_erase.mp hcWa).1
      have hlin0 : ∑ q ∈ Wa, μ q * (T {a, c} (v q) - T {b, c} (v q)) = 0 := by
        have := congrArg (T {a, c} - T {b, c}) hμsum
        simpa [map_sum, map_smul, LinearMap.sub_apply, smul_eq_mul] using this
      have hsplit1 : ∑ q ∈ Wa, μ q * (T {a, c} (v q) - T {b, c} (v q)) =
          μ c * (T {a, c} (v c) - T {b, c} (v c)) +
          ∑ q ∈ Wa.erase c, μ q * (T {a, c} (v q) - T {b, c} (v q)) := by
        conv_lhs => rw [← Finset.insert_erase hcWa]
        rw [Finset.sum_insert (notMem_erase c Wa)]
      have hbWac : b ∈ Wa.erase c := mem_erase.mpr ⟨hbc, hbWa⟩
      have hsplit2 : ∑ q ∈ Wa.erase c, μ q * (T {a, c} (v q) - T {b, c} (v q)) =
          μ b * (T {a, c} (v b) - T {b, c} (v b)) +
          ∑ q ∈ (Wa.erase c).erase b, μ q * (T {a, c} (v q) - T {b, c} (v q)) := by
        conv_lhs => rw [← Finset.insert_erase hbWac]
        rw [Finset.sum_insert (notMem_erase b (Wa.erase c))]
      have hTac_c : T {a, c} (v c) = 0 :=
        hT_van {a, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hca.symm]), card_singleton]) c (by simp)
      have hTbc_c : T {b, c} (v c) = 0 :=
        hT_van {b, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hbc]), card_singleton]) c (by simp)
      have hTbc_b : T {b, c} (v b) = 0 :=
        hT_van {b, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hbc]), card_singleton]) b (by simp)
      have hrest : ∑ q ∈ (Wa.erase c).erase b, μ q * (T {a, c} (v q) - T {b, c} (v q)) =
          ∑ q ∈ (Wa.erase c).erase b, Fa b q := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqb : q ≠ b := (mem_erase.mp hq).1
        have hqc : q ≠ c := (mem_erase.mp (mem_erase.mp hq).2).1
        have hqWa : q ∈ Wa := (mem_erase.mp (mem_erase.mp hq).2).2
        have hqa : q ≠ a := (mem_erase.mp hqWa).1
        have hqW : q ∈ W := hWa_sub hqWa
        dsimp only [Fa]
        rw [hg_eq a b q c haW hbW hqW hcW hba.symm hqa.symm hca.symm hqb.symm hbc hqc]
      rw [hsplit1, hsplit2, hTac_c, hTbc_c, hTbc_b, hrest] at hlin0
      linear_combination hlin0
    -- Symmetry step: `Fa b c + Fa c b = Fa b e + Fa e b` for distinct `b, c, e ∈ Wa`.
    have hsym_step : ∀ b ∈ Wa, ∀ c ∈ Wa, ∀ e ∈ Wa, b ≠ c → b ≠ e → c ≠ e →
        Fa b c + Fa c b = Fa b e + Fa e b := by
      intro b hbWa c hcWa e heWa hbc hbe hce
      have h1 := hTac_vb b hbWa c hcWa hbc
      have h2 := hTac_vb b hbWa e heWa hbe
      have hbW : b ∈ W := hWa_sub hbWa
      have hcW : c ∈ W := hWa_sub hcWa
      have heW : e ∈ W := hWa_sub heWa
      have hba : b ≠ a := (mem_erase.mp hbWa).1
      have hca : c ≠ a := (mem_erase.mp hcWa).1
      have hea : e ≠ a := (mem_erase.mp heWa).1
      -- Rewrite both sums over `Wa.erase b` by adding back `c` and `e` respectively.
      have hsum_c : ∑ q ∈ Wa.erase b, Fa b q = Fa b c + ∑ q ∈ (Wa.erase c).erase b, Fa b q := by
        have hcomm : (Wa.erase c).erase b = (Wa.erase b).erase c := Finset.erase_right_comm
        rw [hcomm]
        conv_lhs => rw [← Finset.insert_erase (mem_erase.mpr ⟨hbc.symm, hcWa⟩)]
        rw [Finset.sum_insert (notMem_erase c (Wa.erase b))]
      have hsum_e : ∑ q ∈ Wa.erase b, Fa b q = Fa b e + ∑ q ∈ (Wa.erase e).erase b, Fa b q := by
        have hcomm : (Wa.erase e).erase b = (Wa.erase b).erase e := Finset.erase_right_comm
        rw [hcomm]
        conv_lhs => rw [← Finset.insert_erase (mem_erase.mpr ⟨hbe.symm, heWa⟩)]
        rw [Finset.sum_insert (notMem_erase e (Wa.erase b))]
      have hdiff_rhs : μ b * (T {a, c} (v b) - T {a, e} (v b)) = Fa b c - Fa b e := by
        linear_combination h1 - h2 + hsum_c - hsum_e
      have hdiff_lhs : T {a, c} (v b) - T {a, e} (v b) = g c e b := by
        rw [pair_comm a c, pair_comm a e,
            hg_eq c e b a hcW heW hbW haW hce hbc.symm hca hbe.symm hea hba]
      have hcoc := hg_cocycle c e a b hcW heW haW hbW hce hca hbc.symm hea hbe.symm hba.symm
      have hg_ce : g c e b = g a e b - g a c b := by
        have h1' := hg_antisymm c a b hcW haW hbW hca hbc.symm hba.symm
        have h2' := hg_antisymm e a b heW haW hbW hea hbe.symm hba.symm
        linear_combination hcoc - h2'
      rw [hdiff_lhs, hg_ce] at hdiff_rhs
      dsimp only [Fa] at hdiff_rhs ⊢
      linear_combination -hdiff_rhs
    -- Hence `Fa b c + Fa c b` is constant `Ka` on all distinct pairs in `Wa`.
    have hWa_ge4 : 4 ≤ Wa.card := by omega
    obtain ⟨b₀, hb₀Wa⟩ := Finset.card_pos.mp (by omega : 0 < Wa.card)
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hb₀Wa]; omega : 0 < (Wa.erase b₀).card)
    have hc₀b₀ : c₀ ≠ b₀ := (mem_erase.mp hc₀).1
    have hc₀Wa : c₀ ∈ Wa := (mem_erase.mp hc₀).2
    let Ka : F := Fa b₀ c₀ + Fa c₀ b₀
    have hconst : ∀ b ∈ Wa, ∀ c ∈ Wa, b ≠ c → Fa b c + Fa c b = Ka := by
      intro b hbWa c hcWa hbc
      have hswap : ∀ x y : X, Fa x y + Fa y x = Fa y x + Fa x y := fun _ _ => add_comm _ _
      by_cases hbb0 : b = b₀
      · subst hbb0
        by_cases hcc0 : c = c₀
        · subst hcc0; rfl
        · exact hsym_step b hbWa c hcWa c₀ hc₀Wa hbc hc₀b₀.symm hcc0
      · by_cases hbc0 : b = c₀
        · subst hbc0
          by_cases hcb0 : c = b₀
          · subst hcb0; rw [add_comm]
          · rw [hsym_step b hbWa c hcWa b₀ hb₀Wa hbc hc₀b₀ hcb0, add_comm]
        · -- `b ∉ {b₀, c₀}`
          by_cases hcb0 : c = b₀
          · subst hcb0
            rw [add_comm, hsym_step c hcWa b hbWa c₀ hc₀Wa hbc.symm hc₀b₀.symm hbc0]
          · rw [hsym_step b hbWa c hcWa b₀ hb₀Wa hbc hbb0 hcb0,
                add_comm (Fa b b₀),
                hsym_step b₀ hb₀Wa b hbWa c₀ hc₀Wa (Ne.symm hbb0) hc₀b₀.symm hbc0]
    -- Evaluate `T {a, c₀}` on `∑ b ∈ Wa, μ b • v b = 0` to get `((r + 1) * r : F) * Ka = 0`.
    have hKa0 : Ka = 0 := by
      have hc₀a : c₀ ≠ a := (mem_erase.mp hc₀Wa).1
      have hc₀W : c₀ ∈ W := hWa_sub hc₀Wa
      have hT0 : ∑ b ∈ Wa, μ b * T {a, c₀} (v b) = 0 := by
        have := congrArg (T {a, c₀}) hμsum
        simpa [map_sum, map_smul, smul_eq_mul] using this
      have hTc0_c0 : T {a, c₀} (v c₀) = 0 :=
        hT_van {a, c₀} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hc₀a.symm]), card_singleton]) c₀ (by simp)
      have hsplit : ∑ b ∈ Wa, μ b * T {a, c₀} (v b) =
          μ c₀ * T {a, c₀} (v c₀) + ∑ b ∈ Wa.erase c₀, μ b * T {a, c₀} (v b) := by
        conv_lhs => rw [← Finset.insert_erase hc₀Wa]
        rw [Finset.sum_insert (notMem_erase c₀ Wa)]
      rw [hsplit, hTc0_c0, mul_zero, zero_add] at hT0
      set U := Wa.erase c₀
      have hUcard : U.card = r + 1 := by rw [card_erase_of_mem hc₀Wa, hWa_card]; omega
      have hS_zero : ∑ b ∈ U, ∑ q ∈ U.erase b, Fa b q = 0 := by
        have h1 : ∑ b ∈ U, μ b * T {a, c₀} (v b) = - ∑ b ∈ U, ∑ q ∈ U.erase b, Fa b q := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b hbU => ?_
          exact hTac_vb b (mem_erase.mp hbU).2 c₀ hc₀Wa (mem_erase.mp hbU).1
        rw [h1] at hT0
        exact neg_eq_zero.mp hT0
      have hS_swap : ∑ b ∈ U, ∑ q ∈ U.erase b, Fa b q = ∑ b ∈ U, ∑ q ∈ U.erase b, Fa q b := by
        have hrewrite : ∀ f : X → X → F,
            ∑ b ∈ U, ∑ q ∈ U.erase b, f b q =
            ∑ b ∈ U, ∑ q ∈ U, if q ≠ b then f b q else 0 := fun f =>
          Finset.sum_congr rfl fun b _ => by
            rw [← Finset.sum_filter]
            congr 1; ext q; simp [mem_erase, and_comm]
        rw [hrewrite Fa, hrewrite (fun b q => Fa q b), Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases hbq : b = q
        · simp [hbq]
        · simp [hbq, Ne.symm hbq]
      have hdouble : ∑ b ∈ U, ∑ q ∈ U.erase b, (Fa b q + Fa q b) = 0 := by
        simp_rw [Finset.sum_add_distrib, ← hS_swap, hS_zero, add_zero]
      have hconst_sum : ∑ b ∈ U, ∑ q ∈ U.erase b, (Fa b q + Fa q b) = (((r + 1) * r : ℕ) : F) * Ka := by
        have h1 : ∑ b ∈ U, ∑ q ∈ U.erase b, (Fa b q + Fa q b) = ∑ b ∈ U, ∑ _q ∈ U.erase b, Ka :=
          Finset.sum_congr rfl fun b hbU => Finset.sum_congr rfl fun q hq =>
            hconst b (mem_erase.mp hbU).2 q (mem_erase.mp (mem_erase.mp hq).2).2
              (Ne.symm (mem_erase.mp hq).1)
        rw [h1]
        have h2 : ∀ b ∈ U, (∑ _q ∈ U.erase b, Ka) = (r : F) * Ka := by
          intro b hbU
          rw [Finset.sum_const, card_erase_of_mem hbU, hUcard, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, hUcard, nsmul_eq_mul, ← mul_assoc,
            Nat.cast_mul]
      rw [hconst_sum] at hdouble
      exact (mul_eq_zero.mp hdouble).resolve_left hchar
    exact ⟨μ, hμsum, hμne, fun b hbWa c hcWa hbc => (hconst b hbWa c hcWa hbc).trans hKa0⟩
  -- Step 4: `g a b c = 0` for all distinct `a, b, c ∈ W` via `α_R` and 6-step symmetry/antisymmetry.
  have hg_zero : ∀ (a b c : X), a ∈ W → b ∈ W → c ∈ W → a ≠ b → a ≠ c → b ≠ c → g a b c = 0 := by
    intro a b c haW hbW hcW hab hac hbc
    set R := ((W.erase a).erase b).erase c
    have hRW : R ⊆ W := (erase_subset c _).trans ((erase_subset b _).trans (erase_subset a W))
    have hRcard : R.card = r := by
      have h1 : (W.erase a).card = r + 2 := by rw [card_erase_of_mem haW, hWcard]; omega
      have h2 : ((W.erase a).erase b).card = r + 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbW⟩), h1]; omega
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, hcW⟩⟩), h2]; omega
    have haR : a ∉ R := fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
    have hbR : b ∉ R := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
    have hcR : c ∉ R := fun h => (mem_erase.mp h).1 rfl
    obtain ⟨αR, hαR0, hαRne⟩ := exists_hyperplane_vanishing_on_arc hv hRW hRcard haW haR
    -- Helper: for any permutation `(x, y, z)` of `(a, b, c)`, `αR (v y) * g x y z = αR (v z) * g x z y`.
    have hsym_α : ∀ (x y z : X), x ∈ W → y ∈ W → z ∈ W → x ≠ y → x ≠ z → y ≠ z →
        W.erase x = insert y (insert z R) → y ∉ R → z ∉ R →
        αR (v y) * g x y z = αR (v z) * g x z y := by
      intro x y z hxW hyW hzW hxy hxz hyz hWx hyR hzR
      obtain ⟨μ, hμsum, hμne, hμanti⟩ := hweighted_antisymm x hxW
      have hyWx : y ∈ W.erase x := mem_erase.mpr ⟨hxy.symm, hyW⟩
      have hzWx : z ∈ W.erase x := mem_erase.mpr ⟨hxz.symm, hzW⟩
      have hαsum : ∑ q ∈ W.erase x, μ q * αR (v q) = 0 := by
        have := congrArg αR hμsum
        simpa [map_sum, map_smul, smul_eq_mul] using this
      rw [hWx, Finset.sum_insert (by simp [hyz, hyR]), Finset.sum_insert hzR] at hαsum
      have hRsum0 : ∑ q ∈ R, μ q * αR (v q) = 0 :=
        Finset.sum_eq_zero fun q hq => by rw [hαR0 q hq, mul_zero]
      rw [hRsum0, add_zero] at hαsum
      have hanti := hμanti y hyWx z hzWx hyz
      have hmul : μ z * (αR (v y) * g x y z - αR (v z) * g x z y) = 0 := by
        linear_combination αR (v y) * hanti - g x z y * hαsum
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hμne z hzWx))
    have hWa_eq : W.erase a = insert b (insert c R) := by
      ext q; simp only [R, mem_erase, mem_insert]
      constructor
      · rintro ⟨hqa, hqW⟩
        by_cases hqb : q = b
        · exact Or.inl hqb
        · by_cases hqc : q = c
          · exact Or.inr (Or.inl hqc)
          · exact Or.inr (Or.inr ⟨hqc, hqb, hqa, hqW⟩)
      · rintro (rfl | rfl | ⟨_, _, hqa, hqW⟩)
        · exact ⟨hab.symm, hbW⟩
        · exact ⟨hac.symm, hcW⟩
        · exact ⟨hqa, hqW⟩
    have hWb_eq : W.erase b = insert c (insert a R) := by
      ext q; simp only [R, mem_erase, mem_insert]
      constructor
      · rintro ⟨hqb, hqW⟩
        by_cases hqc : q = c
        · exact Or.inl hqc
        · by_cases hqa : q = a
          · exact Or.inr (Or.inl hqa)
          · exact Or.inr (Or.inr ⟨hqc, hqb, hqa, hqW⟩)
      · rintro (rfl | rfl | ⟨_, hqb, _, hqW⟩)
        · exact ⟨hbc.symm, hcW⟩
        · exact ⟨hab, haW⟩
        · exact ⟨hqb, hqW⟩
    have hWc_eq : W.erase c = insert a (insert b R) := by
      ext q; simp only [R, mem_erase, mem_insert]
      constructor
      · rintro ⟨hqc, hqW⟩
        by_cases hqa : q = a
        · exact Or.inl hqa
        · by_cases hqb : q = b
          · exact Or.inr (Or.inl hqb)
          · exact Or.inr (Or.inr ⟨hqc, hqb, hqa, hqW⟩)
      · rintro (rfl | rfl | ⟨hqc, _, _, hqW⟩)
        · exact ⟨hac, haW⟩
        · exact ⟨hbc, hbW⟩
        · exact ⟨hqc, hqW⟩
    have h1 := hsym_α a b c haW hbW hcW hab hac hbc hWa_eq hbR hcR
    have h2 := hsym_α b c a hbW hcW haW hbc hab.symm hac.symm hWb_eq hcR haR
    have h3 := hsym_α c a b hcW haW hbW hac.symm hbc.symm hab hWc_eq haR hbR
    have ha1 := hg_antisymm a b c haW hbW hcW hab hac hbc
    have ha2 := hg_antisymm a c b haW hcW hbW hac hab hbc.symm
    have ha3 := hg_antisymm b c a hbW hcW haW hbc hab.symm hac.symm
    have hαa : αR (v a) ≠ 0 := hαRne a haW haR
    have hαb : αR (v b) ≠ 0 := hαRne b hbW hbR
    have hαc : αR (v c) ≠ 0 := hαRne c hcW hcR
    have h2prod : (2 : F) * (αR (v a) * αR (v b) * g a b c) = 0 := by
      linear_combination αR (v a) * h1 + αR (v a) * αR (v c) * ha2
        - αR (v c) * h3 - αR (v b) * αR (v c) * ha3
        + αR (v b) * h2 + αR (v a) * αR (v b) * ha1
    have hprod0 := (mul_eq_zero.mp h2prod).resolve_left h2ne
    exact (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hαa hαb)
  -- Step 5: `T {a, d} = T {b, d}` for all distinct `a, b, d ∈ W`, hence `T A = 0`.
  have hT_eq : ∀ (a b d : X), a ∈ W → b ∈ W → d ∈ W → a ≠ b → a ≠ d → b ≠ d →
      T {a, d} = T {b, d} := by
    intro a b d haW hbW hdW hab had hbd
    set Q := (W.erase a).erase b
    have hQsub : Q ⊆ W := (erase_subset b _).trans (erase_subset a W)
    have hQcard : Q.card = r + 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbW⟩), card_erase_of_mem haW, hWcard]; omega
    have hdiff0 : T {a, d} - T {b, d} = 0 := by
      refine linearForm_eq_zero_of_arc_vanish hv hQsub hQcard (T {a, d} - T {b, d}) fun c hcQ => ?_
      have hcb : c ≠ b := (mem_erase.mp hcQ).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hcQ).2).1
      have hcW : c ∈ W := hQsub hcQ
      simp only [LinearMap.sub_apply]
      by_cases hcd : c = d
      · subst hcd
        rw [hT_van {a, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
              (by rw [card_insert_of_notMem (by simp [had]), card_singleton]) c (by simp),
            hT_van {b, c} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
              (by rw [card_insert_of_notMem (by simp [hbd]), card_singleton]) c (by simp),
            sub_self]
      · rw [← hg_eq a b c d haW hbW hcW hdW hab hca.symm had hcb.symm hbd hcd,
            hg_zero a b c haW hbW hcW hab hca.symm hcb.symm]
    exact sub_eq_zero.mp hdiff0
  intro A hAW hAcard
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hAcard
  have haW : a ∈ W := hAW (by simp)
  have hbW : b ∈ W := hAW (by simp)
  obtain ⟨U, hUW, hUcard⟩ := Finset.exists_subset_card_eq (by omega : r + 1 ≤ W.card)
  refine linearForm_eq_zero_of_arc_vanish hv hUW hUcard (T {a, b}) fun u huU => ?_
  have huW : u ∈ W := hUW huU
  by_cases hua : u = a
  · subst hua; exact hT_van {u, b} hAW (by rw [card_insert_of_notMem (by simp [hab]), card_singleton]) u (by simp)
  · by_cases hub : u = b
    · subst hub; exact hT_van {a, u} hAW (by rw [card_insert_of_notMem (by simp [hab]), card_singleton]) u (by simp)
    · rw [hT_eq a u b haW huW hbW (Ne.symm hua) hab hub]
      have hsub : ({u, b} : Finset X) ⊆ W := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have hcard : ({u, b} : Finset X).card = 2 := by
        rw [card_insert_of_notMem (by simp [hub]), card_singleton]
      exact hT_van {u, b} hsub hcard u (by simp)

/-! ### Part 4: Abstract `S_K` Vanishing at `r = 5` for `char(F) ∉ {2, 3, 5}` -/

/-- **Theorem 51.5 (Abstract `S_K` Vanishing at `r = 5` for `(30 : F) ≠ 0`)**:
    Over ANY field `F` with `(30 : F) ≠ 0` (i.e. `char(F) ∉ {2, 3, 5}`), on ANY `12`-arc
    `Y ⊂ ℙ^5`, every family `S_K ∈ K^⊥` (`|K| = 4`) in the `4`-matching kernel at every
    `a ∈ Y` vanishes identically (`S_K = 0`). -/
theorem abstract_SK_vanishing_dim5 (h30 : (30 : F) ≠ 0)
    {Y : Finset X} {v : X → (Fin 6 → F)} (hv : IsArcOn Y v) (hYcard : Y.card = 12)
    (S : Finset X → ((Fin 6 → F) →ₗ[F] F))
    (hS_van : ∀ K, K ⊆ Y → K.card = 4 → ∀ k ∈ K, S K (v k) = 0)
    (hS_ker : ∀ a ∈ Y, ∀ P : Fin 4 → X × X, IsPresentedMatching P →
      matchingSupport P ⊆ Y.erase a →
      matchingDiff P (fun K => S K (v a)) = 0) :
    ∀ K, K ⊆ Y → K.card = 4 → S K = 0 := by
  classical
  -- Step A: For every 2-matching P'' in Y and every 2-subset A ⊆ Y \ supp(P''),
  -- `matchingDiff P'' (fun K'' => S (A ∪ K'')) = 0`.
  have h2match : ∀ (a b : X), a ∈ Y → b ∈ Y → a ≠ b →
      ∀ (P'' : Fin 2 → X × X), IsPresentedMatching P'' →
      matchingSupport P'' ⊆ (Y.erase a).erase b →
      matchingDiff P'' (fun K'' => S (insert a (insert b K''))) = 0 := by
    intro a b haY hbY hab P'' hP'' hP''sub
    have hP''Y : matchingSupport P'' ⊆ Y := hP''sub.trans ((erase_subset b _).trans (erase_subset a Y))
    set W := Y \ matchingSupport P''
    have hWsub : W ⊆ Y := sdiff_subset
    have hWcard : W.card = 5 + 3 := by
      rw [card_sdiff_of_subset hP''Y, hYcard, matchingSupport_card hP'']
    have hvW : IsArcOn W v := fun S hSc hSsub => hv S hSc (hSsub.trans hWsub)
    let U : Finset X → ((Fin 6 → F) →ₗ[F] F) := fun A =>
      matchingDiff P'' (fun K'' => S (A ∪ K''))
    have hU0 : ∀ A, A ⊆ W → A.card = 2 → U A = 0 := by
      refine abstract_T2_vanishing (r := 5) (by omega) (by norm_num; exact h30) hvW hWcard U ?_ ?_
      · intro A hAW hAcard c hcA
        rw [matchingDiff_linear_eval]
        unfold matchingDiff
        refine Finset.sum_eq_zero fun ε _ => ?_
        set K'' := transversal P'' ε
        have hK''supp : K'' ⊆ matchingSupport P'' := transversal_subset_support P'' ε
        have hdisj : Disjoint A K'' :=
          disjoint_of_subset_right hK''supp (disjoint_of_subset_left hAW disjoint_sdiff_self_left)
        have hsub : A ∪ K'' ⊆ Y := union_subset (hAW.trans hWsub) (hK''supp.trans hP''Y)
        have hcard : (A ∪ K'').card = 4 := by
          rw [card_union_of_disjoint hdisj, hAcard, transversal_card hP'' ε]
        dsimp only
        rw [hS_van (A ∪ K'') hsub hcard c (mem_union_left K'' hcA), smul_zero]
      · intro u huW P₂ hP₂ hP₂sub
        -- Adjoin the two pairs `P₂ 0` and `P₂ 1` to `P''` to form a 4-matching in `Y.erase u`.
        have hP₂_disj_supp : ∀ (i : Fin 2) (c : Bool),
            (if c then (P₂ i).2 else (P₂ i).1) ∉ matchingSupport P'' := fun i c h =>
          (mem_sdiff.mp ((erase_subset u W) (hP₂sub (Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, rfl⟩)))).2 h
        have hP₂0_ne : (P₂ 0).1 ≠ (P₂ 0).2 := fun heq => by
          have := hP₂ (a₁ := (0, false)) (a₂ := (0, true)) (by simpa using heq)
          exact absurd (congrArg Prod.snd this) (by decide)
        have hP₂1_ne : (P₂ 1).1 ≠ (P₂ 1).2 := fun heq => by
          have := hP₂ (a₁ := (1, false)) (a₂ := (1, true)) (by simpa using heq)
          exact absurd (congrArg Prod.snd this) (by decide)
        let P3 : Fin 3 → X × X := Fin.snoc (α := fun _ : Fin 3 => X × X) P'' (P₂ 0)
        have hP3 : IsPresentedMatching P3 :=
          isPresentedMatching_snoc hP'' hP₂0_ne (hP₂_disj_supp 0 false) (hP₂_disj_supp 0 true)
        have hnot_P3 : ∀ c : Bool, (if c then (P₂ 1).2 else (P₂ 1).1) ∉ matchingSupport P3 := by
          intro c hmem
          obtain ⟨⟨i, c'⟩, _, heq⟩ := Finset.mem_image.mp hmem
          refine Fin.lastCases ?_ ?_ i heq
          · intro heq'
            simp only [P3, Fin.snoc_last] at heq'
            have hpair := hP₂ (a₁ := (0, c')) (a₂ := (1, c)) heq'
            have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst hpair
            exact absurd h01 (by decide)
          · intro j heq'
            simp only [P3, Fin.snoc_castSucc] at heq'
            exact hP₂_disj_supp 1 c (heq' ▸ Finset.mem_image.mpr ⟨(j, c'), Finset.mem_univ _, rfl⟩)
        let P4 : Fin 4 → X × X := Fin.snoc (α := fun _ : Fin 4 => X × X) P3 (P₂ 1)
        have hP4 : IsPresentedMatching P4 :=
          isPresentedMatching_snoc hP3 hP₂1_ne (hnot_P3 false) (hnot_P3 true)
        have hmem_Yu : ∀ (i : Fin 2) (c : Bool),
            (if c then (P₂ i).2 else (P₂ i).1) ∈ Y.erase u := fun i c => by
          have h := hP₂sub (Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, rfl⟩)
          exact mem_erase.mpr ⟨(mem_erase.mp h).1, hWsub (mem_erase.mp h).2⟩
        have hP3sub : matchingSupport P3 ⊆ Y.erase u :=
          matchingSupport_snoc_subset
            (fun z hz => mem_erase.mpr ⟨fun h => (mem_sdiff.mp huW).2 (h ▸ hz), hP''Y hz⟩)
            (by simpa using hmem_Yu 0 false) (by simpa using hmem_Yu 0 true)
        have hP4sub : matchingSupport P4 ⊆ Y.erase u :=
          matchingSupport_snoc_subset hP3sub
            (by simpa using hmem_Yu 1 false) (by simpa using hmem_Yu 1 true)
        have hker4 := hS_ker u (hWsub huW) P4 hP4 hP4sub
        rw [matchingDiff_snoc_pair_gen P3 (P₂ 1).1 (P₂ 1).2 (fun K => S K (v u)),
            matchingDiff_snoc_pair_gen P'' (P₂ 0).1 (P₂ 0).2 (fun K => S (insert (P₂ 1).1 K) (v u)),
            matchingDiff_snoc_pair_gen P'' (P₂ 0).1 (P₂ 0).2 (fun K => S (insert (P₂ 1).2 K) (v u))] at hker4
        -- Expand `matchingDiff P₂ (fun A => U A (v u))` into the same 4 terms!
        have hP₂_expand : matchingDiff P₂ (fun A => U A (v u)) =
            (matchingDiff P'' (fun K'' => S (insert (P₂ 1).1 (insert (P₂ 0).1 K'')) (v u)) -
             matchingDiff P'' (fun K'' => S (insert (P₂ 1).1 (insert (P₂ 0).2 K'')) (v u))) -
            (matchingDiff P'' (fun K'' => S (insert (P₂ 1).2 (insert (P₂ 0).1 K'')) (v u)) -
             matchingDiff P'' (fun K'' => S (insert (P₂ 1).2 (insert (P₂ 0).2 K'')) (v u))) := by
          let P₂' : Fin 1 → X × X := fun _ => P₂ 0
          have hP₂_eq : P₂ = Fin.snoc (α := fun _ : Fin 2 => X × X) P₂' (P₂ 1) := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · exact (Fin.snoc_last (α := fun _ : Fin 2 => X × X) (P₂ 1) P₂').symm
            · intro j; rw [Fin.snoc_castSucc]; simp [P₂', Subsingleton.elim j 0]
          conv_lhs => rw [hP₂_eq]
          rw [matchingDiff_snoc_pair_gen P₂' (P₂ 1).1 (P₂ 1).2 (fun A => U A (v u))]
          have h1step : ∀ d : X, matchingDiff P₂' (fun K' => U (insert d K') (v u)) =
              matchingDiff P'' (fun K'' => S (insert d (insert (P₂ 0).1 K'')) (v u)) -
              matchingDiff P'' (fun K'' => S (insert d (insert (P₂ 0).2 K'')) (v u)) := by
            intro d
            unfold matchingDiff
            let e1 : (Fin 1 → Bool) ≃ Bool :=
              { toFun := fun ε => ε 0
                invFun := fun c _ => c
                left_inv := fun ε => by ext i; rw [Subsingleton.elim i 0]
                right_inv := fun _ => rfl }
            rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool, sub_eq_add_neg, add_comm]
            have hs0 : matchingSign (e1.symm false) = 1 := by
              unfold matchingSign
              have : (Finset.univ.filter fun i : Fin 1 => e1.symm false i = true) = ∅ := by
                ext i; simp [e1]
              rw [this, card_empty]; rfl
            have hs1 : matchingSign (e1.symm true) = -1 := by
              unfold matchingSign
              have : (Finset.univ.filter fun i : Fin 1 => e1.symm true i = true) = Finset.univ := by
                ext i; simp [e1]
              rw [this, card_univ, Fintype.card_fin]; rfl
            have ht0 : transversal P₂' (e1.symm false) = {(P₂ 0).1} := by
              ext z; simp [transversal, P₂', e1]
            have ht1 : transversal P₂' (e1.symm true) = {(P₂ 0).2} := by
              ext z; simp [transversal, P₂', e1]
            rw [hs0, hs1, ht0, ht1, one_smul, neg_smul, one_smul]
            simp only [U, matchingDiff_linear_eval, insert_union, singleton_union]
            rfl
          rw [h1step (P₂ 1).1, h1step (P₂ 1).2]
        rw [hP₂_expand, hker4]
    have haW : a ∈ W := mem_sdiff.mpr ⟨haY, fun h => (mem_erase.mp (mem_erase.mp (hP''sub h)).2).1 rfl⟩
    have hbW : b ∈ W := mem_sdiff.mpr ⟨hbY, fun h => (mem_erase.mp (hP''sub h)).1 rfl⟩
    have hAsub : ({a, b} : Finset X) ⊆ W := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hAcard : ({a, b} : Finset X).card = 2 := by
      rw [card_insert_of_notMem (by simp [hab]), card_singleton]
    have hUab := hU0 {a, b} hAsub hAcard
    simpa [U, insert_union, singleton_union] using hUab
  -- Step B: For any fixed `4`-subset `K ⊆ Y`, pick `a, b ∈ K` and decompose `K'' ↦ S (insert a (insert b K''))`
  -- on `Z = (Y.erase a).erase b` (`|Z| = 10`).
  intro K hKY hKcard
  obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have hKa_card : (K.erase a).card = 3 := by rw [card_erase_of_mem haK, hKcard]
  obtain ⟨b, hbKa⟩ := Finset.card_pos.mp (by omega : 0 < (K.erase a).card)
  have hba : b ≠ a := (mem_erase.mp hbKa).1
  have hbK : b ∈ K := (mem_erase.mp hbKa).2
  have haY : a ∈ Y := hKY haK
  have hbY : b ∈ Y := hKY hbK
  set Z := (Y.erase a).erase b
  have hZcard : Z.card = 10 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hba, hbY⟩), card_erase_of_mem haY, hYcard]
  obtain ⟨g, _, hdecomp⟩ :=
    inMatchingKernel_decomp_submodule (F := F) (M := (Fin 6 → F) →ₗ[F] F) (t := 2)
      (by omega : 2 * 2 ≤ Z.card) (⊤ : Submodule F ((Fin 6 → F) →ₗ[F] F))
      (fun K'' => S (insert a (insert b K''))) (fun _ _ _ => trivial) (h2match a b haY hbY hba.symm)
  let h₀ : (Fin 6 → F) →ₗ[F] F := g 0 ∅
  let h₁ : X → ((Fin 6 → F) →ₗ[F] F) := fun w => g 1 {w}
  have hpair : ∀ u ∈ Z, ∀ w ∈ Z, u ≠ w → S (insert a (insert b {u, w})) = h₀ + h₁ u + h₁ w := by
    intro u huZ w hwZ huw
    have hsub : ({u, w} : Finset X) ⊆ Z := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hcard : ({u, w} : Finset X).card = 2 := by
      rw [card_insert_of_notMem (by simp [huw]), card_singleton]
    have hd := hdecomp {u, w} hsub hcard
    rw [Fin.sum_univ_two] at hd
    rw [hd]
    simp only [Fin.val_zero, Fin.val_one, incOp, powersetCard_zero, Finset.sum_singleton]
    have hpc1 : ({u, w} : Finset X).powersetCard 1 = {{u}, {w}} := by
      ext T
      simp only [mem_powersetCard, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hTsub, hT1⟩
        obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hT1
        have ht := hTsub (mem_singleton_self t)
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨by intro z hz; simp at hz; subst hz; simp, card_singleton u⟩
        · exact ⟨by intro z hz; simp at hz; subst hz; simp, card_singleton w⟩
    rw [hpc1, Finset.sum_pair (fun h => huw (Finset.singleton_injective h))]
    simp only [h₀, h₁, add_assoc]
  have hh1_const : ∀ w₁ ∈ Z, ∀ w₂ ∈ Z, h₁ w₁ = h₁ w₂ := by
    intro w₁ hw₁Z w₂ hw₂Z
    set W' := (Z.erase w₁).erase w₂
    have hW'card : 6 ≤ W'.card := by
      have h1 : (Z.erase w₁).card = 9 := by rw [card_erase_of_mem hw₁Z, hZcard]
      have h2 : (Z.erase w₁).card - 1 ≤ W'.card := by
        dsimp only [W']
        by_cases h : w₂ ∈ Z.erase w₁
        · rw [card_erase_of_mem h]
        · rw [erase_eq_of_notMem h]; omega
      omega
    obtain ⟨U, hUW', hUcard⟩ := Finset.exists_subset_card_eq hW'card
    have hUY : U ⊆ Y := hUW'.trans ((erase_subset w₂ _).trans ((erase_subset w₁ Z).trans
      ((erase_subset b _).trans (erase_subset a Y))))
    have hdiff0 : h₁ w₁ - h₁ w₂ = 0 := by
      refine linearForm_eq_zero_of_arc_vanish hv hUY hUcard (h₁ w₁ - h₁ w₂) fun u huU => ?_
      have huW' : u ∈ W' := hUW' huU
      have huw2 : u ≠ w₂ := (mem_erase.mp huW').1
      have huw1 : u ≠ w₁ := (mem_erase.mp (mem_erase.mp huW').2).1
      have huZ : u ∈ Z := (mem_erase.mp (mem_erase.mp huW').2).2
      have hvan_pair : ∀ w ∈ Z, u ≠ w → S (insert a (insert b {u, w})) (v u) = 0 := by
        intro w hwZ huw
        have hsub : insert a (insert b {u, w}) ⊆ Y := by
          intro z hz; simp at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact haY
          · exact hbY
          · exact ((erase_subset b _).trans (erase_subset a Y)) huZ
          · exact ((erase_subset b _).trans (erase_subset a Y)) hwZ
        have hcard : (insert a (insert b {u, w}) : Finset X).card = 4 := by
          have hua : u ≠ a := (mem_erase.mp (mem_erase.mp huZ).2).1
          have hub : u ≠ b := (mem_erase.mp huZ).1
          have hwa : w ≠ a := (mem_erase.mp (mem_erase.mp hwZ).2).1
          have hwb : w ≠ b := (mem_erase.mp hwZ).1
          rw [card_insert_of_notMem (by simp [hba.symm, hua.symm, hwa.symm]),
              card_insert_of_notMem (by simp [hub.symm, hwb.symm]),
              card_insert_of_notMem (by simp [huw]), card_singleton]
        exact hS_van _ hsub hcard u (by simp)
      have hv1 := hvan_pair w₁ hw₁Z huw1
      have hv2 := hvan_pair w₂ hw₂Z huw2
      rw [hpair u huZ w₁ hw₁Z huw1] at hv1
      rw [hpair u huZ w₂ hw₂Z huw2] at hv2
      simp only [LinearMap.add_apply, LinearMap.sub_apply] at hv1 hv2 ⊢
      linear_combination hv1 - hv2
    exact sub_eq_zero.mp hdiff0
  obtain ⟨w₀, hw₀Z⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  let φ : (Fin 6 → F) →ₗ[F] F := h₀ + h₁ w₀ + h₁ w₀
  have hS_eq_phi : ∀ u ∈ Z, ∀ w ∈ Z, u ≠ w → S (insert a (insert b {u, w})) = φ := by
    intro u huZ w hwZ huw
    rw [hpair u huZ w hwZ huw, hh1_const u huZ w₀ hw₀Z, hh1_const w hwZ w₀ hw₀Z]
  have hphi0 : φ = 0 := by
    obtain ⟨U, hUZ, hUcard⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ Z.card)
    refine linearForm_eq_zero_of_arc_vanish hv
      (hUZ.trans ((erase_subset b _).trans (erase_subset a Y))) hUcard φ fun u huU => ?_
    have huZ : u ∈ Z := hUZ huU
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem huZ, hZcard]; omega : 0 < (Z.erase u).card)
    have hwu : w ≠ u := (mem_erase.mp hw).1
    have hwZ : w ∈ Z := (mem_erase.mp hw).2
    rw [← hS_eq_phi u huZ w hwZ hwu.symm]
    have hsub : insert a (insert b {u, w}) ⊆ Y := by
      intro z hz; simp at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact haY
      · exact hbY
      · exact ((erase_subset b _).trans (erase_subset a Y)) huZ
      · exact ((erase_subset b _).trans (erase_subset a Y)) hwZ
    have hcard : (insert a (insert b {u, w}) : Finset X).card = 4 := by
      have hua : u ≠ a := (mem_erase.mp (mem_erase.mp huZ).2).1
      have hub : u ≠ b := (mem_erase.mp huZ).1
      have hwa : w ≠ a := (mem_erase.mp (mem_erase.mp hwZ).2).1
      have hwb : w ≠ b := (mem_erase.mp hwZ).1
      rw [card_insert_of_notMem (by simp [hba.symm, hua.symm, hwa.symm]),
          card_insert_of_notMem (by simp [hub.symm, hwb.symm]),
          card_insert_of_notMem (by simp [hwu.symm]), card_singleton]
    exact hS_van _ hsub hcard u (by simp)
  have hK''card : ((K.erase a).erase b).card = 2 := by rw [card_erase_of_mem hbKa, hKa_card]
  obtain ⟨u, w, huw, hK''eq⟩ := Finset.card_eq_two.mp hK''card
  have huZ : u ∈ Z := by
    have : u ∈ (K.erase a).erase b := hK''eq ▸ (by simp)
    exact mem_erase.mpr ⟨(mem_erase.mp this).1,
      mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp this).2).1, hKY (mem_erase.mp (mem_erase.mp this).2).2⟩⟩
  have hwZ : w ∈ Z := by
    have : w ∈ (K.erase a).erase b := hK''eq ▸ (by simp)
    exact mem_erase.mpr ⟨(mem_erase.mp this).1,
      mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp this).2).1, hKY (mem_erase.mp (mem_erase.mp this).2).2⟩⟩
  have hK_eq : K = insert a (insert b {u, w}) := by
    rw [← hK''eq, Finset.insert_erase hbKa, Finset.insert_erase haK]
  rw [hK_eq, hS_eq_phi u huZ w hwZ huw, hphi0]

end FiniteFieldFermat.Stage51GeneralRAbstractSKVanishing
