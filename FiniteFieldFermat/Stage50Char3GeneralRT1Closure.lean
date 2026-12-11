import FiniteFieldFermat.Stage49Char3T1Closure

/-!
# Stage 50: General-`r` Characteristic-3 `T1` Reduction & Unconditional `r = 4` Closure

Pure-kernel Lean 4 formalization generalizing `T1` (`ker D_r^{(1)}(Y) ⊆ S_1(Y)` at `|Y| = 2r + 2`
in characteristic `3`) to general dimension `r ≥ 2`, with an unconditional closure at `r = 4` and
its peeled boundary lift `ker D_4^{(e)}(X₀) ⊆ S_e(X₀)` (in particular `ker D_4^{(3)} ⊆ S_3` on
`12`-arcs in `ℙ^4`):

1. **General-`r` Inclusion-Exclusion & Pigeonhole Matching Annihilation (All fields, All `r ≥ 1`)**:
   - `matchingDiff_disjSum_eq_zero`: Any `t`-matching difference annihilates disjoint-complement
     sums `K ↦ ∑ T ∈ (Z \ K).powersetCard b, g T` for every `b < t`.
   - `disjForm_eval_inclusion_exclusion`: For every `r ≥ 1`, `B ⊆ Y` (`|B| = r`), and `a ∈ B`,
     `disjForm Y α x B (v a) = ∑ j ∈ range r, (-1)^j * ∑ T ∈ (B.erase a).powersetCard j, starForm Y α x T (v a)`.

2. **All-`r` Characteristic-3 Reduction (`All r ≥ 2`, `CharP F 3`, `|Y| = 2r + 2`)**:
   - `char3_matching_kernel_disjSum_annihilated`: On a `(2r + 1)`-set `Z` in characteristic `3`,
     every function `f` in the `r`-matching kernel satisfies
     `matchingDiff P' (fun K => ∑ C ∈ (Z \ K).powersetCard r, f C) = 0` for every `(r - 1)`-matching `P'`
     (because `C(3, 1) = 3 ≡ 0`, `C(4, 2) = 6 ≡ 0 (mod 3)`, and `j ≤ r - 3 < r - 1` is killed by `P'`).
   - **Theorem 50.1 (`char3_ker_Dr_1_implies_starForm_matching_kernel`)**: For EVERY `r ≥ 2` and every
     `(2r + 2)`-arc `Y ⊂ ℙ^r` in characteristic `3`, `x ∈ ker D_r^{(1)}(Y)` implies that for every
     `a ∈ Y` and every `(r - 1)`-matching `P'` in `Y.erase a`,
     `matchingDiff P' (fun K => starForm Y α x K (v a)) = 0`.

3. **The `(r + 2)`-Point Linear-Form Lemma & Unconditional `r = 4` Closure**:
   - `pairwise_agree_vanish_self_eq_zero`: On any `(r + 2)`-arc `Q ⊂ F^{r+1}` over any field with
     `((r + 1 : ℕ) : F) ≠ 0`, linear forms `T a` with `T a (v a) = 0` and `T a (v u) = T b (v u)`
     for distinct `a, b, u ∈ Q` satisfy `(r + 1) * M = 0`, hence `T a = 0` for all `a ∈ Q`.
   - **Theorem 50.2 (`abstract_SK_vanishing_dim4`)**: Over any field with `(5 : F) ≠ 0`, on any
     `10`-arc `Y ⊂ ℙ^4`, any family of linear forms `S_K ∈ K^⊥` (`|K| = 3`) in the `3`-matching
     kernel at every `a ∈ Y` vanishes identically (`S_K = 0`).
   - **Theorem 50.3 (`char3_ker_D4_1_implies_S1`)**: Unconditional `T1` closure at `r = 4` in
     characteristic `3`: `ker D_4^{(1)}(Y) ⊆ S_1(Y)` for every `10`-arc `Y ⊂ ℙ^4`.
   - **Theorem 50.4 (`char3_ker_D4_e_implies_Se`) & Corollary 50.5 (`char3_ker_D4_3_implies_S3`)**:
     Unconditional boundary lift `ker D_4^{(e)}(X₀) ⊆ S_e(X₀)` for all `e ≥ 1` (`|X₀| = e + 9`),
     in particular `ker D_4^{(3)}(X₀) ⊆ S_3(X₀)` for every `12`-arc `X₀ ⊂ ℙ^4` in characteristic `3`.
-/

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.ExteriorLiftingTheorems FiniteFieldFermat.LocalMatchingTheorem
  FiniteFieldFermat.BallMDSConjecture FiniteFieldFermat.BallDeBeuleMDS
  FiniteFieldFermat.MDSDualAndBallLemma FiniteFieldFermat.Stage4FanBoundary
  FiniteFieldFermat.Stage4PeelingAndDuality FiniteFieldFermat.Stage4StarTensorReduction
  FiniteFieldFermat.Stage49Char3T1Closure

namespace FiniteFieldFermat.Stage50Char3GeneralRT1Closure

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-! ### Section 1: Pigeonhole Matching Annihilation & General-`r` Inclusion-Exclusion -/

lemma sum_matchingSign_disjoint_eq_zero_of_miss {a : ℕ} {P : Fin a → X × X}
    (I : Finset X) (i₀ : Fin a)
    (hmiss1 : (P i₀).1 ∉ I) (hmiss2 : (P i₀).2 ∉ I) :
    (∑ ε : Fin a → Bool,
      if Disjoint I (transversal P ε) then matchingSign ε else 0) = 0 := by
  let flip : (Fin a → Bool) → (Fin a → Bool) := fun ε => Function.update ε i₀ (!ε i₀)
  have hinv : Function.Involutive flip := by
    intro ε; ext i
    by_cases hi : i = i₀
    · subst hi; simp [flip]
    · simp [flip, Function.update_of_ne hi]
  have hdisj_iff : ∀ ε, Disjoint I (transversal P (flip ε)) ↔ Disjoint I (transversal P ε) := by
    intro ε
    simp only [Finset.disjoint_left]
    constructor <;> intro h x hx hmem <;> obtain ⟨i, _, hxi⟩ := Finset.mem_image.mp hmem
    · apply h hx
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      by_cases hi : i = i₀
      · subst hi
        cases hε : ε i <;> simp [hε] at hxi
        · exact absurd (hxi ▸ hx) hmiss1
        · exact absurd (hxi ▸ hx) hmiss2
      · simpa [flip, Function.update_of_ne hi] using hxi
    · apply h hx
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      by_cases hi : i = i₀
      · subst hi
        cases hε : ε i <;> simp [flip, hε] at hxi
        · exact absurd (hxi ▸ hx) hmiss2
        · exact absurd (hxi ▸ hx) hmiss1
      · simpa [flip, Function.update_of_ne hi] using hxi
  let g : (Fin a → Bool) → ℤ := fun ε =>
    if Disjoint I (transversal P ε) then matchingSign ε else 0
  have hneg : ∀ ε, g (flip ε) = - g ε := by
    intro ε
    by_cases h : Disjoint I (transversal P ε)
    · have h' : Disjoint I (transversal P (flip ε)) := (hdisj_iff ε).mpr h
      simp only [g, h, h', ↓reduceIte, flip, matchingSign_update_not]
    · have h' : ¬ Disjoint I (transversal P (flip ε)) := fun hc => h ((hdisj_iff ε).mp hc)
      simp only [g, h, h', ↓reduceIte, neg_zero]
  have hsum : (∑ ε, g ε) = ∑ ε, g (flip ε) :=
    (Equiv.sum_comp hinv.toPerm g).symm
  have hsum2 : (∑ ε, g (flip ε)) = - ∑ ε, g ε := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

/-- Any `t`-matching difference annihilates the disjoint-complement sum
    `K ↦ ∑ T ∈ (Z \ K).powersetCard b, g T` whenever `b < t`. -/
theorem matchingDiff_disjSum_eq_zero {H : Type*} [AddCommGroup H] {t b : ℕ} (hbt : b < t)
    {Z : Finset X} (P : Fin t → X × X) (hP : IsPresentedMatching P)
    (g : Finset X → H) :
    matchingDiff P (fun K => ∑ T ∈ (Z \ K).powersetCard b, g T) = 0 := by
  unfold matchingDiff
  have h1 : ∀ ε : Fin t → Bool,
      matchingSign ε • (∑ T ∈ (Z \ transversal P ε).powersetCard b, g T) =
      ∑ T ∈ Z.powersetCard b,
        (if Disjoint T (transversal P ε) then matchingSign ε else 0) • g T := by
    intro ε
    rw [Finset.smul_sum]
    have hfilt : (Z \ transversal P ε).powersetCard b =
        (Z.powersetCard b).filter (fun T => Disjoint T (transversal P ε)) := by
      ext T
      simp only [mem_powersetCard, mem_filter, subset_sdiff]
      tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [← Finset.sum_smul]
  have hTcard : T.card < t := by
    rw [(mem_powersetCard.mp hT).2]; exact hbt
  obtain ⟨i₀, hm1, hm2⟩ := exists_missed_pair hP T hTcard
  rw [sum_matchingSign_disjoint_eq_zero_of_miss T i₀ hm1 hm2, zero_smul]

lemma matchingDiff_sum {H : Type*} [AddCommGroup H] {t : ℕ} {ι : Type*}
    (P : Fin t → X × X) (s : Finset ι) (f : ι → Finset X → H) :
    matchingDiff P (fun K => ∑ i ∈ s, f i K) = ∑ i ∈ s, matchingDiff P (f i) := by
  unfold matchingDiff
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

lemma matchingDiff_smul {t : ℕ} (P : Fin t → X × X) (c : F) (f : Finset X → F) :
    matchingDiff P (fun K => c * f K) = c * matchingDiff P f := by
  unfold matchingDiff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [zsmul_eq_mul]
  ring

lemma matchingDiff_linear_eval {r t : ℕ} (P : Fin t → X × X)
    (S : Finset X → ((Fin (r + 1) → F) →ₗ[F] F)) (z : Fin (r + 1) → F) :
    (matchingDiff P S) z = matchingDiff P (fun K => S K z) := by
  unfold matchingDiff
  simp [LinearMap.sum_apply, LinearMap.smul_apply]

/-- **General-`r` Inclusion-Exclusion for `disjForm` Evaluated at `v a` (`a ∈ B`)**:
    For every `r ≥ 1`, `B ⊆ Y` of size `r`, and `a ∈ B`,
    `disjForm Y α x B (v a) = ∑ j ∈ range r, (-1)^j * ∑ T ∈ (B.erase a).powersetCard j, starForm Y α x T (v a)`. -/
theorem disjForm_eval_inclusion_exclusion {r : ℕ} (hr1 : 1 ≤ r)
    {Y B : Finset X} {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F) (hBcard : B.card = r) {a : X} (haB : a ∈ B) :
    disjForm Y α x B (v a) =
      ∑ j ∈ Finset.range r, (-1 : F) ^ j *
        ∑ T ∈ (B.erase a).powersetCard j, starForm Y α x T (v a) := by
  have hRHS_expand :
      ∑ j ∈ Finset.range r, (-1 : F) ^ j *
        ∑ T ∈ (B.erase a).powersetCard j, starForm Y α x T (v a) =
      ∑ C ∈ Y.powersetCard r,
        (∑ j ∈ Finset.range r,
          (-1 : F) ^ j * (((C ∩ B.erase a).powersetCard j).card : F)) *
        (x C * α C (v a)) := by
    have hstep1 : ∀ j ∈ Finset.range r,
        (-1 : F) ^ j * ∑ T ∈ (B.erase a).powersetCard j, starForm Y α x T (v a) =
        ∑ C ∈ Y.powersetCard r,
          ((-1 : F) ^ j * (((C ∩ B.erase a).powersetCard j).card : F)) * (x C * α C (v a)) := by
      intro j _
      have hinner : ∑ T ∈ (B.erase a).powersetCard j, starForm Y α x T (v a) =
          ∑ C ∈ Y.powersetCard r,
            (((C ∩ B.erase a).powersetCard j).card : F) * (x C * α C (v a)) := by
        simp_rw [starForm_apply, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        refine congrArg Finset.card ?_
        ext T
        simp only [mem_filter, mem_powersetCard, subset_inter_iff]
        tauto
      rw [hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_mul]
  rw [hRHS_expand, disjForm_apply]
  have hfilt : (Y \ B).powersetCard r = (Y.powersetCard r).filter (fun C => Disjoint C B) := by
    ext C
    simp only [mem_powersetCard, mem_filter, subset_sdiff]
    tauto
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C hC => ?_
  rcases mem_powersetCard.mp hC with ⟨hCY, hCcard⟩
  by_cases haC : a ∈ C
  · have hα0 : α C (v a) = 0 := hα_van C hCY hCcard a haC
    have hnd : ¬ Disjoint C B := fun hd => Finset.disjoint_left.mp hd haC haB
    simp [hα0, hnd]
  · set M := C ∩ B.erase a
    have hMcard_lt : M.card < r := by
      have hle : M.card ≤ (B.erase a).card := Finset.card_le_card inter_subset_right
      rw [card_erase_of_mem haB, hBcard] at hle
      omega
    have hcoeff :
        ∑ j ∈ Finset.range r, (-1 : F) ^ j * ((M.powersetCard j).card : F) =
        if M = ∅ then 1 else 0 := by
      have hsplit : ∑ j ∈ Finset.range r, (-1 : F) ^ j * ((M.powersetCard j).card : F) =
          ∑ j ∈ Finset.range (M.card + 1), (-1 : F) ^ j * (M.card.choose j : F) := by
        simp_rw [card_powersetCard]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
        rw [Finset.mem_range] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      rw [hsplit]
      by_cases hM : M = ∅
      · simp [hM]
      · simp only [hM, ↓reduceIte]
        have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
        have h0 : ((-1 : F) + 1) ^ M.card = 0 := by
          rw [neg_add_cancel, zero_pow (by omega)]
        rw [add_pow] at h0
        simpa [one_pow, mul_one] using h0
    have hdisj_iff : Disjoint C B ↔ M = ∅ := by
      simp only [M, Finset.disjoint_iff_inter_eq_empty]
      constructor
      · intro h
        exact Finset.subset_empty.mp (h ▸ inter_subset_inter_left (erase_subset a B))
      · intro h
        ext z
        simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hzC hzB
        have hza : z ≠ a := fun hzeq => haC (hzeq ▸ hzC)
        have : z ∈ C ∩ B.erase a := mem_inter.mpr ⟨hzC, mem_erase.mpr ⟨hza, hzB⟩⟩
        rw [h] at this
        exact notMem_empty z this
    rw [hcoeff]
    by_cases hM : M = ∅
    · have hD : Disjoint C B := hdisj_iff.mpr hM
      simp [hM, hD]
    · have hD : ¬ Disjoint C B := fun h => hM (hdisj_iff.mp h)
      simp [hM, hD]

/-! ### Section 2: All-`r` Characteristic-3 Reduction (`ker D_r^{(1)} → starForm` `(r-1)`-Matching Kernel) -/

/-- Double-counting identity for summing `incOp j h` over all `r`-subsets of a `w`-set `W`. -/
lemma sum_powersetCard_incOp {r j : ℕ} (hjr : j ≤ r) {W : Finset X} (h : Finset X → F) :
    ∑ C ∈ W.powersetCard r, incOp j h C =
      ((Nat.choose (W.card - j) (r - j) : ℕ) : F) * ∑ T ∈ W.powersetCard j, h T := by
  unfold incOp
  have hsplit : ∀ C ∈ W.powersetCard r,
      ∑ T ∈ C.powersetCard j, h T = ∑ T ∈ W.powersetCard j, if T ⊆ C then h T else 0 := by
    intro C hC
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_powersetCard, mem_filter]
    exact ⟨fun ⟨hTC, hTj⟩ => ⟨⟨hTC.trans (mem_powersetCard.mp hC).1, hTj⟩, hTC⟩,
      fun ⟨⟨_, hTj⟩, hTC⟩ => ⟨hTC, hTj⟩⟩
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rcases mem_powersetCard.mp hT with ⟨hTW, hTj⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hcard_eq : ((W.powersetCard r).filter (fun C => T ⊆ C)).card =
      ((W \ T).powersetCard (r - j)).card := by
    refine Finset.card_bij (fun C _ => C \ T) ?_ ?_ ?_
    · intro C hC
      rcases mem_filter.mp hC with ⟨hCpc, hTC⟩
      rcases mem_powersetCard.mp hCpc with ⟨hCW, hCr⟩
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff hCW (subset_refl T), ?_⟩
      rw [card_sdiff_of_subset hTC, hCr, hTj]
    · intro C₁ hC₁ C₂ hC₂ heq
      have h1 : T ⊆ C₁ := (mem_filter.mp hC₁).2
      have h2 : T ⊆ C₂ := (mem_filter.mp hC₂).2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
    · intro U hU
      rcases mem_powersetCard.mp hU with ⟨hUWT, hUcard⟩
      have hdisj : Disjoint U T := disjoint_sdiff_self_left.mono_left hUWT
      refine ⟨U ∪ T, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset (hUWT.trans sdiff_subset) hTW, ?_⟩, subset_union_right⟩,
        union_sdiff_cancel_right hdisj⟩
      rw [card_union_of_disjoint hdisj, hUcard, hTj]; omega
  rw [hcard_eq, card_powersetCard, card_sdiff_of_subset hTW, hTj]

/-- **All-`r` Char-3 Matching-Kernel Disjoint-Sum Annihilation**:
    In characteristic `3`, for any `r ≥ 2` and `(2r + 1)`-set `Z`, if `f` lies in the `r`-matching
    kernel on `Z`, then `K ↦ ∑ C ∈ (Z \ K).powersetCard r, f C` lies in the `(r - 1)`-matching
    kernel on `Z`. -/
theorem char3_matching_kernel_disjSum_annihilated [CharP F 3] {r : ℕ} (hr2 : 2 ≤ r)
    {Z : Finset X} (hZcard : Z.card = 2 * r + 1) (f : Finset X → F)
    (hker : ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ Z →
      matchingDiff P f = 0)
    (P' : Fin (r - 1) → X × X) (hP' : IsPresentedMatching P') (hP'sub : matchingSupport P' ⊆ Z) :
    matchingDiff P' (fun K => ∑ C ∈ (Z \ K).powersetCard r, f C) = 0 := by
  obtain ⟨g, _, hdecomp⟩ :=
    inMatchingKernel_decomp_submodule (F := F) (M := F) (t := r) (by omega : 2 * r ≤ Z.card)
      (⊤ : Submodule F F) f (fun _ _ _ => trivial) hker
  have hcongr : matchingDiff P' (fun K => ∑ C ∈ (Z \ K).powersetCard r, f C) =
      matchingDiff P' (fun K =>
        ∑ i : Fin r,
          ((Nat.choose (r + 2 - i.1) (r - i.1) : ℕ) : F) *
            ∑ T ∈ (Z \ K).powersetCard i.1, g i T) := by
    unfold matchingDiff
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    set K := transversal P' ε
    have hKZ : K ⊆ Z := (transversal_subset_support P' ε).trans hP'sub
    have hKcard : K.card = r - 1 := transversal_card hP' ε
    have hWcard : (Z \ K).card = r + 2 := by
      rw [card_sdiff_of_subset hKZ, hZcard, hKcard]; omega
    have hf : ∑ C ∈ (Z \ K).powersetCard r, f C =
        ∑ C ∈ (Z \ K).powersetCard r, ∑ i : Fin r, incOp i.1 (g i) C := by
      refine Finset.sum_congr rfl fun C hC => ?_
      rcases mem_powersetCard.mp hC with ⟨hCW, hCr⟩
      exact hdecomp C (hCW.trans sdiff_subset) hCr
    dsimp only
    rw [hf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_powersetCard_incOp (by omega : i.1 ≤ r) (g i), hWcard]
  rw [hcongr, matchingDiff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [matchingDiff_smul]
  by_cases hi1 : i.1 = r - 1
  · have hchoose : ((Nat.choose (r + 2 - i.1) (r - i.1) : ℕ) : F) = 0 := by
      have h1 : r + 2 - i.1 = 3 := by omega
      have h2 : r - i.1 = 1 := by omega
      rw [h1, h2]
      have : Nat.choose 3 1 = 3 := by decide
      rw [this, CharP.cast_eq_zero F 3]
    rw [hchoose, zero_mul]
  · by_cases hi2 : i.1 = r - 2
    · have hchoose : ((Nat.choose (r + 2 - i.1) (r - i.1) : ℕ) : F) = 0 := by
        have h1 : r + 2 - i.1 = 4 := by omega
        have h2 : r - i.1 = 2 := by omega
        rw [h1, h2]
        have : Nat.choose 4 2 = 3 * 2 := by decide
        rw [this, Nat.cast_mul, CharP.cast_eq_zero F 3, zero_mul]
      rw [hchoose, zero_mul]
    · have hlt : i.1 < r - 1 := by omega
      rw [matchingDiff_disjSum_eq_zero hlt P' hP' (g i), mul_zero]

/-- **Theorem 50.1 (All-`r` Characteristic-3 `T1` Reduction to `starForm` Matching Kernel)**:
    Over ANY field `F` of characteristic `3`, for ANY `r ≥ 2` and ANY `(2r + 2)`-arc `Y ⊂ ℙ^r`,
    if `x ∈ ker D_r^{(1)}(Y)`, then for every `a ∈ Y` and every `(r - 1)`-matching `P'` in
    `Y.erase a`, `matchingDiff P' (fun K => starForm Y α x K (v a)) = 0`. -/
theorem char3_ker_Dr_1_implies_starForm_matching_kernel [CharP F 3] {r : ℕ} (hr2 : 2 ≤ r)
    {Y : Finset X} {v : X → (Fin (r + 1) → F)} (hYcard : Y.card = 2 * r + 2)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F)
    (hker : ∀ u ∈ Y, ∀ P : Fin r → X × X, IsPresentedMatching P →
      matchingSupport P ⊆ Y.erase u →
      matchingDiff P (fun C => x C * α C (v u)) = 0)
    {a : X} (haY : a ∈ Y)
    (P' : Fin (r - 1) → X × X) (hP' : IsPresentedMatching P')
    (hP'sub : matchingSupport P' ⊆ Y.erase a) :
    matchingDiff P' (fun K => starForm Y α x K (v a)) = 0 := by
  have hZcard : (Y.erase a).card = 2 * r + 1 := by
    rw [card_erase_of_mem haY, hYcard]; omega
  have hdisj0 : matchingDiff P' (fun K => ∑ C ∈ (Y.erase a \ K).powersetCard r, x C * α C (v a)) = 0 :=
    char3_matching_kernel_disjSum_annihilated hr2 hZcard (fun C => x C * α C (v a))
      (hker a haY) P' hP' hP'sub
  have hrewrite :
      matchingDiff P' (fun K => ∑ C ∈ (Y.erase a \ K).powersetCard r, x C * α C (v a)) =
      matchingDiff P' (fun K =>
        (∑ j ∈ Finset.range (r - 1),
          (-1 : F) ^ j * incOp j (fun T => starForm Y α x T (v a)) K) +
        (-1 : F) ^ (r - 1) * starForm Y α x K (v a)) := by
    unfold matchingDiff
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    set K := transversal P' ε
    have hKZ : K ⊆ Y.erase a := (transversal_subset_support P' ε).trans hP'sub
    have haK : a ∉ K := fun h => (mem_erase.mp (hKZ h)).1 rfl
    have hKcard : K.card = r - 1 := transversal_card hP' ε
    have hBcard : (insert a K).card = r := by rw [card_insert_of_notMem haK, hKcard]; omega
    have hBerase : (insert a K).erase a = K := erase_insert haK
    have hsdiff : Y \ insert a K = Y.erase a \ K := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_erase, not_or]
      tauto
    have hie := disjForm_eval_inclusion_exclusion (by omega : 1 ≤ r) α hα_van x hBcard
      (mem_insert_self a K)
    rw [disjForm_apply, hsdiff, hBerase] at hie
    dsimp only
    rw [hie]
    have hr_eq : Finset.range r = Finset.range ((r - 1) + 1) := congrArg Finset.range (by omega)
    rw [hr_eq, Finset.sum_range_succ]
    congr 1
    rw [← hKcard, powersetCard_self, Finset.sum_singleton]
  rw [hrewrite] at hdisj0
  have hadd : matchingDiff P' (fun K =>
      (∑ j ∈ Finset.range (r - 1),
        (-1 : F) ^ j * incOp j (fun T => starForm Y α x T (v a)) K) +
      (-1 : F) ^ (r - 1) * starForm Y α x K (v a)) =
      (∑ j ∈ Finset.range (r - 1),
        (-1 : F) ^ j * matchingDiff P' (incOp j (fun T => starForm Y α x T (v a)))) +
      (-1 : F) ^ (r - 1) * matchingDiff P' (fun K => starForm Y α x K (v a)) := by
    have h1 : matchingDiff P' (fun K =>
        (∑ j ∈ Finset.range (r - 1),
          (-1 : F) ^ j * incOp j (fun T => starForm Y α x T (v a)) K) +
        (-1 : F) ^ (r - 1) * starForm Y α x K (v a)) =
        matchingDiff P' (fun K => ∑ j ∈ Finset.range (r - 1),
          (-1 : F) ^ j * incOp j (fun T => starForm Y α x T (v a)) K) +
        matchingDiff P' (fun K => (-1 : F) ^ (r - 1) * starForm Y α x K (v a)) := by
      unfold matchingDiff
      simp_rw [smul_add, Finset.sum_add_distrib]
    rw [h1, matchingDiff_sum, matchingDiff_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => matchingDiff_smul P' ((-1 : F) ^ j) _
  rw [hadd] at hdisj0
  have hlow : ∑ j ∈ Finset.range (r - 1),
      (-1 : F) ^ j * matchingDiff P' (incOp j (fun T => starForm Y α x T (v a))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [matchingDiff_incOp_eq_zero (Finset.mem_range.mp hj) P' hP', mul_zero]
  rw [hlow, zero_add] at hdisj0
  have hsign : (-1 : F) ^ (r - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hdisj0).resolve_left hsign

/-! ### Section 3: The `(r + 2)`-Point Linear-Form Lemma & Unconditional `r = 4` Closure -/

/-- Any `(r + 2)`-subset `Q` of an arc `v : X → F^{r+1}` satisfies a linear dependence
    `∑ u ∈ Q, lam u • v u = 0` with every coefficient `lam u ≠ 0`. -/
lemma arc_unique_dep_all_nonzero {r : ℕ} {Y Q : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn Y v) (hQsub : Q ⊆ Y) (hQcard : Q.card = r + 2) :
    ∃ lam : X → F, (∀ u ∈ Q, lam u ≠ 0) ∧ ∑ u ∈ Q, lam u • v u = 0 := by
  classical
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀Q⟩ := hQne
  set S := Q.erase u₀
  have hSsub : S ⊆ Y := (erase_subset u₀ Q).trans hQsub
  have hScard : S.card = r + 1 := by rw [card_erase_of_mem hu₀Q, hQcard]; omega
  obtain ⟨c, hc⟩ := arc_span_repr hv hSsub hScard (v u₀)
  let lam : X → F := fun u => if u = u₀ then -1 else c u
  refine ⟨lam, ?_, ?_⟩
  · intro u huQ hlam0
    by_cases hu0 : u = u₀
    · simp only [lam, hu0, ↓reduceIte] at hlam0
      exact neg_ne_zero.mpr one_ne_zero hlam0
    · have hcu : c u = 0 := by simpa [lam, hu0] using hlam0
      set S' := insert u₀ (S.erase u)
      have huS : u ∈ S := mem_erase.mpr ⟨hu0, huQ⟩
      have hu₀S' : u₀ ∉ S.erase u := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
      have hS'sub : S' ⊆ Y := insert_subset (hQsub hu₀Q) ((erase_subset u S).trans hSsub)
      have hS'card : S'.card = r + 1 := by
        rw [card_insert_of_notMem hu₀S', card_erase_of_mem huS, hScard]; omega
      have hsum_S' : ∑ w ∈ S', lam w • v w = 0 := by
        have hQ_eq : Q = insert u S' := by
          ext w
          simp only [S', S, mem_insert, mem_erase]
          by_cases hw0 : w = u₀
          · subst hw0; simp [hu₀Q]
          · by_cases hwu : w = u
            · subst hwu; simp [huQ]
            · simp [hw0, hwu]
        have hu_not_S' : u ∉ S' := by
          simp only [S', mem_insert, mem_erase, not_or, not_and]
          exact ⟨hu0, fun h => absurd rfl h⟩
        have hQsum : ∑ w ∈ Q, lam w • v w = 0 := by
          rw [← Finset.insert_erase hu₀Q, Finset.sum_insert (notMem_erase u₀ Q)]
          have hSsum : ∑ w ∈ S, lam w • v w = v u₀ := by
            rw [← hc]
            refine Finset.sum_congr rfl fun w hw => ?_
            have hw0 : w ≠ u₀ := (mem_erase.mp hw).1
            simp [lam, hw0]
          change lam u₀ • v u₀ + ∑ w ∈ S, lam w • v w = 0
          rw [hSsum]
          simp [lam]
        rw [hQ_eq, Finset.sum_insert hu_not_S', hlam0, zero_smul, zero_add] at hQsum
        exact hQsum
      let A : Matrix (Fin (r + 1)) (Fin (r + 1)) F := arcCols v S' hS'card
      have hAunit : IsUnit A.det := hv S' hS'card hS'sub
      let e := S'.orderEmbOfFin hS'card
      let y : Fin (r + 1) → F := fun k => lam (e k)
      have hAy : A.mulVec y = 0 := by
        ext i
        simp only [A, y, Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply, Pi.zero_apply]
        have hhi := congrFun hsum_S' i
        rw [Finset.sum_apply] at hhi
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hhi
        rw [← hhi]
        let equiv : Fin (r + 1) ≃ {w // w ∈ S'} :=
          Equiv.ofBijective (fun k => ⟨e k, S'.orderEmbOfFin_mem hS'card k⟩)
            ⟨fun a b hab => e.injective (congrArg Subtype.val hab),
             fun ⟨w, hw⟩ => by
               have hr : w ∈ Set.range e := by rw [S'.range_orderEmbOfFin hS'card]; exact hw
               obtain ⟨k, hk⟩ := hr
               exact ⟨k, Subtype.ext hk⟩⟩
        rw [← Finset.sum_coe_sort S', ← Equiv.sum_comp equiv]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hy0 : y = 0 := by
        calc y = (1 : Matrix _ _ F).mulVec y := (Matrix.one_mulVec y).symm
          _ = (A⁻¹ * A).mulVec y := by rw [Matrix.nonsing_inv_mul A hAunit]
          _ = A⁻¹.mulVec (A.mulVec y) := (Matrix.mulVec_mulVec y A⁻¹ A).symm
          _ = 0 := by rw [hAy, Matrix.mulVec_zero]
      have hu₀_range : u₀ ∈ Set.range e := by
        rw [S'.range_orderEmbOfFin hS'card]
        exact mem_insert_self u₀ _
      obtain ⟨k₀, hk₀⟩ := hu₀_range
      have hk0 : lam u₀ = 0 := by
        have := congrFun hy0 k₀
        simpa [y, hk₀] using this
      simp only [lam, ↓reduceIte] at hk0
      exact neg_ne_zero.mpr one_ne_zero hk0
  · rw [← Finset.insert_erase hu₀Q, Finset.sum_insert (notMem_erase u₀ Q)]
    have hSsum : ∑ w ∈ S, lam w • v w = v u₀ := by
      rw [← hc]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw0 : w ≠ u₀ := (mem_erase.mp hw).1
      simp [lam, hw0]
    change lam u₀ • v u₀ + ∑ w ∈ S, lam w • v w = 0
    rw [hSsum]
    simp [lam]

/-- **The `(r + 2)`-Point Linear-Form Lemma**:
    On any `(r + 2)`-subset `Q` of an arc `v : X → F^{r+1}` over a field with `((r + 1 : ℕ) : F) ≠ 0`,
    if linear forms `T a` (`a ∈ Q`) satisfy `T a (v a) = 0` and `T a (v u) = T b (v u)` whenever
    `u ≠ a` and `u ≠ b`, then `T a = 0` for every `a ∈ Q`. -/
theorem pairwise_agree_vanish_self_eq_zero {r : ℕ} {Y Q : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn Y v) (hQsub : Q ⊆ Y) (hQcard : Q.card = r + 2)
    (hchar : ((r + 1 : ℕ) : F) ≠ 0)
    (T : X → ((Fin (r + 1) → F) →ₗ[F] F))
    (hself : ∀ a ∈ Q, T a (v a) = 0)
    (hagree : ∀ a ∈ Q, ∀ b ∈ Q, ∀ u ∈ Q, u ≠ a → u ≠ b → T a (v u) = T b (v u)) :
    ∀ a ∈ Q, T a = 0 := by
  classical
  obtain ⟨lam, hlam_ne, hlam_sum⟩ := arc_unique_dep_all_nonzero hv hQsub hQcard
  have hex_other : ∀ u ∈ Q, ∃ b ∈ Q, b ≠ u := by
    intro u huQ
    have hpos : 0 < (Q.erase u).card := by rw [card_erase_of_mem huQ, hQcard]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    exact ⟨b, (mem_erase.mp hb).2, (mem_erase.mp hb).1⟩
  let g : X → F := fun u =>
    if hu : u ∈ Q then T (hex_other u hu).choose (v u) else 0
  have hT_eq_g : ∀ a ∈ Q, ∀ u ∈ Q, u ≠ a → T a (v u) = g u := by
    intro a haQ u huQ hua
    simp only [g, huQ, ↓reduceDIte]
    have hb := (hex_other u huQ).choose_spec
    exact hagree a haQ _ hb.1 u huQ hua hb.2.symm
  set M : F := ∑ u ∈ Q, lam u * g u
  have hlam_g : ∀ a ∈ Q, lam a * g a = M := by
    intro a haQ
    have h0 : T a (∑ u ∈ Q, lam u • v u) = 0 := by rw [hlam_sum, map_zero]
    rw [map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    have hsplit : ∑ u ∈ Q, lam u * T a (v u) = ∑ u ∈ Q.erase a, lam u * g u := by
      conv_lhs => rw [← Finset.insert_erase haQ]
      rw [Finset.sum_insert (notMem_erase a Q), hself a haQ, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hT_eq_g a haQ u (mem_erase.mp hu).2 (mem_erase.mp hu).1]
    rw [hsplit] at h0
    have hM_split : M = lam a * g a + ∑ u ∈ Q.erase a, lam u * g u := by
      dsimp only [M]
      conv_lhs => rw [← Finset.insert_erase haQ]
      rw [Finset.sum_insert (notMem_erase a Q)]
    rw [h0, add_zero] at hM_split
    exact hM_split.symm
  have hM_eq : M = ((r + 2 : ℕ) : F) * M := by
    calc M = ∑ a ∈ Q, lam a * g a := rfl
      _ = ∑ _a ∈ Q, M := Finset.sum_congr rfl fun a ha => hlam_g a ha
      _ = (Q.card : F) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((r + 2 : ℕ) : F) * M := by rw [hQcard]
  have hM0 : M = 0 := by
    have hmul : ((r + 1 : ℕ) : F) * M = 0 := by
      have hcast : ((r + 2 : ℕ) : F) = ((r + 1 : ℕ) : F) + 1 := by push_cast; ring
      rw [hcast] at hM_eq
      linear_combination -hM_eq
    exact (mul_eq_zero.mp hmul).resolve_left hchar
  have hg0 : ∀ u ∈ Q, g u = 0 := by
    intro u huQ
    have h := hlam_g u huQ
    rw [hM0] at h
    exact (mul_eq_zero.mp h).resolve_left (hlam_ne u huQ)
  intro a haQ
  have hSsub : Q.erase a ⊆ Y := (erase_subset a Q).trans hQsub
  have hScard : (Q.erase a).card = r + 1 := by rw [card_erase_of_mem haQ, hQcard]; omega
  refine linearForm_eq_zero_of_arc_vanish hv hSsub hScard (T a) fun u hu => ?_
  rw [hT_eq_g a haQ u (mem_erase.mp hu).2 (mem_erase.mp hu).1, hg0 u (mem_erase.mp hu).2]

/-- Appending a disjoint pair `(a, b)` to a `2`-matching `P'` produces a `3`-matching `P`
    whose `matchingDiff` is `matchingDiff P' (f ∘ insert a) - matchingDiff P' (f ∘ insert b)`. -/
lemma matchingDiff_snoc_pair {H : Type*} [AddCommGroup H]
    (P' : Fin 2 → X × X) (a b : X)
    (f : Finset X → H) :
    let P : Fin 3 → X × X := Fin.snoc P' (a, b)
    matchingDiff P f =
      matchingDiff P' (fun K' => f (insert a K')) -
      matchingDiff P' (fun K' => f (insert b K')) := by
  intro P
  have hsnoc_last_bool : ∀ (ε' : Fin 2 → Bool) (c : Bool),
      Fin.snoc (α := fun _ : Fin 3 => Bool) ε' c (Fin.last 2) = c :=
    fun ε' c => Fin.snoc_last (α := fun _ : Fin 3 => Bool) c ε'
  have hsnoc_cast_bool : ∀ (ε' : Fin 2 → Bool) (c : Bool) (j : Fin 2),
      Fin.snoc (α := fun _ : Fin 3 => Bool) ε' c j.castSucc = ε' j :=
    fun ε' c j => Fin.snoc_castSucc (α := fun _ : Fin 3 => Bool) c ε' j
  have hP_last : P (Fin.last 2) = (a, b) := Fin.snoc_last (α := fun _ : Fin 3 => X × X) (a, b) P'
  have hP_cast : ∀ j : Fin 2, P j.castSucc = P' j :=
    fun j => Fin.snoc_castSucc (α := fun _ : Fin 3 => X × X) (a, b) P' j
  unfold matchingDiff
  let equiv : (Fin 3 → Bool) ≃ (Fin 2 → Bool) × Bool :=
    { toFun := fun ε => (fun i => ε i.castSucc, ε (Fin.last 2))
      invFun := fun p => Fin.snoc (α := fun _ : Fin 3 => Bool) p.1 p.2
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
  have hsign_false : ∀ ε' : Fin 2 → Bool,
      matchingSign (Fin.snoc (α := fun _ : Fin 3 => Bool) ε' false) = matchingSign ε' := by
    intro ε'
    unfold matchingSign
    congr 1
    symm
    refine Finset.card_bij (fun (i : Fin 2) _ => (i.castSucc : Fin 3)) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [hsnoc_cast_bool]; exact hi
    · intro i _ j _ hij
      exact Fin.castSucc_injective 2 hij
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
  have hsign_true : ∀ ε' : Fin 2 → Bool,
      matchingSign (Fin.snoc (α := fun _ : Fin 3 => Bool) ε' true) = - matchingSign ε' := by
    intro ε'
    have hupd : Function.update (Fin.snoc (α := fun _ : Fin 3 => Bool) ε' false) (Fin.last 2)
        (!(Fin.snoc (α := fun _ : Fin 3 => Bool) ε' false (Fin.last 2))) =
        Fin.snoc (α := fun _ : Fin 3 => Bool) ε' true := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Function.update_self, hsnoc_last_bool, hsnoc_last_bool]; rfl
      · intro j
        rw [Function.update_of_ne (Fin.castSucc_ne_last j), hsnoc_cast_bool, hsnoc_cast_bool]
    rw [← hupd, matchingSign_update_not, hsign_false]
  have htrans : ∀ (ε' : Fin 2 → Bool) (c : Bool),
      transversal P (Fin.snoc (α := fun _ : Fin 3 => Bool) ε' c) =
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
      · exact ⟨Fin.last 2, by rw [hsnoc_last_bool, hP_last]⟩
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

/-- **Theorem 50.2 (Abstract `S_K` Vanishing at `r = 4` for `5 ≠ 0`)**:
    Over ANY field `F` with `(5 : F) ≠ 0`, on ANY `10`-arc `Y ⊂ ℙ^4`, if a family of linear forms
    `S : Finset X → ((Fin 5 → F) →ₗ[F] F)` satisfies `S K (v k) = 0` for all `k ∈ K` (`|K| = 3`)
    and `matchingDiff P (fun K => S K (v a)) = 0` for every `a ∈ Y` and `3`-matching `P` in
    `Y.erase a`, then `S K = 0` for every `3`-subset `K ⊆ Y`. -/
theorem abstract_SK_vanishing_dim4 (h5 : (5 : F) ≠ 0)
    {Y : Finset X} {v : X → (Fin 5 → F)} (hv : IsArcOn Y v) (hYcard : Y.card = 10)
    (S : Finset X → ((Fin 5 → F) →ₗ[F] F))
    (hS_van : ∀ K, K ⊆ Y → K.card = 3 → ∀ k ∈ K, S K (v k) = 0)
    (hS_ker : ∀ a ∈ Y, ∀ P : Fin 3 → X × X, IsPresentedMatching P →
      matchingSupport P ⊆ Y.erase a →
      matchingDiff P (fun K => S K (v a)) = 0) :
    ∀ K, K ⊆ Y → K.card = 3 → S K = 0 := by
  classical
  -- Step A: For every 2-matching P' in Y and a ∈ Y \ supp(P'), matchingDiff P' (S ∘ insert a) = 0.
  have h2match : ∀ (a : X), a ∈ Y →
      ∀ (P' : Fin 2 → X × X), IsPresentedMatching P' → matchingSupport P' ⊆ Y.erase a →
      matchingDiff P' (fun K' => S (insert a K')) = 0 := by
    intro a haY P' hP' hP'sub
    have hP'Y : matchingSupport P' ⊆ Y := hP'sub.trans (erase_subset a Y)
    set Q := Y \ matchingSupport P'
    have hQsub : Q ⊆ Y := sdiff_subset
    have hQcard : Q.card = 4 + 2 := by
      rw [card_sdiff_of_subset hP'Y, hYcard, matchingSupport_card hP']
    have haQ : a ∈ Q := mem_sdiff.mpr ⟨haY, fun h => (mem_erase.mp (hP'sub h)).1 rfl⟩
    let T : X → ((Fin 5 → F) →ₗ[F] F) := fun c => matchingDiff P' (fun K' => S (insert c K'))
    have hchar : ((4 + 1 : ℕ) : F) ≠ 0 := by norm_num; exact h5
    refine pairwise_agree_vanish_self_eq_zero hv hQsub hQcard hchar T ?_ ?_ a haQ
    · intro c hcQ
      rw [matchingDiff_linear_eval]
      unfold matchingDiff
      refine Finset.sum_eq_zero fun ε _ => ?_
      set K' := transversal P' ε
      have hK'supp : K' ⊆ matchingSupport P' := transversal_subset_support P' ε
      have hcK' : c ∉ K' := fun h => (mem_sdiff.mp hcQ).2 (hK'supp h)
      have hsub : insert c K' ⊆ Y := insert_subset (hQsub hcQ) (hK'supp.trans hP'Y)
      have hcard : (insert c K').card = 3 := by
        rw [card_insert_of_notMem hcK', transversal_card hP' ε]
      dsimp only
      rw [hS_van (insert c K') hsub hcard c (mem_insert_self c K'), smul_zero]
    · intro c₁ hc₁Q c₂ hc₂Q u huQ huc₁ huc₂
      by_cases hc12 : c₁ = c₂
      · subst hc12; rfl
      · let P : Fin 3 → X × X := Fin.snoc P' (c₁, c₂)
        have hP : IsPresentedMatching P := by
          intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
          have hnot_supp : ∀ c ∈ Q, ∀ j : Fin 2, ∀ b : Bool,
              (if b then (P' j).2 else (P' j).1) ≠ c := by
            intro c hcQ j b h
            exact (mem_sdiff.mp hcQ).2 (h ▸ Finset.mem_image.mpr ⟨(j, b), Finset.mem_univ _, rfl⟩)
          revert heq
          refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
          · -- both last
            intro heq
            cases b₁ <;> cases b₂ <;> simp [P] at heq ⊢
            · exact absurd heq hc12
            · exact absurd heq.symm hc12
          · -- last vs castSucc
            intro j₂ heq
            cases b₁ <;> simp [P, Fin.snoc_castSucc] at heq
            · exact absurd heq.symm (hnot_supp c₁ hc₁Q j₂ b₂)
            · exact absurd heq.symm (hnot_supp c₂ hc₂Q j₂ b₂)
          · -- castSucc vs last
            intro j₁ heq
            cases b₂ <;> simp [P, Fin.snoc_castSucc] at heq
            · exact absurd heq (hnot_supp c₁ hc₁Q j₁ b₁)
            · exact absurd heq (hnot_supp c₂ hc₂Q j₁ b₁)
          · -- both castSucc
            intro j₁ j₂ heq
            simp only [P, Fin.snoc_castSucc] at heq
            have h := hP' (a₁ := (j₂, b₁)) (a₂ := (j₁, b₂)) heq
            have h1 : j₂ = j₁ := congrArg Prod.fst h
            have h2 : b₁ = b₂ := congrArg Prod.snd h
            exact Prod.ext (congrArg Fin.castSucc h1) h2
        have hPsub : matchingSupport P ⊆ Y.erase u := by
          intro z hz
          obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hz
          refine Fin.lastCases ?_ ?_ i
          · cases b <;> simp only [P, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
            · exact mem_erase.mpr ⟨huc₁.symm, hQsub hc₁Q⟩
            · exact mem_erase.mpr ⟨huc₂.symm, hQsub hc₂Q⟩
          · intro j
            have hj : (if b then (P' j).2 else (P' j).1) ∈ matchingSupport P' :=
              Finset.mem_image.mpr ⟨(j, b), Finset.mem_univ _, rfl⟩
            have hne : (if b then (P' j).2 else (P' j).1) ≠ u :=
              fun heq => (mem_sdiff.mp huQ).2 (heq ▸ hj)
            simpa [P] using mem_erase.mpr ⟨hne, hP'Y hj⟩
        have hdiff0 := hS_ker u (hQsub huQ) P hP hPsub
        have hsnoc := matchingDiff_snoc_pair P' c₁ c₂ (fun K => S K (v u))
        dsimp only at hsnoc
        rw [hsnoc] at hdiff0
        have hsub0 : T c₁ (v u) - T c₂ (v u) = 0 := by
          simpa [T, matchingDiff_linear_eval] using hdiff0
        exact sub_eq_zero.mp hsub0
  -- Step B: For each fixed a ∈ Y, decompose K' ↦ S (insert a K') on Z = Y.erase a.
  intro K hKY hKcard
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haK⟩ := hKne
  have haY : a ∈ Y := hKY haK
  set Z := Y.erase a
  have hZcard : Z.card = 9 := by rw [card_erase_of_mem haY, hYcard]
  obtain ⟨g, _, hdecomp⟩ :=
    inMatchingKernel_decomp_submodule (F := F) (M := (Fin 5 → F) →ₗ[F] F) (t := 2)
      (by omega : 2 * 2 ≤ Z.card) (⊤ : Submodule F ((Fin 5 → F) →ₗ[F] F))
      (fun K' => S (insert a K')) (fun _ _ _ => trivial) (h2match a haY)
  let h₀ : (Fin 5 → F) →ₗ[F] F := g 0 ∅
  let h₁ : X → ((Fin 5 → F) →ₗ[F] F) := fun w => g 1 {w}
  have hpair : ∀ u ∈ Z, ∀ w ∈ Z, u ≠ w → S (insert a {u, w}) = h₀ + h₁ u + h₁ w := by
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
  -- Show h₁ w₁ = h₁ w₂ for all w₁, w₂ ∈ Z.
  have hh1_const : ∀ w₁ ∈ Z, ∀ w₂ ∈ Z, h₁ w₁ = h₁ w₂ := by
    intro w₁ hw₁Z w₂ hw₂Z
    set W := (Z.erase w₁).erase w₂
    have hWcard : 5 ≤ W.card := by
      have h1 : (Z.erase w₁).card = 8 := by rw [card_erase_of_mem hw₁Z, hZcard]
      have h2 : (Z.erase w₁).card - 1 ≤ W.card := by
        dsimp only [W]
        by_cases h : w₂ ∈ Z.erase w₁
        · rw [card_erase_of_mem h]
        · rw [erase_eq_of_notMem h]; omega
      omega
    obtain ⟨U, hUW, hUcard⟩ := Finset.exists_subset_card_eq hWcard
    have hUY : U ⊆ Y := hUW.trans ((erase_subset w₂ _).trans ((erase_subset w₁ Z).trans (erase_subset a Y)))
    have hdiff0 : h₁ w₁ - h₁ w₂ = 0 := by
      refine linearForm_eq_zero_of_arc_vanish hv hUY hUcard (h₁ w₁ - h₁ w₂) fun u huU => ?_
      have huW : u ∈ W := hUW huU
      have huw2 : u ≠ w₂ := (mem_erase.mp huW).1
      have huw1 : u ≠ w₁ := (mem_erase.mp (mem_erase.mp huW).2).1
      have huZ : u ∈ Z := (mem_erase.mp (mem_erase.mp huW).2).2
      have hv1 : S (insert a {u, w₁}) (v u) = 0 := by
        have hsub : insert a {u, w₁} ⊆ Y := by
          intro z hz; simp at hz
          rcases hz with rfl | rfl | rfl
          · exact haY
          · exact (erase_subset a Y) huZ
          · exact (erase_subset a Y) hw₁Z
        have hcard : (insert a {u, w₁} : Finset X).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem (by simp [huw1]), card_singleton]
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨(mem_erase.mp huZ).1.symm, (mem_erase.mp hw₁Z).1.symm⟩
        exact hS_van _ hsub hcard u (by simp)
      have hv2 : S (insert a {u, w₂}) (v u) = 0 := by
        have hsub : insert a {u, w₂} ⊆ Y := by
          intro z hz; simp at hz
          rcases hz with rfl | rfl | rfl
          · exact haY
          · exact (erase_subset a Y) huZ
          · exact (erase_subset a Y) hw₂Z
        have hcard : (insert a {u, w₂} : Finset X).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem (by simp [huw2]), card_singleton]
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨(mem_erase.mp huZ).1.symm, (mem_erase.mp hw₂Z).1.symm⟩
        exact hS_van _ hsub hcard u (by simp)
      rw [hpair u huZ w₁ hw₁Z huw1] at hv1
      rw [hpair u huZ w₂ hw₂Z huw2] at hv2
      simp only [LinearMap.add_apply, LinearMap.sub_apply] at hv1 hv2 ⊢
      linear_combination hv1 - hv2
    exact sub_eq_zero.mp hdiff0
  -- Hence K' ↦ S (insert a K') is constant φ on all 2-subsets of Z, and φ vanishes on all of Z.
  have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w₀, hw₀Z⟩ := hZne
  let φ : (Fin 5 → F) →ₗ[F] F := h₀ + h₁ w₀ + h₁ w₀
  have hS_eq_phi : ∀ u ∈ Z, ∀ w ∈ Z, u ≠ w → S (insert a {u, w}) = φ := by
    intro u huZ w hwZ huw
    rw [hpair u huZ w hwZ huw, hh1_const u huZ w₀ hw₀Z, hh1_const w hwZ w₀ hw₀Z]
  have hphi0 : φ = 0 := by
    obtain ⟨U, hUZ, hUcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ Z.card)
    refine linearForm_eq_zero_of_arc_vanish hv (hUZ.trans (erase_subset a Y)) hUcard φ fun u huU => ?_
    have huZ : u ∈ Z := hUZ huU
    have hpos : 0 < (Z.erase u).card := by rw [card_erase_of_mem huZ, hZcard]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwu : w ≠ u := (mem_erase.mp hw).1
    have hwZ : w ∈ Z := (mem_erase.mp hw).2
    rw [← hS_eq_phi u huZ w hwZ hwu.symm]
    have hsub : insert a {u, w} ⊆ Y := by
      intro z hz; simp at hz
      rcases hz with rfl | rfl | rfl
      · exact haY
      · exact (erase_subset a Y) huZ
      · exact (erase_subset a Y) hwZ
    have hcard : (insert a {u, w} : Finset X).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem (by simp [hwu.symm]), card_singleton]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(mem_erase.mp huZ).1.symm, (mem_erase.mp hwZ).1.symm⟩
    exact hS_van _ hsub hcard u (by simp)
  have hK'card : (K.erase a).card = 2 := by rw [card_erase_of_mem haK, hKcard]
  obtain ⟨u, w, huw, hK'eq⟩ := Finset.card_eq_two.mp hK'card
  have huZ : u ∈ Z := by
    have : u ∈ K.erase a := hK'eq ▸ (by simp)
    exact mem_erase.mpr ⟨(mem_erase.mp this).1, hKY (mem_erase.mp this).2⟩
  have hwZ : w ∈ Z := by
    have : w ∈ K.erase a := hK'eq ▸ (by simp)
    exact mem_erase.mpr ⟨(mem_erase.mp this).1, hKY (mem_erase.mp this).2⟩
  have hK_eq : K = insert a {u, w} := by rw [← hK'eq, Finset.insert_erase haK]
  rw [hK_eq, hS_eq_phi u huZ w hwZ huw, hphi0]

/-- **Theorem 50.3 (Unconditional Closure of `T1` at `r = 4` in Characteristic `3`)**:
    Over ANY field `F` of characteristic `3`, for ANY `10`-arc `Y ⊂ ℙ^4`, every
    `x ∈ ker D_4^{(1)}(Y)` unconditionally satisfies `StarTensorSystem 1 Y α x` (`S_1(Y)`). -/
theorem char3_ker_D4_1_implies_S1 [CharP F 3] {Y : Finset X} {v : X → (Fin 5 → F)}
    (hv : IsArcOn Y v) (hYcard : Y.card = 10)
    (α : Finset X → (Fin 5 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 4 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F)
    (hker : ∀ u ∈ Y, ∀ P : Fin 4 → X × X, IsPresentedMatching P →
      matchingSupport P ⊆ Y.erase u →
      matchingDiff P (fun C => x C * α C (v u)) = 0) :
    StarTensorSystem 1 Y α x := by
  have h5 : (5 : F) ≠ 0 := by
    intro h
    have hcast : ((5 : ℕ) : F) = 0 := by simpa using h
    have hdvd : 3 ∣ 5 := (CharP.cast_eq_zero_iff F 3 5).mp hcast
    omega
  rw [starTensorSystem_one_iff_starForm_zero (by omega : 1 ≤ 4)]
  refine abstract_SK_vanishing_dim4 h5 hv hYcard (starForm Y α x) ?_ ?_
  · intro K _ _ k hk
    exact starForm_vanish α hα_van x hk
  · intro a haY P' hP' hP'sub
    exact char3_ker_Dr_1_implies_starForm_matching_kernel (r := 4) (by omega) hYcard α hα_van x
      hker haY P' hP' hP'sub

/-- **Theorem 50.4 (Unconditional Boundary Lift `ker D_4^{(e)}(X₀) ⊆ S_e(X₀)` in Characteristic `3`)**:
    Over ANY field `F` of characteristic `3`, for ANY `e ≥ 1` and ANY `(e + 9)`-arc `X₀ ⊂ ℙ^4`,
    every `x ∈ ker D_4^{(e)}(X₀)` unconditionally satisfies `StarTensorSystem e X₀ α x` (`S_e(X₀)`). -/
theorem char3_ker_D4_e_implies_Se [CharP F 3] {e : ℕ} (he1 : 1 ≤ e)
    {X₀ : Finset X} {v : X → (Fin 5 → F)}
    (hv : IsArcOn X₀ v) (hX₀card : X₀.card = e + 9)
    (α : Finset X → (Fin 5 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 4 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 4 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = e →
      ∀ P : Fin 4 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) :
    StarTensorSystem e X₀ α x := by
  refine peeling_S1_lifts_to_Se (r := 4) (e := e) (by omega) he1 hv (by omega) α
    hα_van hα_ne x hker ?_
  intro P hPX₀ hPcard z hz_ker
  have hYcard : (X₀ \ P).card = 10 := by rw [card_sdiff_of_subset hPX₀, hX₀card, hPcard]; omega
  have hv' : IsArcOn (X₀ \ P) v := fun S hSc hSsub => hv S hSc (hSsub.trans sdiff_subset)
  have hα_van' : ∀ C, C ⊆ X₀ \ P → C.card = 4 → ∀ c ∈ C, α C (v c) = 0 :=
    fun C hC => hα_van C (hC.trans sdiff_subset)
  exact char3_ker_D4_1_implies_S1 hv' hYcard α hα_van' z hz_ker

/-- **Corollary 50.5 (Unconditional `ker D_4^{(3)}(X₀) ⊆ S_3(X₀)` on `12`-Arcs in `ℙ^4`, Char `3`)**:
    Over ANY field `F` of characteristic `3`, for ANY `12`-arc `X₀ ⊂ ℙ^4`, every
    `x ∈ ker D_4^{(3)}(X₀)` unconditionally satisfies `StarTensorSystem 3 X₀ α x` (`S_3(X₀)`). -/
theorem char3_ker_D4_3_implies_S3 [CharP F 3] {X₀ : Finset X} {v : X → (Fin 5 → F)}
    (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 12)
    (α : Finset X → (Fin 5 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 4 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 4 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = 3 →
      ∀ P : Fin 4 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) :
    StarTensorSystem 3 X₀ α x :=
  char3_ker_D4_e_implies_Se (by omega) hv hX₀card α hα_van hα_ne x hker

end FiniteFieldFermat.Stage50Char3GeneralRT1Closure
