import FiniteFieldFermat.ExteriorLiftingTheorems

/-!
# Subset-Degree Descent (Lemma 3.3) and Local Matching Theorem (Theorem 3.4)

Completes Section 3 of Fan 2026 in pure-kernel Lean 4:

1. **Disjointness-Matrix Cancellation (`disjointness_cancellation_matching`)**:
   On any `(2t + 1)`-set `Y₀` in prime characteristic `p`, complementing rows of
   `U_{t+1} R + ∑_{i ≤ s, p ∣ (t - i)} E_{t+1, i+1} H_i = 0` and multiplying by `E_{t, t+1-p}ᵀ`
   kills `U_{t+1} R` (via `C(p, p-1) = 0`) and reduces each `H_i` to `1` (via Lucas
   `C((m+1)p - 1, p - 1) ≡ 1 (mod p)`), yielding `matchingDiff P (H_s) = 0` for every
   `(s + 1)`-matching `P` in `Y₀`.
2. **Lemma 3.3 (`exterior_descent`)**:
   If `G ∈ C_{e+1}(μ, t - 1)` satisfies `(∂ G)_E ∈ L_t(Y \ E; A_E)` for all `|E| = μ - 1`,
   then `G = ∂ Z + ∑_{i < t - 1} E_{t - 1, i} Q_i`.
3. **Theorem 3.4 (`local_matching_theorem`)**:
   At `μ = e + 1`, `D = t + e`, `|Y| = 2t + e`, `2 ≤ t ≤ e * (p - 2)`, `Z` vanishes identically
   and `G` lies in the lower-inclusion span, so `G_E ∈ L_{t - 1}(Y \ E)` for every `(e + 1)`-subset `E`.
-/

namespace FiniteFieldFermat.LocalMatchingTheorem

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.ExteriorLiftingTheorems

section DisjointnessCancellation

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- Counting `t`-subsets `A ⊆ Y₀` containing `A₀` and disjoint from `B` (for `A₀.card ≤ t`). -/
private lemma card_powersetCard_superset_disjoint {Y₀ A₀ B : Finset X} {t : ℕ}
    (hle : A₀.card ≤ t) (hA₀ : A₀ ⊆ Y₀) (hB : B ⊆ Y₀) (hdisj : Disjoint A₀ B) :
    ((Y₀.powersetCard t).filter (fun A => A₀ ⊆ A ∧ Disjoint A B)).card =
      (Y₀.card - A₀.card - B.card).choose (t - A₀.card) := by
  have hbij : ((Y₀.powersetCard t).filter (fun A => A₀ ⊆ A ∧ Disjoint A B)).card =
      ((Y₀ \ (A₀ ∪ B)).powersetCard (t - A₀.card)).card := by
    refine card_bij (fun A _ => A \ A₀)
      (fun A hA => by
        rw [mem_filter, mem_powersetCard] at hA
        obtain ⟨⟨hAY, hAt⟩, hA₀A, hAB⟩ := hA
        rw [mem_powersetCard]
        refine ⟨fun x hx => ?_, by rw [card_sdiff, Finset.inter_eq_left.mpr hA₀A, hAt]⟩
        rw [mem_sdiff] at hx ⊢
        exact ⟨hAY hx.1, fun h => (mem_union.mp h).elim hx.2 (disjoint_left.mp hAB hx.1)⟩)
      (fun A₁ hA₁ A₂ hA₂ h => by
        have h1 := (mem_filter.mp hA₁).2.1
        have h2 := (mem_filter.mp hA₂).2.1
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h])
      (fun S hS => by
        obtain ⟨hSsub, hSc⟩ := mem_powersetCard.mp hS
        have hdisjSA₀ : Disjoint S A₀ :=
          disjoint_of_subset_left hSsub (disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint)
        have hdisjSB : Disjoint S B :=
          disjoint_of_subset_left hSsub (disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint)
        refine ⟨S ∪ A₀, ?_, Finset.union_sdiff_cancel_right hdisjSA₀⟩
        rw [mem_filter, mem_powersetCard]
        exact ⟨⟨Finset.union_subset (hSsub.trans Finset.sdiff_subset) hA₀,
          by rw [card_union_of_disjoint hdisjSA₀, hSc]; omega⟩,
          Finset.subset_union_right, Finset.disjoint_union_left.mpr ⟨hdisjSB, hdisj⟩⟩)
  rw [hbij, Finset.card_powersetCard]
  have hcard : (Y₀ \ (A₀ ∪ B)).card = Y₀.card - A₀.card - B.card := by
    rw [card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset hA₀ hB),
      card_union_of_disjoint hdisj]; omega
  rw [hcard]

/-- Sum of `incOp b f (Y₀ \ A)` over `A ∈ Y₀.powersetCard t` with `A₀ ⊆ A` (for `|Y₀| = 2t + 1`). -/
private lemma sum_superset_incOp_sdiff {M : Type*} [AddCommGroup M] [Module F M]
    {Y₀ A₀ : Finset X} {t b : ℕ} (hle : A₀.card ≤ t) (hA₀ : A₀ ⊆ Y₀) (f : Finset X → M) :
    (∑ A ∈ (Y₀.powersetCard t).filter (fun A => A₀ ⊆ A), incOp b f (Y₀ \ A)) =
      ∑ B ∈ (Y₀ \ A₀).powersetCard b,
        ((Y₀.card - A₀.card - b).choose (t - A₀.card) : F) • f B := by
  have hL : (∑ A ∈ (Y₀.powersetCard t).filter (fun A => A₀ ⊆ A), incOp b f (Y₀ \ A)) =
      ∑ A ∈ (Y₀.powersetCard t).filter (fun A => A₀ ⊆ A),
        ∑ B ∈ Y₀.powersetCard b, if Disjoint A B then f B else 0 := by
    refine sum_congr rfl fun A _ => ?_
    unfold incOp; rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext B; simp only [mem_filter, mem_powersetCard, Finset.subset_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.1, h2⟩, h1.2.symm⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3.symm⟩, h2⟩⟩
  rw [hL, sum_comm]
  have hR_flt : (∑ B ∈ Y₀.powersetCard b,
      ∑ A ∈ (Y₀.powersetCard t).filter (fun A => A₀ ⊆ A), if Disjoint A B then f B else 0) =
      ∑ B ∈ (Y₀.powersetCard b).filter (fun B => Disjoint A₀ B),
        ∑ A ∈ (Y₀.powersetCard t).filter (fun A => A₀ ⊆ A), if Disjoint A B then f B else 0 := by
    symm; refine sum_subset (filter_subset _ _) fun B _ hnot => ?_
    simp only [mem_filter, not_and] at hnot
    refine sum_eq_zero fun A hA => ?_
    have hnotAB : ¬ Disjoint A B := fun h => hnot (by assumption) (disjoint_of_subset_left (mem_filter.mp hA).2 h)
    simp [hnotAB]
  -- Cleanly identify `(Y₀ \ A₀).powersetCard b = (Y₀.powersetCard b).filter (Disjoint A₀ ·)`
  have hset : (Y₀ \ A₀).powersetCard b = (Y₀.powersetCard b).filter (fun B => Disjoint A₀ B) := by
    ext B; simp only [mem_powersetCard, mem_filter, Finset.subset_sdiff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2.symm⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2.symm⟩, h3⟩⟩
  rw [hR_flt, ← hset]
  refine sum_congr rfl fun B hB => ?_
  have hB' := mem_filter.mp (hset ▸ hB)
  have hBY : B ⊆ Y₀ := (mem_powersetCard.mp hB'.1).1
  have hBc : B.card = b := (mem_powersetCard.mp hB'.1).2
  have hdisj : Disjoint A₀ B := hB'.2
  rw [← sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul F]
  have hfilt_eq : ((Y₀.powersetCard t).filter (fun A => A₀ ⊆ A)).filter (fun A => Disjoint A B) =
      (Y₀.powersetCard t).filter (fun A => A₀ ⊆ A ∧ Disjoint A B) := by
    ext A; simp [mem_filter, and_assoc]
  rw [hfilt_eq, card_powersetCard_superset_disjoint hle hA₀ hBY hdisj, hBc]

/-- Matching-sign identity for the bitwise complement `fun i => !ε i`:
    `matchingSign (fun i => !ε i) = (-1)^a * matchingSign ε`. -/
private lemma matchingSign_not {a : ℕ} (ε : Fin a → Bool) :
    matchingSign (fun i => !ε i) = (-1 : ℤ) ^ a * matchingSign ε := by
  unfold matchingSign
  have hsum : (univ.filter (fun i : Fin a => (!ε i) = true)).card +
      (univ.filter (fun i : Fin a => ε i = true)).card = a := by
    have h1 : univ.filter (fun i : Fin a => (!ε i) = true) =
        univ.filter (fun i : Fin a => ¬ (ε i = true)) := by
      ext i; cases ε i <;> simp
    rw [h1, add_comm, Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hsq : ((-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card) *
      ((-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ (univ.filter (fun i : Fin a => (!ε i) = true)).card
      = (-1 : ℤ) ^ (univ.filter (fun i : Fin a => (!ε i) = true)).card *
        ((-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card *
         (-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card) := by rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ ((univ.filter (fun i : Fin a => (!ε i) = true)).card +
          (univ.filter (fun i : Fin a => ε i = true)).card)) *
        (-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card := by rw [pow_add, mul_assoc]
    _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card := by rw [hsum]

/-- For an `a`-matching `P`, alternating sum of `∑_{B ⊆ Y₀ \ (R₀ ∪ tr P ε), |B| = a} f B`
    equals `(-1)^a • matchingDiff P f`! -/
private lemma alt_sum_disjoint_eq_matchingDiff {M : Type*} [AddCommGroup M]
    {a : ℕ} {Y₀ R₀ : Finset X} (P : Fin a → X × X) (hP : IsPresentedMatching P)
    (hPsub : matchingSupport P ⊆ Y₀) (hR₀ : R₀ ⊆ Y₀) (hdisjPR : Disjoint (matchingSupport P) R₀)
    (f : Finset X → M) :
    (∑ ε : Fin a → Bool, matchingSign ε • ∑ B ∈ (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard a, f B) =
      ((-1 : ℤ) ^ a) • matchingDiff P f := by
  have hL : (∑ ε : Fin a → Bool, matchingSign ε • ∑ B ∈ (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard a, f B) =
      ∑ B ∈ (Y₀ \ R₀).powersetCard a,
        (∑ ε : Fin a → Bool, if Disjoint B (transversal P ε) then matchingSign ε else 0) • f B := by
    have h1 : ∀ ε : Fin a → Bool,
        matchingSign ε • ∑ B ∈ (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard a, f B =
        ∑ B ∈ (Y₀ \ R₀).powersetCard a, (if Disjoint B (transversal P ε) then matchingSign ε else 0) • f B := by
      intro ε
      rw [smul_sum]
      have hflt : (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard a =
          ((Y₀ \ R₀).powersetCard a).filter (fun B => Disjoint B (transversal P ε)) := by
        ext B; simp only [mem_powersetCard, mem_filter, Finset.subset_sdiff, Finset.disjoint_union_right]
        tauto
      rw [hflt, sum_filter]
      exact sum_congr rfl fun B _ => by split_ifs <;> simp
    rw [sum_congr rfl (fun ε _ => h1 ε), sum_comm]
    exact sum_congr rfl fun B _ => by rw [← Finset.sum_smul]
  rw [hL]
  -- Evaluate the integer coefficient `c(B) := ∑ ε, if Disjoint B (transversal P ε) then matchingSign ε else 0`!
  -- Only transversals `B = transversal P ε_B` survive (with coefficient `(-1)^a * matchingSign ε_B`)!
  have hcoeff_miss : ∀ B : Finset X, (∃ i₀ : Fin a, (P i₀).1 ∉ B ∧ (P i₀).2 ∉ B) →
      (∑ ε : Fin a → Bool, if Disjoint B (transversal P ε) then matchingSign ε else 0) = 0 := by
    rintro B ⟨i₀, hi1, hi2⟩
    let flip : (Fin a → Bool) → (Fin a → Bool) := fun ε => Function.update ε i₀ (!ε i₀)
    have hinv : ∀ ε, flip (flip ε) = ε := fun ε => by ext i; by_cases h : i = i₀ <;> simp [flip, h]
    have hdisj_eq : ∀ ε, Disjoint B (transversal P (flip ε)) ↔ Disjoint B (transversal P ε) := fun ε => by
      simp only [disjoint_left, transversal, mem_image, mem_univ, true_and, not_exists]
      constructor <;> intro h x hx i hxi <;> by_cases hi : i = i₀
      · subst i; cases hε : ε i₀ <;> simp [hε] at hxi; exact hi1 (hxi ▸ hx); exact hi2 (hxi ▸ hx)
      · exact h hx i (by simpa [flip, hi] using hxi)
      · subst i; cases hε : flip ε i₀ <;> simp [hε] at hxi; exact hi1 (hxi ▸ hx); exact hi2 (hxi ▸ hx)
      · exact h hx i (by simpa [flip, hi] using hxi)
    rw [← sum_filter_add_sum_filter_not univ (fun ε : Fin a → Bool => ε i₀ = false)]
    have hbij : (∑ ε ∈ univ.filter (fun ε : Fin a → Bool => ¬ ε i₀ = false),
          if Disjoint B (transversal P ε) then matchingSign ε else 0) =
        - ∑ ε ∈ univ.filter (fun ε : Fin a → Bool => ε i₀ = false),
          if Disjoint B (transversal P ε) then matchingSign ε else 0 := by
      rw [← sum_neg_distrib]
      refine sum_bij (fun ε _ => flip ε)
        (fun ε hε => by simp only [mem_filter, mem_univ, true_and] at hε ⊢; cases h : ε i₀ <;> simp [flip, h] at hε ⊢)
        (fun ε₁ _ ε₂ _ h => by simpa [hinv] using congrArg flip h)
        (fun ε hε => ⟨flip ε, by simp only [mem_filter, mem_univ, true_and] at hε ⊢; simp [flip, hε], hinv ε⟩)
        (fun ε _ => by
          rw [← hinv ε, matchingSign_update_not]; simp only [hinv, hdisj_eq]; split_ifs <;> simp)
    rw [hbij, add_neg_cancel]
  -- If `B.card = a` and `B` hits every pair of `P`, then `B = transversal P ε_B` for a unique `ε_B`!
  have htr_char : ∀ B : Finset X, B.card = a → (∀ i : Fin a, (P i).1 ∈ B ∨ (P i).2 ∈ B) →
      ∃ ε_B : Fin a → Bool, B = transversal P ε_B := by
    intro B hBc hhit
    classical
    let ε_B : Fin a → Bool := fun i => if (P i).1 ∈ B then false else true
    refine ⟨ε_B, (Finset.eq_of_subset_of_card_le ?_ (by rw [hBc, transversal_card hP ε_B])).symm⟩
    intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    by_cases h1 : (P i).1 ∈ B
    · simp [ε_B, h1]
    · simp [ε_B, h1]; exact (hhit i).resolve_left h1
  -- Filter `(Y₀ \ R₀).powersetCard a` to transversals of `P`!
  have hflt_tr : (∑ B ∈ (Y₀ \ R₀).powersetCard a,
        (∑ ε : Fin a → Bool, if Disjoint B (transversal P ε) then matchingSign ε else 0) • f B) =
      ∑ B ∈ ((Y₀ \ R₀).powersetCard a).filter (fun B => ∀ i : Fin a, (P i).1 ∈ B ∨ (P i).2 ∈ B),
        (∑ ε : Fin a → Bool, if Disjoint B (transversal P ε) then matchingSign ε else 0) • f B := by
    symm; refine sum_subset (filter_subset _ _) fun B _ hnot => ?_
    simp only [mem_filter, not_and] at hnot
    have hex : ∃ i₀ : Fin a, (P i₀).1 ∉ B ∧ (P i₀).2 ∉ B := by
      have hna := hnot (by assumption); push Not at hna; exact hna
    rw [hcoeff_miss B hex, zero_zsmul]
  rw [hflt_tr]
  unfold matchingDiff; rw [smul_sum]
  symm
  refine sum_bij (fun ε _ => transversal P ε)
    (fun ε _ => by
      rw [mem_filter, mem_powersetCard, Finset.subset_sdiff]
      refine ⟨⟨⟨(transversal_subset_support P ε).trans hPsub,
        disjoint_of_subset_left (transversal_subset_support P ε) hdisjPR⟩, transversal_card hP ε⟩, fun i => ?_⟩
      cases h : ε i
      · left; exact mem_image.mpr ⟨i, mem_univ _, by simp [h]⟩
      · right; exact mem_image.mpr ⟨i, mem_univ _, by simp [h]⟩)
    (fun ε₁ _ ε₂ _ h => by
      ext i
      have h1 : (if ε₁ i then (P i).2 else (P i).1) ∈ transversal P ε₂ :=
        h ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩
      obtain ⟨j, _, hj⟩ := mem_image.mp h1
      have heq := hP (a₁ := (j, ε₂ j)) (a₂ := (i, ε₁ i)) hj
      have hij : j = i := congrArg Prod.fst heq
      have hb : ε₂ j = ε₁ i := congrArg Prod.snd heq
      rw [hij] at hb; exact hb.symm)
    (fun B hB => by
      rw [mem_filter, mem_powersetCard] at hB
      obtain ⟨ε_B, rfl⟩ := htr_char B hB.1.2 hB.2
      exact ⟨ε_B, mem_univ _, rfl⟩)
    (fun ε_B _ => by
      rw [smul_smul]
      congr 1
      -- Only `ε = fun i => !ε_B i` is disjoint from `transversal P ε_B`!
      rw [sum_eq_single (fun i => !ε_B i)]
      · have hdisj : Disjoint (transversal P ε_B) (transversal P fun i => !ε_B i) := by
          rw [disjoint_left]; intro x hx1 hx2
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
          obtain ⟨j, _, hj⟩ := mem_image.mp hx2
          have heq := hP (a₁ := (j, !ε_B j)) (a₂ := (i, ε_B i)) hj
          have hij : j = i := congrArg Prod.fst heq
          have hb : (!ε_B j) = ε_B i := congrArg Prod.snd heq
          rw [hij] at hb; cases h : ε_B i <;> simp [h] at hb
        rw [if_pos hdisj, matchingSign_not]
      · intro ε _ hne
        have hnot : ¬ Disjoint (transversal P ε_B) (transversal P ε) := by
          intro hdisj; apply hne; ext i
          by_contra hneq
          have heq : ε i = ε_B i := by cases h1 : ε i <;> cases h2 : ε_B i <;> simp [h1, h2] at hneq ⊢
          have hmem : (if ε_B i then (P i).2 else (P i).1) ∈ transversal P ε :=
            mem_image.mpr ⟨i, mem_univ _, by rw [heq]⟩
          exact disjoint_left.mp hdisj (mem_image.mpr ⟨i, mem_univ _, rfl⟩) hmem
        simp [hnot]
      · exact fun h => absurd (mem_univ _) h)

/-- **Disjointness-Matrix Cancellation Lemma**:
    On any `(2t + 1)`-set `Y₀` in prime characteristic `p`, if `s < t`, `p ∣ (t - s)`, and
    `upOp (t + 1) R C + ∑ i ∈ (range (s + 1)).filter (fun i => p ∣ (t - i)), incOp (i + 1) (H i) C = 0`
    for all `(t + 1)`-subsets `C ⊆ Y₀`, then `matchingDiff P (H s) = 0` for every presented
    `(s + 1)`-matching `P` in `Y₀`. -/
theorem disjointness_cancellation_matching {M : Type*} [AddCommGroup M] [Module F M]
    {p t s : ℕ} [CharP F p] (hp : Nat.Prime p) (hst : s < t) (hdvd : p ∣ (t - s))
    {Y₀ : Finset X} (hY₀ : Y₀.card = 2 * t + 1)
    (R : Finset X → M) (H : ℕ → Finset X → M)
    (heq : ∀ C, C ⊆ Y₀ → C.card = t + 1 →
      upOp (t + 1) R C + ∑ i ∈ (Finset.range (s + 1)).filter (fun i => p ∣ (t - i)),
        incOp (i + 1) (H i) C = 0)
    (P : Fin (s + 1) → X × X) (hP : IsPresentedMatching P) (hPsub : matchingSupport P ⊆ Y₀) :
    matchingDiff P (H s) = 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpt_le : p ≤ t - s := Nat.le_of_dvd (by omega) hdvd
  let s₀ := t + 1 - p
  have hs_le_s₀ : s + 1 ≤ s₀ := by omega
  have hs₀_le_t : s₀ ≤ t := by omega
  -- Step 1: For EVERY `A₀ ⊆ Y₀` with `A₀.card = s₀`, summing `heq (Y₀ \ A)` over `A ⊇ A₀` (`|A| = t`) gives:
  -- `∑ i ∈ ..., ∑ B ∈ (Y₀ \ A₀).powersetCard (i + 1), H i B = 0`!
  have h39 : ∀ A₀ : Finset X, A₀ ⊆ Y₀ → A₀.card = s₀ →
      ∑ i ∈ (Finset.range (s + 1)).filter (fun i => p ∣ (t - i)),
        ∑ B ∈ (Y₀ \ A₀).powersetCard (i + 1), H i B = 0 := by
    intro A₀ hA₀Y hA₀c
    have hsum0 : ∑ A ∈ (Y₀.powersetCard t).filter (fun A => A₀ ⊆ A),
        (upOp (t + 1) R (Y₀ \ A) +
          ∑ i ∈ (Finset.range (s + 1)).filter (fun i => p ∣ (t - i)), incOp (i + 1) (H i) (Y₀ \ A)) = 0 := by
      refine sum_eq_zero fun A hA => ?_
      have hAY : A ⊆ Y₀ := (mem_powersetCard.mp (mem_filter.mp hA).1).1
      have hAc : A.card = t := (mem_powersetCard.mp (mem_filter.mp hA).1).2
      exact heq (Y₀ \ A) Finset.sdiff_subset (by rw [card_sdiff, Finset.inter_eq_left.mpr hAY, hY₀, hAc]; omega)
    rw [sum_add_distrib, sum_comm] at hsum0
    -- Term 1 (`upOp (t + 1) R`): coefficient is `C(p, p - 1) = p = 0` in `CharP F p`!
    have hR0 : ∑ A ∈ (Y₀.powersetCard t).filter (fun A => A₀ ⊆ A), upOp (t + 1) R (Y₀ \ A) = 0 := by
      have hup : ∀ A, upOp (t + 1) R (Y₀ \ A) = incOp t R (Y₀ \ A) := fun A => by simp [upOp]
      simp_rw [hup]
      rw [sum_superset_incOp_sdiff (F := F) (by omega) hA₀Y R]
      refine sum_eq_zero fun B _ => ?_
      have hch : (Y₀.card - A₀.card - t).choose (t - A₀.card) = p := by
        rw [hY₀, hA₀c, show 2 * t + 1 - s₀ - t = p by omega, show t - s₀ = p - 1 by omega,
          ← Nat.choose_symm (by omega), show p - (p - 1) = 1 by omega, Nat.choose_one_right]
      rw [hch, CharP.cast_eq_zero F p, zero_smul]
    rw [hR0, zero_add] at hsum0
    rw [← hsum0]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_superset_incOp_sdiff (F := F) (by omega) hA₀Y (H i)]
    refine sum_congr rfl fun B _ => ?_
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_filter.mp hi).1)
    have hi_dvd : p ∣ (t - i) := (mem_filter.mp hi).2
    obtain ⟨m, hm⟩ := hi_dvd
    have hm_pos : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm; omega
    have hch : (Y₀.card - A₀.card - (i + 1)).choose (t - A₀.card) = ((m + 1) * p - 1).choose (p - 1) := by
      rw [hY₀, hA₀c]
      congr 1
      · have h1 : t - i = m * p := by rw [hm, mul_comm]
        have h2 : (m + 1) * p = m * p + p := by ring
        omega
      · omega
    have hmod1 : ((((m + 1) * p - 1).choose (p - 1) : ℕ) : F) = 1 := by
      have hmod := choose_mul_prime_sub_one_modEq hp (show 1 ≤ m + 1 by omega)
      rw [CharP.cast_eq_mod F p, hmod, ← CharP.cast_eq_mod F p]; simp
    rw [hch, hmod1, one_smul]
  -- Step 2: Pick `R₀ ⊆ Y₀ \ matchingSupport P` of size `s₀ - (s + 1)` and take alternating sum over `P`!
  have hrem : s₀ - (s + 1) ≤ (Y₀ \ matchingSupport P).card := by
    rw [card_sdiff, Finset.inter_eq_left.mpr hPsub, hY₀, matchingSupport_card hP]; omega
  obtain ⟨R₀, hR₀sub, hR₀c⟩ := Finset.exists_subset_card_eq hrem
  have hdisjPR : Disjoint (matchingSupport P) R₀ :=
    disjoint_of_subset_right hR₀sub Finset.disjoint_sdiff
  have hR₀Y : R₀ ⊆ Y₀ := hR₀sub.trans Finset.sdiff_subset
  have halt0 : ∑ ε : Fin (s + 1) → Bool,
      matchingSign ε • ∑ i ∈ (Finset.range (s + 1)).filter (fun i => p ∣ (t - i)),
        ∑ B ∈ (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard (i + 1), H i B = 0 := by
    refine sum_eq_zero fun ε _ => ?_
    have htrY : transversal P ε ⊆ Y₀ := (transversal_subset_support P ε).trans hPsub
    have hdisjRtr : Disjoint R₀ (transversal P ε) :=
      (disjoint_of_subset_left (transversal_subset_support P ε) hdisjPR).symm
    have hA₀c : (R₀ ∪ transversal P ε).card = s₀ := by
      rw [card_union_of_disjoint hdisjRtr, hR₀c, transversal_card hP ε]; omega
    rw [h39 (R₀ ∪ transversal P ε) (Finset.union_subset hR₀Y htrY) hA₀c, smul_zero]
  have halt1 : ∑ ε : Fin (s + 1) → Bool, ∑ i ∈ (Finset.range (s + 1)).filter (fun i => p ∣ (t - i)),
      matchingSign ε • ∑ B ∈ (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard (i + 1), H i B = 0 := by
    rw [← halt0]; exact sum_congr rfl fun _ _ => smul_sum.symm
  rw [sum_comm] at halt1
  -- Every `i < s` vanishes by `matchingDiff_disjoint_indicator_eq_zero`!
  have hs_mem : s ∈ (Finset.range (s + 1)).filter (fun i => p ∣ (t - i)) :=
    mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self s), hdvd⟩
  rw [sum_eq_single s] at halt1
  · rw [alt_sum_disjoint_eq_matchingDiff P hP hPsub hR₀Y hdisjPR (H s)] at halt1
    rw [← Int.cast_smul_eq_zsmul F] at halt1
    have hne : (((-1 : ℤ) ^ (s + 1) : ℤ) : F) ≠ 0 := by
      push_cast; exact pow_ne_zero _ (by norm_num)
    exact (smul_eq_zero.mp halt1).resolve_left hne
  · intro i hi hne
    have hilt : i + 1 < s + 1 := by
      have := Finset.mem_range.mp (mem_filter.mp hi).1; omega
    -- Rewrite as `∑ B ∈ (Y₀ \ R₀).powersetCard (i + 1), (matchingDiff P (Disjoint B ·)) • H i B = 0`
    have hswap : (∑ ε : Fin (s + 1) → Bool,
          matchingSign ε • ∑ B ∈ (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard (i + 1), H i B) =
        ∑ B ∈ (Y₀ \ R₀).powersetCard (i + 1),
          matchingDiff P (fun T => if Disjoint B T then (1 : F) else 0) • H i B := by
      have h1 : ∀ ε : Fin (s + 1) → Bool,
          matchingSign ε • ∑ B ∈ (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard (i + 1), H i B =
          ∑ B ∈ (Y₀ \ R₀).powersetCard (i + 1),
            (matchingSign ε • (if Disjoint B (transversal P ε) then (1 : F) else 0)) • H i B := by
        intro ε; rw [smul_sum]
        have hflt : (Y₀ \ (R₀ ∪ transversal P ε)).powersetCard (i + 1) =
            ((Y₀ \ R₀).powersetCard (i + 1)).filter (fun B => Disjoint B (transversal P ε)) := by
          ext B; simp only [mem_powersetCard, mem_filter, Finset.subset_sdiff, Finset.disjoint_union_right]; tauto
        rw [hflt, sum_filter]
        refine sum_congr rfl fun B _ => ?_
        by_cases hd : Disjoint B (transversal P ε)
        · simp [hd, ← Int.cast_smul_eq_zsmul F]
        · simp [hd]
      rw [sum_congr rfl (fun ε _ => h1 ε), sum_comm]
      exact sum_congr rfl fun B _ => by rw [← Finset.sum_smul]; rfl
    rw [hswap]
    refine sum_eq_zero fun B hB => ?_
    have hBc : B.card < s + 1 := by rw [(mem_powersetCard.mp hB).2]; exact hilt
    rw [matchingDiff_disjoint_indicator_eq_zero (F := F) P hP B hBc, zero_smul]
  · exact fun h => absurd hs_mem h

end DisjointnessCancellation


/-! ### Part 2: Subset-Degree Descent (Lemma 3.3) and Local Matching Theorem (Theorem 3.4) -/

section ExteriorDescentAndTheorem34

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- Absorbing a lower-degree inclusion `incOp i f` into `upOp t` when `p ∤ (t - i)`. -/
private lemma upOp_incOp_absorb {M : Type*} [AddCommGroup M] [Module F M]
    {p t i : ℕ} [CharP F p] (hit : i < t) (hndvd : ¬ p ∣ (t - i))
    (f : Finset X → M) {I : Finset X} (hI : I.card = t) :
    upOp t (fun S => (((t - i : ℕ) : F)⁻¹) • incOp i f S) I = incOp i f I := by
  have ht0 : t ≠ 0 := by omega
  simp only [upOp, ht0, ↓reduceIte]
  rw [incOp_smul, incOp_comp (b := t - 1) (c := i) (by omega) f I (by omega), hI]
  have hch : (t - i).choose ((t - 1) - i) = t - i := by
    rw [← Nat.choose_symm (by omega), show (t - i) - ((t - 1) - i) = 1 by omega, Nat.choose_one_right]
  rw [hch, ← Nat.cast_smul_eq_nsmul F, smul_smul]
  have hne : ((t - i : ℕ) : F) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff F p]
  rw [inv_mul_cancel₀ hne, one_smul]

/-- **Lemma 3.3 (Subset-Degree Descent)** on an arc `w` on `Y` in `F^D`:
    In prime characteristic `p`, let `1 ≤ μ ≤ e + 1`, `1 ≤ t`, `e + 2 ≤ D`, `t + μ - 1 ≤ D`,
    `2 * t + e ≤ D + (μ - 1) * (p - 2)`, `D ≤ |Y|`, `2 * t + μ - 1 ≤ |Y|`.
    If `G ∈ C_{e+1}(μ, t - 1)` satisfies `(∂ G)_E ∈ L_t(Y \ E)` for all `|E| = μ - 1`, then:
    - if `t = 1`, `G E ∅ = 0` for all `|E| = μ`;
    - if `2 ≤ t`, there exist `Z ∈ C_{e+1}(μ + 1, t - 2)` and `Q : Fin (t - 1) → C_{e+1}(μ, ·)`
      such that `G E I = extBdry Z E I + ∑ i : Fin (t - 1), incOp i.1 (Q i E) I`. -/
theorem exterior_descent {D e p : ℕ} [CharP F p] (hp : Nat.Prime p)
    {Y : Finset X} {w : X → (Fin D → F)} (hw : IsArcOn Y w) (hDY : D ≤ Y.card)
    (heD : e + 2 ≤ D) :
    ∀ (μ : ℕ), 1 ≤ μ → μ ≤ e + 1 →
      ∀ (t : ℕ), 1 ≤ t → t + μ - 1 ≤ D → 2 * t + e ≤ D + (μ - 1) * (p - 2) →
        2 * t + μ - 1 ≤ Y.card →
        ∀ (G : Finset X → Finset X → ExtPower D (e + 1) F),
          IsAltExtArray Y w (e + 1) μ (t - 1) G →
          (∀ E, E ⊆ Y → E.card = μ - 1 →
            ∀ P : Fin t → X × X, IsPresentedMatching P → matchingSupport P ⊆ Y \ E →
              matchingDiff P (extBdry G E) = 0) →
          (t = 1 → ∀ E, E ⊆ Y → E.card = μ → G E ∅ = 0) ∧
          (2 ≤ t → ∃ (Z : Finset X → Finset X → ExtPower D (e + 1) F)
            (Q : Fin (t - 1) → Finset X → Finset X → ExtPower D (e + 1) F),
            IsAltExtArray Y w (e + 1) (μ + 1) (t - 2) Z ∧
            (∀ i : Fin (t - 1), IsAltExtArray Y w (e + 1) μ i.1 (Q i)) ∧
            ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ → I.card = t - 1 →
              G E I = extBdry Z E I + ∑ i : Fin (t - 1), incOp i.1 (Q i E) I) := by
  have hp2 : 2 ≤ p := hp.two_le
  intro μ
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    intro hμ1 hμe t ht1 htμD hbound hYM G hG hGL
    constructor
    · -- Case `t = 1`: `G E ∅ = 0` for all `E ⊆ Y` (`|E| = μ`)!
      intro ht_eq E hEY hEc
      subst ht_eq
      obtain ⟨z₀, hz₀E⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
      let E' := E.erase z₀
      have hE'Y : E' ⊆ Y := (erase_subset z₀ E).trans hEY
      have hE'c : E'.card = μ - 1 := by rw [card_erase_of_mem hz₀E, hEc]
      have hz₀YE' : z₀ ∈ Y \ E' := mem_sdiff.mpr ⟨hEY hz₀E, notMem_erase z₀ E⟩
      -- Show `extBdry G E' {z₀} = 0` using `eq_zero_of_mem_extWedgeSubspace_all_insert`!
      have h0 : extBdry G E' {z₀} = 0 := by
        refine eq_zero_of_mem_extWedgeSubspace_all_insert hw hDY (by omega : e + 1 < D)
          hE'Y (by omega : E'.card < D) fun z hz => ?_
        have hconst : extBdry G E' {z₀} = extBdry G E' {z} := by
          by_cases hzz : z₀ = z
          · rw [hzz]
          · let P : Fin 1 → X × X := fun _ => (z₀, z)
            have hP : IsPresentedMatching P := by
              rintro ⟨i, bi⟩ ⟨j, bj⟩ hab
              have hij : i = j := Subsingleton.elim i j
              subst hij; cases bi <;> cases bj <;> simp [P] at hab
              · rfl
              · exact absurd hab hzz
              · exact absurd hab.symm hzz
              · rfl
            have hPsub : matchingSupport P ⊆ Y \ E' := by
              intro y hy; obtain ⟨⟨_, b⟩, _, rfl⟩ := mem_image.mp hy
              cases b; · simpa [P] using hz₀YE'
              · simpa [P] using hz
            have hmd := hGL E' hE'Y hE'c P hP hPsub
            unfold matchingDiff at hmd
            have hsum : (∑ ε : Fin 1 → Bool, matchingSign ε • extBdry G E' (transversal P ε)) =
                extBdry G E' {z₀} - extBdry G E' {z} := by
              let eF : Fin 1 → Bool := fun _ => false
              let eT : Fin 1 → Bool := fun _ => true
              have huniv : (univ : Finset (Fin 1 → Bool)) = {eF, eT} := by
                ext ε; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
                cases h : ε 0
                · left; ext i; rw [Subsingleton.elim i 0]; exact h
                · right; ext i; rw [Subsingleton.elim i 0]; exact h
              have hne : eF ≠ eT := fun h => by have := congrFun h 0; simp [eF, eT] at this
              rw [huniv, Finset.sum_pair hne]
              have hsF : matchingSign eF = 1 := by simp [matchingSign, eF]
              have hsT : matchingSign eT = -1 := by simp [matchingSign, eT]
              have htrF : transversal P eF = {z₀} := by ext y; simp [transversal, P, eF]
              have htrT : transversal P eT = {z} := by ext y; simp [transversal, P, eT]
              rw [hsF, hsT, htrF, htrT, one_zsmul, neg_one_zsmul, sub_eq_add_neg]
            rw [hsum] at hmd
            exact sub_eq_zero.mp hmd
        rw [hconst]; unfold extBdry; rw [Finset.sum_singleton, Finset.erase_singleton]
        have hzY : z ∈ Y := (mem_sdiff.mp hz).1
        have hzE' : z ∉ E' := (mem_sdiff.mp hz).2
        exact Submodule.smul_mem _ _ (hG (insert z E') ∅ (Finset.insert_subset hzY hE'Y)
          (empty_subset Y) (Finset.disjoint_empty_right _)
          (by rw [card_insert_of_notMem hzE', hE'c]; omega) rfl)
      unfold extBdry at h0; rw [Finset.sum_singleton, Finset.erase_singleton, insert_erase hz₀E] at h0
      have hs_ne : simpPosSign (F := F) E' z₀ ≠ 0 := by unfold simpPosSign; exact pow_ne_zero _ (by norm_num)
      exact (smul_eq_zero.mp h0).resolve_left hs_ne
    · -- Case `2 ≤ t`:
      intro ht2
      by_cases hμ_eq1 : μ = 1
      · -- Base case `μ = 1`: apply `supported_lower_decomp_arc` directly!
        subst hμ_eq1
        have hsupp : ∀ A, A ⊆ Y → A.card = t → extBdry G ∅ A ∈ extSupport w A := fun A hAY hAc =>
          extBdry_empty_mem_extSupport hG hAY (by omega)
        have hker : ∀ P : Fin t → X × X, IsPresentedMatching P → matchingSupport P ⊆ Y →
            matchingDiff P (extBdry G ∅) = 0 := fun P hP hPsub =>
          hGL ∅ (empty_subset Y) rfl P hP (by simpa using hPsub)
        obtain ⟨g, hg_supp, hg_rec⟩ := supported_lower_decomp_arc (F := F) Y.card rfl hDY
          (by omega : 2 * t + e ≤ D) hw (extBdry G ∅) hsupp hker
        -- `g 0 ∅ ∈ extSupport w ∅ = ⊥`, so `g 0 ∅ = 0`; lift each `g (i + 1)` via `extBdry_exact_at_zero`!
        have hg0 : g ⟨0, by omega⟩ ∅ = 0 := by
          have hm := hg_supp ⟨0, by omega⟩ ∅ (empty_subset Y) rfl
          have hbot : extSupport (e := e) w ∅ = ⊥ := by unfold extSupport; simp
          rw [hbot, Submodule.mem_bot] at hm; exact hm
        have hQ_ex : ∀ i : Fin (t - 1),
            ∃ Qi : Finset X → Finset X → ExtPower D (e + 1) F,
              IsAltExtArray Y w (e + 1) 1 i.1 Qi ∧
              ∀ I, I ⊆ Y → I.card = i.1 + 1 → g ⟨i.1 + 1, by have := i.2; omega⟩ I = extBdry Qi ∅ I := fun i => by
          simpa using extBdry_exact_at_zero hw hDY (by omega : 1 ≤ i.1 + 1) (by omega : i.1 + 1 ≤ D)
            (g ⟨i.1 + 1, by have := i.2; omega⟩) (hg_supp ⟨i.1 + 1, by omega⟩)
        choose Q hQ hQ_rec using hQ_ex
        -- `G' := G - ∑ i : Fin (t - 1), incOp i.1 (Q i)` is `∂`-closed!
        let G' : Finset X → Finset X → ExtPower D (e + 1) F := fun E I =>
          G E I - ∑ i : Fin (t - 1), incOp i.1 (Q i E) I
        have hG' : IsAltExtArray Y w (e + 1) 1 (t - 1) G' := fun E I hEY hIY hdisj hEc hIc =>
          Submodule.sub_mem _ (hG E I hEY hIY hdisj hEc hIc)
            (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun B hB =>
              hQ i E B hEY ((mem_powersetCard.mp hB).1.trans hIY)
                (disjoint_of_subset_right (mem_powersetCard.mp hB).1 hdisj) hEc (mem_powersetCard.mp hB).2)
        have hG'_cl : ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = 0 → I.card = (t - 1) + 1 →
            extBdry G' E I = 0 := by
          intro E I hEY hIY _ hEc hIc
          have hE0 := card_eq_zero.mp hEc; subst hE0
          have hIc' : I.card = t := by omega
          have hsub : extBdry G' ∅ I = extBdry G ∅ I - ∑ i : Fin (t - 1), extBdry (fun E' => incOp i.1 (Q i E')) ∅ I := by
            unfold extBdry; simp only [G', smul_sub, Finset.sum_sub_distrib, smul_sum]; rw [sum_comm]
          rw [hsub, hg_rec I hIY hIc']
          have hsum_shift : (∑ j : Fin t, incOp j.1 (g j) I) =
              ∑ i : Fin (t - 1), incOp (i.1 + 1) (g ⟨i.1 + 1, by have := i.2; omega⟩) I := by
            have hflt : (∑ j : Fin t, incOp j.1 (g j) I) =
                ∑ j ∈ univ.filter (fun j : Fin t => 1 ≤ j.1), incOp j.1 (g j) I := by
              symm; refine sum_subset (subset_univ _) fun j _ hnot => ?_
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by simp only [mem_filter, mem_univ, true_and, not_le] at hnot; dsimp only; omega)
              subst hj0; simp [incOp, hg0]
            rw [hflt]
            refine sum_bij (fun j hj => ⟨j.1 - 1, by have := (mem_filter.mp hj).2; have := j.2; omega⟩)
              (fun _ _ => mem_univ _)
              (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
                have h1 := (mem_filter.mp hj₁).2; have h2 := (mem_filter.mp hj₂).2
                have h3 := congrArg Fin.val h; dsimp only at h3; omega))
              (fun i _ => ⟨⟨i.1 + 1, by have := i.2; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩)
              (fun j hj => by
                have hj1 : 1 ≤ j.1 := (mem_filter.mp hj).2
                have hjeq : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin t) = j := Fin.ext (by dsimp only; omega)
                simp [hjeq, show j.1 - 1 + 1 = j.1 by omega])
          rw [hsum_shift]
          have hmatch : ∀ i : Fin (t - 1),
              extBdry (fun E' => incOp i.1 (Q i E')) ∅ I = incOp (i.1 + 1) (g ⟨i.1 + 1, by have := i.2; omega⟩) I := fun i => by
            rw [extBdry_incOp]; unfold incOp
            exact sum_congr rfl fun B hB => (hQ_rec i B ((mem_powersetCard.mp hB).1.trans hIY) (mem_powersetCard.mp hB).2).symm
          simp_rw [hmatch]; rw [sub_self]
        obtain ⟨Z, hZ, hZ_rec⟩ := extBdry_exact_pos hw hDY le_rfl (by omega) (by omega) G' hG' hG'_cl
        refine ⟨Z, Q, by simpa [show t - 1 - 1 = t - 2 by omega] using hZ, hQ, fun E I hEY hIY hdisj hEc hIc => ?_⟩
        exact eq_add_of_sub_eq (hZ_rec E I hEY hIY hdisj hEc hIc)
      · -- Case `μ ≥ 2` and `t ≥ 2`:
        have hμ2 : 2 ≤ μ := by omega
        -- Step 1: Decompose `extBdry G E ∈ L_t(Y \ E)` for each `|E| = μ - 1` into `U_t R + ∑_{i < t, p ∣ (t - i)} incOp i (H i)`!
        have hdG_mem : IsAltExtArray Y w (e + 1) (μ - 1) t (extBdry G) := by
          have hG' : IsAltExtArray Y w (e + 1) ((μ - 1) + 1) (t - 1) G := by rwa [show μ - 1 + 1 = μ by omega]
          have h1 := extBdry_isAltExtArray hw hDY (by omega : (μ - 1) + 1 ≤ D) hG'
          rwa [show t - 1 + 1 = t by omega] at h1
        have hdec_ex : ∀ E : {E : Finset X // E ⊆ Y ∧ E.card = μ - 1},
            ∃ gE : Fin t → Finset X → ExtPower D (e + 1) F,
              (∀ (i : Fin t) (S : Finset X), S ⊆ Y \ E.1 → S.card = i.1 → gE i S ∈ extWedgeSubspace w E.1 (e + 1)) ∧
              (∀ I, I ⊆ Y \ E.1 → I.card = t → extBdry G E.1 I = ∑ i : Fin t, incOp i.1 (gE i) I) := by
          intro E
          have hZE_c : 2 * t ≤ (Y \ E.1).card := by rw [card_sdiff, Finset.inter_eq_left.mpr E.2.1, E.2.2]; omega
          exact inMatchingKernel_decomp_submodule (F := F) hZE_c (extWedgeSubspace w E.1 (e + 1))
            (extBdry G E.1)
            (fun I hI hIc => hdG_mem E.1 I E.2.1 (hI.trans Finset.sdiff_subset)
              (disjoint_of_subset_right hI Finset.disjoint_sdiff) E.2.2 hIc)
            (hGL E.1 E.2.1 E.2.2)
        choose gE hgE_mem hgE_rec using hdec_ex
        -- Split `gE` into `R₀` (absorbing `p ∤ (t - i)`) and `H₀` (keeping `p ∣ (t - i)`)!
        let R₀ : Finset X → Finset X → ExtPower D (e + 1) F := fun E S =>
          if h : E ⊆ Y ∧ E.card = μ - 1 then
            ∑ i ∈ univ.filter (fun i : Fin t => ¬ p ∣ (t - i.1)),
              (((t - i.1 : ℕ) : F)⁻¹) • incOp i.1 (gE ⟨E, h⟩ i) S
          else 0
        let H₀ : ℕ → Finset X → Finset X → ExtPower D (e + 1) F := fun k E S =>
          if hk : k < t ∧ p ∣ (t - k) then
            if h : E ⊆ Y ∧ E.card = μ - 1 then gE ⟨E, h⟩ ⟨k, hk.1⟩ S else 0
          else 0
        -- Prove by induction on `bound : ℕ` that ANY `(G', R', H')` with `∀ k ≥ bound, H' k = 0`
        -- and `extBdry G' = upOp t R' + ∑_{k < bound, p ∣ (t - k)} incOp k (H' k)` descends!
        have hstep : ∀ (bound : ℕ), bound ≤ t →
            ∀ (G' R' : Finset X → Finset X → ExtPower D (e + 1) F)
              (H' : ℕ → Finset X → Finset X → ExtPower D (e + 1) F),
              IsAltExtArray Y w (e + 1) μ (t - 1) G' →
              IsAltExtArray Y w (e + 1) (μ - 1) (t - 1) R' →
              (∀ k, k < bound → p ∣ (t - k) → IsAltExtArray Y w (e + 1) (μ - 1) k (H' k)) →
              (∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 1 → I.card = t →
                extBdry G' E I = upOp t (R' E) I +
                  ∑ k ∈ (Finset.range bound).filter (fun k => p ∣ (t - k)), incOp k (H' k E) I) →
              ∃ (Z : Finset X → Finset X → ExtPower D (e + 1) F)
                (Q : Fin (t - 1) → Finset X → Finset X → ExtPower D (e + 1) F),
                IsAltExtArray Y w (e + 1) (μ + 1) (t - 2) Z ∧
                (∀ i : Fin (t - 1), IsAltExtArray Y w (e + 1) μ i.1 (Q i)) ∧
                ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ → I.card = t - 1 →
                  G' E I = extBdry Z E I + ∑ i : Fin (t - 1), incOp i.1 (Q i E) I := by
          intro bound
          induction bound with
          | zero =>
            intro _ G' R' H' hG' hR' _ hEq
            have hGR' : ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 1 → I.card = t →
                extBdry G' E I = upOp t (R' E) I := fun E I hEY hIY hdisj hEc hIc => by
              simpa using hEq E I hEY hIY hdisj hEc hIc
            obtain ⟨Z, Qtop, hZ, hQtop, hrec⟩ := exterior_lifting (F := F) hp hw hDY heD μ hμ1 hμe t ht2
              htμD hbound hYM G' R' hG' hR' hGR'
            let Q : Fin (t - 1) → Finset X → Finset X → ExtPower D (e + 1) F := fun i E S =>
              if i.1 = t - 2 then Qtop E S else 0
            refine ⟨Z, Q, hZ, fun i => ?_, fun E I hEY hIY hdisj hEc hIc => ?_⟩
            · intro E S hEY hSY hd hEc hSc
              dsimp only [Q]; split_ifs with hi
              · exact hQtop E S hEY hSY hd hEc (by omega)
              · exact Submodule.zero_mem _
            · rw [hrec E I hEY hIY hdisj hEc hIc]
              congr 1
              rw [sum_eq_single (⟨t - 2, by omega⟩ : Fin (t - 1))]
              · simp only [Q, ↓reduceIte, upOp, show t - 1 ≠ 0 by omega, show t - 1 - 1 = t - 2 by omega]
              · intro i _ hne
                have hi : i.1 ≠ t - 2 := fun h => hne (Fin.ext h)
                simp [Q, hi, incOp]
              · exact fun h => absurd (mem_univ _) h
          | succ s ih_s =>
            intro hs_le G' R' H' hG' hR' hH' hEq
            by_cases hdvd : p ∣ (t - s)
            · -- `s < t` and `p ∣ (t - s)`: apply `disjointness_cancellation_matching` to `extBdry (H' s)`!
              have hst : s < t := by omega
              have hHs_L : ∀ F₀, F₀ ⊆ Y → F₀.card = μ - 2 →
                  ∀ P : Fin (s + 1) → X × X, IsPresentedMatching P → matchingSupport P ⊆ Y \ F₀ →
                    matchingDiff P (extBdry (H' s) F₀) = 0 := by
                intro F₀ hF₀Y hF₀c P hP hPsub
                -- Extend `matchingSupport P` to a `(2*t + 1)`-subset `Y₀ ⊆ Y \ F₀`!
                have hpt_le : p ≤ t - s := Nat.le_of_dvd (by omega) hdvd
                have hPcard : (matchingSupport P).card = 2 * (s + 1) := matchingSupport_card hP
                have hYFc : 2 * t + 1 ≤ (Y \ F₀).card := by
                  rw [card_sdiff, Finset.inter_eq_left.mpr hF₀Y, hF₀c]; omega
                have hrem : (2 * t + 1) - 2 * (s + 1) ≤ ((Y \ F₀) \ matchingSupport P).card := by
                  rw [card_sdiff, Finset.inter_eq_left.mpr hPsub, hPcard]; omega
                obtain ⟨R₁, hR₁sub, hR₁c⟩ := Finset.exists_subset_card_eq hrem
                let Y₀ := matchingSupport P ∪ R₁
                have hdisjPR₁ : Disjoint (matchingSupport P) R₁ :=
                  disjoint_of_subset_right hR₁sub Finset.disjoint_sdiff
                have hY₀c : Y₀.card = 2 * t + 1 := by
                  rw [card_union_of_disjoint hdisjPR₁, hPcard, hR₁c]; omega
                have hY₀sub : Y₀ ⊆ Y \ F₀ := Finset.union_subset hPsub (hR₁sub.trans Finset.sdiff_subset)
                refine disjointness_cancellation_matching (F := F) hp hst hdvd hY₀c
                  (extBdry R' F₀) (fun k => extBdry (H' k) F₀) ?_ P hP Finset.subset_union_left
                intro C hCY₀ hCc
                have hCYF : C ⊆ Y \ F₀ := hCY₀.trans hY₀sub
                have hCY : C ⊆ Y := hCYF.trans Finset.sdiff_subset
                have hdisjFC : Disjoint F₀ C := disjoint_of_subset_right hCYF Finset.disjoint_sdiff
                -- Differentiate `hEq` at `(F₀, C)`: `0 = extBdry (extBdry G') F₀ C = upOp (t + 1) (extBdry R' F₀) C + ∑ ...`!
                have h0 := extBdry_extBdry G' hdisjFC
                rw [← h0, ← extBdry_upOp (by omega : 1 ≤ t)]
                have hcomm : ∀ k ∈ (Finset.range (s + 1)).filter (fun k => p ∣ (t - k)),
                    incOp (k + 1) (extBdry (H' k) F₀) C = extBdry (fun E' => incOp k (H' k E')) F₀ C :=
                  fun k _ => (extBdry_incOp k (H' k) F₀ C).symm
                rw [sum_congr rfl hcomm]
                have hpush : extBdry (fun E' => upOp t (R' E')) F₀ C +
                    (∑ k ∈ (Finset.range (s + 1)).filter (fun k => p ∣ (t - k)),
                      extBdry (fun E' => incOp k (H' k E')) F₀ C) =
                    ∑ z ∈ C, simpPosSign (F := F) F₀ z •
                      (upOp t (R' (insert z F₀)) (C.erase z) +
                        ∑ k ∈ (Finset.range (s + 1)).filter (fun k => p ∣ (t - k)),
                          incOp k (H' k (insert z F₀)) (C.erase z)) := by
                  unfold extBdry
                  rw [sum_comm (s := (Finset.range (s + 1)).filter (fun k => p ∣ (t - k))) (t := C), ← sum_add_distrib]
                  exact sum_congr rfl fun z _ => by rw [smul_add, smul_sum]
                rw [hpush]; conv_rhs => unfold extBdry
                refine sum_congr rfl fun z hz => congrArg (simpPosSign (F := F) F₀ z • ·) ?_
                have hzF₀ : z ∉ F₀ := disjoint_right.mp hdisjFC hz
                exact (hEq (insert z F₀) (C.erase z) (Finset.insert_subset (hCY hz) hF₀Y)
                  ((erase_subset z C).trans hCY)
                  (Finset.disjoint_insert_left.mpr ⟨notMem_erase z C, disjoint_of_subset_right (erase_subset z C) hdisjFC⟩)
                  (by rw [card_insert_of_notMem hzF₀, hF₀c]; omega) (by rw [card_erase_of_mem hz, hCc]; omega)).symm
              -- Apply outer IH of Lemma 3.3 to `H' s ∈ C(μ - 1, s)` at `(μ' = μ - 1, t' = s + 1)`!
              have hpt_le : p ≤ t - s := Nat.le_of_dvd (by omega) hdvd
              have hbound_s : 2 * (s + 1) + e ≤ D + ((μ - 1) - 1) * (p - 2) := by
                have h1 : (μ - 1) * (p - 2) = (μ - 2) * (p - 2) + (p - 2) := by
                  rw [show μ - 1 = (μ - 2) + 1 by omega, add_mul, one_mul]
                have h2 : (μ - 1) - 1 = μ - 2 := by omega
                rw [h2]; omega
              have hIHs := ih (μ - 1) (by omega) (by omega) (by omega) (s + 1) (by omega)
                (by omega) hbound_s (by omega) (H' s) (hH' s (Nat.lt_succ_self s) hdvd)
                (by simpa [show μ - 1 - 1 = μ - 2 by omega] using hHs_L)
              by_cases hs0 : s = 0
              · -- `s = 0`: `H' 0 E ∅ = 0` directly from `hIHs.1`!
                subst hs0
                refine ih_s (by omega) G' R' H' hG' hR' (fun k hk => hH' k (by omega)) fun E I hEY hIY hdisj hEc hIc => ?_
                rw [hEq E I hEY hIY hdisj hEc hIc]
                have h0 : ∑ k ∈ (Finset.range 1).filter (fun k => p ∣ (t - k)), incOp k (H' k E) I = 0 := by
                  refine sum_eq_zero fun k hk => ?_
                  have hk0 : k = 0 := by have := Finset.mem_range.mp (mem_filter.mp hk).1; omega
                  subst hk0; simp [incOp, hIHs.1 rfl E hEY hEc]
                rw [h0, add_zero]; simp
              · -- `s ≥ 1`: `H' s = ∂ Zs + ∑ j : Fin s, incOp j.1 (Cs j)`!
                obtain ⟨Zs, Cs, hZs, hCs, hHs_rec⟩ := hIHs.2 (by omega)
                let G'' : Finset X → Finset X → ExtPower D (e + 1) F := fun E I =>
                  G' E I - incOp (s - 1) (Zs E) I
                let R'' : Finset X → Finset X → ExtPower D (e + 1) F := fun E S =>
                  R' E S + ∑ j ∈ univ.filter (fun j : Fin s => ¬ p ∣ (t - j.1)),
                    ((((t - j.1).choose (s - j.1) : ℕ) : F) * (((t - j.1 : ℕ) : F)⁻¹)) • incOp j.1 (Cs j E) S
                let H'' : ℕ → Finset X → Finset X → ExtPower D (e + 1) F := fun k E S =>
                  if hk : k < s then
                    H' k E S + (((t - k).choose (s - k) : ℕ) : F) • Cs ⟨k, hk⟩ E S
                  else H' k E S
                have hG'' : IsAltExtArray Y w (e + 1) μ (t - 1) G'' :=
                  fun E I hEY hIY hdisj hEc hIc =>
                    Submodule.sub_mem _ (hG' E I hEY hIY hdisj hEc hIc)
                      (Submodule.sum_mem _ fun B hB =>
                        hZs E B hEY ((mem_powersetCard.mp hB).1.trans hIY)
                          (disjoint_of_subset_right (mem_powersetCard.mp hB).1 hdisj) (by omega)
                          (by simpa [show s + 1 - 2 = s - 1 by omega] using (mem_powersetCard.mp hB).2))
                have hR'' : IsAltExtArray Y w (e + 1) (μ - 1) (t - 1) R'' :=
                  fun E I hEY hIY hdisj hEc hIc =>
                    Submodule.add_mem _ (hR' E I hEY hIY hdisj hEc hIc)
                      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun B hB =>
                        hCs j E B hEY ((mem_powersetCard.mp hB).1.trans hIY)
                          (disjoint_of_subset_right (mem_powersetCard.mp hB).1 hdisj) hEc (mem_powersetCard.mp hB).2)
                have hH'' : ∀ k, k < s → p ∣ (t - k) → IsAltExtArray Y w (e + 1) (μ - 1) k (H'' k) :=
                  fun k hks hkd E I hEY hIY hdisj hEc hIc => by
                    simp only [H'', hks, ↓reduceDIte]
                    exact Submodule.add_mem _ (hH' k (by omega) hkd E I hEY hIY hdisj hEc hIc)
                      (Submodule.smul_mem _ _ (hCs ⟨k, hks⟩ E I hEY hIY hdisj hEc hIc))
                have hEq'' : ∀ E I, E ⊆ Y → I ⊆ Y → Disjoint E I → E.card = μ - 1 → I.card = t →
                    extBdry G'' E I = upOp t (R'' E) I +
                      ∑ k ∈ (Finset.range s).filter (fun k => p ∣ (t - k)), incOp k (H'' k E) I := by
                  intro E I hEY hIY hdisj hEc hIc
                  have hdG'' : extBdry G'' E I = extBdry G' E I - incOp s (extBdry Zs E) I := by
                    have hsub : extBdry G'' E I = extBdry G' E I - extBdry (fun E' => incOp (s - 1) (Zs E')) E I := by
                      simp [extBdry, G'', smul_sub, Finset.sum_sub_distrib]
                    rw [hsub, extBdry_incOp, show s - 1 + 1 = s by omega]
                  rw [hdG'', hEq E I hEY hIY hdisj hEc hIc]
                  -- Split `range (s + 1)` into `s` and `range s`!
                  have hsplit_s : (∑ k ∈ (Finset.range (s + 1)).filter (fun k => p ∣ (t - k)), incOp k (H' k E) I) =
                      incOp s (H' s E) I + ∑ k ∈ (Finset.range s).filter (fun k => p ∣ (t - k)), incOp k (H' k E) I := by
                    rw [Finset.range_add_one, filter_insert, if_pos hdvd, sum_insert (by simp)]
                  rw [hsplit_s]
                  -- Expand `incOp s (H' s E) I = incOp s (extBdry Zs E) I + ∑ j : Fin s, C(t-j, s-j) • incOp j (Cs j E) I`!
                  have hHs_exp : incOp s (H' s E) I =
                      incOp s (extBdry Zs E) I +
                        ∑ j : Fin s, (((t - j.1).choose (s - j.1) : ℕ) : F) • incOp j.1 (Cs j E) I := by
                    have h1 : incOp s (H' s E) I =
                        incOp s (extBdry Zs E) I + ∑ j : Fin s, incOp s (incOp j.1 (Cs j E)) I := by
                      change ∑ B ∈ I.powersetCard s, H' s E B =
                        (∑ B ∈ I.powersetCard s, extBdry Zs E B) + ∑ j : Fin s, ∑ B ∈ I.powersetCard s, incOp j.1 (Cs j E) B
                      have hterm : ∀ B ∈ I.powersetCard s,
                          H' s E B = extBdry Zs E B + ∑ j : Fin s, incOp j.1 (Cs j E) B := fun B hB =>
                        hHs_rec E B hEY ((mem_powersetCard.mp hB).1.trans hIY)
                          (disjoint_of_subset_right (mem_powersetCard.mp hB).1 hdisj) hEc (mem_powersetCard.mp hB).2
                      rw [sum_congr rfl hterm, sum_add_distrib, sum_comm]
                    rw [h1]; congr 1
                    refine sum_congr rfl fun j _ => ?_
                    rw [incOp_comp (b := s) (c := j.1) (by have := j.2; omega) (Cs j E) I (by rw [hIc]; omega), hIc,
                      ← Nat.cast_smul_eq_nsmul F]
                  rw [hHs_exp]
                  -- Expand `upOp t (R'' E) I` and `∑_{k < s, p ∣ (t - k)} incOp k (H'' k E) I`!
                  have hup_R'' : upOp t (R'' E) I = upOp t (R' E) I +
                      ∑ j ∈ univ.filter (fun j : Fin s => ¬ p ∣ (t - j.1)),
                        (((t - j.1).choose (s - j.1) : ℕ) : F) • incOp j.1 (Cs j E) I := by
                    have ht0 : t ≠ 0 := by omega
                    simp only [upOp, ht0, ↓reduceIte, R'', incOp_add]
                    congr 1
                    change (∑ B ∈ I.powersetCard (t - 1), ∑ j ∈ univ.filter (fun j : Fin s => ¬ p ∣ (t - j.1)),
                        ((((t - j.1).choose (s - j.1) : ℕ) : F) * (((t - j.1 : ℕ) : F)⁻¹)) • incOp j.1 (Cs j E) B) = _
                    rw [sum_comm]
                    refine sum_congr rfl fun j hj => ?_
                    have hndvd : ¬ p ∣ (t - j.1) := (mem_filter.mp hj).2
                    have h1 := upOp_incOp_absorb (F := F) (by have := j.2; omega : j.1 < t) hndvd (Cs j E) hIc
                    simp only [upOp, ht0, ↓reduceIte] at h1
                    have hpull : (∑ B ∈ I.powersetCard (t - 1),
                        ((((t - j.1).choose (s - j.1) : ℕ) : F) * (((t - j.1 : ℕ) : F)⁻¹)) • incOp j.1 (Cs j E) B) =
                        (((t - j.1).choose (s - j.1) : ℕ) : F) •
                          incOp (t - 1) (fun S => (((t - j.1 : ℕ) : F)⁻¹) • incOp j.1 (Cs j E) S) I := by
                      change _ = (((t - j.1).choose (s - j.1) : ℕ) : F) •
                        ∑ B ∈ I.powersetCard (t - 1), (((t - j.1 : ℕ) : F)⁻¹) • incOp j.1 (Cs j E) B
                      rw [smul_sum]; exact sum_congr rfl fun B _ => by rw [smul_smul]
                    rw [hpull, h1]
                  have hH''_exp : (∑ k ∈ (Finset.range s).filter (fun k => p ∣ (t - k)), incOp k (H'' k E) I) =
                      (∑ k ∈ (Finset.range s).filter (fun k => p ∣ (t - k)), incOp k (H' k E) I) +
                      (∑ j ∈ univ.filter (fun j : Fin s => p ∣ (t - j.1)),
                        (((t - j.1).choose (s - j.1) : ℕ) : F) • incOp j.1 (Cs j E) I) := by
                    have hterm : ∀ k ∈ (Finset.range s).filter (fun k => p ∣ (t - k)),
                        incOp k (H'' k E) I = incOp k (H' k E) I +
                          if hk : k < s then (((t - k).choose (s - k) : ℕ) : F) • incOp k (Cs ⟨k, hk⟩ E) I else 0 := by
                      intro k hk
                      have hks : k < s := Finset.mem_range.mp (mem_filter.mp hk).1
                      simp only [hks, ↓reduceDIte, H'', incOp_add, incOp_smul]
                    rw [sum_congr rfl hterm, sum_add_distrib]
                    congr 1
                    refine sum_bij (fun k hk => ⟨k, Finset.mem_range.mp (mem_filter.mp hk).1⟩)
                      (fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩)
                      (fun _ _ _ _ h => congrArg Fin.val h)
                      (fun j hj => ⟨j.1, mem_filter.mpr ⟨Finset.mem_range.mpr j.2, (mem_filter.mp hj).2⟩, rfl⟩)
                      (fun k hk => by simp [Finset.mem_range.mp (mem_filter.mp hk).1])
                  rw [hup_R'', hH''_exp]
                  have hsplit_j : (∑ j : Fin s, (((t - j.1).choose (s - j.1) : ℕ) : F) • incOp j.1 (Cs j E) I) =
                      (∑ j ∈ univ.filter (fun j : Fin s => p ∣ (t - j.1)),
                        (((t - j.1).choose (s - j.1) : ℕ) : F) • incOp j.1 (Cs j E) I) +
                      (∑ j ∈ univ.filter (fun j : Fin s => ¬ p ∣ (t - j.1)),
                        (((t - j.1).choose (s - j.1) : ℕ) : F) • incOp j.1 (Cs j E) I) :=
                    (sum_filter_add_sum_filter_not univ (fun j : Fin s => p ∣ (t - j.1)) _).symm
                  rw [hsplit_j]; abel
                obtain ⟨Z, Q', hZ, hQ', hrec''⟩ := ih_s (by omega) G'' R'' H'' hG'' hR'' hH'' hEq''
                -- Add `Zs` back into `Q'` at degree `s - 1`!
                let Q : Fin (t - 1) → Finset X → Finset X → ExtPower D (e + 1) F := fun i E S =>
                  if i.1 = s - 1 then Q' i E S + Zs E S else Q' i E S
                refine ⟨Z, Q, hZ, fun i => ?_, fun E I hEY hIY hdisj hEc hIc => ?_⟩
                · intro E S hEY hSY hd hEc hSc
                  dsimp only [Q]; split_ifs with hi
                  · exact Submodule.add_mem _ (hQ' i E S hEY hSY hd hEc hSc)
                      (hZs E S hEY hSY hd (by omega) (by omega))
                  · exact hQ' i E S hEY hSY hd hEc hSc
                · have h1 := hrec'' E I hEY hIY hdisj hEc hIc
                  dsimp only [G''] at h1
                  have hQ_sum : (∑ i : Fin (t - 1), incOp i.1 (Q i E) I) =
                      (∑ i : Fin (t - 1), incOp i.1 (Q' i E) I) + incOp (s - 1) (Zs E) I := by
                    have hterm : ∀ i : Fin (t - 1), incOp i.1 (Q i E) I =
                        incOp i.1 (Q' i E) I + if i.1 = s - 1 then incOp (s - 1) (Zs E) I else 0 := by
                      intro i; dsimp only [Q]; split_ifs with hi
                      · rw [hi, incOp_add]
                      · rw [add_zero]
                    rw [sum_congr rfl (fun i _ => hterm i), sum_add_distrib]
                    congr 1
                    rw [sum_eq_single (⟨s - 1, by omega⟩ : Fin (t - 1))]
                    · simp
                    · intro i _ hne; rw [if_neg (fun h => hne (Fin.ext h))]
                    · exact fun h => absurd (mem_univ _) h
                  rw [hQ_sum]; rw [eq_add_of_sub_eq h1]; abel
            · -- `¬ p ∣ (t - s)`: `range (s + 1)` filter equals `range s` filter!
              refine ih_s (by omega) G' R' H' hG' hR' (fun k hk => hH' k (by omega)) fun E I hEY hIY hdisj hEc hIc => ?_
              rw [hEq E I hEY hIY hdisj hEc hIc, Finset.range_add_one, filter_insert, if_neg hdvd]
        -- Apply `hstep t` to `(G, R₀, H₀)`!
        refine hstep t le_rfl G R₀ H₀ hG ?_ ?_ ?_
        · intro E I hEY hIY hdisj hEc _
          simp only [R₀, hEY, hEc, and_self, ↓reduceDIte]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun B hB =>
            hgE_mem ⟨E, hEY, hEc⟩ i B (Finset.subset_sdiff.mpr ⟨(mem_powersetCard.mp hB).1.trans hIY,
              (disjoint_of_subset_right (mem_powersetCard.mp hB).1 hdisj).symm⟩) (mem_powersetCard.mp hB).2
        · intro k hkt hkd E I hEY hIY hdisj hEc hIc
          simp only [H₀, hkt, hkd, hEY, hEc, and_self, ↓reduceDIte]
          exact hgE_mem ⟨E, hEY, hEc⟩ ⟨k, hkt⟩ I (Finset.subset_sdiff.mpr ⟨hIY, hdisj.symm⟩) hIc
        · intro E I hEY hIY hdisj hEc hIc
          rw [hgE_rec ⟨E, hEY, hEc⟩ I (Finset.subset_sdiff.mpr ⟨hIY, hdisj.symm⟩) hIc]
          rw [← sum_filter_add_sum_filter_not univ (fun i : Fin t => ¬ p ∣ (t - i.1))]
          congr 1
          · have ht0 : t ≠ 0 := by omega
            simp only [upOp, ht0, ↓reduceIte, R₀, hEY, hEc, and_self, ↓reduceDIte]
            change _ = ∑ B ∈ I.powersetCard (t - 1), ∑ i ∈ univ.filter (fun i : Fin t => ¬ p ∣ (t - i.1)),
              (((t - i.1 : ℕ) : F)⁻¹) • incOp i.1 (gE ⟨E, hEY, hEc⟩ i) B
            rw [sum_comm]
            refine sum_congr rfl fun i hi => ?_
            have h1 := upOp_incOp_absorb (F := F) i.2 (mem_filter.mp hi).2 (gE ⟨E, hEY, hEc⟩ i) hIc
            simp only [upOp, ht0, ↓reduceIte] at h1; exact h1.symm
          · refine sum_bij (fun i _ => i.1)
              (fun i hi => by
                simp only [mem_filter, mem_univ, true_and, not_not] at hi
                exact mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi⟩)
              (fun _ _ _ _ h => Fin.ext h)
              (fun k hk => ⟨⟨k, Finset.mem_range.mp (mem_filter.mp hk).1⟩,
                mem_filter.mpr ⟨mem_univ _, not_not.mpr (mem_filter.mp hk).2⟩, rfl⟩)
              (fun i hi => by
                have hd : p ∣ (t - i.1) := by simpa using (mem_filter.mp hi).2
                unfold incOp; refine sum_congr rfl fun B _ => ?_
                simp [H₀, i.2, hd, hEY, hEc])

/-- **Theorem 3.4 (Local Matching Theorem)**:
    In prime characteristic `p`, let `e ≥ 1` (written `e + 1`), `2 ≤ t`, `t ≤ e * (p - 2)`,
    `D = t + e`, and let `w` be an arc on `Y` in `F^D` with `2 * t + e ≤ |Y|`.
    If `G ∈ C_{e+1}(e + 1, t - 1)` satisfies `(∂ G)_E ∈ L_t(Y \ E)` for all `|E| = e`,
    then for EVERY `(e + 1)`-subset `E ⊆ Y`, `G E ∈ L_{t - 1}(Y \ E)`! -/
theorem local_matching_theorem {e t p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (ht2 : 2 ≤ t) (ht_bound : t ≤ e * (p - 2))
    {Y : Finset X} {w : X → (Fin (t + e) → F)} (hw : IsArcOn Y w)
    (hYM : 2 * t + e ≤ Y.card)
    (G : Finset X → Finset X → ExtPower (t + e) (e + 1) F)
    (hG : IsAltExtArray Y w (e + 1) (e + 1) (t - 1) G)
    (hGL : ∀ E, E ⊆ Y → E.card = e →
      ∀ P : Fin t → X × X, IsPresentedMatching P → matchingSupport P ⊆ Y \ E →
        matchingDiff P (extBdry G E) = 0) :
    ∀ E, E ⊆ Y → E.card = e + 1 →
      ∀ P : Fin (t - 1) → X × X, IsPresentedMatching P → matchingSupport P ⊆ Y \ E →
        matchingDiff P (G E) = 0 := by
  have hdesc := (exterior_descent (F := F) hp hw (by omega) (by omega) (e + 1)
    (by omega) le_rfl t (by omega) (by omega) (by simp only [Nat.add_sub_cancel]; omega) (by omega) G hG
    (by simpa using hGL)).2 ht2
  obtain ⟨Z, Q, hZ, _, hrec⟩ := hdesc
  intro E hEY hEc P hP hPsub
  -- `Z` has tuple degree `e + 2 > e + 1`, so `extWedgeSubspace w E' (e + 1) = ⊥`, hence `extBdry Z E I = 0`!
  have hZ0 : ∀ I, I ⊆ Y \ E → I.card = t - 1 → extBdry Z E I = 0 := by
    intro I hI hIc
    have hIY : I ⊆ Y := hI.trans Finset.sdiff_subset
    have hdisj : Disjoint E I := disjoint_of_subset_right hI Finset.disjoint_sdiff
    unfold extBdry; refine sum_eq_zero fun z hz => ?_
    have hzE : z ∉ E := disjoint_right.mp hdisj hz
    have hm := hZ (insert z E) (I.erase z) (Finset.insert_subset (hIY hz) hEY)
      ((erase_subset z I).trans hIY)
      (Finset.disjoint_insert_left.mpr ⟨notMem_erase z I, disjoint_of_subset_right (erase_subset z I) hdisj⟩)
      (by rw [card_insert_of_notMem hzE, hEc]) (by rw [card_erase_of_mem hz, hIc]; omega)
    have hbot : extWedgeSubspace w (insert z E) (e + 1) = ⊥ := by
      unfold extWedgeSubspace
      have hgt : ¬ (insert z E).card ≤ e + 1 := by rw [card_insert_of_notMem hzE, hEc]; omega
      simp [hgt]
    rw [hbot, Submodule.mem_bot] at hm; rw [hm, smul_zero]
  have hmd_eq : matchingDiff P (G E) = ∑ i : Fin (t - 1), matchingDiff P (incOp i.1 (Q i E)) := by
    unfold matchingDiff
    have h1 : ∀ ε : Fin (t - 1) → Bool,
        G E (transversal P ε) = ∑ i : Fin (t - 1), incOp i.1 (Q i E) (transversal P ε) := fun ε => by
      have htrYE : transversal P ε ⊆ Y \ E := (transversal_subset_support P ε).trans hPsub
      have htrc : (transversal P ε).card = t - 1 := transversal_card hP ε
      rw [hrec E (transversal P ε) hEY (htrYE.trans Finset.sdiff_subset)
        (disjoint_of_subset_right htrYE Finset.disjoint_sdiff) hEc htrc, hZ0 _ htrYE htrc, zero_add]
    simp_rw [h1, smul_sum]; rw [sum_comm]
  rw [hmd_eq]
  exact sum_eq_zero fun i _ => matchingDiff_incOp_eq_zero i.2 P hP (Q i E)

end ExteriorDescentAndTheorem34

end FiniteFieldFermat.LocalMatchingTheorem
