import FiniteFieldFermat.Stage54Char3Dim3PluckerU4AndCauchyBinetQZero
import FiniteFieldFermat.Stage4T2Rigidity

/-!
# Stage 55: Characteristic-3 `D_3^{(1)}` Matching Collapse and Characteristic-Free `S_2` Rigidity

This module advances BOTH branches of the Stage 53 Link 2 (`T2`) reduction interface at `r = 3`
(`ℙ^3`) with pure elementary algebra:

## Main Theorems

1. `char3_matchingDiff_swap_excluded`, `char3_matchingDiff_eq_pm_of_zero_pairSum`, &
   `char3_S1_D31_collapse_to_eight_scalars` (**Theorem 55.1 — Route 1**):
   In `CharP F 3`, on any `7`-set `S`, if `f : Finset X → F` has zero `2`-subset sums on `S`,
   then swapping the unique excluded element `q ∈ S \ matchingSupport P` with any endpoint of a
   presented `3`-matching `P` negates `matchingDiff P f`. Consequently, all `105` `3`-matchings on
   `S` evaluate to the same scalar up to sign `±1`. On any `8`-arc `Y ⊂ ℙ^3` in `CharP F 3`, for
   any `z ∈ S_1(Y)`, ALL `8 × 105 = 840` matching-difference equations of `D_3^{(1)}(Y)(z) = 0`
   collapse to just `8` scalar equations (one arbitrary `3`-matching per `u ∈ Y`).

2. `simplex_M5_det_eq_prod_ver2_minors`, `simplex_S2_P2_seven_vanish_of_one_zero`, &
   `char_ne_two_S2_P2_seven_eq_span_ver2` (**Theorem 55.2 — Route 2**):
   Over ANY field `F` with `(2 : F) ≠ 0`, on any `7`-arc `P ⊂ ℙ^2(F)` not lying on a conic
   (`rk(Ver_2(P)) = 6`), the star-tensor kernel `ker S_2(P)` is `1`-dimensional, spanned by
   `{y₁, y₂} ↦ c(y₁) * c(y₂)` where `c` is the unique (up to scalar) Veronese-`2` linear
   dependence on `P`. Proved via the exact `5 × 5` polynomial identity
   `det(M) = det(V_0) * det(V_2) * det(V_5) * det(V_6)` over `ℤ[a,b,c,d,e,f]`.

3. `quadric_pencil_at_most_two_cone_vertices_on_8arc` &
   `char_ne_two_S2_P3_eight_implies_ver2_dep` (**Theorem 55.3 — Route 2**):
   Over ANY field `F` with `(2 : F) ≠ 0`, on any `8`-arc `Y ⊂ ℙ^3(F)` with `¬ HasVer2Dep Y v`
   (`rk(Ver_2(Y)) = 8`), at most `2` points `p ∈ Y` have a conic projection `π_p(Y \ {p})`.
   Gluing `3` non-conic projections via Theorem 55.2 proves characteristic-free `ℙ^3` `8`-arc
   `S_2`-rigidity: `S_2(Y) ≠ 0 ⟹ HasVer2Dep Y v`.
-/

namespace FiniteFieldFermat.Stage55Char3Dim3MatchingCollapseAndS2Rigidity

open Finset Matrix
open FiniteFieldFermat.InclusionBallot
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage4T2Rigidity
open FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge
open FiniteFieldFermat.Stage53Char3Dim3WextAndQZeroBridge
open FiniteFieldFermat.Stage54Char3Dim3PluckerU4AndCauchyBinetQZero

/-! ### Section 1: Characteristic-3 `D_3^{(1)}` 840 → 8 Matching Collapse -/

section Theorem55_1

variable {F : Type*} [Field F] {X : Type*} [DecidableEq X]

private lemma matchingSupport_card {a : ℕ} {P : Fin a → X × X} (hP : IsPresentedMatching P) :
    (matchingSupport P).card = 2 * a := by
  unfold matchingSupport
  rw [Finset.card_image_of_injective _ hP]
  simp [Fintype.card_prod, Nat.mul_comm]

private lemma matchingDiff_three_expand (P : Fin 3 → X × X) (f : Finset X → F) :
    matchingDiff P f =
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        (((if b₁ then (-1 : ℤ) else 1) * (if b₂ then (-1 : ℤ) else 1)) •
          (f { (P 0).1, (if b₁ then (P 1).2 else (P 1).1), (if b₂ then (P 2).2 else (P 2).1) } -
           f { (P 0).2, (if b₁ then (P 1).2 else (P 1).1), (if b₂ then (P 2).2 else (P 2).1) })) := by
  unfold matchingDiff
  let e : (Fin 3 → Bool) ≃ Bool × (Bool × Bool) :=
    { toFun := fun ε => (ε 0, (ε 1, ε 2))
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun ε => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨b₀, b₁, b₂⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp_rw [Fintype.sum_prod_type]
  have htr : ∀ (b₀ b₁ b₂ : Bool),
      transversal P (e.symm (b₀, (b₁, b₂))) =
        { (if b₀ then (P 0).2 else (P 0).1),
          (if b₁ then (P 1).2 else (P 1).1),
          (if b₂ then (P 2).2 else (P 2).1) } := by
    intro b₀ b₁ b₂
    ext x
    simp only [transversal, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton, e]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  have hsign : ∀ (b₀ b₁ b₂ : Bool),
      matchingSign (e.symm (b₀, (b₁, b₂))) =
        (if b₀ then (-1 : ℤ) else 1) *
        ((if b₁ then (-1 : ℤ) else 1) * (if b₂ then (-1 : ℤ) else 1)) := by
    intro b₀ b₁ b₂
    cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  simp only [htr, hsign, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
    one_smul, neg_smul, sub_eq_add_neg]
  ring

private lemma matchingDiff_perm_slots (σ : Equiv.Perm (Fin 3)) (P : Fin 3 → X × X)
    (f : Finset X → F) :
    matchingDiff (P ∘ σ) f = matchingDiff P f := by
  unfold matchingDiff
  let e : (Fin 3 → Bool) ≃ (Fin 3 → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hsign : matchingSign (e.symm ε) = matchingSign ε := by
    unfold matchingSign
    congr 1
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [e] using hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [e] using hj
  have htr : transversal (P ∘ σ) (e.symm ε) = transversal P ε := by
    ext x
    simp only [transversal, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, e]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ i, by simpa using hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨σ.symm j, by simpa using hj⟩
  rw [hsign, htr]

private lemma matchingDiff_flip_slot0 (P : Fin 3 → X × X) (f : Finset X → F) :
    matchingDiff (fun i => if i = 0 then ((P 0).2, (P 0).1) else P i) f = -matchingDiff P f := by
  rw [matchingDiff_three_expand, matchingDiff_three_expand]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [↓reduceIte, h10, h20, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  rw [← smul_neg, neg_sub]

/-- **Core Char-3 Matching Swap Lemma**:
    In `CharP F 3`, on any `7`-set `S`, if `f : Finset X → F` has zero `2`-subset sums on `S`,
    then replacing `(P 0).2` by the unique excluded element `q ∈ S \ matchingSupport P` negates
    `matchingDiff P f`. -/
theorem char3_matchingDiff_swap_excluded [CharP F 3]
    {S : Finset X} (hScard : S.card = 7) (f : Finset X → F)
    (hf : ∀ A, A ⊆ S → A.card = 2 → ∑ C ∈ (S.powersetCard 3).filter (fun C => A ⊆ C), f C = 0)
    {P : Fin 3 → X × X} (hP : IsPresentedMatching P) (hPsub : matchingSupport P ⊆ S)
    {q : X} (hqS : q ∈ S) (hqP : q ∉ matchingSupport P) :
    matchingDiff (fun i => if i = 0 then ((P 0).1, q) else P i) f = -matchingDiff P f := by
  have h2eq : (2 : F) = -1 := by
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    linear_combination h3
  have hmem : ∀ (i : Fin 3) (b : Bool), (if b then (P i).2 else (P i).1) ∈ matchingSupport P := by
    intro i b
    exact Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩
  have hne : ∀ (i j : Fin 3) (bi bj : Bool), (i, bi) ≠ (j, bj) →
      (if bi then (P i).2 else (P i).1) ≠ (if bj then (P j).2 else (P j).1) := by
    intro i j bi bj hij h
    exact hij (hP h)
  have hqne : ∀ (i : Fin 3) (b : Bool), q ≠ (if b then (P i).2 else (P i).1) := by
    intro i b h
    exact hqP (h ▸ hmem i b)
  have hSeq : S = insert q (matchingSupport P) := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hqS hPsub) ?_).symm
    rw [Finset.card_insert_of_notMem hqP, matchingSupport_card hP, hScard]
  have h5 : ∀ (b₁ b₂ : Bool),
      let x₁ := if b₁ then (P 1).2 else (P 1).1
      let y₁ := if b₁ then (P 1).1 else (P 1).2
      let x₂ := if b₂ then (P 2).2 else (P 2).1
      let y₂ := if b₂ then (P 2).1 else (P 2).2
      f { (P 0).1, x₁, x₂ } + f { (P 0).2, x₁, x₂ } + f { q, x₁, x₂ } +
        f { y₁, x₁, x₂ } + f { y₂, x₁, x₂ } = 0 := by
    intro b₁ b₂
    dsimp only
    set x₁ := if b₁ then (P 1).2 else (P 1).1
    set y₁ := if b₁ then (P 1).1 else (P 1).2
    set x₂ := if b₂ then (P 2).2 else (P 2).1
    set y₂ := if b₂ then (P 2).1 else (P 2).2
    have hy₁_eq : y₁ = if !b₁ then (P 1).2 else (P 1).1 := by cases b₁ <;> rfl
    have hy₂_eq : y₂ = if !b₂ then (P 2).2 else (P 2).1 := by cases b₂ <;> rfl
    have hx₁S : x₁ ∈ S := hPsub (hmem 1 b₁)
    have hx₂S : x₂ ∈ S := hPsub (hmem 2 b₂)
    have hx₁x₂ : x₁ ≠ x₂ := hne 1 2 b₁ b₂ (by simp)
    have hAsub : ({x₁, x₂} : Finset X) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hAcard : ({x₁, x₂} : Finset X).card = 2 := Finset.card_pair hx₁x₂
    have hsum := hf {x₁, x₂} hAsub hAcard
    let rem : Finset X := {(P 0).1, (P 0).2, q, y₁, y₂}
    have hrem_notA : ∀ w ∈ rem, w ∉ ({x₁, x₂} : Finset X) := by
      intro w hw
      simp only [rem, Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hne 0 1 false b₁ (by simp), hne 0 2 false b₂ (by simp)⟩
      · exact ⟨hne 0 1 true b₁ (by simp), hne 0 2 true b₂ (by simp)⟩
      · exact ⟨hqne 1 b₁, hqne 2 b₂⟩
      · rw [hy₁_eq]
        exact ⟨hne 1 1 (!b₁) b₁ (by cases b₁ <;> simp), hne 1 2 (!b₁) b₂ (by simp)⟩
      · rw [hy₂_eq]
        exact ⟨hne 2 1 (!b₂) b₁ (by simp), hne 2 2 (!b₂) b₂ (by cases b₂ <;> simp)⟩
    have hfil : (S.powersetCard 3).filter (fun C => ({x₁, x₂} : Finset X) ⊆ C) =
        rem.image (fun w => insert w {x₁, x₂}) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hCS, hCcard⟩, hAC⟩
        have hdiff_card : (C \ {x₁, x₂}).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAC, hCcard, hAcard]
        rcases Finset.card_eq_one.mp hdiff_card with ⟨w, hw⟩
        have hwC : w ∈ C := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
        have hwA : w ∉ ({x₁, x₂} : Finset X) :=
          (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
        have hwS : w ∈ S := hCS hwC
        have hwrem : w ∈ rem := by
          rw [hSeq] at hwS
          simp only [Finset.mem_insert, matchingSupport, Finset.mem_image, Finset.mem_univ,
            true_and, Prod.exists, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
            Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Bool.exists_bool] at hwS
          simp only [rem, Finset.mem_insert, Finset.mem_singleton]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwA
          rcases hwS with rfl | (h0 | h0) | (h1 | h1) | (h2 | h2)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl (by simpa using h0.symm)
          · exact Or.inr (Or.inl (by simpa using h0.symm))
          · cases b₁
            · exact absurd (by simpa [x₁] using h1.symm) hwA.1
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [y₁] using h1.symm))))
          · cases b₁
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [y₁] using h1.symm))))
            · exact absurd (by simpa [x₁] using h1.symm) hwA.1
          · cases b₂
            · exact absurd (by simpa [x₂] using h2.symm) hwA.2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [y₂] using h2.symm))))
          · cases b₂
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [y₂] using h2.symm))))
            · exact absurd (by simpa [x₂] using h2.symm) hwA.2
        refine ⟨w, hwrem, ?_⟩
        ext z
        by_cases hz : z ∈ ({x₁, x₂} : Finset X)
        · simp [hz, hAC hz]
        · have : z ∈ C \ {x₁, x₂} ↔ z = w := by rw [hw, Finset.mem_singleton]
          simpa [Finset.mem_sdiff, hz] using this.symm
      · rintro ⟨w, hwrem, rfl⟩
        have hwS : w ∈ S := by
          simp only [rem, Finset.mem_insert, Finset.mem_singleton] at hwrem
          rcases hwrem with rfl | rfl | rfl | rfl | rfl
          · exact hPsub (hmem 0 false)
          · exact hPsub (hmem 0 true)
          · exact hqS
          · rw [hy₁_eq]; exact hPsub (hmem 1 (!b₁))
          · rw [hy₂_eq]; exact hPsub (hmem 2 (!b₂))
        have hwA : w ∉ ({x₁, x₂} : Finset X) := hrem_notA w hwrem
        refine ⟨⟨Finset.insert_subset hwS hAsub, ?_⟩, Finset.subset_insert w _⟩
        rw [Finset.card_insert_of_notMem hwA, hAcard]
    rw [hfil, Finset.sum_image] at hsum
    · have hne01 : (P 0).1 ≠ (P 0).2 := hne 0 0 false true (by decide)
      have hne0q : (P 0).1 ≠ q := (hqne 0 false).symm
      have hne1q : (P 0).2 ≠ q := (hqne 0 true).symm
      have hne0y1 : (P 0).1 ≠ y₁ := by
        rw [hy₁_eq]; exact hne 0 1 false (!b₁) (by simp)
      have hne0y2 : (P 0).1 ≠ y₂ := by
        rw [hy₂_eq]; exact hne 0 2 false (!b₂) (by simp)
      have hne1y1 : (P 0).2 ≠ y₁ := by
        rw [hy₁_eq]; exact hne 0 1 true (!b₁) (by simp)
      have hne1y2 : (P 0).2 ≠ y₂ := by
        rw [hy₂_eq]; exact hne 0 2 true (!b₂) (by simp)
      have hneqy1 : q ≠ y₁ := by rw [hy₁_eq]; exact hqne 1 (!b₁)
      have hneqy2 : q ≠ y₂ := by rw [hy₂_eq]; exact hqne 2 (!b₂)
      have hney1y2 : y₁ ≠ y₂ := by
        rw [hy₁_eq, hy₂_eq]; exact hne 1 2 (!b₁) (!b₂) (by simp)
      simp only [rem] at hsum
      rw [Finset.sum_insert (by simp [hne01, hne0q, hne0y1, hne0y2]),
          Finset.sum_insert (by simp [hne1q, hne1y1, hne1y2]),
          Finset.sum_insert (by simp [hneqy1, hneqy2]),
          Finset.sum_insert (by simp [hney1y2]),
          Finset.sum_singleton] at hsum
      linear_combination hsum
    · intro w₁ hw₁ w₂ hw₂ heq
      have heq' : insert w₁ ({x₁, x₂} : Finset X) = insert w₂ ({x₁, x₂} : Finset X) := heq
      have hmem1 : w₁ ∈ insert w₂ ({x₁, x₂} : Finset X) := heq' ▸ Finset.mem_insert_self w₁ _
      exact (Finset.mem_insert.mp hmem1).resolve_right (hrem_notA w₁ hw₁)
  apply eq_neg_of_add_eq_zero_left
  rw [matchingDiff_three_expand, matchingDiff_three_expand]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [↓reduceIte, h10, h20]
  rw [← Finset.sum_add_distrib]
  have hcombine : ∀ b₁ : Bool,
      (∑ b₂ : Bool,
          ((if b₁ then (-1 : ℤ) else 1) * (if b₂ then (-1 : ℤ) else 1)) •
            (f { (P 0).1, (if b₁ then (P 1).2 else (P 1).1), (if b₂ then (P 2).2 else (P 2).1) } -
             f { q, (if b₁ then (P 1).2 else (P 1).1), (if b₂ then (P 2).2 else (P 2).1) })) +
      (∑ b₂ : Bool,
          ((if b₁ then (-1 : ℤ) else 1) * (if b₂ then (-1 : ℤ) else 1)) •
            (f { (P 0).1, (if b₁ then (P 1).2 else (P 1).1), (if b₂ then (P 2).2 else (P 2).1) } -
             f { (P 0).2, (if b₁ then (P 1).2 else (P 1).1), (if b₂ then (P 2).2 else (P 2).1) })) =
      ∑ b₂ : Bool,
        ((if b₁ then (-1 : ℤ) else 1) * (if b₂ then (-1 : ℤ) else 1)) •
          (f { (P 1).1, (P 1).2, (if b₂ then (P 2).2 else (P 2).1) } +
           f { (P 2).1, (P 2).2, (if b₁ then (P 1).2 else (P 1).1) }) := by
    intro b₁
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [← smul_add]
    congr 1
    have hrel := h5 b₁ b₂
    dsimp only at hrel
    have hs1 : ({ (if b₁ then (P 1).1 else (P 1).2),
                  (if b₁ then (P 1).2 else (P 1).1),
                  (if b₂ then (P 2).2 else (P 2).1) } : Finset X) =
               { (P 1).1, (P 1).2, (if b₂ then (P 2).2 else (P 2).1) } := by
      cases b₁
      · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rfl
    have hs2 : ({ (if b₂ then (P 2).1 else (P 2).2),
                  (if b₁ then (P 1).2 else (P 1).1),
                  (if b₂ then (P 2).2 else (P 2).1) } : Finset X) =
               { (P 2).1, (P 2).2, (if b₁ then (P 1).2 else (P 1).1) } := by
      cases b₂
      · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hs1, hs2] at hrel
    have hchar : (2 : F) * f { (P 0).1, (if b₁ then (P 1).2 else (P 1).1),
        (if b₂ then (P 2).2 else (P 2).1) } =
      -f { (P 0).1, (if b₁ then (P 1).2 else (P 1).1), (if b₂ then (P 2).2 else (P 2).1) } := by
      rw [h2eq]; ring
    linear_combination -hrel + hchar
  simp_rw [hcombine]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
    neg_neg, one_smul, neg_one_smul]
  ring

private def applyPermMatching (τ : Equiv.Perm X) (P : Fin 3 → X × X) : Fin 3 → X × X :=
  fun i => (τ (P i).1, τ (P i).2)

omit [DecidableEq X] in
private lemma applyPermMatching_one (P : Fin 3 → X × X) :
    applyPermMatching (1 : Equiv.Perm X) P = P := by
  ext i <;> rfl

omit [DecidableEq X] in
private lemma isPresentedMatching_applyPerm (τ : Equiv.Perm X) {P : Fin 3 → X × X}
    (hP : IsPresentedMatching P) : IsPresentedMatching (applyPermMatching τ P) := by
  intro p₁ p₂ h
  apply hP
  apply τ.injective
  have h' : (if p₁.2 then τ (P p₁.1).2 else τ (P p₁.1).1) =
            (if p₂.2 then τ (P p₂.1).2 else τ (P p₂.1).1) := h
  cases hb₁ : p₁.2 <;> cases hb₂ : p₂.2 <;> simpa [hb₁, hb₂] using h'

private lemma matchingSupport_applyPerm (τ : Equiv.Perm X) (P : Fin 3 → X × X) :
    matchingSupport (applyPermMatching τ P) = (matchingSupport P).image τ := by
  ext x
  simp only [matchingSupport, applyPermMatching, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨if b then (P i).2 else (P i).1, ⟨(i, b), rfl⟩, ?_⟩
    cases b <;> rfl
  · rintro ⟨y, ⟨⟨i, b⟩, rfl⟩, rfl⟩
    refine ⟨(i, b), ?_⟩
    cases b <;> rfl

private lemma char3_matchingDiff_swap_mem_excluded [CharP F 3]
    {S : Finset X} (hScard : S.card = 7) (f : Finset X → F)
    (hf : ∀ A, A ⊆ S → A.card = 2 → ∑ C ∈ (S.powersetCard 3).filter (fun C => A ⊆ C), f C = 0)
    {P : Fin 3 → X × X} (hP : IsPresentedMatching P) (hPsub : matchingSupport P ⊆ S)
    {x q : X} (hxP : x ∈ matchingSupport P) (hqS : q ∈ S) (hqP : q ∉ matchingSupport P) :
    matchingDiff (applyPermMatching (Equiv.swap x q) P) f = -matchingDiff P f := by
  rcases Finset.mem_image.mp hxP with ⟨⟨i₀, b₀⟩, _, hxeq⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  let P₁ : Fin 3 → X × X := P ∘ σ
  have hP₁ : IsPresentedMatching P₁ := by
    intro p₁ p₂ h
    have h' : (σ p₁.1, p₁.2) = (σ p₂.1, p₂.2) := hP h
    rcases Prod.mk.inj h' with ⟨h1, h2⟩
    exact Prod.ext (σ.injective h1) h2
  have hP₁supp : matchingSupport P₁ = matchingSupport P := by
    ext z
    simp only [matchingSupport, P₁, Function.comp_apply, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.exists]
    constructor
    · rintro ⟨i, b, rfl⟩; exact ⟨σ i, b, rfl⟩
    · rintro ⟨i, b, rfl⟩; exact ⟨σ.symm i, b, by simp⟩
  let P₂ : Fin 3 → X × X :=
    if b₀ then P₁ else (fun i => if i = 0 then ((P₁ 0).2, (P₁ 0).1) else P₁ i)
  have hP₂ : IsPresentedMatching P₂ := by
    cases b₀
    · intro p₁ p₂ h
      let fflip : Fin 3 × Bool → Fin 3 × Bool :=
        fun p => if p.1 = 0 then (0, !p.2) else p
      have hfflip : Function.Injective fflip := by
        rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hab
        by_cases ha : i₁ = 0 <;> by_cases hb : i₂ = 0
        · simp only [fflip, ha, hb, ↓reduceIte, Prod.mk.injEq, Bool.not_inj_iff] at hab
          exact Prod.ext (ha.trans hb.symm) hab.2
        · simp only [fflip, ha, hb, ↓reduceIte, Prod.mk.injEq] at hab
          exact absurd hab.1.symm hb
        · simp only [fflip, ha, hb, ↓reduceIte, Prod.mk.injEq] at hab
          exact False.elim hab.1
        · simpa [fflip, ha, hb] using hab
      apply hfflip
      apply hP₁
      have hev : ∀ p : Fin 3 × Bool,
          (if p.2 then (P₂ p.1).2 else (P₂ p.1).1) =
          (if (fflip p).2 then (P₁ (fflip p).1).2 else (P₁ (fflip p).1).1) := by
        intro ⟨i, b⟩
        by_cases hi : i = 0
        · subst hi; cases b <;> rfl
        · simp [P₂, fflip, hi]
      exact (hev p₁).symm.trans (h.trans (hev p₂))
    · exact hP₁
  have hP₂supp : matchingSupport P₂ = matchingSupport P := by
    rw [← hP₁supp]
    cases b₀
    · ext z
      simp only [matchingSupport, P₂, Bool.false_eq_true, ↓reduceIte, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨i, b, rfl⟩
        by_cases hi : i = 0
        · subst hi; refine ⟨0, !b, ?_⟩; cases b <;> rfl
        · exact ⟨i, b, by simp [hi]⟩
      · rintro ⟨i, b, rfl⟩
        by_cases hi : i = 0
        · subst hi; refine ⟨0, !b, ?_⟩; cases b <;> rfl
        · exact ⟨i, b, by simp [hi]⟩
    · rfl
  have hP₂_02 : (P₂ 0).2 = x := by
    cases b₀
    · simp only [P₂, P₁, σ, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
        Equiv.swap_apply_left]
      simpa using hxeq
    · simp only [P₂, P₁, σ, ↓reduceIte, Function.comp_apply, Equiv.swap_apply_left]
      simpa using hxeq
  have hswapP₂ : applyPermMatching (Equiv.swap x q) P₂ =
      (fun i => if i = 0 then ((P₂ 0).1, q) else P₂ i) := by
    ext i
    · have hne1 : (P₂ i).1 ≠ x := by
        rw [← hP₂_02]
        intro h
        have := hP₂ (a₁ := (i, false)) (a₂ := (0, true)) h
        simp at this
      have hneq1 : (P₂ i).1 ≠ q := by
        intro h
        exact hqP (hP₂supp ▸ h ▸ (Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, rfl⟩))
      simp only [applyPermMatching, Equiv.swap_apply_of_ne_of_ne hne1 hneq1]
      split_ifs with hi
      · subst hi; rfl
      · rfl
    · by_cases hi : i = 0
      · subst hi
        simp [applyPermMatching, hP₂_02]
      · have hne2 : (P₂ i).2 ≠ x := by
          rw [← hP₂_02]
          intro h
          have := hP₂ (a₁ := (i, true)) (a₂ := (0, true)) h
          exact hi (congrArg Prod.fst this)
        have hneq2 : (P₂ i).2 ≠ q := by
          intro h
          exact hqP (hP₂supp ▸ h ▸ (Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, rfl⟩))
        simp [applyPermMatching, hi, Equiv.swap_apply_of_ne_of_ne hne2 hneq2]
  have hmain := char3_matchingDiff_swap_excluded hScard f hf hP₂ (hP₂supp ▸ hPsub) hqS
    (hP₂supp ▸ hqP)
  rw [← hswapP₂] at hmain
  have hrel : ∀ (τ : Equiv.Perm X),
      matchingDiff (applyPermMatching τ P₂) f =
        if b₀ then matchingDiff (applyPermMatching τ P) f
        else -matchingDiff (applyPermMatching τ P) f := by
    intro τ
    cases b₀
    · simp only [Bool.false_eq_true, ↓reduceIte, P₂]
      have hcomm : applyPermMatching τ (fun i => if i = 0 then ((P₁ 0).2, (P₁ 0).1) else P₁ i) =
          (fun i => if i = 0 then ((applyPermMatching τ P₁ 0).2, (applyPermMatching τ P₁ 0).1)
            else applyPermMatching τ P₁ i) := by
        ext i <;> by_cases hi : i = 0 <;> simp [applyPermMatching, hi]
      rw [hcomm, matchingDiff_flip_slot0]
      have hcomp : applyPermMatching τ P₁ = (applyPermMatching τ P) ∘ σ := rfl
      rw [hcomp, matchingDiff_perm_slots]
    · simp only [↓reduceIte, P₂]
      have hcomp : applyPermMatching τ P₁ = (applyPermMatching τ P) ∘ σ := rfl
      rw [hcomp, matchingDiff_perm_slots]
  have h1 := hrel (Equiv.swap x q)
  have h2 := hrel 1
  rw [applyPermMatching_one, applyPermMatching_one] at h2
  cases b₀
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    rw [h1, h2] at hmain
    exact neg_inj.mp hmain
  · simp only [↓reduceIte] at h1 h2
    rwa [h1, h2] at hmain

private lemma char3_matchingDiff_swap_any [CharP F 3]
    {S : Finset X} (hScard : S.card = 7) (f : Finset X → F)
    (hf : ∀ A, A ⊆ S → A.card = 2 → ∑ C ∈ (S.powersetCard 3).filter (fun C => A ⊆ C), f C = 0)
    {P : Fin 3 → X × X} (hP : IsPresentedMatching P) (hPsub : matchingSupport P ⊆ S)
    {x y : X} (hxS : x ∈ S) (hyS : y ∈ S) :
    matchingDiff (applyPermMatching (Equiv.swap x y) P) f = matchingDiff P f ∨
    matchingDiff (applyPermMatching (Equiv.swap x y) P) f = -matchingDiff P f := by
  by_cases hxy : x = y
  · subst hxy
    left
    rw [Equiv.swap_self]
    exact congrArg (fun Q => matchingDiff Q f) (applyPermMatching_one P)
  by_cases hxP : x ∈ matchingSupport P
  · by_cases hyP : y ∈ matchingSupport P
    · have hdiff_pos : 0 < (S \ matchingSupport P).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hScard, matchingSupport_card hP]
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hdiff_pos
      have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
      have hqP : q ∉ matchingSupport P := (Finset.mem_sdiff.mp hq).2
      have hxq : x ≠ q := fun h => hqP (h ▸ hxP)
      have hyq : y ≠ q := fun h => hqP (h ▸ hyP)
      have hyx : y ≠ x := Ne.symm hxy
      have hstep_comp : ∀ (σ₁ σ₂ : Equiv.Perm X) (Q : Fin 3 → X × X),
          applyPermMatching (σ₁ * σ₂) Q = applyPermMatching σ₁ (applyPermMatching σ₂ Q) := by
        intro σ₁ σ₂ Q; ext i <;> rfl
      have hdecomp : Equiv.swap x y = Equiv.swap q y * Equiv.swap y x * Equiv.swap x q := by
        ext z
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      right
      rw [hdecomp, hstep_comp, hstep_comp]
      set Q₁ := applyPermMatching (Equiv.swap x q) P
      set Q₂ := applyPermMatching (Equiv.swap y x) Q₁
      have hQ₁ : IsPresentedMatching Q₁ := isPresentedMatching_applyPerm _ hP
      have hQ₁sub : matchingSupport Q₁ ⊆ S := by
        rw [matchingSupport_applyPerm]
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        by_cases hwx : w = x
        · subst hwx; simpa using hqS
        · by_cases hwq : w = q
          · exact absurd (hwq ▸ hw) hqP
          · rw [Equiv.swap_apply_of_ne_of_ne hwx hwq]; exact hPsub hw
      have hyQ₁ : y ∈ matchingSupport Q₁ := by
        rw [matchingSupport_applyPerm]
        exact Finset.mem_image.mpr ⟨y, hyP, Equiv.swap_apply_of_ne_of_ne hyx hyq⟩
      have hxQ₁ : x ∉ matchingSupport Q₁ := by
        rw [matchingSupport_applyPerm]
        intro hx'
        rcases Finset.mem_image.mp hx' with ⟨w, hw, hweq⟩
        have : w = q := by
          have := congrArg (Equiv.swap x q) hweq; simpa using this
        exact hqP (this ▸ hw)
      have hqQ₁ : q ∈ matchingSupport Q₁ := by
        rw [matchingSupport_applyPerm]
        exact Finset.mem_image.mpr ⟨x, hxP, Equiv.swap_apply_left x q⟩
      have hQ₂ : IsPresentedMatching Q₂ := isPresentedMatching_applyPerm _ hQ₁
      have hQ₂sub : matchingSupport Q₂ ⊆ S := by
        rw [matchingSupport_applyPerm]
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        by_cases hwy : w = y
        · subst hwy; simpa using hxS
        · by_cases hwx : w = x
          · exact absurd (hwx ▸ hw) hxQ₁
          · rw [Equiv.swap_apply_of_ne_of_ne hwy hwx]; exact hQ₁sub hw
      have hqQ₂ : q ∈ matchingSupport Q₂ := by
        rw [matchingSupport_applyPerm]
        exact Finset.mem_image.mpr ⟨q, hqQ₁, Equiv.swap_apply_of_ne_of_ne hyq.symm hxq.symm⟩
      have hyQ₂ : y ∉ matchingSupport Q₂ := by
        rw [matchingSupport_applyPerm]
        intro hy'
        rcases Finset.mem_image.mp hy' with ⟨w, hw, hweq⟩
        have : w = x := by
          have := congrArg (Equiv.swap y x) hweq; simpa using this
        exact hxQ₁ (this ▸ hw)
      rw [char3_matchingDiff_swap_mem_excluded hScard f hf hQ₂ hQ₂sub hqQ₂ hyS hyQ₂,
          char3_matchingDiff_swap_mem_excluded hScard f hf hQ₁ hQ₁sub hyQ₁ hxS hxQ₁,
          char3_matchingDiff_swap_mem_excluded hScard f hf hP hPsub hxP hqS hqP]
      ring
    · right
      exact char3_matchingDiff_swap_mem_excluded hScard f hf hP hPsub hxP hyS hyP
  · by_cases hyP : y ∈ matchingSupport P
    · right
      rw [Equiv.swap_comm]
      exact char3_matchingDiff_swap_mem_excluded hScard f hf hP hPsub hyP hxS hxP
    · have hdiff_card : (S \ matchingSupport P).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hScard, matchingSupport_card hP]
      rcases Finset.card_eq_one.mp hdiff_card with ⟨q, hq⟩
      have hx' : x = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_sdiff.mpr ⟨hxS, hxP⟩)
      have hy' : y = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_sdiff.mpr ⟨hyS, hyP⟩)
      exact absurd (hx'.trans hy'.symm) hxy

/-- **Theorem 55.1a (All 105 `3`-Matchings on a `7`-Set Agree up to Sign in Characteristic `3`)**:
    In `CharP F 3`, if `f : Finset X → F` has zero `2`-subset sums on a `7`-set `S`, then any two
    presented `3`-matchings `P, Q` supported in `S` satisfy `matchingDiff Q f = ± matchingDiff P f`. -/
theorem char3_matchingDiff_eq_pm_of_zero_pairSum [CharP F 3]
    {S : Finset X} (hScard : S.card = 7) (f : Finset X → F)
    (hf : ∀ A, A ⊆ S → A.card = 2 → ∑ C ∈ (S.powersetCard 3).filter (fun C => A ⊆ C), f C = 0)
    {P Q : Fin 3 → X × X} (hP : IsPresentedMatching P) (hPsub : matchingSupport P ⊆ S)
    (hQ : IsPresentedMatching Q) (hQsub : matchingSupport Q ⊆ S) :
    matchingDiff Q f = matchingDiff P f ∨ matchingDiff Q f = -matchingDiff P f := by
  have hdiffP : (S \ matchingSupport P).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hScard, matchingSupport_card hP]
  have hdiffQ : (S \ matchingSupport Q).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQsub, hScard, matchingSupport_card hQ]
  rcases Finset.card_eq_one.mp hdiffP with ⟨qP, hqP_eq⟩
  rcases Finset.card_eq_one.mp hdiffQ with ⟨qQ, hqQ_eq⟩
  have hqP_mem : qP ∈ S \ matchingSupport P := hqP_eq ▸ Finset.mem_singleton_self qP
  have hqQ_mem : qQ ∈ S \ matchingSupport Q := hqQ_eq ▸ Finset.mem_singleton_self qQ
  let fP : (Fin 3 × Bool) ⊕ Unit → S := fun u =>
    match u with
    | Sum.inl p => ⟨if p.2 then (P p.1).2 else (P p.1).1,
        hPsub (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)⟩
    | Sum.inr () => ⟨qP, (Finset.mem_sdiff.mp hqP_mem).1⟩
  let fQ : (Fin 3 × Bool) ⊕ Unit → S := fun u =>
    match u with
    | Sum.inl p => ⟨if p.2 then (Q p.1).2 else (Q p.1).1,
        hQsub (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)⟩
    | Sum.inr () => ⟨qQ, (Finset.mem_sdiff.mp hqQ_mem).1⟩
  have hfP_inj : Function.Injective fP := by
    rintro (p₁ | ⟨⟩) (p₂ | ⟨⟩) h
    · exact congrArg Sum.inl (hP (congrArg Subtype.val h))
    · exfalso
      have h1 : (if p₁.2 then (P p₁.1).2 else (P p₁.1).1) = qP := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp hqP_mem).2 (h1 ▸ Finset.mem_image.mpr ⟨p₁, Finset.mem_univ _, rfl⟩)
    · exfalso
      have h1 : qP = (if p₂.2 then (P p₂.1).2 else (P p₂.1).1) := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp hqP_mem).2 (h1.symm ▸ Finset.mem_image.mpr ⟨p₂, Finset.mem_univ _, rfl⟩)
    · rfl
  have hfQ_inj : Function.Injective fQ := by
    rintro (p₁ | ⟨⟩) (p₂ | ⟨⟩) h
    · exact congrArg Sum.inl (hQ (congrArg Subtype.val h))
    · exfalso
      have h1 : (if p₁.2 then (Q p₁.1).2 else (Q p₁.1).1) = qQ := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp hqQ_mem).2 (h1 ▸ Finset.mem_image.mpr ⟨p₁, Finset.mem_univ _, rfl⟩)
    · exfalso
      have h1 : qQ = (if p₂.2 then (Q p₂.1).2 else (Q p₂.1).1) := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp hqQ_mem).2 (h1.symm ▸ Finset.mem_image.mpr ⟨p₂, Finset.mem_univ _, rfl⟩)
    · rfl
  have hcard_dom : Fintype.card ((Fin 3 × Bool) ⊕ Unit) = Fintype.card S := by
    simp [Fintype.card_coe, hScard]
  let eP : ((Fin 3 × Bool) ⊕ Unit) ≃ S := Equiv.ofBijective fP ((Fintype.bijective_iff_injective_and_card fP).mpr ⟨hfP_inj, hcard_dom⟩)
  let eQ : ((Fin 3 × Bool) ⊕ Unit) ≃ S := Equiv.ofBijective fQ ((Fintype.bijective_iff_injective_and_card fQ).mpr ⟨hfQ_inj, hcard_dom⟩)
  let σ : Equiv.Perm S := eP.symm.trans eQ
  let liftPerm : Equiv.Perm S → Equiv.Perm X := Equiv.Perm.ofSubtype
  have hlift_apply : ∀ (τ : Equiv.Perm S) (x : X) (hx : x ∈ S),
      liftPerm τ x = (τ ⟨x, hx⟩).val := fun τ x hx =>
    Equiv.Perm.ofSubtype_apply_of_mem τ hx
  have hlift_swap : ∀ (a b : S), liftPerm (Equiv.swap a b) = Equiv.swap a.val b.val := by
    intro a b
    ext z
    by_cases hz : z ∈ S
    · rw [hlift_apply (Equiv.swap a b) z hz]
      by_cases hza : z = a.val
      · have : (⟨z, hz⟩ : S) = a := Subtype.ext hza
        rw [this, Equiv.swap_apply_left, hza, Equiv.swap_apply_left]
      · by_cases hzb : z = b.val
        · have : (⟨z, hz⟩ : S) = b := Subtype.ext hzb
          rw [this, Equiv.swap_apply_right, hzb, Equiv.swap_apply_right]
        · have hne_a : (⟨z, hz⟩ : S) ≠ a := fun h => hza (congrArg Subtype.val h)
          have hne_b : (⟨z, hz⟩ : S) ≠ b := fun h => hzb (congrArg Subtype.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, Equiv.swap_apply_of_ne_of_ne hza hzb]
    · have hza : z ≠ a.val := fun h => hz (h ▸ a.property)
      have hzb : z ≠ b.val := fun h => hz (h ▸ b.property)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hz, Equiv.swap_apply_of_ne_of_ne hza hzb]
  have hQeq : applyPermMatching (liftPerm σ) P = Q := by
    ext i
    · have hmem1 : (P i).1 ∈ S := hPsub (Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, rfl⟩)
      rw [applyPermMatching, hlift_apply σ (P i).1 hmem1]
      have : (⟨(P i).1, hmem1⟩ : S) = eP (Sum.inl (i, false)) := rfl
      rw [this]
      simp [σ, eQ, fQ]
    · have hmem2 : (P i).2 ∈ S := hPsub (Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, rfl⟩)
      rw [applyPermMatching, hlift_apply σ (P i).2 hmem2]
      have : (⟨(P i).2, hmem2⟩ : S) = eP (Sum.inl (i, true)) := rfl
      rw [this]
      simp [σ, eQ, fQ]
  rw [← hQeq]
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    left
    have h1 : liftPerm 1 = 1 := map_one Equiv.Perm.ofSubtype
    rw [h1, applyPermMatching_one]
  | swap_mul τ a b hab ih =>
    have hmul : applyPermMatching (liftPerm (Equiv.swap a b * τ)) P =
        applyPermMatching (Equiv.swap a.val b.val) (applyPermMatching (liftPerm τ) P) := by
      have hm : liftPerm (Equiv.swap a b * τ) = Equiv.swap a.val b.val * liftPerm τ := by
        rw [show liftPerm (Equiv.swap a b * τ) = liftPerm (Equiv.swap a b) * liftPerm τ from
          map_mul Equiv.Perm.ofSubtype (Equiv.swap a b) τ, hlift_swap]
      rw [hm]
      ext i <;> rfl
    rw [hmul]
    set R := applyPermMatching (liftPerm τ) P
    have hR : IsPresentedMatching R := isPresentedMatching_applyPerm _ hP
    have hRsub : matchingSupport R ⊆ S := by
      rw [matchingSupport_applyPerm]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rw [hlift_apply τ w (hPsub hw)]
      exact (τ ⟨w, hPsub hw⟩).property
    rcases char3_matchingDiff_swap_any hScard f hf hR hRsub a.property b.property with h1 | h1
    · rw [h1]; exact ih
    · rw [h1]
      rcases ih with h2 | h2
      · right; rw [h2]
      · left; rw [h2, neg_neg]

/-- **Theorem 55.1b (Char-3 `D_3^{(1)}` 840 → 8 Collapse on `8`-Arcs in `ℙ^3`)**:
    In `CharP F 3`, on any `8`-subset `Y ⊂ ℙ^3`, if `z ∈ StarTensorSystem 1 Y α z` and for each
    `u ∈ Y` there exists ONE presented `3`-matching `P_u` in `Y.erase u` with
    `matchingDiff P_u (fun C => z C * α C (v u)) = 0`, then
    `matchingDiff P (fun C => z C * α C (v u)) = 0` holds for ALL `u ∈ Y` and ALL presented
    `3`-matchings `P` in `Y.erase u`. -/
theorem char3_S1_D31_collapse_to_eight_scalars {F : Type*} [Field F] {X : Type*} [LinearOrder X] [CharP F 3]
    {Y : Finset X} (hYcard : Y.card = 8) {v : X → (Fin 4 → F)}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (z : Finset X → F) (hS1 : StarTensorSystem 1 Y α z)
    (h8 : ∀ u ∈ Y, ∃ P : Fin 3 → X × X, IsPresentedMatching P ∧
      matchingSupport P ⊆ Y.erase u ∧
      matchingDiff P (fun C => z C * α C (v u)) = 0) :
    ∀ u ∈ Y, ∀ P : Fin 3 → X × X, IsPresentedMatching P →
      matchingSupport P ⊆ Y.erase u →
      matchingDiff P (fun C => z C * α C (v u)) = 0 := by
  intro u hu P hP hPsub
  rcases h8 u hu with ⟨P₀, hP₀, hP₀sub, hP₀zero⟩
  have hScard : (Y.erase u).card = 7 := by rw [Finset.card_erase_of_mem hu, hYcard]
  have hf : ∀ A, A ⊆ Y.erase u → A.card = 2 →
      ∑ C ∈ ((Y.erase u).powersetCard 3).filter (fun C => A ⊆ C),
        z C * α C (v u) = 0 := by
    intro A hAsub hAcard
    have hAY : A ⊆ Y := hAsub.trans (Finset.erase_subset u Y)
    have hS1A := hS1 A hAY hAcard (fun _ => v u)
    simp only [Fin.prod_univ_one] at hS1A
    have hbij : ∑ C ∈ ((Y.erase u).powersetCard 3).filter (fun C => A ⊆ C),
          z C * α C (v u) =
        ∑ w ∈ (Y.erase u) \ A, z (insert w A) * α (insert w A) (v u) := by
      symm
      refine Finset.sum_bij (fun w _ => insert w A) ?_ ?_ ?_ ?_
      · intro w hw
        have hwY : w ∈ Y.erase u := (Finset.mem_sdiff.mp hw).1
        have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.insert_subset hwY hAsub, by rw [Finset.card_insert_of_notMem hwA, hAcard]⟩,
          Finset.subset_insert w A⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw₁A : w₁ ∉ A := (Finset.mem_sdiff.mp hw₁).2
        have : w₁ ∈ insert w₂ A := heq ▸ Finset.mem_insert_self w₁ A
        exact (Finset.mem_insert.mp this).resolve_right hw₁A
      · intro C hC
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hC
        rcases hC with ⟨⟨hCS, hCcard⟩, hAC⟩
        have hdc : (C \ A).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAC, hCcard, hAcard]
        rcases Finset.card_eq_one.mp hdc with ⟨w, hw⟩
        have hwCA : w ∈ C \ A := hw ▸ Finset.mem_singleton_self w
        refine ⟨w, Finset.mem_sdiff.mpr ⟨hCS (Finset.mem_sdiff.mp hwCA).1,
          (Finset.mem_sdiff.mp hwCA).2⟩, ?_⟩
        ext x
        by_cases hx : x ∈ A
        · simp [hx, hAC hx]
        · have : x ∈ C \ A ↔ x = w := by rw [hw, Finset.mem_singleton]
          simpa [Finset.mem_sdiff, hx] using this.symm
      · intro _ _; rfl
    rw [hbij]
    have huA : u ∉ A := fun h => (Finset.mem_erase.mp (hAsub h)).1 rfl
    have hsplit : Y \ A = insert u ((Y.erase u) \ A) := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [hu, huA]
      · simp [hwu]
    have hu_notmem : u ∉ (Y.erase u) \ A := by simp
    rw [hsplit, Finset.sum_insert hu_notmem] at hS1A
    have hvan : α (insert u A) (v u) = 0 :=
      hα_van (insert u A) (Finset.insert_subset hu hAY)
        (by rw [Finset.card_insert_of_notMem huA, hAcard]) u (Finset.mem_insert_self u A)
    rw [hvan, mul_zero, zero_add] at hS1A
    exact hS1A
  rcases char3_matchingDiff_eq_pm_of_zero_pairSum hScard _ hf hP₀ hP₀sub hP hPsub with h | h
  · rw [h, hP₀zero]
  · rw [h, hP₀zero, neg_zero]

end Theorem55_1

/-! ## Section 2: Characteristic-Free `ℙ^2` `7`-Arc `S_2` Rigidity (Theorem 55.2)

We prove that over any field `F` with `(2 : F) ≠ 0`, on any `7`-arc `P ⊂ ℙ^2(F)` whose
Veronese-`2` span has full rank `6` (i.e., `P` does not lie on a conic), the `S_2` star-tensor
kernel on `P` (with canonical `cofForm` hyperplanes) is `1`-dimensional, spanned by
`{y₁, y₂} ↦ c(y₁) * c(y₂)` where `c` is the unique (up to scalar) Veronese-`2` linear dependence
on `P`. -/

section

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- The `6`-coordinate Veronese-`2` vector `(x², y², z², xy, xz, yz)` of a vector in `F³`. -/
def ver2VecP2 (u : Fin 3 → F) : Fin 6 → F :=
  ![u 0 * u 0, u 1 * u 1, u 2 * u 2, u 0 * u 1, u 0 * u 2, u 1 * u 2]

/-- The `6 × 6` Veronese-`2` matrix whose columns are `ver2VecP2 (pts j)` for `j : Fin 6`. -/
def ver2MatP2 (pts : Fin 6 → (Fin 3 → F)) : Matrix (Fin 6) (Fin 6) F :=
  fun i j => ver2VecP2 (pts j) i

/-- The `5 × 5` elimination matrix `M` governing the `7`-arc `S_2` system in simplex coordinates
    when `x 5 6 = 0`. -/
def simplexM5 (a b c d e f : F) : Matrix (Fin 5) (Fin 5) F :=
  ![ ![(a - 1) * (b - 1), (c - 1) * (d - 1), (e - 1) * (f - 1),
       (a - c) * (b - d), (a - e) * (b - f)],
     ![(a - 1) * (a - b), (c - 1) * (c - d), (e - 1) * (e - f),
       (a - c) * (a * d - b * c), (a - e) * (a * f - b * e)],
     ![-(a - b) * (b - 1), -(c - d) * (d - 1), -(e - f) * (f - 1),
       -(b - d) * (a * d - b * c), -(b - f) * (a * f - b * e)],
     ![d * f * (a - 1) * (a - b ^ 2), b * f * (c - 1) * (c - d ^ 2),
       b * d * (e - 1) * (e - f ^ 2), f * (a - c) * (a * d ^ 2 - b ^ 2 * c),
       d * (a - e) * (a * f ^ 2 - b ^ 2 * e)],
     ![-(a - b) * (a * b - 1), -(c - d) * (c * d - 1), -(e - f) * (e * f - 1),
       -(a * d - b * c) * (a * b - c * d), -(a * f - b * e) * (a * b - e * f)] ]

/-- Reduced `4 × 4` Veronese-`2` minor `d_0` (omitting `(1,0,0)`). -/
def ver2Minor0 (a b c d e f : F) : F :=
  (Matrix.of ![![1, 1, 1, 1],
               ![1, a, c, e],
               ![1, b, d, f],
               ![1, a * b, c * d, e * f]] : Matrix (Fin 4) (Fin 4) F).det

/-- Reduced `4 × 4` Veronese-`2` minor `d_2` (omitting `(0,0,1)`). -/
def ver2Minor2 (a b c d e f : F) : F :=
  (Matrix.of ![![1, b * b, d * d, f * f],
               ![1, a, c, e],
               ![1, b, d, f],
               ![1, a * b, c * d, e * f]] : Matrix (Fin 4) (Fin 4) F).det

/-- Reduced `3 × 3` Veronese-`2` minor `d_5` (omitting `(1,c,d)`). -/
def ver2Minor5 (a b e f : F) : F :=
  (Matrix.of ![![1, a, e],
               ![1, b, f],
               ![1, a * b, e * f]] : Matrix (Fin 3) (Fin 3) F).det

/-- Reduced `3 × 3` Veronese-`2` minor `d_6` (omitting `(1,e,f)`). -/
def ver2Minor6 (a b c d : F) : F :=
  (Matrix.of ![![1, a, c],
               ![1, b, d],
               ![1, a * b, c * d]] : Matrix (Fin 3) (Fin 3) F).det

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) F) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private lemma det_fin5_block_zero (B : Matrix (Fin 5) (Fin 5) F)
    (h10 : B 1 0 = 0) (h20 : B 2 0 = 0) (h30 : B 3 0 = 0) (h40 : B 4 0 = 0)
    (h23 : B 2 3 = 0) (h24 : B 2 4 = 0) (h33 : B 3 3 = 0) (h34 : B 3 4 = 0) :
    B.det = B 0 0 * (B 2 1 * B 3 2 - B 2 2 * B 3 1) * (B 1 3 * B 4 4 - B 1 4 * B 4 3) := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, pow_zero, one_mul, h10, h20, h30, h40,
    zero_mul, mul_zero, add_zero]
  rw [det_fin_four]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 4).succ = (3 : Fin 5) from rfl,
    show (3 : Fin 4).succ = (4 : Fin 5) from rfl, h23, h24, h33, h34]
  ring

private lemma mul3_fin5_apply (A M C : Matrix (Fin 5) (Fin 5) F) (i j : Fin 5) :
    (A * M * C) i j = ∑ k : Fin 5, (∑ l : Fin 5, A i l * M l k) * C k j := by
  simp only [Matrix.mul_apply]

/-- **Exact `5 × 5` Veronese-Minor Determinant Identity (Characteristic-Free)**:
    Over any field `F`, whenever `(a - 1) * (b - 1) * (d - c) * (f - e) ≠ 0`,
      `det(simplexM5 a b c d e f) = d_0 * d_2 * d_5 * d_6`,
    where `d_0, d_2, d_5, d_6` are the four `6 × 6` Veronese-`2` minors obtained by omitting
    points `0, 2, 5, 6` respectively. -/
theorem simplex_M5_det_eq_prod_ver2_minors (a b c d e f : F)
    (hden : (a - 1) * (b - 1) * (d - c) * (f - e) ≠ 0) :
    (simplexM5 a b c d e f).det =
      ver2Minor0 a b c d e f * ver2Minor2 a b c d e f *
      ver2Minor5 a b e f * ver2Minor6 a b c d := by
  let L : Matrix (Fin 5) (Fin 5) F :=
    ![ ![1, 0, 0, 0, 0],
       ![a - b, -(b - 1), 0, 0, 0],
       ![0, b - 1, a - 1, 0, 0],
       ![0, b, -1, 0, 1],
       ![d * f * b, -d * f, 0, 1, 0] ]
  let Rc : Matrix (Fin 5) (Fin 5) F :=
    ![ ![1, 0, 0, 0, 0],
       ![0, 1, 0, -(a * d - b * c), 0],
       ![0, 0, 1, 0, -(a * f - b * e)],
       ![0, 0, 0, d - c, 0],
       ![0, 0, 0, 0, f - e] ]
  have hLdet : L.det = (a - 1) * (b - 1) := by
    have hL4 : L.submatrix Fin.succ (0 : Fin 5).succAbove =
        Matrix.of ![![-(b - 1), 0, 0, 0], ![b - 1, a - 1, 0, 0], ![b, -1, 0, 1], ![-d * f, 0, 1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_five, Fin.val_zero, pow_zero, one_mul,
      show L 0 0 = 1 from rfl, show L 0 1 = 0 from rfl, show L 0 2 = 0 from rfl,
      show L 0 3 = 0 from rfl, show L 0 4 = 0 from rfl, zero_mul, mul_zero, add_zero]
    rw [hL4, det_fin_four]
    simp
    ring
  have hRdet : Rc.det = (d - c) * (f - e) := by
    have hR4 : Rc.submatrix Fin.succ (0 : Fin 5).succAbove =
        Matrix.of ![![1, 0, -(a * d - b * c), 0], ![0, 1, 0, -(a * f - b * e)],
                    ![0, 0, d - c, 0], ![0, 0, 0, f - e]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_five, Fin.val_zero, pow_zero, one_mul,
      show Rc 0 0 = 1 from rfl, show Rc 0 1 = 0 from rfl, show Rc 0 2 = 0 from rfl,
      show Rc 0 3 = 0 from rfl, show Rc 0 4 = 0 from rfl, zero_mul, mul_zero, add_zero]
    rw [hR4, det_fin_four]
    simp
  set B : Matrix (Fin 5) (Fin 5) F := L * simplexM5 a b c d e f * Rc
  have hB00 : B 0 0 = (a - 1) * (b - 1) := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
  have hB10 : B 1 0 = 0 := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB20 : B 2 0 = 0 := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB30 : B 3 0 = 0 := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB40 : B 4 0 = 0 := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB23 : B 2 3 = 0 := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB24 : B 2 4 = 0 := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB33 : B 3 3 = 0 := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB34 : B 3 4 = 0 := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB21 : B 2 1 = -(c - d) * (a * d - a - b * c + b + c - d) := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB22 : B 2 2 = -(e - f) * (a * f - a - b * e + b + e - f) := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB31 : B 3 1 = (b - d) * (c - 1) * (c - d) := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB32 : B 3 2 = (b - f) * (e - 1) * (e - f) := by
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hd5 : ver2Minor5 a b e f = a * b * e - a * b * f - a * e * f + a * f + b * e * f - b * e := by
    unfold ver2Minor5
    rw [Matrix.det_fin_three]
    simp
    ring
  have hd6 : ver2Minor6 a b c d = a * b * c - a * b * d - a * c * d + a * d + b * c * d - b * c := by
    unfold ver2Minor6
    rw [Matrix.det_fin_three]
    simp
    ring
  have hB13 : B 1 3 = (a * d - a - b * c + b + c - d) * ver2Minor6 a b c d := by
    rw [hd6]
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB14 : B 1 4 = (a * f - a - b * e + b + e - f) * ver2Minor5 a b e f := by
    rw [hd5]
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB43 : B 4 3 = f * (b - d) * (c - d) * ver2Minor6 a b c d := by
    rw [hd6]
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hB44 : B 4 4 = d * (b - f) * (e - f) * ver2Minor5 a b e f := by
    rw [hd5]
    dsimp only [B]
    rw [mul3_fin5_apply]
    simp [Fin.sum_univ_five, L, Rc, simplexM5]
    ring
  have hdetA : B 2 1 * B 3 2 - B 2 2 * B 3 1 = (d - c) * (f - e) * ver2Minor0 a b c d e f := by
    rw [hB21, hB22, hB31, hB32]
    unfold ver2Minor0
    rw [det_fin_four]
    simp
    ring
  have hdetB : B 1 3 * B 4 4 - B 1 4 * B 4 3 =
      ver2Minor5 a b e f * ver2Minor6 a b c d * ver2Minor2 a b c d e f := by
    rw [hB13, hB14, hB43, hB44]
    have hcore :
        (a * d - a - b * c + b + c - d) * (d * (b - f) * (e - f)) -
        (a * f - a - b * e + b + e - f) * (f * (b - d) * (c - d)) =
        ver2Minor2 a b c d e f := by
      unfold ver2Minor2
      rw [det_fin_four]
      simp
      ring
    rw [← hcore]
    ring
  have hBdet : B.det =
      (a - 1) * (b - 1) * (d - c) * (f - e) *
      (ver2Minor0 a b c d e f * ver2Minor2 a b c d e f *
       ver2Minor5 a b e f * ver2Minor6 a b c d) := by
    rw [det_fin5_block_zero B hB10 hB20 hB30 hB40 hB23 hB24 hB33 hB34, hB00, hdetA, hdetB]
    ring
  have hmul : (a - 1) * (b - 1) * (d - c) * (f - e) * (simplexM5 a b c d e f).det =
      (a - 1) * (b - 1) * (d - c) * (f - e) *
      (ver2Minor0 a b c d e f * ver2Minor2 a b c d e f *
       ver2Minor5 a b e f * ver2Minor6 a b c d) := by
    calc (a - 1) * (b - 1) * (d - c) * (f - e) * (simplexM5 a b c d e f).det
        = L.det * (simplexM5 a b c d e f).det * Rc.det := by rw [hLdet, hRdet]; ring
      _ = B.det := by simp only [B, Matrix.det_mul]
      _ = _ := hBdet
  exact mul_left_cancel₀ hden hmul

private lemma ver2MatP2_drop0_det (a b c d e f : F) :
    (ver2MatP2 ![![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c, d], ![1, e, f]]).det =
      ver2Minor0 a b c d e f := by
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_six, ver2MatP2, ver2VecP2]
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_five, ver2MatP2, ver2VecP2, Fin.succAbove, Fin.lt_def]
  unfold ver2Minor0
  apply congrArg (Matrix.det : Matrix (Fin 4) (Fin 4) F → F)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ver2MatP2, ver2VecP2, Fin.succAbove, Fin.lt_def]

private lemma ver2MatP2_drop2_det (a b c d e f : F) :
    (ver2MatP2 ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1], ![1, a, b], ![1, c, d], ![1, e, f]]).det =
      ver2Minor2 a b c d e f := by
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_six, ver2MatP2, ver2VecP2]
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_five, ver2MatP2, ver2VecP2]
  unfold ver2Minor2
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ver2MatP2, ver2VecP2]

private lemma ver2MatP2_drop5_det (a b e f : F) :
    (ver2MatP2 ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, e, f]]).det =
      ver2Minor5 a b e f := by
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_six, ver2MatP2, ver2VecP2]
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_five, ver2MatP2, ver2VecP2]
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_four, ver2MatP2, ver2VecP2]
  unfold ver2Minor5
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ver2MatP2, ver2VecP2]

private lemma ver2MatP2_drop6_det (a b c d : F) :
    (ver2MatP2 ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c, d]]).det =
      ver2Minor6 a b c d :=
  ver2MatP2_drop5_det a b c d

/-- **Simplex `7`-Arc `S_2` Vanishing Lemma**:
    For `7` simplex-normalized points in `ℙ^2(F)` (`(2 : F) ≠ 0`) with nonzero coordinates
    `a, b, c, d, e, f`, `(a - 1)*(b - 1)*(d - c)*(f - e) ≠ 0`, and all four Veronese-`2` minors
    `d_0, d_2, d_5, d_6 ≠ 0`, any symmetric solution `x` to the `S_2` star-tensor system with
    `x 5 6 = 0` must vanish identically (`x i j = 0` for all `i ≠ j`). -/
theorem simplex_S2_P2_seven_vanish_of_one_zero (h2 : (2 : F) ≠ 0)
    (a b c d e f : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hden : (a - 1) * (b - 1) * (d - c) * (f - e) ≠ 0)
    (hd0 : ver2Minor0 a b c d e f ≠ 0) (hd2 : ver2Minor2 a b c d e f ≠ 0)
    (hd5 : ver2Minor5 a b e f ≠ 0) (hd6 : ver2Minor6 a b c d ≠ 0)
    (x : Fin 7 → Fin 7 → F) (hsym : ∀ i j, x i j = x j i) (hx56 : x 5 6 = 0)
    (hS2 : ∀ i : Fin 7, ∀ u v : Fin 3,
      let pts : Fin 7 → (Fin 3 → F) := ![
        ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c, d], ![1, e, f]]
      ∑ j ∈ (univ : Finset (Fin 7)).erase i,
        x i j * cofForm (pts i) (pts j) (Pi.single u 1) *
          cofForm (pts i) (pts j) (Pi.single v 1) = 0) :
    ∀ i j : Fin 7, i ≠ j → x i j = 0 := by
  have h_eval : ∀ (i : Fin 7) (u v : Fin 3),
      let pts : Fin 7 → (Fin 3 → F) := ![
        ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c, d], ![1, e, f]]
      ∑ j ∈ (univ : Finset (Fin 7)).erase i,
        x i j * cofForm (pts i) (pts j) (Pi.single u 1) *
          cofForm (pts i) (pts j) (Pi.single v 1) = 0 := hS2
  have hx65 : x 6 5 = 0 := by rw [hsym 6 5, hx56]
  -- Extract the 19 equations needed for the exact elimination
  have h0_12 : -x 0 3 - a * b * x 0 4 - c * d * x 0 5 - e * f * x 0 6 = 0 := by
    have h := h_eval 0 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm] at h
    linear_combination h
  have h1_02 : -x 1 3 - b * x 1 4 - d * x 1 5 - f * x 1 6 = 0 := by
    have h := h_eval 1 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm] at h
    linear_combination h
  have h2_01 : -x 2 3 - a * x 2 4 - c * x 2 5 - e * x 2 6 = 0 := by
    have h := h_eval 2 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm] at h
    linear_combination h
  have h0_22 : x 0 1 + x 0 3 + a ^ 2 * x 0 4 + c ^ 2 * x 0 5 + e ^ 2 * x 0 6 = 0 := by
    have h := h_eval 0 2 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm] at h
    linear_combination h
  have h0_11 : x 0 2 + x 0 3 + b ^ 2 * x 0 4 + d ^ 2 * x 0 5 + f ^ 2 * x 0 6 = 0 := by
    have h := h_eval 0 1 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm] at h
    linear_combination h
  have h1_22 : x 0 1 + x 1 3 + x 1 4 + x 1 5 + x 1 6 = 0 := by
    have h := h_eval 1 2 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm, hsym 1 0] at h
    linear_combination h
  have h1_00 : x 1 2 + x 1 3 + b ^ 2 * x 1 4 + d ^ 2 * x 1 5 + f ^ 2 * x 1 6 = 0 := by
    have h := h_eval 1 0 0
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm, hsym 1 0] at h
    linear_combination h
  have h2_00 : x 1 2 + x 2 3 + a ^ 2 * x 2 4 + c ^ 2 * x 2 5 + e ^ 2 * x 2 6 = 0 := by
    have h := h_eval 2 0 0
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm, hsym 2 0, hsym 2 1] at h
    linear_combination h
  have h3_12 : -x 0 3 + (-a * b + a + b - 1) * x 3 4 + (-c * d + c + d - 1) * x 3 5 +
      (-e * f + e + f - 1) * x 3 6 = 0 := by
    have h := h_eval 3 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm, hsym 3 0, hsym 3 1, hsym 3 2] at h
    linear_combination h
  have h3_02 : -x 1 3 + (-a ^ 2 + a * b + a - b) * x 3 4 + (-c ^ 2 + c * d + c - d) * x 3 5 +
      (-e ^ 2 + e * f + e - f) * x 3 6 = 0 := by
    have h := h_eval 3 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm, hsym 3 0, hsym 3 1, hsym 3 2] at h
    linear_combination h
  have h3_01 : -x 2 3 + (a * b - a - b ^ 2 + b) * x 3 4 + (c * d - c - d ^ 2 + d) * x 3 5 +
      (e * f - e - f ^ 2 + f) * x 3 6 = 0 := by
    have h := h_eval 3 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm, hsym 3 0, hsym 3 1, hsym 3 2] at h
    linear_combination h
  have h4_12 : -a * b * x 0 4 + (-a * b + a + b - 1) * x 3 4 +
      (-a * b + a * d + b * c - c * d) * x 4 5 + (-a * b + a * f + b * e - e * f) * x 4 6 = 0 := by
    have h := h_eval 4 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3] at h
    linear_combination h
  have h4_02 : -b * x 1 4 + (-a ^ 2 + a * b + a - b) * x 3 4 +
      (-a ^ 2 * d + a * b * c + a * c * d - b * c ^ 2) * x 4 5 +
      (-a ^ 2 * f + a * b * e + a * e * f - b * e ^ 2) * x 4 6 = 0 := by
    have h := h_eval 4 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3] at h
    linear_combination h
  have h4_01 : -a * x 2 4 + (a * b - a - b ^ 2 + b) * x 3 4 +
      (a * b * d - a * d ^ 2 - b ^ 2 * c + b * c * d) * x 4 5 +
      (a * b * f - a * f ^ 2 - b ^ 2 * e + b * e * f) * x 4 6 = 0 := by
    have h := h_eval 4 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3] at h
    linear_combination h
  have h5_12 : -c * d * x 0 5 + (-c * d + c + d - 1) * x 3 5 +
      (-a * b + a * d + b * c - c * d) * x 4 5 = 0 := by
    have h := h_eval 5 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 5 0, hsym 5 1, hsym 5 2, hsym 5 3, hsym 5 4, hx56] at h
    linear_combination h
  have h5_02 : -d * x 1 5 + (-c ^ 2 + c * d + c - d) * x 3 5 +
      (-a ^ 2 * d + a * b * c + a * c * d - b * c ^ 2) * x 4 5 = 0 := by
    have h := h_eval 5 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 5 0, hsym 5 1, hsym 5 2, hsym 5 3, hsym 5 4, hx56] at h
    linear_combination h
  have h5_01 : -c * x 2 5 + (c * d - c - d ^ 2 + d) * x 3 5 +
      (a * b * d - a * d ^ 2 - b ^ 2 * c + b * c * d) * x 4 5 = 0 := by
    have h := h_eval 5 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 5 0, hsym 5 1, hsym 5 2, hsym 5 3, hsym 5 4, hx56] at h
    linear_combination h
  have h6_12 : -e * f * x 0 6 + (-e * f + e + f - 1) * x 3 6 +
      (-a * b + a * f + b * e - e * f) * x 4 6 = 0 := by
    have h := h_eval 6 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 6 0, hsym 6 1, hsym 6 2, hsym 6 3, hsym 6 4, hx65] at h
    linear_combination h
  have h6_02 : -f * x 1 6 + (-e ^ 2 + e * f + e - f) * x 3 6 +
      (-a ^ 2 * f + a * b * e + a * e * f - b * e ^ 2) * x 4 6 = 0 := by
    have h := h_eval 6 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 6 0, hsym 6 1, hsym 6 2, hsym 6 3, hsym 6 4, hx65] at h
    linear_combination h
  have h6_01 : -e * x 2 6 + (e * f - e - f ^ 2 + f) * x 3 6 +
      (a * b * f - a * f ^ 2 - b ^ 2 * e + b * e * f) * x 4 6 = 0 := by
    have h := h_eval 6 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_seven, cofForm,
      hsym 6 0, hsym 6 1, hsym 6 2, hsym 6 3, hsym 6 4, hx65] at h
    linear_combination h
  -- Assemble M * w = 0 for w = ![x 3 4, x 3 5, x 3 6, x 4 5, x 4 6]
  let w : Fin 5 → F := ![x 3 4, x 3 5, x 3 6, x 4 5, x 4 6]
  have hMw0 : (simplexM5 a b c d e f).mulVec w 0 = 0 := by
    apply mul_left_cancel₀ h2; rw [mul_zero]
    simp only [Matrix.mulVec, dotProduct, simplexM5, w, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h0_12 - h3_12 - h4_12 - h5_12 - h6_12
  have hMw1 : (simplexM5 a b c d e f).mulVec w 1 = 0 := by
    apply mul_left_cancel₀ h2; rw [mul_zero]
    simp only [Matrix.mulVec, dotProduct, simplexM5, w, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h1_02 - h3_02 - h4_02 - h5_02 - h6_02
  have hMw2 : (simplexM5 a b c d e f).mulVec w 2 = 0 := by
    apply mul_left_cancel₀ h2; rw [mul_zero]
    simp only [Matrix.mulVec, dotProduct, simplexM5, w, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h2_01 - h3_01 - h4_01 - h5_01 - h6_01
  have hMw3 : (simplexM5 a b c d e f).mulVec w 3 = 0 := by
    apply mul_left_cancel₀ h2; rw [mul_zero]
    simp only [Matrix.mulVec, dotProduct, simplexM5, w, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination b * d * f * (h0_22 - h1_22) +
      b * d * f * h3_12 + a * d * f * h4_12 + c * b * f * h5_12 + e * b * d * h6_12 -
      b * d * f * h3_02 - d * f * h4_02 - b * f * h5_02 - b * d * h6_02
  have hMw4 : (simplexM5 a b c d e f).mulVec w 4 = 0 := by
    apply mul_left_cancel₀ h2; rw [mul_zero]
    simp only [Matrix.mulVec, dotProduct, simplexM5, w, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (h1_00 - h2_00) +
      h3_02 + b * h4_02 + d * h5_02 + f * h6_02 -
      h3_01 - a * h4_01 - c * h5_01 - e * h6_01
  have hMw : (simplexM5 a b c d e f).mulVec w = 0 := by
    ext k; fin_cases k
    · exact hMw0
    · exact hMw1
    · exact hMw2
    · exact hMw3
    · exact hMw4
  -- Since det(M) = d0 * d2 * d5 * d6 ≠ 0, w = 0
  have hMdet : (simplexM5 a b c d e f).det ≠ 0 := by
    rw [simplex_M5_det_eq_prod_ver2_minors a b c d e f hden]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd2) hd5) hd6
  have hw0 : w = 0 := by
    by_contra hw_ne
    have hdet0 : (simplexM5 a b c d e f).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hMw⟩
    exact hMdet hdet0
  have hx34 : x 3 4 = 0 := congrFun hw0 0
  have hx35 : x 3 5 = 0 := congrFun hw0 1
  have hx36 : x 3 6 = 0 := congrFun hw0 2
  have hx45 : x 4 5 = 0 := congrFun hw0 3
  have hx46 : x 4 6 = 0 := congrFun hw0 4
  -- Back-substitute to kill all remaining x i j (i < j)
  have hx03 : x 0 3 = 0 := by linear_combination -h3_12 + (-a * b + a + b - 1) * hx34 +
    (-c * d + c + d - 1) * hx35 + (-e * f + e + f - 1) * hx36
  have hx13 : x 1 3 = 0 := by linear_combination -h3_02 + (-a ^ 2 + a * b + a - b) * hx34 +
    (-c ^ 2 + c * d + c - d) * hx35 + (-e ^ 2 + e * f + e - f) * hx36
  have hx23 : x 2 3 = 0 := by linear_combination -h3_01 + (a * b - a - b ^ 2 + b) * hx34 +
    (c * d - c - d ^ 2 + d) * hx35 + (e * f - e - f ^ 2 + f) * hx36
  have hx04 : x 0 4 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    rw [mul_zero]
    linear_combination -h4_12 + (-a * b + a + b - 1) * hx34 +
      (-a * b + a * d + b * c - c * d) * hx45 + (-a * b + a * f + b * e - e * f) * hx46
  have hx14 : x 1 4 = 0 := by
    apply mul_left_cancel₀ hb
    rw [mul_zero]
    linear_combination -h4_02 + (-a ^ 2 + a * b + a - b) * hx34 +
      (-a ^ 2 * d + a * b * c + a * c * d - b * c ^ 2) * hx45 +
      (-a ^ 2 * f + a * b * e + a * e * f - b * e ^ 2) * hx46
  have hx24 : x 2 4 = 0 := by
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    linear_combination -h4_01 + (a * b - a - b ^ 2 + b) * hx34 +
      (a * b * d - a * d ^ 2 - b ^ 2 * c + b * c * d) * hx45 +
      (a * b * f - a * f ^ 2 - b ^ 2 * e + b * e * f) * hx46
  have hx05 : x 0 5 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hc hd)
    rw [mul_zero]
    linear_combination -h5_12 + (-c * d + c + d - 1) * hx35 +
      (-a * b + a * d + b * c - c * d) * hx45
  have hx15 : x 1 5 = 0 := by
    apply mul_left_cancel₀ hd
    rw [mul_zero]
    linear_combination -h5_02 + (-c ^ 2 + c * d + c - d) * hx35 +
      (-a ^ 2 * d + a * b * c + a * c * d - b * c ^ 2) * hx45
  have hx25 : x 2 5 = 0 := by
    apply mul_left_cancel₀ hc
    rw [mul_zero]
    linear_combination -h5_01 + (c * d - c - d ^ 2 + d) * hx35 +
      (a * b * d - a * d ^ 2 - b ^ 2 * c + b * c * d) * hx45
  have hx06 : x 0 6 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero he hf)
    rw [mul_zero]
    linear_combination -h6_12 + (-e * f + e + f - 1) * hx36 +
      (-a * b + a * f + b * e - e * f) * hx46
  have hx16 : x 1 6 = 0 := by
    apply mul_left_cancel₀ hf
    rw [mul_zero]
    linear_combination -h6_02 + (-e ^ 2 + e * f + e - f) * hx36 +
      (-a ^ 2 * f + a * b * e + a * e * f - b * e ^ 2) * hx46
  have hx26 : x 2 6 = 0 := by
    apply mul_left_cancel₀ he
    rw [mul_zero]
    linear_combination -h6_01 + (e * f - e - f ^ 2 + f) * hx36 +
      (a * b * f - a * f ^ 2 - b ^ 2 * e + b * e * f) * hx46
  have hx01 : x 0 1 = 0 := by
    linear_combination h0_22 - hx03 - a ^ 2 * hx04 - c ^ 2 * hx05 - e ^ 2 * hx06
  have hx02 : x 0 2 = 0 := by
    linear_combination h0_11 - hx03 - b ^ 2 * hx04 - d ^ 2 * hx05 - f ^ 2 * hx06
  have hx12 : x 1 2 = 0 := by
    linear_combination h1_00 - hx13 - b ^ 2 * hx14 - d ^ 2 * hx15 - f ^ 2 * hx16
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact hx01 | exact hx02 | exact hx03 | exact hx04 | exact hx05 | exact hx06
    | exact hx12 | exact hx13 | exact hx14 | exact hx15 | exact hx16
    | exact hx23 | exact hx24 | exact hx25 | exact hx26
    | exact hx34 | exact hx35 | exact hx36 | exact hx45 | exact hx46 | exact hx56
    | (rw [hsym]; first
      | exact hx01 | exact hx02 | exact hx03 | exact hx04 | exact hx05 | exact hx06
      | exact hx12 | exact hx13 | exact hx14 | exact hx15 | exact hx16
      | exact hx23 | exact hx24 | exact hx25 | exact hx26
      | exact hx34 | exact hx35 | exact hx36 | exact hx45 | exact hx46 | exact hx56)

/-- Linear map on `Fin 6 → F` induced by `A : Matrix (Fin 3) (Fin 3) F` on Veronese-`2` vectors. -/
private def ver2MulVecMapP2 (A : Matrix (Fin 3) (Fin 3) F) : (Fin 6 → F) →ₗ[F] (Fin 6 → F) where
  toFun q :=
    ![ A 0 0 * A 0 0 * q 0 + A 0 1 * A 0 1 * q 1 + A 0 2 * A 0 2 * q 2 +
         (A 0 0 * A 0 1 + A 0 1 * A 0 0) * q 3 + (A 0 0 * A 0 2 + A 0 2 * A 0 0) * q 4 +
         (A 0 1 * A 0 2 + A 0 2 * A 0 1) * q 5,
       A 1 0 * A 1 0 * q 0 + A 1 1 * A 1 1 * q 1 + A 1 2 * A 1 2 * q 2 +
         (A 1 0 * A 1 1 + A 1 1 * A 1 0) * q 3 + (A 1 0 * A 1 2 + A 1 2 * A 1 0) * q 4 +
         (A 1 1 * A 1 2 + A 1 2 * A 1 1) * q 5,
       A 2 0 * A 2 0 * q 0 + A 2 1 * A 2 1 * q 1 + A 2 2 * A 2 2 * q 2 +
         (A 2 0 * A 2 1 + A 2 1 * A 2 0) * q 3 + (A 2 0 * A 2 2 + A 2 2 * A 2 0) * q 4 +
         (A 2 1 * A 2 2 + A 2 2 * A 2 1) * q 5,
       A 0 0 * A 1 0 * q 0 + A 0 1 * A 1 1 * q 1 + A 0 2 * A 1 2 * q 2 +
         (A 0 0 * A 1 1 + A 0 1 * A 1 0) * q 3 + (A 0 0 * A 1 2 + A 0 2 * A 1 0) * q 4 +
         (A 0 1 * A 1 2 + A 0 2 * A 1 1) * q 5,
       A 0 0 * A 2 0 * q 0 + A 0 1 * A 2 1 * q 1 + A 0 2 * A 2 2 * q 2 +
         (A 0 0 * A 2 1 + A 0 1 * A 2 0) * q 3 + (A 0 0 * A 2 2 + A 0 2 * A 2 0) * q 4 +
         (A 0 1 * A 2 2 + A 0 2 * A 2 1) * q 5,
       A 1 0 * A 2 0 * q 0 + A 1 1 * A 2 1 * q 1 + A 1 2 * A 2 2 * q 2 +
         (A 1 0 * A 2 1 + A 1 1 * A 2 0) * q 3 + (A 1 0 * A 2 2 + A 1 2 * A 2 0) * q 4 +
         (A 1 1 * A 2 2 + A 1 2 * A 2 1) * q 5 ]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp <;> ring

private lemma ver2MulVecMapP2_ver2VecP2 (A : Matrix (Fin 3) (Fin 3) F) (u : Fin 3 → F) :
    ver2MulVecMapP2 A (ver2VecP2 u) = ver2VecP2 (A.mulVec u) := by
  ext i
  fin_cases i <;>
    simp [ver2MulVecMapP2, ver2VecP2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma ver2VecP2_smul (σ : F) (u : Fin 3 → F) :
    ver2VecP2 (σ • u) = (σ * σ) • ver2VecP2 u := by
  ext i
  fin_cases i <;> simp [ver2VecP2] <;> ring

private lemma isArcOn_linearIndependent_s55 {r : ℕ} {S : Finset X}
    {v : X → (Fin (r + 1) → F)} (hv : IsArcOn S v) (f : Fin (r + 1) → X)
    (hf_inj : Function.Injective f) (hf_mem : ∀ k, f k ∈ S) :
    LinearIndependent F (fun k => v (f k)) := by
  let T : Finset X := univ.image f
  have hTsub : T ⊆ S := image_subset_iff.mpr fun k _ => hf_mem k
  have hTcard : T.card = r + 1 := by
    rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  have hdet : IsUnit (arcCols v T hTcard).transpose.det := by
    rw [Matrix.det_transpose]; exact hv T hTcard hTsub
  have hli_ord : LinearIndependent F (fun j => v ((T.orderEmbOfFin hTcard) j)) := by
    have hunit : IsUnit (arcCols v T hTcard).transpose := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    exact Matrix.linearIndependent_row_iff_isUnit.mpr hunit
  have hbij : ∀ k, ∃ j, (T.orderEmbOfFin hTcard) j = f k := fun k => by
    have hk : f k ∈ T := mem_image_of_mem f (mem_univ k)
    have hrange : Set.range (T.orderEmbOfFin hTcard) = (T : Set X) := T.range_orderEmbOfFin hTcard
    have hk' : f k ∈ (T : Set X) := hk; rw [← hrange] at hk'; exact hk'
  choose g hg using hbij
  have hg_inj : Function.Injective g := fun k₁ k₂ h => hf_inj (by rw [← hg k₁, ← hg k₂, h])
  have hfun : (fun k => v (f k)) = (fun j => v ((T.orderEmbOfFin hTcard) j)) ∘ g := by
    ext k i; simp [hg k]
  rw [hfun]
  exact hli_ord.comp g hg_inj

/-- **5-Arc Veronese-2 Independence in `ℙ^2`** (characteristic-free):
    Any `5`-arc in `ℙ^2(F)` has linearly independent Veronese-`2` vectors. -/
theorem ver2P2_five_arc_linearIndependent {S : Finset X} (hScard : S.card = 5)
    {v : X → (Fin 3 → F)} (hv : IsArcOn S v) :
    LinearIndependent F (fun s : S => ver2VecP2 (v s.1)) := by
  let eqS : Fin 5 ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let pt : Fin 5 → X := fun i => (eqS i).1
  have hpt_inj : Function.Injective pt := fun i j h => eqS.injective (Subtype.ext h)
  have hpt_mem : ∀ i, pt i ∈ S := fun i => (eqS i).2
  let e : Fin 3 → X := fun k => pt ⟨k.1, by omega⟩
  have he_inj : Function.Injective e := fun k₁ k₂ h =>
    Fin.ext (by simpa using congrArg Fin.val (hpt_inj h))
  have he_mem : ∀ k, e k ∈ S := fun k => hpt_mem _
  have hp3_ne : ∀ k, pt 3 ≠ e k := fun k h => by
    have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
  have hp4_ne : ∀ k, pt 4 ≠ e k := fun k h => by
    have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
  obtain ⟨A, hA_unit, he_std, hp3_ones, hnz, _⟩ :=
    exists_simplex_normalization_of_isArc hv e he_inj he_mem (pt 3) (hpt_mem 3) hp3_ne
  let w : X → (Fin 3 → F) := fun y => A.mulVec (v y)
  have hw40 : w (pt 4) 0 ≠ 0 := hnz (pt 4) (hpt_mem 4) hp4_ne 0
  let a : F := w (pt 4) 1 / w (pt 4) 0
  let b : F := w (pt 4) 2 / w (pt 4) 0
  have hab : a ≠ b := by
    intro h
    have hdet : (Matrix.of (fun i : Fin 3 =>
        ![w (pt 0), w (pt 3), w (pt 4)] i)).det = 0 := by
      rcases he_std 0 with ⟨σ₀, _, hσ₀⟩
      have h01 : w (pt 0) 1 = 0 := by
        have := congrFun hσ₀ 1; simpa [w, e, stdBasisVec] using this
      have h02 : w (pt 0) 2 = 0 := by
        have := congrFun hσ₀ 2; simpa [w, e, stdBasisVec] using this
      have h31 : w (pt 3) 1 = 1 := by
        have := congrFun hp3_ones 1; simpa [w, allOnesVec] using this
      have h32 : w (pt 3) 2 = 1 := by
        have := congrFun hp3_ones 2; simpa [w, allOnesVec] using this
      have h4eq : w (pt 4) 1 = w (pt 4) 2 := by
        have := congrArg (· * w (pt 4) 0) h
        simpa [a, b, div_mul_cancel₀ _ hw40] using this
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        h01, h02, h31, h32, h4eq]
      ring
    have hli : LinearIndependent F (fun i : Fin 3 => v (![pt 0, pt 3, pt 4] i)) :=
      isArcOn_linearIndependent_s55 hv ![pt 0, pt 3, pt 4]
        (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [hpt_inj.eq_iff])
        (fun i => by fin_cases i <;> exact hpt_mem _)
    -- A * [v(pt 0), v(pt 3), v(pt 4)]^T has det 0, contradicting A unit & hli
    have hA_inj : Function.Injective A.mulVec := by
      intro x₁ x₂ hx
      have h1 := congrArg (A⁻¹.mulVec) hx
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit] using h1
    have hli_w : LinearIndependent F (fun i : Fin 3 => ![w (pt 0), w (pt 3), w (pt 4)] i) := by
      have hcomp : (fun i : Fin 3 => ![w (pt 0), w (pt 3), w (pt 4)] i) =
          A.mulVecLin ∘ (fun i : Fin 3 => v (![pt 0, pt 3, pt 4] i)) := by
        ext i k; fin_cases i <;> rfl
      rw [hcomp]
      exact hli.map' A.mulVecLin (LinearMap.ker_eq_bot.mpr hA_inj)
    have hne0 : (Matrix.of (fun i : Fin 3 => ![w (pt 0), w (pt 3), w (pt 4)] i)).det ≠ 0 := by
      intro h0
      rw [← Matrix.det_transpose] at h0
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨c, hc_ne, hcmul⟩
      have hsum : ∑ i : Fin 3, c i • (![w (pt 0), w (pt 3), w (pt 4)] i) = 0 := by
        ext k
        have := congrFun hcmul k
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm] using this
      have hc0 : ∀ i, c i = 0 := fun i => Fintype.linearIndependent_iff.mp hli_w c hsum i
      exact hc_ne (funext hc0)
    exact hne0 hdet
  -- Now prove LinearIndependent F (fun s : S => ver2VecP2 (v s.1))
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Push the relation through ver2MulVecMapP2 A
  have hgw : ∑ i : Fin 5, g (eqS i) • ver2VecP2 (w (pt i)) = 0 := by
    have hsum : ∑ s : S, g s • ver2VecP2 (w s.1) = 0 := by
      have hmap := congrArg (ver2MulVecMapP2 A) hg
      simp only [map_sum, map_smul, map_zero, ver2MulVecMapP2_ver2VecP2] at hmap
      exact hmap
    rw [← Equiv.sum_comp eqS] at hsum
    exact hsum
  -- Rescale to pts = ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![1,a,b]]
  let pts : Fin 5 → (Fin 3 → F) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b]]
  have hscale : ∀ i : Fin 5, ∃ σ : F, σ ≠ 0 ∧ w (pt i) = σ • pts i := by
    intro i; fin_cases i
    · rcases he_std 0 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩; change A.mulVec (v (e 0)) = σ • pts 0; rw [hEq]
      ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · rcases he_std 1 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩; change A.mulVec (v (e 1)) = σ • pts 1; rw [hEq]
      ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · rcases he_std 2 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩; change A.mulVec (v (e 2)) = σ • pts 2; rw [hEq]
      ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · refine ⟨1, one_ne_zero, ?_⟩
      change A.mulVec (v (pt 3)) = 1 • pts 3
      rw [hp3_ones]; ext k; fin_cases k <;> simp [pts, allOnesVec]
    · refine ⟨w (pt 4) 0, hw40, ?_⟩
      ext k; fin_cases k <;> simp [pts, a, b, mul_div_cancel₀ _ hw40]
  choose σ hσ_ne hσ_eq using hscale
  let c : Fin 5 → F := fun i => g (eqS i) * (σ i * σ i)
  have hc_sum : ∑ i : Fin 5, c i • ver2VecP2 (pts i) = 0 := by
    convert hgw using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ_eq i, ver2VecP2_smul, smul_smul]
  have hxy : c 3 + a * c 4 = 0 := by
    have h := congrFun hc_sum 3
    simp [Fin.sum_univ_five, pts, ver2VecP2] at h
    linear_combination h
  have hxz : c 3 + b * c 4 = 0 := by
    have h := congrFun hc_sum 4
    simp [Fin.sum_univ_five, pts, ver2VecP2] at h
    linear_combination h
  have hc4 : c 4 = 0 := by
    have : (a - b) * c 4 = 0 := by linear_combination hxy - hxz
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)
  have hc3 : c 3 = 0 := by linear_combination hxy - a * hc4
  have hc0 : c 0 = 0 := by
    have h := congrFun hc_sum 0
    simp [Fin.sum_univ_five, pts, ver2VecP2] at h
    linear_combination h - hc3 - hc4
  have hc1 : c 1 = 0 := by
    have h := congrFun hc_sum 1
    simp [Fin.sum_univ_five, pts, ver2VecP2] at h
    linear_combination h - hc3 - a ^ 2 * hc4
  have hc2 : c 2 = 0 := by
    have h := congrFun hc_sum 2
    simp [Fin.sum_univ_five, pts, ver2VecP2] at h
    linear_combination h - hc3 - b ^ 2 * hc4
  intro s
  have hci : c (eqS.symm s) = 0 := by
    generalize eqS.symm s = i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  have hmul0 : g s * (σ (eqS.symm s) * σ (eqS.symm s)) = 0 := by
    simpa [c, Equiv.apply_symm_apply] using hci
  exact (mul_eq_zero.mp hmul0).resolve_right (mul_ne_zero (hσ_ne _) (hσ_ne _))

/-- Helper: if `∑ y ∈ P, c y • ver2VecP2 (v y) = 0`, then `{y₁, y₂} ↦ c y₁ * c y₂` solves the
    `cofForm`-normalized `S_2` system at every `y ∈ P`. -/
private lemma ver2_dep_solves_cofForm_S2 {P : Finset X} {v : X → (Fin 3 → F)}
    {c : X → F} (hc : ∑ y ∈ P, c y • ver2VecP2 (v y) = 0) :
    ∀ y ∈ P, ∀ u w : Fin 3 → F,
      ∑ z ∈ P.erase y, (c y * c z) * cofForm (v y) (v z) u * cofForm (v y) (v z) w = 0 := by
  intro y hy u w
  -- Factor out c y and include the z = y term (which is 0 since cofForm (v y) (v y) = 0)
  have hadd : ∑ z ∈ P.erase y, (c y * c z) * cofForm (v y) (v z) u * cofForm (v y) (v z) w =
      c y * ∑ z ∈ P, c z * (cofForm (v y) (v z) u * cofForm (v y) (v z) w) := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hy]
    have hself : cofForm (v y) (v y) u = 0 := by
      simp only [cofForm, LinearMap.coe_mk, AddHom.coe_mk]; ring
    simp only [hself, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hadd]
  -- cofForm (v y) (v z) u is linear in v z, so the product is a linear functional of ver2VecP2 (v z)
  let a0 := v y 1 * u 2 - v y 2 * u 1
  let a1 := v y 2 * u 0 - v y 0 * u 2
  let a2 := v y 0 * u 1 - v y 1 * u 0
  let b0 := v y 1 * w 2 - v y 2 * w 1
  let b1 := v y 2 * w 0 - v y 0 * w 2
  let b2 := v y 0 * w 1 - v y 1 * w 0
  have hprod : ∀ z : X,
      cofForm (v y) (v z) u * cofForm (v y) (v z) w =
        (a0 * b0) * ver2VecP2 (v z) 0 + (a1 * b1) * ver2VecP2 (v z) 1 +
        (a2 * b2) * ver2VecP2 (v z) 2 + (a0 * b1 + a1 * b0) * ver2VecP2 (v z) 3 +
        (a0 * b2 + a2 * b0) * ver2VecP2 (v z) 4 + (a1 * b2 + a2 * b1) * ver2VecP2 (v z) 5 := by
    intro z
    simp only [cofForm, LinearMap.coe_mk, AddHom.coe_mk, ver2VecP2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a0, a1, a2, b0, b1, b2]
    ring
  have hcoord : ∀ k : Fin 6, ∑ z ∈ P, c z * ver2VecP2 (v z) k = 0 := by
    intro k
    have := congrFun hc k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hsum0 : ∑ z ∈ P, c z * (cofForm (v y) (v z) u * cofForm (v y) (v z) w) = 0 := by
    simp_rw [hprod]
    have hre : ∑ z ∈ P, c z *
        ((a0 * b0) * ver2VecP2 (v z) 0 + (a1 * b1) * ver2VecP2 (v z) 1 +
         (a2 * b2) * ver2VecP2 (v z) 2 + (a0 * b1 + a1 * b0) * ver2VecP2 (v z) 3 +
         (a0 * b2 + a2 * b0) * ver2VecP2 (v z) 4 + (a1 * b2 + a2 * b1) * ver2VecP2 (v z) 5) =
        (a0 * b0) * (∑ z ∈ P, c z * ver2VecP2 (v z) 0) +
        (a1 * b1) * (∑ z ∈ P, c z * ver2VecP2 (v z) 1) +
        (a2 * b2) * (∑ z ∈ P, c z * ver2VecP2 (v z) 2) +
        (a0 * b1 + a1 * b0) * (∑ z ∈ P, c z * ver2VecP2 (v z) 3) +
        (a0 * b2 + a2 * b0) * (∑ z ∈ P, c z * ver2VecP2 (v z) 4) +
        (a1 * b2 + a2 * b1) * (∑ z ∈ P, c z * ver2VecP2 (v z) 5) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hre, hcoord 0, hcoord 1, hcoord 2, hcoord 3, hcoord 4, hcoord 5]
    ring
  rw [hsum0, mul_zero]

private lemma cofForm_mulVec {A : Matrix (Fin 3) (Fin 3) F} (hA_unit : IsUnit A.det)
    (u₁ u₂ z : Fin 3 → F) :
    cofForm (A.mulVec u₁) (A.mulVec u₂) z = A.det * cofForm u₁ u₂ (A⁻¹.mulVec z) := by
  have hdet_eq : ∀ (a₁ a₂ a₃ : Fin 3 → F),
      cofForm a₁ a₂ a₃ = (Matrix.of (fun t : Fin 3 => ![a₁, a₂, a₃] t)).det := by
    intro a₁ a₂ a₃
    rw [Matrix.det_fin_three]
    simp only [cofForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hdet_eq, hdet_eq]
  have hmat : Matrix.of (fun t : Fin 3 => ![A.mulVec u₁, A.mulVec u₂, z] t) =
      (Matrix.of (fun t : Fin 3 => ![u₁, u₂, A⁻¹.mulVec z] t)) * Aᵀ := by
    ext t k
    fin_cases t
    · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    · have hz : A.mulVec (A⁻¹.mulVec z) = z := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
      have hzk := congrFun hz k
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct] at hzk ⊢
      rw [← hzk]
      refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-- **Theorem 55.2 (`ℙ^2` `7`-Arc `S_2` Rigidity, Characteristic-Free for `2 ≠ 0`)**:
    Let `P ⊂ ℙ^2(F)` (`(2 : F) ≠ 0`) be a `7`-arc whose Veronese-`2` image spans all of `F⁶`
    (equivalently, `P` does not lie on a conic). Then there exists a nonzero Veronese-`2`
    dependence `c : X → F` (`∑ y ∈ P, c y • ver2VecP2 (v y) = 0`, with at most one zero on `P`),
    and ANY symmetric function `x : X → X → F` satisfying the `cofForm`-normalized `S_2` system
    on `P` is a scalar multiple of `(y₁, y₂) ↦ c y₁ * c y₂` on distinct pairs of `P`. -/
theorem char_ne_two_S2_P2_seven_eq_span_ver2 (h2 : (2 : F) ≠ 0)
    {P : Finset X} (hPcard : P.card = 7)
    {v : X → (Fin 3 → F)} (hv : IsArcOn P v)
    (hfull : Submodule.span F (Set.range (fun y : P => ver2VecP2 (v y.1))) = ⊤) :
    ∃ c : X → F,
      (∑ y ∈ P, c y • ver2VecP2 (v y) = 0) ∧
      (∀ y ∈ P, ∀ z ∈ P, y ≠ z → c y ≠ 0 ∨ c z ≠ 0) ∧
      ∀ x : X → X → F, (∀ y z, x y z = x z y) →
        (∀ y ∈ P, ∀ u w : Fin 3 → F,
          ∑ z ∈ P.erase y, x y z * cofForm (v y) (v z) u * cofForm (v y) (v z) w = 0) →
        ∃ lam : F, ∀ y ∈ P, ∀ z ∈ P, y ≠ z → x y z = lam * c y * c z := by
  -- Step 1: Build the linear map L : (P → F) →ₗ[F] (Fin 6 → F) and show finrank (ker L) = 1.
  let L : (P → F) →ₗ[F] (Fin 6 → F) := Fintype.linearCombination F (fun y : P => ver2VecP2 (v y.1))
  have hL_range : LinearMap.range L = ⊤ := by
    rw [Fintype.range_linearCombination, hfull]
  have hker_dim : Module.finrank F (LinearMap.ker L) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hL_range, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hPcard] at hrn
    omega
  -- Pick a nonzero vector c_sub ∈ ker L
  have hker_nontriv : Nontrivial (LinearMap.ker L) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank F (LinearMap.ker L))
  obtain ⟨⟨c_sub, hc_mem⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker L)
  have hc_sub_ne : c_sub ≠ 0 := fun h => hc_ne (Subtype.ext h)
  have hc_sum_sub : ∑ y : P, c_sub y • ver2VecP2 (v y.1) = 0 := by
    simpa [L, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hc_mem
  let c : X → F := fun y => if hy : y ∈ P then c_sub ⟨y, hy⟩ else 0
  have hc_sum : ∑ y ∈ P, c y • ver2VecP2 (v y) = 0 := by
    rw [← Finset.sum_attach P]
    convert hc_sum_sub using 1
    refine Finset.sum_congr rfl fun y _ => by simp [c, y.2]
  -- Step 2: At most one y ∈ P has c y = 0 (by 5-arc Veronese-2 independence!)
  have hc_at_most_one_zero : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → c y ≠ 0 ∨ c z ≠ 0 := by
    intro y hy z hz hyz
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hcy, hcz⟩
    let S : Finset X := (P.erase y).erase z
    have hz_er : z ∈ P.erase y := Finset.mem_erase.mpr ⟨hyz.symm, hz⟩
    have hScard : S.card = 5 := by
      rw [Finset.card_erase_of_mem hz_er, Finset.card_erase_of_mem hy, hPcard]
    have hSsub : S ⊆ P := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hSarc : IsArcOn S v := fun T hTcard hT => hv T hTcard (hT.trans hSsub)
    have hli5 := ver2P2_five_arc_linearIndependent hScard hSarc
    have hsumS : ∑ s : S, c s.1 • ver2VecP2 (v s.1) = 0 := by
      have h1 : ∑ s ∈ S, c s • ver2VecP2 (v s) = ∑ s ∈ P, c s • ver2VecP2 (v s) := by
        symm
        rw [← Finset.add_sum_erase _ _ hy, hcy, zero_smul, zero_add,
            ← Finset.add_sum_erase _ _ hz_er, hcz, zero_smul, zero_add]
      rw [Finset.sum_coe_sort S (fun s => c s • ver2VecP2 (v s)), h1, hc_sum]
    have hcS0 : ∀ s : S, c s.1 = 0 := Fintype.linearIndependent_iff.mp hli5 (fun s => c s.1) hsumS
    apply hc_sub_ne
    ext ⟨u, hu⟩
    by_cases huy : u = y
    · subst huy; simpa [c, hu] using hcy
    · by_cases huz : u = z
      · subst huz; simpa [c, hu] using hcz
      · have huS : u ∈ S := Finset.mem_erase.mpr ⟨huz, Finset.mem_erase.mpr ⟨huy, hu⟩⟩
        simpa [c, hu] using hcS0 ⟨u, huS⟩
  -- Step 3: For any k ∈ P with c k ≠ 0, the 6-subset P.erase k is Veronese-2 linearly independent
  have hli6_of_ne : ∀ k ∈ P, c k ≠ 0 →
      LinearIndependent F (fun s : (P.erase k) => ver2VecP2 (v s.1)) := by
    intro k hk hck
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let g_ext : P → F := fun y =>
      if hy : y.1 = k then 0 else g ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩
    have hg_ker : g_ext ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      have h1 : ∑ y : P, g_ext y • ver2VecP2 (v y.1) =
          ∑ y ∈ P, (if hy : y ∈ P then g_ext ⟨y, hy⟩ else 0) • ver2VecP2 (v y) := by
        rw [← Finset.sum_attach P]
        refine Finset.sum_congr rfl fun y _ => by simp [y.2]
      rw [h1, ← Finset.add_sum_erase _ _ hk]
      have hk0 : (if hy : k ∈ P then g_ext ⟨k, hy⟩ else 0) = 0 := by simp [hk, g_ext]
      rw [hk0, zero_smul, zero_add]
      have h2 : ∑ y ∈ P.erase k, (if hy : y ∈ P then g_ext ⟨y, hy⟩ else 0) • ver2VecP2 (v y) =
          ∑ s : (P.erase k), g s • ver2VecP2 (v s.1) := by
        rw [← Finset.sum_attach (P.erase k)]
        refine Finset.sum_congr rfl fun s _ => by
          have hsP : s.1 ∈ P := Finset.mem_of_mem_erase s.2
          have hsne : s.1 ≠ k := (Finset.mem_erase.mp s.2).1
          simp [hsP, g_ext, hsne]
      rw [h2, hg]
    -- Since dim(ker L) = 1 and c_sub ≠ 0, g_ext = t • c_sub
    have hspan_ker : Submodule.span F ({⟨c_sub, hc_mem⟩} : Set (LinearMap.ker L)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hker_dim, finrank_span_singleton hc_ne]
    have hmem_span : (⟨g_ext, hg_ker⟩ : LinearMap.ker L) ∈
        Submodule.span F ({⟨c_sub, hc_mem⟩} : Set (LinearMap.ker L)) := by
      rw [hspan_ker]; trivial
    rcases Submodule.mem_span_singleton.mp hmem_span with ⟨t, ht⟩
    have ht_eq : ∀ y : P, g_ext y = t * c_sub y := fun y =>
      (congrFun (congrArg Subtype.val ht) y).symm
    have ht0 : t = 0 := by
      have hk_eq := ht_eq ⟨k, hk⟩
      have hgk : g_ext ⟨k, hk⟩ = 0 := by simp [g_ext]
      have hck' : c_sub ⟨k, hk⟩ ≠ 0 := by simpa [c, hk] using hck
      rw [hgk] at hk_eq
      exact (mul_eq_zero.mp hk_eq.symm).resolve_right hck'
    intro s
    have hs := ht_eq ⟨s.1, Finset.mem_of_mem_erase s.2⟩
    have hsne : s.1 ≠ k := (Finset.mem_erase.mp s.2).1
    simpa [g_ext, hsne, ht0] using hs
  -- Step 4: Enumerate P via eqP : Fin 7 ≃ P placing any zero of c at index 1!
  classical
  let eqP₀ : Fin 7 ≃ P := (Fintype.equivFinOfCardEq (by simp [hPcard])).symm
  let eqP : Fin 7 ≃ P :=
    if h : ∃ y : P, c y.1 = 0 then
      (Equiv.swap (1 : Fin 7) (eqP₀.symm h.choose)).trans eqP₀
    else eqP₀
  let pt : Fin 7 → X := fun i => (eqP i).1
  have hpt_inj : Function.Injective pt := fun i j h => eqP.injective (Subtype.ext h)
  have hpt_mem : ∀ i, pt i ∈ P := fun i => (eqP i).2
  have hc_ne_of_ne1 : ∀ i : Fin 7, i ≠ 1 → c (pt i) ≠ 0 := by
    intro i hi1
    by_cases hex : ∃ y : P, c y.1 = 0
    · have hpt1 : c (pt 1) = 0 := by
        have h1 : eqP 1 = hex.choose := by
          simp [eqP, hex]
        simp only [pt, h1]
        exact hex.choose_spec
      rcases hc_at_most_one_zero (pt 1) (hpt_mem 1) (pt i) (hpt_mem i)
          (hpt_inj.ne hi1.symm) with h | h
      · exact absurd hpt1 h
      · exact h
    · push Not at hex
      exact hex (eqP i)
  -- Return c and prove the S_2 rigidity!
  refine ⟨c, hc_sum, hc_at_most_one_zero, ?_⟩
  intro x hxsym hxS2
  -- Subtract (x (pt 5) (pt 6) / (c (pt 5) * c (pt 6))) * c_i * c_j to kill the (5, 6) entry
  have hc5 : c (pt 5) ≠ 0 := hc_ne_of_ne1 5 (by decide)
  have hc6 : c (pt 6) ≠ 0 := hc_ne_of_ne1 6 (by decide)
  let lam : F := x (pt 5) (pt 6) / (c (pt 5) * c (pt 6))
  refine ⟨lam, ?_⟩
  let x' : X → X → F := fun y z => x y z - lam * c y * c z
  have hx'sym : ∀ y z, x' y z = x' z y := fun y z => by
    simp only [x', hxsym y z]; ring
  have hx'56 : x' (pt 5) (pt 6) = 0 := by
    simp only [x', lam]
    have h56 : c (pt 5) * c (pt 6) ≠ 0 := mul_ne_zero hc5 hc6
    rw [show x (pt 5) (pt 6) / (c (pt 5) * c (pt 6)) * c (pt 5) * c (pt 6) =
        x (pt 5) (pt 6) / (c (pt 5) * c (pt 6)) * (c (pt 5) * c (pt 6)) by ring,
      div_mul_cancel₀ _ h56, sub_self]
  have hx'S2 : ∀ y ∈ P, ∀ u w : Fin 3 → F,
      ∑ z ∈ P.erase y, x' y z * cofForm (v y) (v z) u * cofForm (v y) (v z) w = 0 := by
    intro y hy u w
    have h1 := hxS2 y hy u w
    have h2' := ver2_dep_solves_cofForm_S2 hc_sum y hy u w
    have hsplit : ∑ z ∈ P.erase y, x' y z * cofForm (v y) (v z) u * cofForm (v y) (v z) w =
        (∑ z ∈ P.erase y, x y z * cofForm (v y) (v z) u * cofForm (v y) (v z) w) -
        lam * (∑ z ∈ P.erase y, (c y * c z) * cofForm (v y) (v z) u * cofForm (v y) (v z) w) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by simp only [x']; ring
    rw [hsplit, h1, h2', mul_zero, sub_zero]
  -- Simplex-normalize (pt 0, pt 1, pt 2, pt 3) via GL_3(F)
  let e : Fin 3 → X := fun k => pt ⟨k.1, by omega⟩
  have he_inj : Function.Injective e := fun k₁ k₂ h =>
    Fin.ext (by simpa using congrArg Fin.val (hpt_inj h))
  have he_mem : ∀ k, e k ∈ P := fun k => hpt_mem _
  have hp_ne : ∀ i : Fin 7, 3 ≤ i.1 → ∀ k : Fin 3, pt i ≠ e k := fun i hi k h => by
    have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
  obtain ⟨A, hA_unit, he_std, hp3_ones, hnz, _⟩ :=
    exists_simplex_normalization_of_isArc hv e he_inj he_mem (pt 3) (hpt_mem 3) (hp_ne 3 (by decide))
  let w : X → (Fin 3 → F) := fun y => A.mulVec (v y)
  have hw40 : w (pt 4) 0 ≠ 0 := hnz (pt 4) (hpt_mem 4) (hp_ne 4 (by decide)) 0
  have hw50 : w (pt 5) 0 ≠ 0 := hnz (pt 5) (hpt_mem 5) (hp_ne 5 (by decide)) 0
  have hw60 : w (pt 6) 0 ≠ 0 := hnz (pt 6) (hpt_mem 6) (hp_ne 6 (by decide)) 0
  let a : F := w (pt 4) 1 / w (pt 4) 0
  let b : F := w (pt 4) 2 / w (pt 4) 0
  let c₀ : F := w (pt 5) 1 / w (pt 5) 0
  let d₀ : F := w (pt 5) 2 / w (pt 5) 0
  let e₀ : F := w (pt 6) 1 / w (pt 6) 0
  let f₀ : F := w (pt 6) 2 / w (pt 6) 0
  have ha : a ≠ 0 := div_ne_zero (hnz (pt 4) (hpt_mem 4) (hp_ne 4 (by decide)) 1) hw40
  have hb : b ≠ 0 := div_ne_zero (hnz (pt 4) (hpt_mem 4) (hp_ne 4 (by decide)) 2) hw40
  have hc₀ : c₀ ≠ 0 := div_ne_zero (hnz (pt 5) (hpt_mem 5) (hp_ne 5 (by decide)) 1) hw50
  have hd₀ : d₀ ≠ 0 := div_ne_zero (hnz (pt 5) (hpt_mem 5) (hp_ne 5 (by decide)) 2) hw50
  have he₀ : e₀ ≠ 0 := div_ne_zero (hnz (pt 6) (hpt_mem 6) (hp_ne 6 (by decide)) 1) hw60
  have hf₀ : f₀ ≠ 0 := div_ne_zero (hnz (pt 6) (hpt_mem 6) (hp_ne 6 (by decide)) 2) hw60
  let pts : Fin 7 → (Fin 3 → F) := ![
    ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c₀, d₀], ![1, e₀, f₀]]
  have hscale : ∀ i : Fin 7, ∃ σ : F, σ ≠ 0 ∧ w (pt i) = σ • pts i := by
    intro i; fin_cases i
    · rcases he_std 0 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩; change A.mulVec (v (e 0)) = σ • pts 0; rw [hEq]
      ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · rcases he_std 1 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩; change A.mulVec (v (e 1)) = σ • pts 1; rw [hEq]
      ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · rcases he_std 2 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩; change A.mulVec (v (e 2)) = σ • pts 2; rw [hEq]
      ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · refine ⟨1, one_ne_zero, ?_⟩
      change A.mulVec (v (pt 3)) = 1 • pts 3
      rw [hp3_ones]; ext k; fin_cases k <;> simp [pts, allOnesVec]
    · refine ⟨w (pt 4) 0, hw40, ?_⟩
      ext k; fin_cases k <;> simp [pts, a, b, mul_div_cancel₀ _ hw40]
    · refine ⟨w (pt 5) 0, hw50, ?_⟩
      ext k; fin_cases k <;> simp [pts, c₀, d₀, mul_div_cancel₀ _ hw50]
    · refine ⟨w (pt 6) 0, hw60, ?_⟩
      ext k; fin_cases k <;> simp [pts, e₀, f₀, mul_div_cancel₀ _ hw60]
  choose σ hσ_ne hσ_eq using hscale
  -- Helper: any 3 distinct pts i, j, k have nonzero 3×3 determinant
  have hdet3_ne : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
      (Matrix.of (fun t : Fin 3 => ![pts i, pts j, pts k] t)).det ≠ 0 := by
    intro i j k hij hik hjk hdet0
    have hli3 : LinearIndependent F (fun t : Fin 3 => v (![pt i, pt j, pt k] t)) :=
      isArcOn_linearIndependent_s55 hv ![pt i, pt j, pt k]
        (fun t₁ t₂ ht => by
          fin_cases t₁ <;> fin_cases t₂ <;>
            simp [hpt_inj.eq_iff, hij, hik, hjk, hij.symm, hik.symm, hjk.symm] at ht ⊢)
        (fun t => by fin_cases t <;> exact hpt_mem _)
    have hA_inj : Function.Injective A.mulVec := fun x₁ x₂ hx => by
      have h1 := congrArg (A⁻¹.mulVec) hx
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit] using h1
    have hli_w : LinearIndependent F (fun t : Fin 3 => ![w (pt i), w (pt j), w (pt k)] t) := by
      have hcomp : (fun t : Fin 3 => ![w (pt i), w (pt j), w (pt k)] t) =
          A.mulVecLin ∘ (fun t : Fin 3 => v (![pt i, pt j, pt k] t)) := by
        ext t m; fin_cases t <;> rfl
      rw [hcomp]
      exact hli3.map' A.mulVecLin (LinearMap.ker_eq_bot.mpr hA_inj)
    rw [← Matrix.det_transpose] at hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨g, hg_ne, hgmul⟩
    have hsum : ∑ t : Fin 3, (g t * (![σ i, σ j, σ k] t)⁻¹) •
        (![w (pt i), w (pt j), w (pt k)] t) = 0 := by
      have hsum_pts : ∑ t : Fin 3, g t • (![pts i, pts j, pts k] t) = 0 := by
        ext m
        have := congrFun hgmul m
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm] using this
      rw [← hsum_pts]
      refine Finset.sum_congr rfl fun t _ => ?_
      fin_cases t <;>
        simp [hσ_eq, smul_smul, mul_assoc, inv_mul_cancel₀ (hσ_ne _)]
    have hg0 : ∀ t : Fin 3, g t = 0 := fun t => by
      have h0 := Fintype.linearIndependent_iff.mp hli_w _ hsum t
      have hinv : (![σ i, σ j, σ k] t)⁻¹ ≠ 0 := by
        fin_cases t <;> exact inv_ne_zero (hσ_ne _)
      exact (mul_eq_zero.mp h0).resolve_right hinv
    exact hg_ne (funext hg0)
  have ha1 : a - 1 ≠ 0 := by
    intro h
    apply hdet3_ne 2 3 4 (by decide) (by decide) (by decide)
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h
  have hb1 : b - 1 ≠ 0 := by
    intro h
    apply hdet3_ne 1 3 4 (by decide) (by decide) (by decide)
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -h
  have hdc : d₀ - c₀ ≠ 0 := by
    intro h
    apply hdet3_ne 0 3 5 (by decide) (by decide) (by decide)
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h
  have hfe : f₀ - e₀ ≠ 0 := by
    intro h
    apply hdet3_ne 0 3 6 (by decide) (by decide) (by decide)
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h
  have hden : (a - 1) * (b - 1) * (d₀ - c₀) * (f₀ - e₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hb1) hdc) hfe
  -- Helper: Veronese-2 linear independence of P.erase (pt k) implies ver2MatP2 det ≠ 0
  have hver2_det_ne : ∀ (k : Fin 7) (idx : Fin 6 → Fin 7),
      Function.Injective idx → (∀ j, idx j ≠ k) → c (pt k) ≠ 0 →
      (ver2MatP2 (fun j => pts (idx j))).det ≠ 0 := by
    intro k idx hidx_inj hidx_ne hck hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨g, hg_ne, hgmul⟩
    have hli6 := hli6_of_ne (pt k) (hpt_mem k) hck
    have hsum_pts : ∑ j : Fin 6, g j • ver2VecP2 (pts (idx j)) = 0 := by
      ext m
      have := congrFun hgmul m
      simpa [Matrix.mulVec, dotProduct, ver2MatP2, Finset.sum_apply, mul_comm] using this
    -- Pull back via ver2MulVecMapP2 A⁻¹ and σ⁻¹^2
    have hsum_v : ∑ j : Fin 6,
        (g j * (σ (idx j) * σ (idx j))⁻¹) • ver2VecP2 (v (pt (idx j))) = 0 := by
      have hsum_w : ∑ j : Fin 6,
          (g j * (σ (idx j) * σ (idx j))⁻¹) • ver2VecP2 (w (pt (idx j))) = 0 := by
        rw [← hsum_pts]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hσ_eq (idx j), ver2VecP2_smul, smul_smul, mul_assoc,
          inv_mul_cancel₀ (mul_ne_zero (hσ_ne _) (hσ_ne _)), mul_one]
      have hmap := congrArg (ver2MulVecMapP2 A⁻¹) hsum_w
      simp only [map_sum, map_smul, map_zero, ver2MulVecMapP2_ver2VecP2] at hmap
      convert hmap using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
    let e6 : Fin 6 → (P.erase (pt k)) := fun j =>
      ⟨pt (idx j), Finset.mem_erase.mpr ⟨hpt_inj.ne (hidx_ne j), hpt_mem (idx j)⟩⟩
    have he6_inj : Function.Injective e6 := fun j₁ j₂ h =>
      hidx_inj (hpt_inj (by simpa [e6] using Subtype.ext_iff.mp h))
    have hli_idx := hli6.comp e6 he6_inj
    have hg0 : ∀ j : Fin 6, g j = 0 := fun j => by
      have h0 := Fintype.linearIndependent_iff.mp hli_idx _ hsum_v j
      exact (mul_eq_zero.mp h0).resolve_right
        (inv_ne_zero (mul_ne_zero (hσ_ne _) (hσ_ne _)))
    exact hg_ne (funext hg0)
  have hd0_ne : ver2Minor0 a b c₀ d₀ e₀ f₀ ≠ 0 := by
    rw [← ver2MatP2_drop0_det]
    have hmat : ver2MatP2 ![![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c₀, d₀], ![1, e₀, f₀]] =
        ver2MatP2 (fun j => pts ((0 : Fin 7).succAbove j)) := by
      congr 1
    rw [hmat]
    exact hver2_det_ne 0 (0 : Fin 7).succAbove (Fin.succAbove_right_injective)
      (Fin.succAbove_ne 0) (hc_ne_of_ne1 0 (by decide))
  have hd2_ne : ver2Minor2 a b c₀ d₀ e₀ f₀ ≠ 0 := by
    rw [← ver2MatP2_drop2_det]
    have hmat : ver2MatP2 ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1], ![1, a, b], ![1, c₀, d₀], ![1, e₀, f₀]] =
        ver2MatP2 (fun j => pts ((2 : Fin 7).succAbove j)) := by
      congr 1; ext j; fin_cases j <;> rfl
    rw [hmat]
    exact hver2_det_ne 2 (2 : Fin 7).succAbove (Fin.succAbove_right_injective)
      (Fin.succAbove_ne 2) (hc_ne_of_ne1 2 (by decide))
  have hd5_ne : ver2Minor5 a b e₀ f₀ ≠ 0 := by
    rw [← ver2MatP2_drop5_det]
    have hmat : ver2MatP2 ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, e₀, f₀]] =
        ver2MatP2 (fun j => pts ((5 : Fin 7).succAbove j)) := by
      congr 1; ext j; fin_cases j <;> rfl
    rw [hmat]
    exact hver2_det_ne 5 (5 : Fin 7).succAbove (Fin.succAbove_right_injective)
      (Fin.succAbove_ne 5) (hc_ne_of_ne1 5 (by decide))
  have hd6_ne : ver2Minor6 a b c₀ d₀ ≠ 0 := by
    rw [← ver2MatP2_drop6_det]
    have hmat : ver2MatP2 ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c₀, d₀]] =
        ver2MatP2 (fun j => pts ((6 : Fin 7).succAbove j)) := by
      congr 1; ext j; fin_cases j <;> rfl
    rw [hmat]
    exact hver2_det_ne 6 (6 : Fin 7).succAbove (Fin.succAbove_right_injective)
      (Fin.succAbove_ne 6) (hc_ne_of_ne1 6 (by decide))
  -- Transport x' to simplex coordinates: y_sim i j := x' (pt i) (pt j) / (σ i * σ j)^2
  -- Wait: cofForm (A u) (A w) z = det(A) * cofForm u w (A⁻¹ z)!
  -- So cofForm (pts i) (pts j) z = (σ i * σ j)⁻¹ * det(A) * cofForm (v (pt i)) (v (pt j)) (A⁻¹ z)!
  have hcof_mulVec := cofForm_mulVec hA_unit
  let x_sim : Fin 7 → Fin 7 → F := fun i j => x' (pt i) (pt j) * (σ i * σ j) ^ 2
  have hx_sim_sym : ∀ i j, x_sim i j = x_sim j i := fun i j => by
    dsimp only [x_sim]; rw [hx'sym]; ring
  have hx_sim_56 : x_sim 5 6 = 0 := by simp [x_sim, hx'56]
  have hx_sim_S2 : ∀ i : Fin 7, ∀ u₁ u₂ : Fin 3,
      ∑ j ∈ (univ : Finset (Fin 7)).erase i,
        x_sim i j * cofForm (pts i) (pts j) (Pi.single u₁ 1) *
          cofForm (pts i) (pts j) (Pi.single u₂ 1) = 0 := by
    intro i u₁ u₂
    have hA_det_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp hA_unit
    have h1 := hx'S2 (pt i) (hpt_mem i) (A⁻¹.mulVec (Pi.single u₁ 1)) (A⁻¹.mulVec (Pi.single u₂ 1))
    -- Reindex P.erase (pt i) by univ.erase i
    have hbij : ∑ j ∈ (univ : Finset (Fin 7)).erase i,
          x_sim i j * cofForm (pts i) (pts j) (Pi.single u₁ 1) *
            cofForm (pts i) (pts j) (Pi.single u₂ 1) =
        A.det ^ 2 * ∑ z ∈ P.erase (pt i),
          x' (pt i) z * cofForm (v (pt i)) (v z) (A⁻¹.mulVec (Pi.single u₁ 1)) *
            cofForm (v (pt i)) (v z) (A⁻¹.mulVec (Pi.single u₂ 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => pt j) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_erase.mpr ⟨hpt_inj.ne (Finset.mem_erase.mp hj).1, hpt_mem j⟩
      · intro j₁ _ j₂ _ h; exact hpt_inj h
      · intro z hz
        have hzP : z ∈ P := Finset.mem_of_mem_erase hz
        refine ⟨eqP.symm ⟨z, hzP⟩, ?_, by simp [pt]⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have : z = pt i := by
          have := congrArg (fun t => (eqP t).1) heq
          simpa [pt] using this
        exact (Finset.mem_erase.mp hz).1 this
      · intro j _
        have hcof_pt : ∀ z : Fin 3 → F,
            σ i * σ j * cofForm (pts i) (pts j) z =
              A.det * cofForm (v (pt i)) (v (pt j)) (A⁻¹.mulVec z) := by
          intro z
          rw [← hcof_mulVec]
          change σ i * σ j * cofForm (pts i) (pts j) z = cofForm (w (pt i)) (w (pt j)) z
          rw [hσ_eq i, hσ_eq j]
          simp only [cofForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
          ring
        have h1' := hcof_pt (Pi.single u₁ 1)
        have h2' := hcof_pt (Pi.single u₂ 1)
        calc x_sim i j * cofForm (pts i) (pts j) (Pi.single u₁ 1) *
              cofForm (pts i) (pts j) (Pi.single u₂ 1)
            = x' (pt i) (pt j) *
                (σ i * σ j * cofForm (pts i) (pts j) (Pi.single u₁ 1)) *
                (σ i * σ j * cofForm (pts i) (pts j) (Pi.single u₂ 1)) := by
              simp only [x_sim]; ring
          _ = x' (pt i) (pt j) *
                (A.det * cofForm (v (pt i)) (v (pt j)) (A⁻¹.mulVec (Pi.single u₁ 1))) *
                (A.det * cofForm (v (pt i)) (v (pt j)) (A⁻¹.mulVec (Pi.single u₂ 1))) := by
              rw [h1', h2']
          _ = _ := by ring
    rw [hbij, h1, mul_zero]
  have hx_sim_zero := simplex_S2_P2_seven_vanish_of_one_zero h2 a b c₀ d₀ e₀ f₀
    ha hb hc₀ hd₀ he₀ hf₀ hden hd0_ne hd2_ne hd5_ne hd6_ne
    x_sim hx_sim_sym hx_sim_56 hx_sim_S2
  intro y hy z hz hyz
  let i := eqP.symm ⟨y, hy⟩
  let j := eqP.symm ⟨z, hz⟩
  have hij : i ≠ j := fun h => hyz (by
    have := congrArg (fun t => (eqP t).1) h
    simpa [i, j] using this)
  have h0 : x_sim i j = 0 := hx_sim_zero i j hij
  have hσ2 : (σ i * σ j) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (hσ_ne i) (hσ_ne j))
  have hx'0 : x' (pt i) (pt j) = 0 := (mul_eq_zero.mp h0).resolve_right hσ2
  have hpti : pt i = y := by simp [pt, i]
  have hptj : pt j = z := by simp [pt, j]
  rw [hpti, hptj] at hx'0
  exact sub_eq_zero.mp hx'0

end

/-! ## Section 3: Characteristic-Free `ℙ^3` `8`-Arc `S_2` Rigidity (Theorem 55.3)

We prove that over any field `F` with `(2 : F) ≠ 0`, on any `8`-arc `Y ⊂ ℙ^3(F)`:
1. (`quadric_pencil_at_most_two_cone_vertices_on_8arc`): If `¬ HasVer2Dep Y v` (so the quadrics
   vanishing on `Y` form a `2`-dimensional pencil), then at most `2` points `p ∈ Y` have a conic
   projection `π_p(Y \ {p})`.
2. (`char_ne_two_S2_P3_eight_implies_ver2_dep`): Gluing `3` non-conic projections via Theorem 55.2
   proves that any nonzero solution to `StarTensorSystem 2 Y α x` forces `HasVer2Dep Y v`. -/

section Theorem55_3

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- A point `p ∈ Y` has a conic projection if projecting `Y.erase p` from `v p` (using some
    nonzero coordinate `i₀`) lands in a proper subspace of the `6`-dimensional Veronese-`2`
    space of `ℙ^2`. -/
def HasConicProj (Y : Finset X) (v : X → (Fin 4 → F)) (p : X) : Prop :=
  ∃ i₀ : Fin 4, v p i₀ ≠ 0 ∧
    Submodule.span F (Set.range (fun y : Y.erase p =>
      ver2VecP2 (projAlong (v p) i₀ (v y.1)))) ≠ ⊤

/-- Helper: a nonzero linear form on `F³` vanishes on at most `2` points of a `ℙ^2`-arc. -/
private lemma card_filter_linearForm_eq_zero_le_two [DecidableEq F] {S : Finset X}
    {v : X → (Fin 3 → F)} (hv : IsArcOn S v) (L : (Fin 3 → F) →ₗ[F] F) (hL : L ≠ 0) :
    (S.filter (fun y => L (v y) = 0)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
  have hTS : T ⊆ S := hTsub.trans (Finset.filter_subset _ _)
  let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  have hli : LinearIndependent F (fun i : Fin 3 => v (eT i).1) :=
    isArcOn_linearIndependent_s55 hv (fun i => (eT i).1)
      (fun i j h => eT.injective (Subtype.ext h)) (fun i => hTS (eT i).2)
  have hspan : Submodule.span F (Set.range (fun i : Fin 3 => v (eT i).1)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  apply hL
  apply LinearMap.ext
  intro u
  have hu : u ∈ Submodule.span F (Set.range (fun i : Fin 3 => v (eT i).1)) := by
    rw [hspan]; trivial
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy])
    (fun r _ _ hx => by simp [hx]) hu
  rintro _ ⟨i, rfl⟩
  exact (Finset.mem_filter.mp (hTsub (eT i).2)).2

/-- Helper: a quadratic `a * t^2 + b * t + c = 0` with `a ≠ 0` has at most `2` roots in a field. -/
private lemma quad_at_most_two_roots {a b c r₁ r₂ r₃ : F} (ha : a ≠ 0)
    (h1 : a * r₁ ^ 2 + b * r₁ + c = 0)
    (h2 : a * r₂ ^ 2 + b * r₂ + c = 0)
    (h3 : a * r₃ ^ 2 + b * r₃ + c = 0) :
    r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃ := by
  by_contra h
  push Not at h
  rcases h with ⟨h12, h13, h23⟩
  have heq12 : (r₁ - r₂) * (a * (r₁ + r₂) + b) = 0 := by linear_combination h1 - h2
  have heq13 : (r₁ - r₃) * (a * (r₁ + r₃) + b) = 0 := by linear_combination h1 - h3
  have hs12 : a * (r₁ + r₂) + b = 0 := (mul_eq_zero.mp heq12).resolve_left (sub_ne_zero.mpr h12)
  have hs13 : a * (r₁ + r₃) + b = 0 := (mul_eq_zero.mp heq13).resolve_left (sub_ne_zero.mpr h13)
  have hdiff : a * (r₂ - r₃) = 0 := by linear_combination hs12 - hs13
  exact (mul_eq_zero.mp hdiff).elim ha (sub_ne_zero.mpr h23)

/-- **Conic Nondegeneracy on a `5`-Arc in `ℙ^2`** (`(2 : F) ≠ 0`):
    Any nonzero symmetric `3 × 3` matrix `A` whose quadratic form vanishes on a `5`-arc in `ℙ^2`
    must be nonsingular (`A.det ≠ 0`). -/
private lemma symQuadP2_nondegenerate_of_five_arc (h2 : (2 : F) ≠ 0)
    {S : Finset X} (hScard : S.card = 5) {v : X → (Fin 3 → F)} (hv : IsArcOn S v)
    {A : Matrix (Fin 3) (Fin 3) F} (hAsym : Aᵀ = A) (hAne : A ≠ 0)
    (hvan : ∀ y ∈ S, dotProduct (v y) (A.mulVec (v y)) = 0) :
    A.det ≠ 0 := by
  classical
  intro hdet0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨w, hw_ne, hAw⟩
  have hex_i : ∃ i₀ : Fin 3, w i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hw_ne (funext h)
  rcases hex_i with ⟨i₀, hwi₀⟩
  let P : Matrix (Fin 3) (Fin 3) F :=
    Matrix.of fun r c =>
      match c with
      | 0 => w r
      | 1 => if r = i₀.succAbove 0 then 1 else 0
      | 2 => if r = i₀.succAbove 1 then 1 else 0
  have hPunit : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]
    fin_cases i₀ <;>
    · rw [Matrix.det_fin_three]
      simp only [P, Matrix.of_apply, Fin.succAbove, Fin.lt_def]
      norm_num
      simpa using hwi₀
  let B : Matrix (Fin 3) (Fin 3) F := Pᵀ * A * P
  have hBsym : Bᵀ = B := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hAsym, Matrix.mul_assoc]
  have hBne : B ≠ 0 := by
    intro hB0
    apply hAne
    have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
    have hPTunit : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hPunit
    have hPTinv : Pᵀ⁻¹ * Pᵀ = 1 := Matrix.nonsing_inv_mul Pᵀ hPTunit
    calc A = Pᵀ⁻¹ * B * P⁻¹ := by
            simp only [B, Matrix.mul_assoc, hPinv, Matrix.mul_one]
            rw [← Matrix.mul_assoc, hPTinv, Matrix.one_mul]
      _ = Pᵀ⁻¹ * 0 * P⁻¹ := by rw [hB0]
      _ = 0 := by simp
  have hP0 : P.mulVec ![1, 0, 0] = w := by
    ext r; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hBcol0 : ∀ r : Fin 3, B r 0 = 0 := by
    intro r
    have h1 : B.mulVec ![1, 0, 0] = 0 := by
      simp only [B, ← Matrix.mulVec_mulVec, hP0, hAw, Matrix.mulVec_zero]
    have hr := congrFun h1 r
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hr
  have hBrow0 : ∀ c : Fin 3, B 0 c = 0 := fun c => by
    have := congrFun (congrFun hBsym c) 0
    simpa [Matrix.transpose_apply, hBcol0 c] using this
  have hnot_two_lines : ∀ L₁ L₂ : (Fin 3 → F) →ₗ[F] F, L₁ ≠ 0 → L₂ ≠ 0 →
      ¬ (∀ y ∈ S, L₁ (v y) = 0 ∨ L₂ (v y) = 0) := by
    intro L₁ L₂ hL₁ hL₂ hcov
    have hsub : S ⊆ S.filter (fun y => L₁ (v y) = 0) ∪ S.filter (fun y => L₂ (v y) = 0) := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hcov y hy with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := card_filter_linearForm_eq_zero_le_two hv L₁ hL₁
    have h2' := card_filter_linearForm_eq_zero_le_two hv L₂ hL₂
    omega
  let c1 : (Fin 3 → F) →ₗ[F] F := (LinearMap.proj 1).comp P⁻¹.mulVecLin
  let c2 : (Fin 3 → F) →ₗ[F] F := (LinearMap.proj 2).comp P⁻¹.mulVecLin
  have hc_lin_ne : ∀ (α β : F), (α ≠ 0 ∨ β ≠ 0) → α • c1 + β • c2 ≠ 0 := by
    intro α β hαβ h0
    have hev : ∀ k : Fin 3, (α • c1 + β • c2) (P.mulVec (Pi.single k 1)) = 0 := fun k => by
      rw [h0]; rfl
    have h1 : (α • c1 + β • c2) (P.mulVec (Pi.single 1 1)) = α := by
      simp only [c1, c2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul P hPunit, Matrix.one_mulVec, Pi.single_apply, smul_eq_mul]
      norm_num
    have h2' : (α • c1 + β • c2) (P.mulVec (Pi.single 2 1)) = β := by
      simp only [c1, c2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul P hPunit, Matrix.one_mulVec, Pi.single_apply, smul_eq_mul]
      norm_num
    rcases hαβ with hα | hβ
    · exact hα (h1 ▸ hev 1)
    · exact hβ (h2' ▸ hev 2)
  have hq : ∀ y ∈ S,
      B 1 1 * c1 (v y) ^ 2 + 2 * B 1 2 * c1 (v y) * c2 (v y) + B 2 2 * c2 (v y) ^ 2 = 0 := by
    intro y hy
    let u := P⁻¹.mulVec (v y)
    have hPu : P.mulVec u = v y := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPunit, Matrix.one_mulVec]
    have h0 : dotProduct u (B.mulVec u) = 0 := by
      calc dotProduct u (B.mulVec u)
          = dotProduct u (Pᵀ.mulVec (A.mulVec (P.mulVec u))) := by
              simp only [B, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct (u ᵥ* Pᵀ) (A.mulVec (P.mulVec u)) := Matrix.dotProduct_mulVec u Pᵀ _
        _ = dotProduct (P.mulVec u) (A.mulVec (P.mulVec u)) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct (v y) (A.mulVec (v y)) := by rw [hPu]
        _ = 0 := hvan y hy
    have hB21 : B 2 1 = B 1 2 := by
      have := congrFun (congrFun hBsym 1) 2
      simpa [Matrix.transpose_apply] using this
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hBrow0, hBcol0, hB21] at h0
    have hc1u : c1 (v y) = u 1 := rfl
    have hc2u : c2 (v y) = u 2 := rfl
    rw [hc1u, hc2u]
    linear_combination h0
  by_cases hB11 : B 1 1 = 0
  · have hB12_or_22 : 2 * B 1 2 ≠ 0 ∨ B 2 2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      rcases hboth with ⟨h12', h22⟩
      have h12 : B 1 2 = 0 := (mul_eq_zero.mp h12').resolve_left h2
      have h21 : B 2 1 = 0 := by
        have := congrFun (congrFun hBsym 1) 2
        simpa [Matrix.transpose_apply, h12] using this
      apply hBne
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [hBrow0, hBcol0, hB11, h12, h21, h22]
    apply hnot_two_lines c2 ((2 * B 1 2) • c1 + B 2 2 • c2)
      (by simpa using hc_lin_ne 0 1 (Or.inr one_ne_zero))
      (hc_lin_ne (2 * B 1 2) (B 2 2) hB12_or_22)
    intro y hy
    have hyq := hq y hy
    rw [hB11, zero_mul, zero_add] at hyq
    have hfac : c2 (v y) * (2 * B 1 2 * c1 (v y) + B 2 2 * c2 (v y)) = 0 := by
      linear_combination hyq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [LinearMap.add_apply, LinearMap.smul_apply] using h)
  · let R : Finset F := (S.filter (fun y => c2 (v y) ≠ 0)).image (fun y => c1 (v y) / c2 (v y))
    have hR_root : ∀ r ∈ R, B 1 1 * r ^ 2 + (2 * B 1 2) * r + B 2 2 = 0 := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨y, hyf, rfl⟩
      rcases Finset.mem_filter.mp hyf with ⟨hyS, hc2ne⟩
      have hyq := hq y hyS
      have hmul : (B 1 1 * (c1 (v y) / c2 (v y)) ^ 2 + 2 * B 1 2 * (c1 (v y) / c2 (v y)) + B 2 2) *
          c2 (v y) ^ 2 = 0 := by
        have h1 : (c1 (v y) / c2 (v y)) * c2 (v y) = c1 (v y) := div_mul_cancel₀ _ hc2ne
        calc (B 1 1 * (c1 (v y) / c2 (v y)) ^ 2 + 2 * B 1 2 * (c1 (v y) / c2 (v y)) + B 2 2) *
              c2 (v y) ^ 2
            = B 1 1 * ((c1 (v y) / c2 (v y)) * c2 (v y)) ^ 2 +
              2 * B 1 2 * ((c1 (v y) / c2 (v y)) * c2 (v y)) * c2 (v y) + B 2 2 * c2 (v y) ^ 2 := by
              ring
          _ = B 1 1 * c1 (v y) ^ 2 + 2 * B 1 2 * c1 (v y) * c2 (v y) + B 2 2 * c2 (v y) ^ 2 := by
              rw [h1]
          _ = 0 := hyq
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hc2ne)
    have hRcard : R.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
      let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
      have h12 : (eT 0).1 ≠ (eT 1).1 := fun h => by
        have := eT.injective (Subtype.ext h); exact absurd this (by decide)
      have h13 : (eT 0).1 ≠ (eT 2).1 := fun h => by
        have := eT.injective (Subtype.ext h); exact absurd this (by decide)
      have h23 : (eT 1).1 ≠ (eT 2).1 := fun h => by
        have := eT.injective (Subtype.ext h); exact absurd this (by decide)
      rcases quad_at_most_two_roots hB11
          (hR_root _ (hTsub (eT 0).2)) (hR_root _ (hTsub (eT 1).2)) (hR_root _ (hTsub (eT 2).2)) with
          h | h | h
      · exact h12 h
      · exact h13 h
      · exact h23 h
    have hex_pair : ∃ r₁ r₂ : F, ∀ r ∈ R, r = r₁ ∨ r = r₂ := by
      rcases Nat.le_iff_lt_or_eq.mp hRcard with hlt | heq
      · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
        · have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
          exact ⟨0, 0, fun r hr => absurd (hR0 ▸ hr) (Finset.notMem_empty r)⟩
        · rcases Finset.card_eq_one.mp h1 with ⟨r₁, hr₁⟩
          exact ⟨r₁, r₁, fun r hr => Or.inl (Finset.mem_singleton.mp (hr₁ ▸ hr))⟩
      · rcases Finset.card_eq_two.mp heq with ⟨r₁, r₂, _, hr12⟩
        exact ⟨r₁, r₂, fun r hr => by simpa [hr12] using hr⟩
    rcases hex_pair with ⟨r₁, r₂, hcovR⟩
    apply hnot_two_lines (c1 + (-r₁) • c2) (c1 + (-r₂) • c2)
      (by simpa using hc_lin_ne 1 (-r₁) (Or.inl one_ne_zero))
      (by simpa using hc_lin_ne 1 (-r₂) (Or.inl one_ne_zero))
    intro y hy
    by_cases hc2y : c2 (v y) = 0
    · have hc1y : c1 (v y) = 0 := by
        have hyq := hq y hy
        rw [hc2y] at hyq
        have : B 1 1 * c1 (v y) ^ 2 = 0 := by linear_combination hyq
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left hB11)
      exact Or.inl (by simp [hc1y, hc2y])
    · have hmemR : c1 (v y) / c2 (v y) ∈ R :=
        Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hc2y⟩, rfl⟩
      rcases hcovR _ hmemR with h | h
      · left
        have h1 : c1 (v y) = r₁ * c2 (v y) := by
          have := congrArg (· * c2 (v y)) h; simpa [div_mul_cancel₀ _ hc2y] using this
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1]; ring
      · right
        have h1 : c1 (v y) = r₂ * c2 (v y) := by
          have := congrArg (· * c2 (v y)) h; simpa [div_mul_cancel₀ _ hc2y] using this
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1]; ring

/-- Helper: build the `4 × 4` symmetric cone matrix `Q` vanishing on `Y` with exact kernel `F • v p`
    from a conic projection at `p ∈ Y`. -/
private lemma exists_cone_quadric_of_hasConicProj (h2 : (2 : F) ≠ 0)
    {Y : Finset X} (hYcard : Y.card = 8) {v : X → (Fin 4 → F)} (hv : IsArcOn Y v)
    {p : X} (hp : p ∈ Y) (hconic : HasConicProj Y v p) :
    ∃ Q : Matrix (Fin 4) (Fin 4) F,
      Qᵀ = Q ∧
      (∀ y ∈ Y, dotProduct (v y) (Q.mulVec (v y)) = 0) ∧
      (∀ w : Fin 4 → F, Q.mulVec w = 0 ↔ ∃ c : F, w = c • v p) := by
  rcases hconic with ⟨i₀, hi₀, hnot_top⟩
  let V := Submodule.span F (Set.range (fun y : Y.erase p =>
    ver2VecP2 (projAlong (v p) i₀ (v y.1))))
  have hVlt : Module.finrank F V < 6 := by
    have hle : Module.finrank F V ≤ Module.finrank F (Fin 6 → F) := Submodule.finrank_le V
    rw [Module.finrank_fin_fun] at hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      exact hnot_top (Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun]))
  let qmap : (Fin 6 → F) →ₗ[F] ((Fin 6 → F) ⧸ V) := Submodule.mkQ V
  have hquot_pos : 0 < Module.finrank F ((Fin 6 → F) ⧸ V) := by
    have hr := Submodule.finrank_quotient_add_finrank V
    rw [Module.finrank_fin_fun] at hr
    omega
  let bq := Module.finBasis F ((Fin 6 → F) ⧸ V)
  let φ : ((Fin 6 → F) ⧸ V) →ₗ[F] F := bq.coord ⟨0, hquot_pos⟩
  let ψ : (Fin 6 → F) →ₗ[F] F := φ.comp qmap
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    rcases Submodule.mkQ_surjective V (bq ⟨0, hquot_pos⟩) with ⟨u, hu⟩
    have h1 := congrArg (fun g => g u) h0
    have h2' : ψ u = 1 := by
      change bq.coord ⟨0, hquot_pos⟩ (Submodule.mkQ V u) = 1
      rw [hu, bq.coord_apply, bq.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero (h2'.symm.trans h1)
  have hψ_van : ∀ y ∈ Y.erase p, ψ (ver2VecP2 (projAlong (v p) i₀ (v y))) = 0 := by
    intro y hy
    have hmem : ver2VecP2 (projAlong (v p) i₀ (v y)) ∈ V :=
      Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
    change φ (Submodule.mkQ V (ver2VecP2 (projAlong (v p) i₀ (v y)))) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hmem, map_zero]
  let f : Fin 6 → F := fun k => ψ (Pi.single k 1)
  have hf_eq : ∀ z : Fin 6 → F, ψ z = ∑ k : Fin 6, f k * z k := by
    intro z
    have hz : z = ∑ k : Fin 6, z k • Pi.single k (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    simp only [map_sum, map_smul, smul_eq_mul, f]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  let A : Matrix (Fin 3) (Fin 3) F :=
    Matrix.of ![![f 0, f 3 / 2, f 4 / 2],
                ![f 3 / 2, f 1, f 5 / 2],
                ![f 4 / 2, f 5 / 2, f 2]]
  have hAsym : Aᵀ = A := by ext r c; fin_cases r <;> fin_cases c <;> rfl
  have hAquad : ∀ u : Fin 3 → F, dotProduct u (A.mulVec u) = ψ (ver2VecP2 u) := by
    intro u
    rw [hf_eq]
    simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_six,
      ver2VecP2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [h2]
    ring
  have hAne : A ≠ 0 := by
    intro hA0
    apply hψ_ne
    ext k
    have hfk : f k = 0 := by
      fin_cases k
      · exact congrFun (congrFun hA0 0) 0
      · exact congrFun (congrFun hA0 1) 1
      · exact congrFun (congrFun hA0 2) 2
      · have h := congrFun (congrFun hA0 0) 1
        simpa [A, div_eq_zero_iff, h2] using h
      · have h := congrFun (congrFun hA0 0) 2
        simpa [A, div_eq_zero_iff, h2] using h
      · have h := congrFun (congrFun hA0 1) 2
        simpa [A, div_eq_zero_iff, h2] using h
    simpa [f] using hfk
  have her_card : (Y.erase p).card = 7 := by rw [Finset.card_erase_of_mem hp, hYcard]
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (Y.erase p).card)
  have hSarc : IsArcOn S (fun y => projAlong (v p) i₀ (v y)) := fun T hTcard hT =>
    isArcOn_projAlong hv hp hi₀ T hTcard (hT.trans hSsub)
  have hAdet : A.det ≠ 0 :=
    symQuadP2_nondegenerate_of_five_arc h2 hScard hSarc hAsym hAne fun y hy => by
      rw [hAquad]; exact hψ_van y (hSsub hy)
  let M : Matrix (Fin 3) (Fin 4) F := Matrix.of fun j k => projAlong (v p) i₀ (Pi.single k 1) j
  have hM_mulVec : ∀ w : Fin 4 → F, M.mulVec w = projAlong (v p) i₀ w := by
    intro w
    have hw : w = ∑ k : Fin 4, w k • Pi.single k (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    ext j
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  let Q : Matrix (Fin 4) (Fin 4) F := Mᵀ * A * M
  refine ⟨Q, ?_, ?_, ?_⟩
  · simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hAsym, Matrix.mul_assoc]
  · intro y hy
    have hq_eq : dotProduct (v y) (Q.mulVec (v y)) =
        dotProduct (projAlong (v p) i₀ (v y)) (A.mulVec (projAlong (v p) i₀ (v y))) := by
      calc dotProduct (v y) (Q.mulVec (v y))
          = dotProduct (v y) (Mᵀ.mulVec (A.mulVec (M.mulVec (v y)))) := by
              simp only [Q, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct (v y ᵥ* Mᵀ) (A.mulVec (M.mulVec (v y))) := Matrix.dotProduct_mulVec (v y) Mᵀ _
        _ = dotProduct (M.mulVec (v y)) (A.mulVec (M.mulVec (v y))) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct (projAlong (v p) i₀ (v y)) (A.mulVec (projAlong (v p) i₀ (v y))) := by
              rw [hM_mulVec]
    rw [hq_eq]
    by_cases hyp : y = p
    · subst hyp; simp [projAlong_self hi₀]
    · rw [hAquad]; exact hψ_van y (Finset.mem_erase.mpr ⟨hyp, hy⟩)
  · intro w
    constructor
    · intro hQw
      have hMT_inj : ∀ u : Fin 3 → F, Mᵀ.mulVec u = 0 → u = 0 := by
        intro u hu
        ext j
        have hdot : dotProduct (sectionAt i₀ (Pi.single j 1)) (Mᵀ.mulVec u) = 0 := by
          rw [hu, dotProduct_zero]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hM_mulVec,
          projAlong_sectionAt] at hdot
        simpa [dotProduct, Pi.single_apply] using hdot
      have hAMw : A.mulVec (M.mulVec w) = 0 := hMT_inj _ (by
        simpa only [Q, ← Matrix.mulVec_mulVec] using hQw)
      have hMw : M.mulVec w = 0 := by
        by_contra hne
        exact hAdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨M.mulVec w, hne, hAMw⟩)
      rw [hM_mulVec] at hMw
      refine ⟨w i₀ / v p i₀, ?_⟩
      have hd := vec_decomp_projAlong hi₀ w
      rw [hMw, map_zero, zero_add] at hd
      exact hd
    · rintro ⟨c, rfl⟩
      simp only [Q, ← Matrix.mulVec_mulVec, hM_mulVec, map_smul, projAlong_self hi₀,
        smul_zero, Matrix.mulVec_zero]

/-- **Theorem 55.3a (Quadric Pencil Cone-Vertex Bound on `8`-Arcs in `ℙ^3`)**:
    Over any field `F` with `(2 : F) ≠ 0`, on any `8`-arc `Y ⊂ ℙ^3(F)` with `¬ HasVer2Dep Y v`,
    at most `2` points `p ∈ Y` can have a conic projection (`HasConicProj Y v p`). -/
theorem quadric_pencil_at_most_two_cone_vertices_on_8arc (h2 : (2 : F) ≠ 0)
    {Y : Finset X} (hYcard : Y.card = 8) {v : X → (Fin 4 → F)} (hv : IsArcOn Y v)
    (hno : ¬ HasVer2Dep Y v)
    {p q r : X} (hp : p ∈ Y) (hq : q ∈ Y) (hr : r ∈ Y)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (HasConicProj Y v p ∧ HasConicProj Y v q ∧ HasConicProj Y v r) := by
  rintro ⟨hcp, hcq, hcr⟩
  obtain ⟨Qp, hQp_sym, hQp_van, hQp_ker⟩ := exists_cone_quadric_of_hasConicProj h2 hYcard hv hp hcp
  obtain ⟨Qq, hQq_sym, hQq_van, hQq_ker⟩ := exists_cone_quadric_of_hasConicProj h2 hYcard hv hq hcq
  obtain ⟨Qr, hQr_sym, hQr_van, hQr_ker⟩ := exists_cone_quadric_of_hasConicProj h2 hYcard hv hr hcr
  let toSym : Matrix (Fin 4) (Fin 4) F →ₗ[F] (SymPair4 → F) :=
    { toFun := fun Q s => if s.1.1 = s.1.2 then Q s.1.1 s.1.2 else 2 * Q s.1.1 s.1.2
      map_add' := fun Q₁ Q₂ => by ext s; simp only [Pi.add_apply]; split_ifs <;> simp [Matrix.add_apply, mul_add]
      map_smul' := fun c Q => by ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [Matrix.smul_apply, smul_eq_mul]; ring }
  have htoSym_dot : ∀ Q : Matrix (Fin 4) (Fin 4) F, Qᵀ = Q → ∀ u : Fin 4 → F,
      ∑ s : SymPair4, toSym Q s * ver2Vec u s = dotProduct u (Q.mulVec u) := by
    intro Q hQsym u
    have hQij : ∀ i j : Fin 4, Q j i = Q i j := fun i j => by
      have := congrFun (congrFun hQsym i) j
      simpa [Matrix.transpose_apply] using this
    simp only [toSym, LinearMap.coe_mk, AddHom.coe_mk, ver2Vec, dotProduct, Matrix.mulVec,
      Fin.sum_univ_four]
    have hsum10 : ∀ g : SymPair4 → F, ∑ s : SymPair4, g s =
        g ⟨(0, 0), by decide⟩ + g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ +
        g ⟨(0, 3), by decide⟩ + g ⟨(1, 1), by decide⟩ + g ⟨(1, 2), by decide⟩ +
        g ⟨(1, 3), by decide⟩ + g ⟨(2, 2), by decide⟩ + g ⟨(2, 3), by decide⟩ +
        g ⟨(3, 3), by decide⟩ := by
      intro g
      have huniv : (Finset.univ : Finset SymPair4) =
          {⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
           ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 2), by decide⟩,
           ⟨(2, 3), by decide⟩, ⟨(3, 3), by decide⟩} := by decide
      rw [huniv]
      simp [Finset.sum_insert, add_assoc]
    rw [hsum10]
    simp only [hQij 0 1, hQij 0 2, hQij 0 3, hQij 1 2, hQij 1 3, hQij 2 3]
    norm_num
    ring
  have htoSym_inj : ∀ Q : Matrix (Fin 4) (Fin 4) F, Qᵀ = Q → toSym Q = 0 → Q = 0 := by
    intro Q hQsym h0
    have hQij : ∀ i j : Fin 4, Q j i = Q i j := fun i j => by
      have := congrFun (congrFun hQsym i) j
      simpa [Matrix.transpose_apply] using this
    ext i j
    rcases le_total i j with hij | hji
    · have hs := congrFun h0 ⟨(i, j), hij⟩
      simp only [toSym, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hs
      split_ifs at hs
      · exact hs
      · exact (mul_eq_zero.mp hs).resolve_left h2
    · rw [← hQij i j]
      have hs := congrFun h0 ⟨(j, i), hji⟩
      simp only [toSym, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hs
      split_ifs at hs
      · exact hs
      · exact (mul_eq_zero.mp hs).resolve_left h2
  let E : (SymPair4 → F) →ₗ[F] (Y → F) :=
    { toFun := fun q y => ∑ s : SymPair4, q s * ver2Vec (v y.1) s
      map_add' := fun q₁ q₂ => by ext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by ext y; simp [Finset.mul_sum, mul_assoc] }
  have hE_surj : LinearMap.range E = ⊤ := by
    let L : (Y → F) →ₗ[F] (SymPair4 → F) := Fintype.linearCombination F (fun y : Y => ver2Vec (v y.1))
    have hL_inj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      by_contra hc_ne
      apply hno
      have hc_ex : ∃ y : Y, c y ≠ 0 := by
        by_contra h; push Not at h; exact hc_ne (funext h)
      rcases hc_ex with ⟨y₀, hy₀⟩
      refine ⟨fun y => if hy : y ∈ Y then c ⟨y, hy⟩ else 0, ⟨y₀.1, y₀.2, by simpa [y₀.2] using hy₀⟩, ?_⟩
      have hsum : ∑ y : Y, c y • ver2Vec (v y.1) = 0 := by
        simpa [L, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hc
      intro i j
      have hpair : ∑ y : Y, c y * (v y.1 i * v y.1 j) = 0 := by
        rcases le_total i j with hij | hji
        · have := congrFun hsum ⟨(i, j), hij⟩
          simpa [ver2Vec, Finset.sum_apply] using this
        · have := congrFun hsum ⟨(j, i), hji⟩
          simpa [ver2Vec, Finset.sum_apply, mul_comm (v _ i) (v _ j)] using this
      rw [← Finset.sum_attach Y]
      convert hpair using 1
      refine Finset.sum_congr rfl fun y _ => by simp [y.2]
    have hL_rk : Module.finrank F (LinearMap.range L) = 8 := by
      rw [LinearMap.finrank_range_of_inj hL_inj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hYcard]
    apply Submodule.eq_top_of_finrank_eq
    have hE_rk : Module.finrank F (LinearMap.range E) = 8 := by
      let M : Matrix Y SymPair4 F := fun y s => ver2Vec (v y.1) s
      have hE_eq : E = M.mulVecLin := by
        apply LinearMap.ext; intro q; funext y
        simp only [E, LinearMap.coe_mk, AddHom.coe_mk, M]
        refine Finset.sum_congr rfl fun s _ => mul_comm _ _
      have hL_eq : L = Mᵀ.mulVecLin := by
        apply LinearMap.ext; intro c; funext s
        simp only [L, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M]
        refine Finset.sum_congr rfl fun y _ => mul_comm _ _
      have hrt : Module.finrank F (LinearMap.range M.mulVecLin) =
          Module.finrank F (LinearMap.range Mᵀ.mulVecLin) := by
        simpa [Matrix.rank] using (Matrix.rank_transpose M).symm
      rw [hE_eq, hrt, ← hL_eq, hL_rk]
    rw [hE_rk, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hYcard]
  have hkerE_dim : Module.finrank F (LinearMap.ker E) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker E
    rw [hE_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hYcard,
      Module.finrank_fintype_fun_eq_card, symPair4_card] at hrn
    omega
  have hmem_ker : ∀ Q : Matrix (Fin 4) (Fin 4) F, Qᵀ = Q →
      (∀ y ∈ Y, dotProduct (v y) (Q.mulVec (v y)) = 0) → toSym Q ∈ LinearMap.ker E := by
    intro Q hQsym hQvan
    rw [LinearMap.mem_ker]
    ext y
    change ∑ s : SymPair4, toSym Q s * ver2Vec (v y.1) s = 0
    rw [htoSym_dot Q hQsym (v y.1), hQvan y.1 y.2]
  let qp : LinearMap.ker E := ⟨toSym Qp, hmem_ker Qp hQp_sym hQp_van⟩
  let qq : LinearMap.ker E := ⟨toSym Qq, hmem_ker Qq hQq_sym hQq_van⟩
  let qr : LinearMap.ker E := ⟨toSym Qr, hmem_ker Qr hQr_sym hQr_van⟩
  have hdep : ¬ LinearIndependent F (![qp, qq, qr] : Fin 3 → LinearMap.ker E) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hkerE_dim] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨coef, hsum_ker, ⟨k₀, hk₀⟩⟩
  have hlin_Q : coef 0 • Qp + coef 1 • Qq + coef 2 • Qr = 0 := by
    apply htoSym_inj _ (by simp [hQp_sym, hQq_sym, hQr_sym])
    have h1 := congrArg Subtype.val hsum_ker
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero, qp, qq, qr] at h1
    simpa [map_add, map_smul] using h1
  have hnot_smul : ∀ {a b : X}, a ∈ Y → b ∈ Y → a ≠ b → ∀ c : F, v a ≠ c • v b := by
    intro a b ha hb hab c hsm
    have hrem : ((Y.erase a).erase b).card = 6 := by
      have hb' : b ∈ Y.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hYcard]
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ ((Y.erase a).erase b).card)
    rcases Finset.card_eq_two.mp hUcard with ⟨u₁, u₂, hu12, rfl⟩
    have hu1_mem := hUsub (by simp : u₁ ∈ ({u₁, u₂} : Finset X))
    have hu2_mem := hUsub (by simp : u₂ ∈ ({u₁, u₂} : Finset X))
    have hli4 := isArcOn_linearIndependent_s55 hv ![a, b, u₁, u₂]
      (fun i j h => by
        have hu1b : u₁ ≠ b := (Finset.mem_erase.mp hu1_mem).1
        have hu1a : u₁ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu1_mem).2).1
        have hu2b : u₂ ≠ b := (Finset.mem_erase.mp hu2_mem).1
        have hu2a : u₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_mem).2).1
        fin_cases i <;> fin_cases j <;>
          simp [hab, hab.symm, hu12, hu12.symm, hu1a, hu1a.symm, hu1b, hu1b.symm,
            hu2a, hu2a.symm, hu2b, hu2b.symm] at h ⊢)
      (fun i => by
        fin_cases i
        · exact ha
        · exact hb
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu1_mem)
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu2_mem))
    have hcomb : ∑ i : Fin 4, (![1, -c, 0, 0] i) • v (![a, b, u₁, u₂] i) = 0 := by
      simp [Fin.sum_univ_four, hsm]
    have h0 := Fintype.linearIndependent_iff.mp hli4 _ hcomb 0
    exact one_ne_zero h0
  have hc0_ne : coef 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hlin_Q
    have hc1_ne : coef 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, zero_add] at hlin_Q
      have hc2_ne : coef 2 ≠ 0 := by
        fin_cases k₀
        · exact absurd h0 hk₀
        · exact absurd h1 hk₀
        · exact hk₀
      have hQr0 : Qr = 0 := by
        have := congrArg (fun M => (coef 2)⁻¹ • M) hlin_Q
        simpa [smul_smul, inv_mul_cancel₀ hc2_ne] using this
      rcases (hQr_ker (v p)).mp (by rw [hQr0, Matrix.zero_mulVec]) with ⟨c, hc⟩
      exact hnot_smul hp hr hpr c hc
    have hmul : (coef 1 • Qq + coef 2 • Qr).mulVec (v r) = 0 := by rw [hlin_Q, Matrix.zero_mulVec]
    have hQrvr : Qr.mulVec (v r) = 0 := (hQr_ker (v r)).mpr ⟨1, by simp⟩
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hQrvr, smul_zero, add_zero] at hmul
    have hQqvr : Qq.mulVec (v r) = 0 := (smul_eq_zero.mp hmul).resolve_left hc1_ne
    rcases (hQq_ker (v r)).mp hQqvr with ⟨c, hc⟩
    exact hnot_smul hr hq hqr.symm c hc
  have hc1_ne : coef 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero] at hlin_Q
    have hmul : (coef 0 • Qp + coef 2 • Qr).mulVec (v r) = 0 := by rw [hlin_Q, Matrix.zero_mulVec]
    have hQrvr : Qr.mulVec (v r) = 0 := (hQr_ker (v r)).mpr ⟨1, by simp⟩
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hQrvr, smul_zero, add_zero] at hmul
    have hQpvr : Qp.mulVec (v r) = 0 := (smul_eq_zero.mp hmul).resolve_left hc0_ne
    rcases (hQp_ker (v r)).mp hQpvr with ⟨c, hc⟩
    exact hnot_smul hr hp hpr.symm c hc
  have hc2_ne : coef 2 ≠ 0 := by
    intro h2'
    rw [h2', zero_smul, add_zero] at hlin_Q
    have hmul : (coef 0 • Qp + coef 1 • Qq).mulVec (v q) = 0 := by rw [hlin_Q, Matrix.zero_mulVec]
    have hQqvq : Qq.mulVec (v q) = 0 := (hQq_ker (v q)).mpr ⟨1, by simp⟩
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hQqvq, smul_zero, add_zero] at hmul
    have hQpvq : Qp.mulVec (v q) = 0 := (smul_eq_zero.mp hmul).resolve_left hc0_ne
    rcases (hQp_ker (v q)).mp hQpvq with ⟨c, hc⟩
    exact hnot_smul hq hp hpq.symm c hc
  let t : F := coef 1 / coef 0
  have ht_ne : t ≠ 0 := div_ne_zero hc1_ne hc0_ne
  have hker_comb : ∀ w : Fin 4 → F, (Qp + t • Qq).mulVec w = 0 ↔ ∃ c : F, w = c • v r := by
    intro w
    have hcomb_eq : coef 0 • (Qp + t • Qq) = -(coef 2) • Qr := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hc0_ne]
      ext i j
      have := congrFun (congrFun hlin_Q i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at this ⊢
      linear_combination this
    rw [← hQr_ker w]
    constructor
    · intro h0
      have h1 : (-(coef 2)) • (Qr.mulVec w) = 0 := by
        rw [← Matrix.smul_mulVec, ← hcomb_eq, Matrix.smul_mulVec, h0, smul_zero]
      exact (smul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hc2_ne)
    · intro h0
      have h1 : coef 0 • ((Qp + t • Qq).mulVec w) = 0 := by
        rw [← Matrix.smul_mulVec, hcomb_eq, Matrix.smul_mulVec, h0, smul_zero]
      exact (smul_eq_zero.mp h1).resolve_left hc0_ne
  have hrem : ((Y.erase p).erase q).card = 6 := by
    have hq' : q ∈ Y.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp, hYcard]
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ ((Y.erase p).erase q).card)
  rcases Finset.card_eq_two.mp hUcard with ⟨y₂, y₃, hy23, rfl⟩
  have hy2_mem := hUsub (by simp : y₂ ∈ ({y₂, y₃} : Finset X))
  have hy3_mem := hUsub (by simp : y₃ ∈ ({y₂, y₃} : Finset X))
  have hy2q : y₂ ≠ q := (Finset.mem_erase.mp hy2_mem).1
  have hy2p : y₂ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hy2_mem).2).1
  have hy3q : y₃ ≠ q := (Finset.mem_erase.mp hy3_mem).1
  have hy3p : y₃ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3_mem).2).1
  have hliP := isArcOn_linearIndependent_s55 hv ![p, q, y₂, y₃]
    (fun i j h => by
      fin_cases i <;> fin_cases j <;>
        simp [hpq, hpq.symm, hy23, hy23.symm, hy2p, hy2p.symm, hy2q, hy2q.symm,
          hy3p, hy3p.symm, hy3q, hy3q.symm] at h ⊢)
    (fun i => by
      fin_cases i
      · exact hp
      · exact hq
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy2_mem)
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy3_mem))
  let P : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => v (![p, q, y₂, y₃] j) i
  have hPunit : IsUnit P.det := by
    have hunit : IsUnit Pᵀ := Matrix.linearIndependent_row_iff_isUnit.mp (by
      simpa [P] using hliP)
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hP_col : ∀ j : Fin 4, P.mulVec (Pi.single j 1) = v (![p, q, y₂, y₃] j) := by
    intro j; ext i; simp [P, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hP_col0 : P.mulVec (Pi.single 0 1) = v p := hP_col 0
  have hP_col1 : P.mulVec (Pi.single 1 1) = v q := hP_col 1
  let Qp' : Matrix (Fin 4) (Fin 4) F := Pᵀ * Qp * P
  let Qq' : Matrix (Fin 4) (Fin 4) F := Pᵀ * Qq * P
  have hQp'_sym : Qp'ᵀ = Qp' := by
    simp only [Qp', Matrix.transpose_mul, Matrix.transpose_transpose, hQp_sym, Matrix.mul_assoc]
  have hQq'_sym : Qq'ᵀ = Qq' := by
    simp only [Qq', Matrix.transpose_mul, Matrix.transpose_transpose, hQq_sym, Matrix.mul_assoc]
  have hQp'_col0 : ∀ i : Fin 4, Qp' i 0 = 0 := fun i => by
    have h1 : Qp'.mulVec (Pi.single 0 1) = 0 := by
      simp only [Qp', ← Matrix.mulVec_mulVec, hP_col0, (hQp_ker (v p)).mpr ⟨1, by simp⟩,
        Matrix.mulVec_zero]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h1 i
  have hQp'_row0 : ∀ j : Fin 4, Qp' 0 j = 0 := fun j => by
    have := congrFun (congrFun hQp'_sym j) 0
    simpa [Matrix.transpose_apply, hQp'_col0 j] using this
  have hQq'_col1 : ∀ i : Fin 4, Qq' i 1 = 0 := fun i => by
    have h1 : Qq'.mulVec (Pi.single 1 1) = 0 := by
      simp only [Qq', ← Matrix.mulVec_mulVec, hP_col1, (hQq_ker (v q)).mpr ⟨1, by simp⟩,
        Matrix.mulVec_zero]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h1 i
  have hQq'_row1 : ∀ j : Fin 4, Qq' 1 j = 0 := fun j => by
    have := congrFun (congrFun hQq'_sym j) 1
    simpa [Matrix.transpose_apply, hQq'_col1 j] using this
  have hQp'_11 : Qp' 1 1 = 0 := by
    have h1 : dotProduct (Pi.single 1 1) (Qp'.mulVec (Pi.single 1 1)) = 0 := by
      calc dotProduct (Pi.single 1 1) (Qp'.mulVec (Pi.single 1 1))
          = dotProduct (Pi.single 1 1) (Pᵀ.mulVec (Qp.mulVec (P.mulVec (Pi.single 1 1)))) := by
              simp only [Qp', Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct ((Pi.single 1 1) ᵥ* Pᵀ) (Qp.mulVec (P.mulVec (Pi.single 1 1))) :=
              Matrix.dotProduct_mulVec _ Pᵀ _
        _ = dotProduct (P.mulVec (Pi.single 1 1)) (Qp.mulVec (P.mulVec (Pi.single 1 1))) := by
              rw [Matrix.vecMul_transpose]
        _ = dotProduct (v q) (Qp.mulVec (v q)) := by rw [hP_col1]
        _ = 0 := hQp_van q hq
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h1
  have hQq'_00 : Qq' 0 0 = 0 := by
    have h1 : dotProduct (Pi.single 0 1) (Qq'.mulVec (Pi.single 0 1)) = 0 := by
      calc dotProduct (Pi.single 0 1) (Qq'.mulVec (Pi.single 0 1))
          = dotProduct (Pi.single 0 1) (Pᵀ.mulVec (Qq.mulVec (P.mulVec (Pi.single 0 1)))) := by
              simp only [Qq', Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct ((Pi.single 0 1) ᵥ* Pᵀ) (Qq.mulVec (P.mulVec (Pi.single 0 1))) :=
              Matrix.dotProduct_mulVec _ Pᵀ _
        _ = dotProduct (P.mulVec (Pi.single 0 1)) (Qq.mulVec (P.mulVec (Pi.single 0 1))) := by
              rw [Matrix.vecMul_transpose]
        _ = dotProduct (v p) (Qq.mulVec (v p)) := by rw [hP_col0]
        _ = 0 := hQq_van p hp
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h1
  have hcomb_det0 : (Qp' + t • Qq').det = 0 := by
    have hv_ne : P⁻¹.mulVec (v r) ≠ 0 := by
      intro h0
      have hvr0 : v r = 0 := by
        have := congrArg P.mulVec h0
        simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPunit] using this
      exact hnot_smul hr hp hpr.symm 0 (by simpa using hvr0)
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨P⁻¹.mulVec (v r), hv_ne, ?_⟩
    have h1 : Qp' + t • Qq' = Pᵀ * (Qp + t • Qq) * P := by
      simp only [Qp', Qq', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hPP : P.mulVec (P⁻¹.mulVec (v r)) = v r := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPunit, Matrix.one_mulVec]
    calc (Qp' + t • Qq').mulVec (P⁻¹.mulVec (v r))
        = Pᵀ.mulVec ((Qp + t • Qq).mulVec (P.mulVec (P⁻¹.mulVec (v r)))) := by
            rw [h1]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Pᵀ.mulVec ((Qp + t • Qq).mulVec (v r)) := by rw [hPP]
      _ = 0 := by rw [(hker_comb (v r)).mpr ⟨1, by simp⟩, Matrix.mulVec_zero]
  have hcross : Qq' 0 2 * Qp' 1 3 - Qq' 0 3 * Qp' 1 2 = 0 := by
    have hQp_21 : Qp' 2 1 = Qp' 1 2 := by
      have := congrFun (congrFun hQp'_sym 1) 2; simpa [Matrix.transpose_apply] using this
    have hQp_31 : Qp' 3 1 = Qp' 1 3 := by
      have := congrFun (congrFun hQp'_sym 1) 3; simpa [Matrix.transpose_apply] using this
    have hQq_20 : Qq' 2 0 = Qq' 0 2 := by
      have := congrFun (congrFun hQq'_sym 0) 2; simpa [Matrix.transpose_apply] using this
    have hQq_30 : Qq' 3 0 = Qq' 0 3 := by
      have := congrFun (congrFun hQq'_sym 0) 3; simpa [Matrix.transpose_apply] using this
    rw [det_fin_four] at hcomb_det0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hQp'_row0, hQp'_col0, hQq'_row1, hQq'_col1, hQp'_11, hQq'_00,
      hQp_21, hQp_31, hQq_20, hQq_30] at hcomb_det0
    have hsq : t ^ 2 * (Qq' 0 2 * Qp' 1 3 - Qq' 0 3 * Qp' 1 2) ^ 2 = 0 := by
      linear_combination hcomb_det0
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 ht_ne))
  have hp12_or_13 : Qp' 1 2 ≠ 0 ∨ Qp' 1 3 ≠ 0 := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨h12, h13⟩
    have hQp_21 : Qp' 2 1 = 0 := by
      have := congrFun (congrFun hQp'_sym 1) 2; simpa [Matrix.transpose_apply, h12] using this
    have hQp_31 : Qp' 3 1 = 0 := by
      have := congrFun (congrFun hQp'_sym 1) 3; simpa [Matrix.transpose_apply, h13] using this
    have hcol1 : Qp'.mulVec (Pi.single 1 1) = 0 := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, hQp'_row0, hQp'_11, hQp_21, hQp_31]
    have hPT_inj : Function.Injective Pᵀ.mulVec := fun x y hxy => by
      have hPTu : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hPunit
      have := congrArg Pᵀ⁻¹.mulVec hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hPTu] using this
    have hQpvq : Qp.mulVec (v q) = 0 := hPT_inj (by
      rw [Matrix.mulVec_zero]
      calc Pᵀ.mulVec (Qp.mulVec (v q))
          = Pᵀ.mulVec (Qp.mulVec (P.mulVec (Pi.single 1 1))) := by rw [hP_col1]
        _ = Qp'.mulVec (Pi.single 1 1) := by simp only [Qp', Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = 0 := hcol1)
    rcases (hQp_ker (v q)).mp hQpvq with ⟨c, hc⟩
    exact hnot_smul hq hp hpq.symm c hc
  have hex_s : ∃ s : F, Qq' 0 2 = s * Qp' 1 2 ∧ Qq' 0 3 = s * Qp' 1 3 := by
    rcases hp12_or_13 with h12 | h13
    · refine ⟨Qq' 0 2 / Qp' 1 2, (div_mul_cancel₀ _ h12).symm, ?_⟩
      apply mul_right_cancel₀ h12
      calc Qq' 0 3 * Qp' 1 2 = Qq' 0 2 * Qp' 1 3 := by linear_combination -hcross
        _ = Qq' 0 2 / Qp' 1 2 * Qp' 1 3 * Qp' 1 2 := by
            rw [mul_right_comm, div_mul_cancel₀ _ h12]
    · refine ⟨Qq' 0 3 / Qp' 1 3, ?_, (div_mul_cancel₀ _ h13).symm⟩
      apply mul_right_cancel₀ h13
      calc Qq' 0 2 * Qp' 1 3 = Qq' 0 3 * Qp' 1 2 := by linear_combination hcross
        _ = Qq' 0 3 / Qp' 1 3 * Qp' 1 2 * Qp' 1 3 := by
            rw [mul_right_comm, div_mul_cancel₀ _ h13]
  rcases hex_s with ⟨s, hs2, hs3⟩
  let w' : Fin 4 → F := ![1, -(s * t), 0, 0]
  have hw'_ker : (Qp' + t • Qq').mulVec w' = 0 := by
    have hQp_21 : Qp' 2 1 = Qp' 1 2 := by
      have := congrFun (congrFun hQp'_sym 1) 2; simpa [Matrix.transpose_apply] using this
    have hQp_31 : Qp' 3 1 = Qp' 1 3 := by
      have := congrFun (congrFun hQp'_sym 1) 3; simpa [Matrix.transpose_apply] using this
    have hQq_20 : Qq' 2 0 = Qq' 0 2 := by
      have := congrFun (congrFun hQq'_sym 0) 2; simpa [Matrix.transpose_apply] using this
    have hQq_30 : Qq' 3 0 = Qq' 0 3 := by
      have := congrFun (congrFun hQq'_sym 0) 3; simpa [Matrix.transpose_apply] using this
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, w', hQp'_row0, hQq'_00, hQq'_col1]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, w', hQp'_col0, hQp'_11, hQq'_row1]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, w', hQp'_col0, hQq'_col1,
        hQp_21, hQq_20, hs2]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, w', hQp'_col0, hQq'_col1,
        hQp_31, hQq_30, hs3]
      ring
  have hPT_inj : Function.Injective Pᵀ.mulVec := fun x y hxy => by
    have hPTu : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hPunit
    have := congrArg Pᵀ⁻¹.mulVec hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hPTu] using this
  have hPw_ker : (Qp + t • Qq).mulVec (P.mulVec w') = 0 := by
    apply hPT_inj
    rw [Matrix.mulVec_zero]
    have h1 : Qp' + t • Qq' = Pᵀ * (Qp + t • Qq) * P := by
      simp only [Qp', Qq', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc Pᵀ.mulVec ((Qp + t • Qq).mulVec (P.mulVec w'))
        = (Qp' + t • Qq').mulVec w' := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = 0 := hw'_ker
  rcases (hker_comb (P.mulVec w')).mp hPw_ker with ⟨c, hc⟩
  have hPw_eq : P.mulVec w' = v p + (-(s * t)) • v q := by
    ext i
    simp [P, w', Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrem3 : (((Y.erase p).erase q).erase r).card = 5 := by
    have hq' : q ∈ Y.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have hr' : r ∈ (Y.erase p).erase q :=
      Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
    rw [Finset.card_erase_of_mem hr', Finset.card_erase_of_mem hq',
      Finset.card_erase_of_mem hp, hYcard]
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < (((Y.erase p).erase q).erase r).card)
  have hz0r : z₀ ≠ r := (Finset.mem_erase.mp hz₀).1
  have hz0q : z₀ ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).1
  have hz0p : z₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).2).1
  have hz0Y : z₀ ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₀))
  have hli_pqr := isArcOn_linearIndependent_s55 hv ![p, q, r, z₀]
    (fun i j h => by
      fin_cases i <;> fin_cases j <;>
        simp [hpq, hpq.symm, hpr, hpr.symm, hqr, hqr.symm,
          hz0p, hz0p.symm, hz0q, hz0q.symm, hz0r, hz0r.symm] at h ⊢)
    (fun i => by fin_cases i <;> assumption)
  have hcomb0 : ∑ i : Fin 4, (![1, -(s * t), -c, 0] i) • v (![p, q, r, z₀] i) = 0 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, zero_smul, add_zero]
    rw [← hPw_eq, hc, neg_smul, add_neg_cancel]
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli_pqr _ hcomb0 0)

/-- Helper: determinant projection identity relating `4 × 4` determinant with row `v p` and
    `sectionAt i₀ u` to `± v p i₀ * cofForm (projAlong (v p) i₀ w₁) (projAlong (v p) i₀ w₂) u`. -/
private lemma det4_sectionAt_eq_cofForm {v₀ w₁ w₂ : Fin 4 → F} {i₀ : Fin 4} (hi₀ : v₀ i₀ ≠ 0)
    (u : Fin 3 → F) :
    (Matrix.of ![v₀, w₁, w₂, sectionAt i₀ u]).det =
      (-1 : F) ^ (i₀ : ℕ) * v₀ i₀ *
        cofForm (projAlong v₀ i₀ w₁) (projAlong v₀ i₀ w₂) u := by
  fin_cases i₀
  · have hnz : v₀ 0 ≠ 0 := hi₀
    change (Matrix.of ![v₀, w₁, w₂, sectionAt 0 u]).det =
      (-1 : F) ^ 0 * v₀ 0 * cofForm (projAlong v₀ 0 w₁) (projAlong v₀ 0 w₂) u
    have hsec : sectionAt (0 : Fin 4) u = ![0, u 0, u 1, u 2] := by
      ext k; fin_cases k <;> rfl
    rw [hsec, det_fin_four]
    simp [projAlong, cofForm, Fin.succAbove]
    field_simp [hnz]; ring
  · have hnz : v₀ 1 ≠ 0 := hi₀
    change (Matrix.of ![v₀, w₁, w₂, sectionAt 1 u]).det =
      (-1 : F) ^ 1 * v₀ 1 * cofForm (projAlong v₀ 1 w₁) (projAlong v₀ 1 w₂) u
    have hsec : sectionAt (1 : Fin 4) u = ![u 0, 0, u 1, u 2] := by
      ext k; fin_cases k <;> rfl
    rw [hsec, det_fin_four]
    simp [projAlong, cofForm, Fin.succAbove, Fin.lt_def]
    field_simp [hnz]; ring
  · have hnz : v₀ 2 ≠ 0 := hi₀
    change (Matrix.of ![v₀, w₁, w₂, sectionAt 2 u]).det =
      (-1 : F) ^ 2 * v₀ 2 * cofForm (projAlong v₀ 2 w₁) (projAlong v₀ 2 w₂) u
    have hsec : sectionAt (2 : Fin 4) u = ![u 0, u 1, 0, u 2] := by
      ext k; fin_cases k <;> rfl
    rw [hsec, det_fin_four]
    simp [projAlong, cofForm, Fin.succAbove, Fin.lt_def]
    field_simp [hnz]; ring
  · have hnz : v₀ 3 ≠ 0 := hi₀
    change (Matrix.of ![v₀, w₁, w₂, sectionAt 3 u]).det =
      (-1 : F) ^ 3 * v₀ 3 * cofForm (projAlong v₀ 3 w₁) (projAlong v₀ 3 w₂) u
    have hsec : sectionAt (3 : Fin 4) u = ![u 0, u 1, u 2, 0] := by
      ext k; fin_cases k <;> rfl
    rw [hsec, det_fin_four]
    simp [projAlong, cofForm, Fin.succAbove, Fin.lt_def]
    field_simp [hnz]; ring

/-- Helper: `sortedDet3 v {p, y₁, y₂} (sectionAt i₀ u)` equals
    `± v p i₀ * cofForm (π_p (v y₁)) (π_p (v y₂)) u`, so its bilinear product at `u₁, u₂` is
    `(v p i₀)^2 * cofForm (π_p (v y₁)) (π_p (v y₂)) u₁ * cofForm (π_p (v y₁)) (π_p (v y₂)) u₂`. -/
private lemma sortedDet3_triple_sectionAt_mul {v : X → (Fin 4 → F)}
    {p y₁ y₂ : X} (hp1 : p ≠ y₁) (hp2 : p ≠ y₂) (h12 : y₁ ≠ y₂)
    {i₀ : Fin 4} (hi₀ : v p i₀ ≠ 0) (u₁ u₂ : Fin 3 → F) :
    sortedDet3 v {p, y₁, y₂} (sectionAt i₀ u₁) * sortedDet3 v {p, y₁, y₂} (sectionAt i₀ u₂) =
      (v p i₀) ^ 2 *
        (cofForm (projAlong (v p) i₀ (v y₁)) (projAlong (v p) i₀ (v y₂)) u₁ *
         cofForm (projAlong (v p) i₀ (v y₁)) (projAlong (v p) i₀ (v y₂)) u₂) := by
  have hcard : ({p, y₁, y₂} : Finset X).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [hp1, hp2]
  let e := ({p, y₁, y₂} : Finset X).orderEmbOfFin hcard
  have hbij : ∀ j : Fin 3, ∃ k : Fin 3, ![p, y₁, y₂] k = e j := fun j => by
    have hmem : e j ∈ ({p, y₁, y₂} : Finset X) := Finset.orderEmbOfFin_mem _ hcard j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  choose f hf using hbij
  have hf_inj : Function.Injective f := fun j₁ j₂ h =>
    e.injective (by rw [← hf j₁, ← hf j₂, h])
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let σ4 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => if hk : k.1 < 3 then (σ ⟨k.1, hk⟩).castSucc else 3
      invFun := fun k => if hk : k.1 < 3 then (σ.symm ⟨k.1, hk⟩).castSucc else 3
      left_inv := fun k => by fin_cases k <;> simp [Fin.castSucc]
      right_inv := fun k => by fin_cases k <;> simp [Fin.castSucc] }
  have hdet_rel : ∀ u : Fin 3 → F,
      sortedDet3 v {p, y₁, y₂} (sectionAt i₀ u) =
        (Equiv.Perm.sign σ4 : F) *
          (Matrix.of ![v p, v y₁, v y₂, sectionAt i₀ u]).det := by
    intro u
    rw [sortedDet3_apply v hcard]
    have hsub : Matrix.of ![v (e 0), v (e 1), v (e 2), sectionAt i₀ u] =
        (Matrix.of ![v p, v y₁, v y₂, sectionAt i₀ u]).submatrix σ4 id := by
      ext r c
      fin_cases r
      · change v (e 0) c = (![v p, v y₁, v y₂, sectionAt i₀ u] ((σ 0).castSucc)) c
        have h0 : ![p, y₁, y₂] (σ 0) = e 0 := hf 0
        generalize hk : σ 0 = k at h0 ⊢
        fin_cases k <;> simp [← h0]
      · change v (e 1) c = (![v p, v y₁, v y₂, sectionAt i₀ u] ((σ 1).castSucc)) c
        have h1 : ![p, y₁, y₂] (σ 1) = e 1 := hf 1
        generalize hk : σ 1 = k at h1 ⊢
        fin_cases k <;> simp [← h1]
      · change v (e 2) c = (![v p, v y₁, v y₂, sectionAt i₀ u] ((σ 2).castSucc)) c
        have h2 : ![p, y₁, y₂] (σ 2) = e 2 := hf 2
        generalize hk : σ 2 = k at h2 ⊢
        fin_cases k <;> simp [← h2]
      · simp [Matrix.submatrix_apply, σ4]
    rw [hsub, Matrix.det_permute]
  rw [hdet_rel u₁, hdet_rel u₂, det4_sectionAt_eq_cofForm hi₀ u₁, det4_sectionAt_eq_cofForm hi₀ u₂]
  have hsign2 : ((Equiv.Perm.sign σ4 : ℤ) : F) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ4) with h | h <;> simp [h]
  have hpow2 : ((-1 : F) ^ (i₀ : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (Equiv.Perm.sign σ4 : F) * ((-1 : F) ^ (i₀ : ℕ) * v p i₀ *
          cofForm (projAlong (v p) i₀ (v y₁)) (projAlong (v p) i₀ (v y₂)) u₁) *
        ((Equiv.Perm.sign σ4 : F) * ((-1 : F) ^ (i₀ : ℕ) * v p i₀ *
          cofForm (projAlong (v p) i₀ (v y₁)) (projAlong (v p) i₀ (v y₂)) u₂))
      = ((Equiv.Perm.sign σ4 : F) ^ 2) * (((-1 : F) ^ (i₀ : ℕ)) ^ 2) * (v p i₀) ^ 2 *
        (cofForm (projAlong (v p) i₀ (v y₁)) (projAlong (v p) i₀ (v y₂)) u₁ *
         cofForm (projAlong (v p) i₀ (v y₁)) (projAlong (v p) i₀ (v y₂)) u₂) := by ring
    _ = _ := by rw [hsign2, hpow2, one_mul, one_mul]

/-- Helper: rescale a `StarTensorSystem 2 Y α x` solution on an `8`-arc `Y ⊂ ℙ^3` to the
    canonical `sortedDet3 v` hyperplane forms, preserving nonzero support. -/
private lemma rescale_S2_to_sortedDet3 {Y : Finset X} (hYcard : Y.card = 8)
    {v : X → (Fin 4 → F)} (hv : IsArcOn Y v)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_nz : ∀ C, C ⊆ Y → C.card = 3 → ∀ y ∈ Y, y ∉ C → α C (v y) ≠ 0)
    (x : Finset X → F) (hS2 : StarTensorSystem 2 Y α x)
    (hsupp : ∃ C₀, C₀ ⊆ Y ∧ C₀.card = 3 ∧ x C₀ ≠ 0) :
    ∃ x' : Finset X → F, StarTensorSystem 2 Y (sortedDet3 v) x' ∧
      ∃ C₀, C₀ ⊆ Y ∧ C₀.card = 3 ∧ x' C₀ ≠ 0 := by
  classical
  have hα_scale : ∀ C, C ⊆ Y → C.card = 3 → ∃ μ : F, μ ≠ 0 ∧ α C = μ • sortedDet3 v C := by
    intro C hCY hCcard
    have hex_y : ∃ y ∈ Y, y ∉ C := by
      have hpos : 0 < (Y \ C).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCY, hYcard, hCcard]; omega
      rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
      exact ⟨y, (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
    rcases hex_y with ⟨y₀, hy₀Y, hy₀C⟩
    let eC := C.orderEmbOfFin hCcard
    have hli4 : LinearIndependent F (fun i : Fin 4 => v (![eC 0, eC 1, eC 2, y₀] i)) :=
      isArcOn_linearIndependent_s55 hv ![eC 0, eC 1, eC 2, y₀]
        (fun i j h => by
          have he_ne : ∀ k : Fin 3, eC k ≠ y₀ := fun k heq =>
            hy₀C (heq ▸ Finset.orderEmbOfFin_mem C hCcard k)
          fin_cases i <;> fin_cases j <;>
            simp [eC.injective.eq_iff, he_ne, (he_ne _).symm] at h ⊢)
        (fun i => by
          fin_cases i
          · exact hCY (Finset.orderEmbOfFin_mem C hCcard 0)
          · exact hCY (Finset.orderEmbOfFin_mem C hCcard 1)
          · exact hCY (Finset.orderEmbOfFin_mem C hCcard 2)
          · exact hy₀Y)
    have hsd_nz : sortedDet3 v C (v y₀) ≠ 0 := by
      rw [sortedDet3_apply v hCcard]
      intro hdet0
      rw [← Matrix.det_transpose] at hdet0
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨g, hg_ne, hgmul⟩
      have hsum : ∑ i : Fin 4, g i • v (![eC 0, eC 1, eC 2, y₀] i) = 0 := by
        ext m
        have := congrFun hgmul m
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this ⊢
        linear_combination this
      exact hg_ne (funext (Fintype.linearIndependent_iff.mp hli4 g hsum))
    let μ : F := α C (v y₀) / sortedDet3 v C (v y₀)
    have hμ_ne : μ ≠ 0 := div_ne_zero (hα_nz C hCY hCcard y₀ hy₀Y hy₀C) hsd_nz
    refine ⟨μ, hμ_ne, ?_⟩
    have hspan : Submodule.span F (Set.range (fun i : Fin 4 => v (![eC 0, eC 1, eC 2, y₀] i))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli4, Fintype.card_fin, Module.finrank_fin_fun]
    apply LinearMap.ext
    intro u
    have hu : u ∈ Submodule.span F (Set.range (fun i : Fin 4 => v (![eC 0, eC 1, eC 2, y₀] i))) := by
      rw [hspan]; trivial
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy, mul_add])
      (fun r _ _ hx => by simp [hx]) hu
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · have h0 : eC 0 ∈ C := Finset.orderEmbOfFin_mem C hCcard 0
      simp [hα_van C hCY hCcard (eC 0) h0, sortedDet3_vanish_mem v hCcard h0]
    · have h1 : eC 1 ∈ C := Finset.orderEmbOfFin_mem C hCcard 1
      simp [hα_van C hCY hCcard (eC 1) h1, sortedDet3_vanish_mem v hCcard h1]
    · have h2' : eC 2 ∈ C := Finset.orderEmbOfFin_mem C hCcard 2
      simp [hα_van C hCY hCcard (eC 2) h2', sortedDet3_vanish_mem v hCcard h2']
    · simp only [LinearMap.smul_apply, smul_eq_mul, μ]
      exact (div_mul_cancel₀ _ hsd_nz).symm
  let μ : Finset X → F := fun C =>
    if h : C ⊆ Y ∧ C.card = 3 then (hα_scale C h.1 h.2).choose else 1
  have hμ_ne : ∀ C, C ⊆ Y → C.card = 3 → μ C ≠ 0 := fun C h1 h2 => by
    simp only [μ, h1, h2, and_self, ↓reduceDIte]
    exact (hα_scale C h1 h2).choose_spec.1
  have hμ_eq : ∀ C, C ⊆ Y → C.card = 3 → α C = μ C • sortedDet3 v C := fun C h1 h2 => by
    simp only [μ, h1, h2, and_self, ↓reduceDIte]
    exact (hα_scale C h1 h2).choose_spec.2
  let x' : Finset X → F := fun C => x C * (μ C) ^ 2
  refine ⟨x', ?_, ?_⟩
  · intro A hAY hAcard us
    have h0 := hS2 A hAY hAcard us
    rw [← h0]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwY : w ∈ Y := (Finset.mem_sdiff.mp hw).1
    have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
    have hsub : insert w A ⊆ Y := Finset.insert_subset hwY hAY
    have hcard : (insert w A).card = 3 := by rw [Finset.card_insert_of_notMem hwA, hAcard]
    simp only [x', Fin.prod_univ_two, hμ_eq (insert w A) hsub hcard,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  · rcases hsupp with ⟨C₀, hC₀Y, hC₀card, hxC₀⟩
    exact ⟨C₀, hC₀Y, hC₀card, mul_ne_zero hxC₀ (pow_ne_zero 2 (hμ_ne C₀ hC₀Y hC₀card))⟩

/-- Helper: a Veronese-`2` dependence on the projected set `Y.erase u` lifts to vanishing on all
    pairs of linear forms `L₁, L₂` vanishing on `v u`. -/
private lemma ver2_proj_vanish_bilinear {Y : Finset X} {v : X → (Fin 4 → F)}
    {d du : X → F} {u : X} {iu : Fin 4} (huY : u ∈ Y) (hiu : v u iu ≠ 0)
    (hsum_du : ∑ r ∈ Y.erase u, du r • ver2VecP2 (projAlong (v u) iu (v r)) = 0)
    (hd_eq : ∀ r ∈ Y.erase u, d r = du r)
    (L₁ L₂ : (Fin 4 → F) →ₗ[F] F) (hL1 : L₁ (v u) = 0) (hL2 : L₂ (v u) = 0) :
    ∑ r ∈ Y, d r * (L₁ (v r) * L₂ (v r)) = 0 := by
  rw [← Finset.add_sum_erase _ _ huY, hL1, zero_mul, mul_zero, zero_add]
  have hfactor : ∀ (L : (Fin 4 → F) →ₗ[F] F), L (v u) = 0 →
      ∀ w : Fin 4 → F, L w = L (sectionAt iu (projAlong (v u) iu w)) := by
    intro L hLu w
    conv_lhs => rw [vec_decomp_projAlong hiu w]
    simp [hLu]
  let a0 := L₁ (sectionAt iu (Pi.single 0 1))
  let a1 := L₁ (sectionAt iu (Pi.single 1 1))
  let a2 := L₁ (sectionAt iu (Pi.single 2 1))
  let b0 := L₂ (sectionAt iu (Pi.single 0 1))
  let b1 := L₂ (sectionAt iu (Pi.single 1 1))
  let b2 := L₂ (sectionAt iu (Pi.single 2 1))
  have hL_eval : ∀ (L : (Fin 4 → F) →ₗ[F] F) (z : Fin 3 → F),
      L (sectionAt iu z) =
        L (sectionAt iu (Pi.single 0 1)) * z 0 +
        L (sectionAt iu (Pi.single 1 1)) * z 1 +
        L (sectionAt iu (Pi.single 2 1)) * z 2 := by
    intro L z
    have hz : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 + z 2 • Pi.single 2 1 := by
      ext k; fin_cases k <;> simp
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hcoord : ∀ k : Fin 6, ∑ r ∈ Y.erase u, du r * ver2VecP2 (projAlong (v u) iu (v r)) k = 0 := by
    intro k
    have := congrFun hsum_du k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hterm : ∀ r ∈ Y.erase u,
      d r * (L₁ (v r) * L₂ (v r)) =
        du r * ((a0 * b0) * ver2VecP2 (projAlong (v u) iu (v r)) 0 +
                (a1 * b1) * ver2VecP2 (projAlong (v u) iu (v r)) 1 +
                (a2 * b2) * ver2VecP2 (projAlong (v u) iu (v r)) 2 +
                (a0 * b1 + a1 * b0) * ver2VecP2 (projAlong (v u) iu (v r)) 3 +
                (a0 * b2 + a2 * b0) * ver2VecP2 (projAlong (v u) iu (v r)) 4 +
                (a1 * b2 + a2 * b1) * ver2VecP2 (projAlong (v u) iu (v r)) 5) := by
    intro r hr
    rw [hd_eq r hr, hfactor L₁ hL1 (v r), hfactor L₂ hL2 (v r), hL_eval L₁, hL_eval L₂]
    simp only [ver2VecP2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      a0, a1, a2, b0, b1, b2]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hre : ∑ r ∈ Y.erase u,
      du r * ((a0 * b0) * ver2VecP2 (projAlong (v u) iu (v r)) 0 +
              (a1 * b1) * ver2VecP2 (projAlong (v u) iu (v r)) 1 +
              (a2 * b2) * ver2VecP2 (projAlong (v u) iu (v r)) 2 +
              (a0 * b1 + a1 * b0) * ver2VecP2 (projAlong (v u) iu (v r)) 3 +
              (a0 * b2 + a2 * b0) * ver2VecP2 (projAlong (v u) iu (v r)) 4 +
              (a1 * b2 + a2 * b1) * ver2VecP2 (projAlong (v u) iu (v r)) 5) =
      (a0 * b0) * (∑ r ∈ Y.erase u, du r * ver2VecP2 (projAlong (v u) iu (v r)) 0) +
      (a1 * b1) * (∑ r ∈ Y.erase u, du r * ver2VecP2 (projAlong (v u) iu (v r)) 1) +
      (a2 * b2) * (∑ r ∈ Y.erase u, du r * ver2VecP2 (projAlong (v u) iu (v r)) 2) +
      (a0 * b1 + a1 * b0) * (∑ r ∈ Y.erase u, du r * ver2VecP2 (projAlong (v u) iu (v r)) 3) +
      (a0 * b2 + a2 * b0) * (∑ r ∈ Y.erase u, du r * ver2VecP2 (projAlong (v u) iu (v r)) 4) +
      (a1 * b2 + a2 * b1) * (∑ r ∈ Y.erase u, du r * ver2VecP2 (projAlong (v u) iu (v r)) 5) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hre, hcoord 0, hcoord 1, hcoord 2, hcoord 3, hcoord 4, hcoord 5]
  ring

/-- Helper: if a nonzero weight vector `d` on a `ℙ^3`-arc `Y` satisfies the quadratic
    bilinear vanishing identity at three distinct points `p, q, s ∈ Y` (with a fourth point
    `t ∈ Y`), then `HasVer2Dep Y v` holds. -/
private lemma hasVer2Dep_of_three_proj_bilinear
    {Y : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn Y v)
    {p q s t : X} (hpY : p ∈ Y) (hqY : q ∈ Y) (hsY : s ∈ Y) (htY : t ∈ Y)
    (hqp : q ≠ p) (hsp : s ≠ p) (hqs : q ≠ s) (htp : t ≠ p) (htq : t ≠ q) (hts : t ≠ s)
    {d : X → F} (hdq : d q ≠ 0)
    (hvan_p : ∀ L₁ L₂ : (Fin 4 → F) →ₗ[F] F, L₁ (v p) = 0 → L₂ (v p) = 0 →
      ∑ r ∈ Y, d r * (L₁ (v r) * L₂ (v r)) = 0)
    (hvan_q : ∀ L₁ L₂ : (Fin 4 → F) →ₗ[F] F, L₁ (v q) = 0 → L₂ (v q) = 0 →
      ∑ r ∈ Y, d r * (L₁ (v r) * L₂ (v r)) = 0)
    (hvan_s : ∀ L₁ L₂ : (Fin 4 → F) →ₗ[F] F, L₁ (v s) = 0 → L₂ (v s) = 0 →
      ∑ r ∈ Y, d r * (L₁ (v r) * L₂ (v r)) = 0) :
    HasVer2Dep Y v := by
  have hli4 := isArcOn_linearIndependent_s55 hv ![p, q, s, t]
    (fun i j h => by
      fin_cases i <;> fin_cases j <;>
        simp [hqp, hqp.symm, hsp, hsp.symm, hqs, hqs.symm,
          htp, htp.symm, htq, htq.symm, hts, hts.symm] at h ⊢)
    (fun i => by fin_cases i <;> assumption)
  let B : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => v (![p, q, s, t] j) i
  have hBunit : IsUnit B.det := by
    have hunit : IsUnit Bᵀ := Matrix.linearIndependent_row_iff_isUnit.mp (by simpa [B] using hli4)
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let dualL : Fin 4 → (Fin 4 → F) →ₗ[F] F := fun k => (LinearMap.proj k).comp B⁻¹.mulVecLin
  have hdual_eval : ∀ (k j : Fin 4), dualL k (v (![p, q, s, t] j)) = if k = j then 1 else 0 := by
    intro k j
    have hcol : B.mulVec (Pi.single j 1) = v (![p, q, s, t] j) := by
      ext i; simp [B, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hcol]
    simp only [dualL, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBunit, Matrix.one_mulVec, Pi.single_apply]
  have hdual_van : ∀ a b : Fin 4, ∑ r ∈ Y, d r * (dualL a (v r) * dualL b (v r)) = 0 := by
    intro a b
    by_cases ha0 : a ≠ 0
    · by_cases hb0 : b ≠ 0
      · exact hvan_p (dualL a) (dualL b)
          (by simpa [ha0] using hdual_eval a 0) (by simpa [hb0] using hdual_eval b 0)
      · push Not at hb0; subst hb0
        by_cases ha1 : a ≠ 1
        · exact hvan_q (dualL a) (dualL 0)
            (by simpa [ha1] using hdual_eval a 1) (by simpa using hdual_eval 0 1)
        · push Not at ha1; subst ha1
          exact hvan_s (dualL 1) (dualL 0)
            (by simpa using hdual_eval 1 2) (by simpa using hdual_eval 0 2)
    · push Not at ha0; subst ha0
      by_cases hb1 : b ≠ 1
      · exact hvan_q (dualL 0) (dualL b)
          (by simpa using hdual_eval 0 1) (by simpa [hb1] using hdual_eval b 1)
      · push Not at hb1; subst hb1
        exact hvan_s (dualL 0) (dualL 1)
          (by simpa using hdual_eval 0 2) (by simpa using hdual_eval 1 2)
  refine ⟨d, ⟨q, hqY, hdq⟩, ?_⟩
  intro i j
  have hcoord_decomp : ∀ (w : Fin 4 → F) (m : Fin 4),
      w m = ∑ a : Fin 4, B m a * dualL a w := by
    intro w m
    have h1 : B.mulVec (B⁻¹.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hBunit, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct, dualL] using (congrFun h1 m).symm
  have hexp : ∑ r ∈ Y, d r * (v r i * v r j) =
      ∑ a : Fin 4, ∑ b : Fin 4, (B i a * B j b) * (∑ r ∈ Y, d r * (dualL a (v r) * dualL b (v r))) := by
    have h1 : ∀ r ∈ Y, d r * (v r i * v r j) =
        ∑ a : Fin 4, ∑ b : Fin 4, (B i a * B j b) * (d r * (dualL a (v r) * dualL b (v r))) := by
      intro r _
      conv_lhs => rw [hcoord_decomp (v r) i, hcoord_decomp (v r) j]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hexp]
  simp [hdual_van]

/-- Helper: at any point `p ∈ Y` with `¬ HasConicProj Y v p` and nonzero coordinate `v p i_p ≠ 0`,
    Theorem 55.2 yields the unique projective Veronese-`2` relation `c_p` on `Y.erase p` and scalar
    `lam_p` such that `x' {p, y₁, y₂} = lam_p * c_p y₁ * c_p y₂`. -/
private lemma proj_data_of_not_hasConicProj (h2 : (2 : F) ≠ 0)
    {Y : Finset X} (hYcard : Y.card = 8) {v : X → (Fin 4 → F)} (hv : IsArcOn Y v)
    {x' : Finset X → F} (hS2' : StarTensorSystem 2 Y (sortedDet3 v) x')
    {p : X} (hpY : p ∈ Y) (hnot_conic : ¬ HasConicProj Y v p)
    {i_p : Fin 4} (hi_p : v p i_p ≠ 0) :
    ∃ (c_p : X → F) (lam_p : F),
      (∑ r ∈ Y.erase p, c_p r • ver2VecP2 (projAlong (v p) i_p (v r)) = 0) ∧
      (∀ r₁ ∈ Y.erase p, ∀ r₂ ∈ Y.erase p, r₁ ≠ r₂ → c_p r₁ ≠ 0 ∨ c_p r₂ ≠ 0) ∧
      (∀ y₁ ∈ Y.erase p, ∀ y₂ ∈ Y.erase p, y₁ ≠ y₂ →
        x' {p, y₁, y₂} = lam_p * c_p y₁ * c_p y₂) := by
  have hfull : Submodule.span F (Set.range (fun y : Y.erase p =>
      ver2VecP2 (projAlong (v p) i_p (v y.1)))) = ⊤ := by
    by_contra hne
    exact hnot_conic ⟨i_p, hi_p, hne⟩
  have her_card : (Y.erase p).card = 7 := by rw [Finset.card_erase_of_mem hpY, hYcard]
  have her_arc : IsArcOn (Y.erase p) (fun r => projAlong (v p) i_p (v r)) :=
    isArcOn_projAlong hv hpY hi_p
  obtain ⟨c_p, hcp_sum, hcp_one0, hcp_rigid⟩ :=
    char_ne_two_S2_P2_seven_eq_span_ver2 h2 her_card her_arc hfull
  let xp : X → X → F := fun y₁ y₂ => x' {p, y₁, y₂}
  have hxp_sym : ∀ y₁ y₂, xp y₁ y₂ = xp y₂ y₁ := fun y₁ y₂ => by
    dsimp only [xp]; congr 1; ext z; simp; tauto
  have hxp_S2 : ∀ y₁ ∈ Y.erase p, ∀ u₁ u₂ : Fin 3 → F,
      ∑ y₂ ∈ (Y.erase p).erase y₁,
        xp y₁ y₂ * cofForm (projAlong (v p) i_p (v y₁)) (projAlong (v p) i_p (v y₂)) u₁ *
          cofForm (projAlong (v p) i_p (v y₁)) (projAlong (v p) i_p (v y₂)) u₂ = 0 := by
    intro y₁ hy₁ u₁ u₂
    have hy1p : y₁ ≠ p := (Finset.mem_erase.mp hy₁).1
    have hy1Y : y₁ ∈ Y := Finset.mem_of_mem_erase hy₁
    have hAsub : ({p, y₁} : Finset X) ⊆ Y := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hpY; exact hy1Y
    have hAcard : ({p, y₁} : Finset X).card = 2 := Finset.card_pair hy1p.symm
    have hS2A := hS2' {p, y₁} hAsub hAcard ![sectionAt i_p u₁, sectionAt i_p u₂]
    have hdom : Y \ {p, y₁} = (Y.erase p).erase y₁ := by
      ext z; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [hdom] at hS2A
    apply mul_left_cancel₀ (pow_ne_zero 2 hi_p)
    rw [mul_zero, Finset.mul_sum, ← hS2A]
    refine Finset.sum_congr rfl fun y₂ hy₂ => ?_
    have hy21 : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
    have hy2p : y₂ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂).2).1
    have hset : insert y₂ ({p, y₁} : Finset X) = {p, y₁, y₂} := by
      ext z; simp; tauto
    rw [hset]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, xp]
    rw [sortedDet3_triple_sectionAt_mul hy1p.symm hy2p.symm hy21.symm hi_p u₁ u₂]
    ring
  obtain ⟨lam_p, hlam_p⟩ := hcp_rigid xp hxp_sym hxp_S2
  exact ⟨c_p, lam_p, hcp_sum, hcp_one0, hlam_p⟩

/-- **Theorem 55.3b (`ℙ^3` `8`-Arc `S_2` Rigidity, Characteristic-Free for `2 ≠ 0`)**:
    Over ANY field `F` with `(2 : F) ≠ 0`, on any `8`-arc `Y ⊂ ℙ^3(F)` and any family `α` of
    hyperplane forms vanishing on each `3`-subset `C ⊆ Y` and nonzero on `Y \ C`, if
    `StarTensorSystem 2 Y α x` admits a nonzero solution (`∃ C₀ ⊆ Y, C₀.card = 3 ∧ x C₀ ≠ 0`),
    then `Y` satisfies a Veronese-`2` linear dependence (`HasVer2Dep Y v`). -/
theorem char_ne_two_S2_P3_eight_implies_ver2_dep (h2 : (2 : F) ≠ 0)
    {Y : Finset X} (hYcard : Y.card = 8) {v : X → (Fin 4 → F)} (hv : IsArcOn Y v)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_nz : ∀ C, C ⊆ Y → C.card = 3 → ∀ y ∈ Y, y ∉ C → α C (v y) ≠ 0)
    (x : Finset X → F) (hS2 : StarTensorSystem 2 Y α x)
    (hsupp : ∃ C₀, C₀ ⊆ Y ∧ C₀.card = 3 ∧ x C₀ ≠ 0) :
    HasVer2Dep Y v := by
  classical
  by_contra hno
  obtain ⟨x', hS2', C₀, hC₀Y, hC₀card, hx'C₀⟩ :=
    rescale_S2_to_sortedDet3 hYcard hv α hα_van hα_nz x hS2 hsupp
  -- Every p ∈ Y has a nonzero coordinate i_p
  have hex_coord : ∀ p ∈ Y, ∃ i : Fin 4, v p i ≠ 0 := by
    intro p hp
    by_contra h; push Not at h
    have hvp0 : v p = 0 := funext h
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_erase_of_mem hp, hYcard]; omega : 3 ≤ (Y.erase p).card)
    let eU : Fin 3 ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    have hli := isArcOn_linearIndependent_s55 hv ![p, (eU 0).1, (eU 1).1, (eU 2).1]
      (fun i j hij => by
        have hne : ∀ k : Fin 3, (eU k).1 ≠ p := fun k => (Finset.mem_erase.mp (hUsub (eU k).2)).1
        fin_cases i <;> fin_cases j <;>
          simp [hne, (hne _).symm, eU.injective.eq_iff] at hij ⊢)
      (fun i => by
        fin_cases i
        · exact hp
        · exact Finset.mem_of_mem_erase (hUsub (eU 0).2)
        · exact Finset.mem_of_mem_erase (hUsub (eU 1).2)
        · exact Finset.mem_of_mem_erase (hUsub (eU 2).2))
    have hcomb : ∑ i : Fin 4, (![(1 : F), 0, 0, 0] i) • v (![p, (eU 0).1, (eU 1).1, (eU 2).1] i) = 0 := by
      simp [Fin.sum_univ_four, hvp0]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![(1 : F), 0, 0, 0] hcomb 0)
  -- G := {p ∈ Y : ¬ HasConicProj Y v p} has card ≥ 6 by Theorem 55.3a
  let G : Finset X := Y.filter (fun p => ¬ HasConicProj Y v p)
  have hbad_le2 : (Y \ G).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
    let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    have hmemY : ∀ k : Fin 3, (eT k).1 ∈ Y := fun k =>
      (Finset.mem_sdiff.mp (hTsub (eT k).2)).1
    have hcon : ∀ k : Fin 3, HasConicProj Y v (eT k).1 := fun k => by
      have hnotG := (Finset.mem_sdiff.mp (hTsub (eT k).2)).2
      simpa [G, hmemY k] using hnotG
    have hne01 : (eT 0).1 ≠ (eT 1).1 := fun h => by
      have := eT.injective (Subtype.ext h); exact absurd this (by decide)
    have hne02 : (eT 0).1 ≠ (eT 2).1 := fun h => by
      have := eT.injective (Subtype.ext h); exact absurd this (by decide)
    have hne12 : (eT 1).1 ≠ (eT 2).1 := fun h => by
      have := eT.injective (Subtype.ext h); exact absurd this (by decide)
    exact quadric_pencil_at_most_two_cone_vertices_on_8arc h2 hYcard hv hno
      (hmemY 0) (hmemY 1) (hmemY 2) hne01 hne02 hne12 ⟨hcon 0, hcon 1, hcon 2⟩
  have hGcard : 6 ≤ G.card := by
    have hGsub : G ⊆ Y := Finset.filter_subset _ _
    have h1 := Finset.card_sdiff_add_card_eq_card hGsub
    omega
  -- Projection data at each p ∈ G via Theorem 55.2
  have hproj_data : ∀ p ∈ G,
      ∃ (i_p : Fin 4) (c_p : X → F) (lam_p : F),
        v p i_p ≠ 0 ∧
        (∑ r ∈ Y.erase p, c_p r • ver2VecP2 (projAlong (v p) i_p (v r)) = 0) ∧
        (∀ r₁ ∈ Y.erase p, ∀ r₂ ∈ Y.erase p, r₁ ≠ r₂ → c_p r₁ ≠ 0 ∨ c_p r₂ ≠ 0) ∧
        (∀ y₁ ∈ Y.erase p, ∀ y₂ ∈ Y.erase p, y₁ ≠ y₂ →
          x' {p, y₁, y₂} = lam_p * c_p y₁ * c_p y₂) := by
    intro p hpG
    have hpY : p ∈ Y := (Finset.mem_filter.mp hpG).1
    have hnot_conic : ¬ HasConicProj Y v p := (Finset.mem_filter.mp hpG).2
    obtain ⟨i_p, hi_p⟩ := hex_coord p hpY
    obtain ⟨c_p, lam_p, hcp_sum, hcp_one0, hlam_p⟩ :=
      proj_data_of_not_hasConicProj h2 hYcard hv hS2' hpY hnot_conic hi_p
    exact ⟨i_p, c_p, lam_p, hi_p, hcp_sum, hcp_one0, hlam_p⟩
  -- Pick p ∈ C₀ ∩ G so lam_p ≠ 0
  have hex_p : ∃ p ∈ C₀, p ∈ G := by
    by_contra h; push Not at h
    have hsub : C₀ ⊆ Y \ G := fun z hz => Finset.mem_sdiff.mpr ⟨hC₀Y hz, h z hz⟩
    have := Finset.card_le_card hsub
    omega
  rcases hex_p with ⟨p, hpC₀, hpG⟩
  have hpY : p ∈ Y := hC₀Y hpC₀
  obtain ⟨i_p, c_p, lam_p, hi_p, hcp_sum, hcp_one0, hcp_eq⟩ := hproj_data p hpG
  have hlam_p_ne : lam_p ≠ 0 := by
    have hrem0 : (C₀.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpC₀, hC₀card]
    rcases Finset.card_eq_two.mp hrem0 with ⟨a₀, b₀, hab₀, hC₀er⟩
    have ha₀_er : a₀ ∈ C₀.erase p := hC₀er ▸ by simp
    have hb₀_er : b₀ ∈ C₀.erase p := hC₀er ▸ by simp
    have hC₀_eq : C₀ = {p, a₀, b₀} := by rw [← Finset.insert_erase hpC₀, hC₀er]
    rw [hC₀_eq, hcp_eq a₀ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha₀_er).1, hC₀Y (Finset.mem_of_mem_erase ha₀_er)⟩)
      b₀ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb₀_er).1, hC₀Y (Finset.mem_of_mem_erase hb₀_er)⟩) hab₀] at hx'C₀
    intro h0; rw [h0, zero_mul, zero_mul] at hx'C₀; exact hx'C₀ rfl
  -- Pick distinct q, s ∈ Tp ∩ G and t ∈ Tp \ {q, s}
  let Tp : Finset X := (Y.erase p).filter (fun r => c_p r ≠ 0)
  have hTp_card : 6 ≤ Tp.card := by
    have hzero_le1 : ((Y.erase p).filter (fun r => c_p r = 0)).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hgt
      rcases Finset.card_eq_two.mp hUcard with ⟨u₁, u₂, hu12, rfl⟩
      have h1 := Finset.mem_filter.mp (hUsub (by simp : u₁ ∈ ({u₁, u₂} : Finset X)))
      have h2' := Finset.mem_filter.mp (hUsub (by simp : u₂ ∈ ({u₁, u₂} : Finset X)))
      rcases hcp_one0 u₁ h1.1 u₂ h2'.1 hu12 with h | h
      · exact h h1.2
      · exact h h2'.2
    have hpart := Finset.card_filter_add_card_filter_not (s := Y.erase p) (p := fun r => c_p r = 0)
    change ((Y.erase p).filter (fun r => c_p r = 0)).card + Tp.card = (Y.erase p).card at hpart
    have her : (Y.erase p).card = 7 := by rw [Finset.card_erase_of_mem hpY, hYcard]
    omega
  have hTpG_card : 2 ≤ (Tp ∩ G).card := by
    have hu := Finset.card_union_add_card_inter Tp G
    have hsub : Tp ∪ G ⊆ Y := Finset.union_subset
      ((Finset.filter_subset _ _).trans (Finset.erase_subset p Y))
      (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨QS, hQSsub, hQScard⟩ := Finset.exists_subset_card_eq hTpG_card
  rcases Finset.card_eq_two.mp hQScard with ⟨q, s, hqs, rfl⟩
  have hq_mem := Finset.mem_inter.mp (hQSsub (by simp : q ∈ ({q, s} : Finset X)))
  have hs_mem := Finset.mem_inter.mp (hQSsub (by simp : s ∈ ({q, s} : Finset X)))
  have hqTp := Finset.mem_filter.mp hq_mem.1
  have hsTp := Finset.mem_filter.mp hs_mem.1
  have hqG : q ∈ G := hq_mem.2
  have hsG : s ∈ G := hs_mem.2
  have hqp : q ≠ p := (Finset.mem_erase.mp hqTp.1).1
  have hsp : s ≠ p := (Finset.mem_erase.mp hsTp.1).1
  have hqY : q ∈ Y := Finset.mem_of_mem_erase hqTp.1
  have hsY : s ∈ Y := Finset.mem_of_mem_erase hsTp.1
  have hcpq : c_p q ≠ 0 := hqTp.2
  have hcps : c_p s ≠ 0 := hsTp.2
  have hTp_rem : 0 < ((Tp.erase q).erase s).card := by
    have hs_er : s ∈ Tp.erase q := Finset.mem_erase.mpr ⟨hqs.symm, hs_mem.1⟩
    rw [Finset.card_erase_of_mem hs_er, Finset.card_erase_of_mem hq_mem.1]
    omega
  obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp hTp_rem
  have hts : t ≠ s := (Finset.mem_erase.mp ht_mem).1
  have htq : t ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).1
  have htTp := Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht_mem))
  have htp : t ≠ p := (Finset.mem_erase.mp htTp.1).1
  have htY : t ∈ Y := Finset.mem_of_mem_erase htTp.1
  have hcpt : c_p t ≠ 0 := htTp.2
  obtain ⟨i_q, c_q, lam_q, hi_q, hcq_sum, _, hcq_eq⟩ := hproj_data q hqG
  obtain ⟨i_s, c_s, lam_s, hi_s, hcs_sum, _, hcs_eq⟩ := hproj_data s hsG
  -- Glue c_p, c_q, c_s
  have hset_pqs : ({q, p, s} : Finset X) = {p, q, s} := Finset.insert_comm q p {s}
  have hset_spq : ({s, p, q} : Finset X) = {p, q, s} := by rw [Finset.insert_comm s p, Finset.pair_comm s q]
  have hset_sqt : ({s, q, t} : Finset X) = {q, s, t} := Finset.insert_comm s q {t}
  have hq_pqs := hcq_eq p (Finset.mem_erase.mpr ⟨hqp.symm, hpY⟩) s (Finset.mem_erase.mpr ⟨hqs.symm, hsY⟩) hsp.symm
  rw [hset_pqs, hcp_eq q hqTp.1 s hsTp.1 hqs] at hq_pqs
  have hs_pqs := hcs_eq p (Finset.mem_erase.mpr ⟨hsp.symm, hpY⟩) q (Finset.mem_erase.mpr ⟨hqs, hqY⟩) hqp.symm
  rw [hset_spq, hcp_eq q hqTp.1 s hsTp.1 hqs] at hs_pqs
  have hpqs_ne : lam_p * c_p q * c_p s ≠ 0 := mul_ne_zero (mul_ne_zero hlam_p_ne hcpq) hcps
  have hlam_q_ne : lam_q ≠ 0 := fun h => hpqs_ne (by rw [hq_pqs, h, zero_mul, zero_mul])
  have hcqp_ne : c_q p ≠ 0 := fun h => hpqs_ne (by rw [hq_pqs, h, mul_zero, zero_mul])
  have hlam_s_ne : lam_s ≠ 0 := fun h => hpqs_ne (by rw [hs_pqs, h, zero_mul, zero_mul])
  have hcsp_ne : c_s p ≠ 0 := fun h => hpqs_ne (by rw [hs_pqs, h, mul_zero, zero_mul])
  let αq : F := lam_q * c_q p / (lam_p * c_p q)
  let αs : F := lam_s * c_s p / (lam_p * c_p s)
  let d_q : X → F := fun r => αq * c_q r
  let d_s : X → F := fun r => αs * c_s r
  have hdq_eq_cp : ∀ r ∈ Y, r ≠ p → r ≠ q → d_q r = c_p r := by
    intro r hr hrp hrq
    have h1 := hcq_eq p (Finset.mem_erase.mpr ⟨hqp.symm, hpY⟩) r (Finset.mem_erase.mpr ⟨hrq, hr⟩) hrp.symm
    have h2' := hcp_eq q hqTp.1 r (Finset.mem_erase.mpr ⟨hrp, hr⟩) hrq.symm
    have hset : ({q, p, r} : Finset X) = {p, q, r} := Finset.insert_comm q p {r}
    rw [hset, h2'] at h1
    dsimp only [d_q, αq]
    have hden : lam_p * c_p q ≠ 0 := mul_ne_zero hlam_p_ne hcpq
    apply mul_left_cancel₀ hden
    calc (lam_p * c_p q) * (lam_q * c_q p / (lam_p * c_p q) * c_q r)
        = lam_q * c_q p * c_q r := by rw [← mul_assoc, mul_div_cancel₀ _ hden]
      _ = lam_p * c_p q * c_p r := h1.symm
  have hds_eq_cp : ∀ r ∈ Y, r ≠ p → r ≠ s → d_s r = c_p r := by
    intro r hr hrp hrs
    have h1 := hcs_eq p (Finset.mem_erase.mpr ⟨hsp.symm, hpY⟩) r (Finset.mem_erase.mpr ⟨hrs, hr⟩) hrp.symm
    have h2' := hcp_eq s hsTp.1 r (Finset.mem_erase.mpr ⟨hrp, hr⟩) hrs.symm
    have hset : ({s, p, r} : Finset X) = {p, s, r} := Finset.insert_comm s p {r}
    rw [hset, h2'] at h1
    dsimp only [d_s, αs]
    have hden : lam_p * c_p s ≠ 0 := mul_ne_zero hlam_p_ne hcps
    apply mul_left_cancel₀ hden
    calc (lam_p * c_p s) * (lam_s * c_s p / (lam_p * c_p s) * c_s r)
        = lam_s * c_s p * c_s r := by rw [← mul_assoc, mul_div_cancel₀ _ hden]
      _ = lam_p * c_p s * c_p r := h1.symm
  have hdqp_eq_dsp : d_q p = d_s p := by
    have hq_qst := hcq_eq s (Finset.mem_erase.mpr ⟨hqs.symm, hsY⟩) t (Finset.mem_erase.mpr ⟨htq, htY⟩) hts.symm
    have hs_qst := hcs_eq q (Finset.mem_erase.mpr ⟨hqs, hqY⟩) t (Finset.mem_erase.mpr ⟨hts, htY⟩) htq.symm
    rw [hset_sqt, hq_qst] at hs_qst
    have hdqs : αq * c_q s = c_p s := hdq_eq_cp s hsY hsp hqs.symm
    have hdqt : αq * c_q t = c_p t := hdq_eq_cp t htY htp htq
    have hdsq : αs * c_s q = c_p q := hds_eq_cp q hqY hqp hqs
    have hdst : αs * c_s t = c_p t := hds_eq_cp t htY htp hts
    have h1 : d_q p * (lam_q * c_q s * c_q t) = lam_p * c_p q * c_p s * c_p t := by
      have hαq_def : αq * (lam_p * c_p q) = lam_q * c_q p := div_mul_cancel₀ _ (mul_ne_zero hlam_p_ne hcpq)
      calc d_q p * (lam_q * c_q s * c_q t)
          = αq * (lam_q * c_q p) * c_q s * c_q t := by dsimp only [d_q]; ring
        _ = αq * (αq * (lam_p * c_p q)) * c_q s * c_q t := by rw [← hαq_def]
        _ = (lam_p * c_p q) * (αq * c_q s) * (αq * c_q t) := by ring
        _ = lam_p * c_p q * c_p s * c_p t := by rw [hdqs, hdqt]
    have h2' : d_s p * (lam_s * c_s q * c_s t) = lam_p * c_p q * c_p s * c_p t := by
      have hαs_def : αs * (lam_p * c_p s) = lam_s * c_s p := div_mul_cancel₀ _ (mul_ne_zero hlam_p_ne hcps)
      calc d_s p * (lam_s * c_s q * c_s t)
          = αs * (lam_s * c_s p) * c_s q * c_s t := by dsimp only [d_s]; ring
        _ = αs * (αs * (lam_p * c_p s)) * c_s q * c_s t := by rw [← hαs_def]
        _ = (lam_p * c_p s) * (αs * c_s q) * (αs * c_s t) := by ring
        _ = lam_p * c_p q * c_p s * c_p t := by rw [hdsq, hdst]; ring
    have hprod_ne : lam_q * c_q s * c_q t ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlam_p_ne hcpq) hcps) hcpt h1.symm
    apply mul_right_cancel₀ hprod_ne
    rw [h1, hs_qst, h2']
  let d : X → F := fun r => if r = p then d_q p else c_p r
  have hvan_p := ver2_proj_vanish_bilinear (d := d) hpY hi_p hcp_sum (fun r hr => by
    simp [d, (Finset.mem_erase.mp hr).1])
  have hvan_q := ver2_proj_vanish_bilinear (d := d) hqY hi_q
    (by
      have : ∑ r ∈ Y.erase q, d_q r • ver2VecP2 (projAlong (v q) i_q (v r)) =
          αq • ∑ r ∈ Y.erase q, c_q r • ver2VecP2 (projAlong (v q) i_q (v r)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => by simp [d_q, smul_smul]
      rw [this, hcq_sum, smul_zero])
    (fun r hr => by
      by_cases hrp : r = p
      · subst hrp; simp [d]
      · simp only [d, hrp, ↓reduceIte]
        exact (hdq_eq_cp r (Finset.mem_of_mem_erase hr) hrp (Finset.mem_erase.mp hr).1).symm)
  have hvan_s := ver2_proj_vanish_bilinear (d := d) hsY hi_s
    (by
      have : ∑ r ∈ Y.erase s, d_s r • ver2VecP2 (projAlong (v s) i_s (v r)) =
          αs • ∑ r ∈ Y.erase s, c_s r • ver2VecP2 (projAlong (v s) i_s (v r)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => by simp [d_s, smul_smul]
      rw [this, hcs_sum, smul_zero])
    (fun r hr => by
      by_cases hrp : r = p
      · subst hrp; simp [d, hdqp_eq_dsp]
      · simp only [d, hrp, ↓reduceIte]
        exact (hds_eq_cp r (Finset.mem_of_mem_erase hr) hrp (Finset.mem_erase.mp hr).1).symm)
  exact hno (hasVer2Dep_of_three_proj_bilinear hv hpY hqY hsY htY hqp hsp hqs htp htq hts
    (by simp [d, hqp, hcpq]) hvan_p hvan_q hvan_s)

end Theorem55_3

end FiniteFieldFermat.Stage55Char3Dim3MatchingCollapseAndS2Rigidity
