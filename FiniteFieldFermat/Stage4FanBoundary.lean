import FiniteFieldFermat.LinearRangeMDS

/-!
# Stage 4.3.D & 4.3.B': Fan Exterior Operator Beyond `r ≤ e * (p - 2)`

Pure-kernel Lean 4 formalization of the Stage 4.3.D unconditional kernel-vanishing theorem
and the Stage 4.3.B' / 4.4.A / 4.4.B master reductions:

1. `theorem_4_2_ker_Dr_eq_zero_unbounded_r`: Removes the upper bound `r ≤ e * (p - 2)`
   completely from `theorem_4_2_ker_Dr_eq_zero`, proving `ker D_r^{(e)}(H) = {0}` for ALL `r`
   whenever `2 * r + e + (r - min r ((e - 1) * (p - 2))) ≤ |X₀|`.
2. `theorem_4_3_D_boundary_plus_one_vanishing` (**Conjecture 4.3.D — Unconditionally Proved**):
   At the exact `+1` boundary `r = e * (p - 2) + 1`, `|X₀| ≥ 2 * r + e + (p - 1)` implies
   `ker D_r^{(e)}(H) = {0}` for every arc `H` in every odd characteristic `p ≥ 3`.
3. `extension_obstruction_boundary_ker_witness`: For EVERY `[q + 2, k]_q` MDS code with
   `2p - 1 ≤ k ≤ (q + 3) / 2` (NO `k ≤ B(p, q)` assumption!), produces an explicit
   `(p - 1)`-quotient arc `w : X₁ → K^{r + 1}` of exact size `|X₁| = 2 * r + e + (p - 2)`
   and an everywhere-nonzero kernel witness `x ∈ ker D_r^{(e)}(w)`.
4. `char3_B_plus_one_exact_gap_one`: For every `q = 3^h` (`h ≥ 3`), at `k = B(3, 3^h) + 1`,
   the parameters satisfy `r = e * (3 - 2) + 1` identically.
5. `mds_conjecture_F121_single_open_pair`: Formally certifies in the Lean kernel that over
   `𝔽₁₂₁`, every `[n, k]₁₂₁` MDS code with `2 ≤ k ≤ 121` and `k ∉ {61, 62}` has `n ≤ 122`.
6. `mds_conjecture_char3_B_plus_one_from_43B`: Master reduction showing that Conjecture 4.3.B'
   immediately closes `k = B(3, 3^h) + 1` (and its dual) for all `h ≥ 3`.
-/

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.LocalMatchingTheorem FiniteFieldFermat.BallMDSConjecture
  FiniteFieldFermat.BallDeBeuleMDS FiniteFieldFermat.MDSDualAndBallLemma

namespace FiniteFieldFermat.Stage4FanBoundary

section UnboundedKernelVanishing

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Stage 4.3.D (General Unbounded-`r` Kernel Vanishing)**:
    For EVERY odd prime `p ≥ 3`, EVERY `e ≥ 2`, and EVERY `r : ℕ` (with NO upper bound
    `r ≤ e * (p - 2)`!), if `v : X → (Fin (r + 1) → F)` is an arc on `X₀` of size
    `2 * r + e + (r - min r ((e - 1) * (p - 2))) ≤ X₀.card`, then `ker D_r^{(e)}(v) = {0}`. -/
theorem theorem_4_2_ker_Dr_eq_zero_unbounded_r {e r p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (he2 : 2 ≤ e)
    {X₀ : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn X₀ v)
    (hX₀ : 2 * r + e + (r - min r ((e - 1) * (p - 2))) ≤ X₀.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = r → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = e →
      ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) :
    ∀ C, C ⊆ X₀ → C.card = r → x C = 0 := by
  by_cases hr0 : r = 0
  · subst hr0; intro C _ hCcard; obtain rfl := card_eq_zero.mp hCcard
    obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq (by omega : e ≤ X₀.card)
    have h0 := hker U hUsub hUcard Fin.elim0 (fun ⟨i, _⟩ => Fin.elim0 i)
      (by intro y hy; simp [matchingSupport] at hy)
    rw [matchingDiff_empty] at h0
    exact (mul_eq_zero.mp h0).resolve_right (prod_ne_zero_iff.mpr fun u hu =>
      hα_ne ∅ (empty_subset _) card_empty u (mem_sdiff.mpr ⟨hUsub hu, notMem_empty u⟩))
  · let T : ℕ := min r ((e - 1) * (p - 2))
    have hT1 : 1 ≤ T := le_min (by omega) (Nat.mul_pos (by omega) (by omega))
    have hT_le_r : T ≤ r := min_le_left _ _
    have hT_bound : T ≤ (e - 1) * (p - 2) := min_le_right _ _
    let s₀ : ℕ := r - T
    let Φ : Finset X → (Fin e → (Fin (r + 1) → F)) → F := fun C ξ => x C * ∏ m : Fin e, α C (ξ m)
    have hΦ_upd : ∀ C (ξ : Fin e → (Fin (r + 1) → F)) (i : Fin e) (a : Fin (r + 1) → F),
        Φ C (Function.update ξ i a) = x C * (α C a * ∏ m ∈ univ.erase i, α C (ξ m)) := fun C ξ i a => by
      dsimp only [Φ]; congr 1
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
      congr 1; exact prod_congr rfl fun m hm => by rw [Function.update_of_ne (mem_erase.mp hm).1]
    have hmd_add : ∀ {s : ℕ} (P : Fin s → X × X) (J : Finset X) (ξ : Fin e → (Fin (r + 1) → F))
        (i : Fin e) (a b : Fin (r + 1) → F),
        matchingDiff P (fun I => Φ (I ∪ J) (Function.update ξ i (a + b))) =
          matchingDiff P (fun I => Φ (I ∪ J) (Function.update ξ i a)) +
          matchingDiff P (fun I => Φ (I ∪ J) (Function.update ξ i b)) := fun P J ξ i a b => by
      unfold matchingDiff; rw [← sum_add_distrib]
      exact sum_congr rfl fun ε _ => by dsimp only; rw [hΦ_upd, hΦ_upd, hΦ_upd, map_add]; rw [← smul_add]; congr 1; ring
    have hmd_smul : ∀ {s : ℕ} (P : Fin s → X × X) (J : Finset X) (ξ : Fin e → (Fin (r + 1) → F))
        (i : Fin e) (c : F) (a : Fin (r + 1) → F),
        matchingDiff P (fun I => Φ (I ∪ J) (Function.update ξ i (c • a))) =
          c * matchingDiff P (fun I => Φ (I ∪ J) (Function.update ξ i a)) := fun P J ξ i c a => by
      unfold matchingDiff; rw [mul_sum]
      exact sum_congr rfl fun ε _ => by dsimp only; rw [hΦ_upd, hΦ_upd, map_smul, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]; ring
    have hΦ_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ (ξ : Fin e → (Fin (r + 1) → F)),
        (∃ m, ∃ c ∈ C, ξ m = v c) → Φ C ξ = 0 := fun C hC hCc ξ ⟨m, c, hcC, hm⟩ => by
      dsimp only [Φ]; rw [prod_eq_zero (mem_univ m) (by rw [hm]; exact hα_van C hC hCc c hcC), mul_zero]
    have hΔs₀ : ∀ (P₀ : Fin s₀ → X × X), IsPresentedMatching P₀ → matchingSupport P₀ ⊆ X₀ →
        ∀ J, J ⊆ X₀ \ matchingSupport P₀ → J.card = T →
          ∀ ξ : Fin e → (Fin (r + 1) → F), matchingDiff P₀ (fun I => Φ (I ∪ J) ξ) = 0 := by
      intro P₀ hP₀ hP₀sub J hJsub hJcard
      let Y : Finset X := X₀ \ matchingSupport P₀
      have hYcard : r + T + e ≤ Y.card := by rw [card_sdiff_of_subset hP₀sub, card_matchingSupport hP₀]; omega
      have hvY : IsArcOn Y v := fun S hS hSY => hv S hS (hSY.trans sdiff_subset)
      apply multilinear_vanish_of_arc_eval hvY (by omega) _ (hmd_add P₀ J) (hmd_smul P₀ J)
      intro u huY
      let S₀ : Finset X := J ∪ univ.image u
      have hS₀sub : S₀ ⊆ Y := union_subset hJsub (fun y hy => by obtain ⟨m, _, rfl⟩ := mem_image.mp hy; exact huY m)
      have hS₀card : S₀.card ≤ r + T + e := by
        have h1 : S₀.card ≤ J.card + (univ.image u).card := card_union_le J (univ.image u)
        have h2 : (univ.image u).card ≤ e := by simpa using card_image_le (f := u) (s := univ)
        omega
      obtain ⟨S₁, hS₁sub, hS₁card⟩ :=
        exists_subset_card_eq (by rw [card_sdiff_of_subset hS₀sub]; omega : (r + T + e) - S₀.card ≤ (Y \ S₀).card)
      let X₁ : Finset X := S₀ ∪ S₁
      have hX₁sub : X₁ ⊆ Y := union_subset hS₀sub (hS₁sub.trans sdiff_subset)
      have hX₁card : X₁.card = (r + 1) + (T + e - 1) := by
        rw [card_union_of_disjoint (disjoint_sdiff.mono_right hS₁sub), hS₁card]; omega
      obtain ⟨w, hw, hw_orth⟩ := exists_gale_dual_arc (fun S hS hSX₁ => hvY S hS (hSX₁.trans hX₁sub)) hX₁card
      let E : Finset X → (Fin e → X) → F := fun J' u' => matchingDiff P₀ (fun I => Φ (I ∪ J') (fun m => v (u' m)))
      have hE_rel : ∀ J', J' ⊆ X₁ → J'.card = T → ∀ u' : Fin e → X, (∀ m, u' m ∈ X₁) →
          ∑ y ∈ X₁, E J' (Function.update u' ⟨0, by omega⟩ y) • w y = 0 := by
        intro J' _ _ u' _
        let ℓ : (Fin (r + 1) → F) →ₗ[F] F :=
          { toFun := fun ξ₀ => matchingDiff P₀ (fun I => Φ (I ∪ J') (Function.update (fun m => v (u' m)) ⟨0, by omega⟩ ξ₀))
            map_add' := fun a b => by simpa [Function.update_idem] using hmd_add P₀ J' (fun m => v (u' m)) ⟨0, by omega⟩ a b
            map_smul' := fun c a => by simpa [Function.update_idem, smul_eq_mul] using hmd_smul P₀ J' (fun m => v (u' m)) ⟨0, by omega⟩ c a }
        rw [← hw_orth ℓ]
        refine sum_congr rfl fun y _ => congrArg (· • w y) ?_
        dsimp only [E, ℓ, LinearMap.coe_mk, AddHom.coe_mk]
        refine congrArg (matchingDiff P₀) (funext fun I => congrArg (Φ (I ∪ J')) (funext fun m => ?_))
        by_cases hm : m = ⟨0, by omega⟩ <;> simp [Function.update, hm]
      have hE_match : ∀ U, U ⊆ X₁ → U.card = e →
          ∀ P : Fin T → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₁ \ U →
            matchingDiff P (fun J' => evalSet (E J') U) = 0 := by
        intro U hUsub hUcard P hP hPsupp
        obtain ⟨Q, hQ, hQsupp, hQdiff⟩ := matchingDiff_append_gen (H := F) P₀ hP₀ P hP
          (disjoint_sdiff.mono_right (hPsupp.trans (sdiff_subset.trans hX₁sub)))
        obtain ⟨Q', hQ', hQ'supp, hQ'diff⟩ := matchingDiff_cast (H := F) (by omega : s₀ + T = r) Q hQ
        have hQ'sub : matchingSupport Q' ⊆ X₀ \ U := by
          rw [hQ'supp, hQsupp]
          exact union_subset (fun y hy => mem_sdiff.mpr ⟨hP₀sub hy, fun hyU => (mem_sdiff.mp (hX₁sub (hUsub hyU))).2 hy⟩)
            (fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp (hX₁sub (mem_sdiff.mp (hPsupp hy)).1)).1, (mem_sdiff.mp (hPsupp hy)).2⟩)
        have h0 := hker U (hUsub.trans (hX₁sub.trans sdiff_subset)) hUcard Q' hQ' hQ'sub
        rw [hQ'diff, hQdiff] at h0; rw [← h0]
        refine congrArg (matchingDiff P) (funext fun J' => ?_)
        unfold evalSet; rw [dif_pos hUcard]
        refine congrArg (matchingDiff P₀) (funext fun I => congrArg (x (I ∪ J') * ·) ?_)
        rw [← Finset.prod_coe_sort U, ← Equiv.prod_comp (U.orderIsoOfFin hUcard).toEquiv]; rfl
      exact lemma_4_1_multilinear_descent hp hp3 he2 T hT1 hT_bound X₁ w hw (by omega) E
        (fun J' _ _ u' σ => congrArg (matchingDiff P₀) (funext fun I => by dsimp only [Φ]; congr 1; exact Equiv.prod_comp σ (fun m => α (I ∪ J') (v (u' m)))))
        (fun J' hJ's hJ'c u' ⟨m, hm⟩ => by
          dsimp only [E]; unfold matchingDiff; refine sum_eq_zero fun ε _ => ?_
          have hIsub := transversal_subset_support P₀ ε
          dsimp only; rw [hΦ_van _ (union_subset (hIsub.trans hP₀sub) (hJ's.trans (hX₁sub.trans sdiff_subset)))
            (by rw [card_union_of_disjoint (disjoint_sdiff.mono hIsub (hJ's.trans hX₁sub)), transversal_card hP₀ ε, hJ'c]; omega)
            _ ⟨m, u' m, mem_union_right _ hm, rfl⟩, smul_zero])
        hE_rel hE_match J (subset_union_left.trans subset_union_left) hJcard u
        (fun m => subset_union_left (mem_union_right J (mem_image.mpr ⟨m, mem_univ _, rfl⟩)))
    have hdesc : ∀ (d s : ℕ), s ≤ s₀ → s₀ - s ≤ d →
        ∀ (P : Fin s → X × X), IsPresentedMatching P → matchingSupport P ⊆ X₀ →
          ∀ J, J ⊆ X₀ \ matchingSupport P → J.card = r - s →
            ∀ ξ : Fin e → (Fin (r + 1) → F), matchingDiff P (fun I => Φ (I ∪ J) ξ) = 0 := by
      intro d; induction d with
      | zero =>
        intro s hs hle P hP hPsub J hJsub hJcard ξ
        obtain rfl : s = s₀ := by omega
        exact hΔs₀ P hP hPsub J hJsub (by omega) ξ
      | succ d ih =>
        intro s hs hle P hP hPsub J hJsub hJcard ξ
        by_cases hle' : s₀ - s ≤ d
        · exact ih s hs hle' P hP hPsub J hJsub hJcard ξ
        · let Y : Finset X := X₀ \ matchingSupport P
          have hYcard : r + 1 ≤ Y.card := by rw [card_sdiff_of_subset hPsub, card_matchingSupport hP]; omega
          have hvY : IsArcOn Y v := fun S hS hSY => hv S hS (hSY.trans sdiff_subset)
          have hconst : ∀ (ξ' : Fin e → (Fin (r + 1) → F)) (k : ℕ) (J₁ J₂ : Finset X),
              J₁ ⊆ Y → J₂ ⊆ Y → J₁.card = r - s → J₂.card = r - s → (J₁ \ J₂).card ≤ k →
              matchingDiff P (fun I => Φ (I ∪ J₁) ξ') = matchingDiff P (fun I => Φ (I ∪ J₂) ξ') := by
            intro ξ' k; induction k with
            | zero =>
              intro J₁ J₂ _ _ hc1 hc2 hdiff0
              rw [eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.le_zero.mp hdiff0))) (by omega)]
            | succ k ihk =>
              intro J₁ J₂ h1 h2 hc1 hc2 hdiff
              by_cases h0 : (J₁ \ J₂).card = 0
              · exact ihk J₁ J₂ h1 h2 hc1 hc2 (by omega)
              · obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
                have ha1 := (mem_sdiff.mp ha).1
                have h21_pos : 0 < (J₂ \ J₁).card := by
                  have := card_sdiff_add_card_inter J₁ J₂
                  have := card_sdiff_add_card_inter J₂ J₁; rw [inter_comm] at this; omega
                obtain ⟨b, hb⟩ := card_pos.mp h21_pos
                have hb2 := (mem_sdiff.mp hb).1
                have hb1 := (mem_sdiff.mp hb).2
                have hab : a ≠ b := fun h => hb1 (h ▸ ha1)
                let J₀ := J₁.erase a
                let J₁' := insert b J₀
                let Q : Fin (s + 1) → X × X := Fin.snoc P (a, b)
                have hQ := isPresentedMatching_snoc P hP hab (mem_sdiff.mp (h1 ha1)).2 (mem_sdiff.mp (h2 hb2)).2
                have hQsub : matchingSupport Q ⊆ X₀ := by
                  rw [matchingSupport_snoc]; exact insert_subset (mem_sdiff.mp (h1 ha1)).1 (insert_subset (mem_sdiff.mp (h2 hb2)).1 hPsub)
                have hJ₀_in_Q : J₀ ⊆ X₀ \ matchingSupport Q := fun y hy => by
                  rw [matchingSupport_snoc]
                  refine mem_sdiff.mpr ⟨(mem_sdiff.mp (h1 (erase_subset _ _ hy))).1, fun h => ?_⟩
                  simp only [mem_insert] at h
                  rcases h with rfl | rfl | hP'
                  · exact (mem_erase.mp hy).1 rfl
                  · exact hb1 (erase_subset _ _ hy)
                  · exact (mem_sdiff.mp (h1 (erase_subset _ _ hy))).2 hP'
                have hQ0 := ih (s + 1) (by omega) (by omega) Q hQ hQsub J₀ hJ₀_in_Q (by rw [card_erase_of_mem ha1, hc1]; omega) ξ'
                rw [matchingDiff_snoc_eq] at hQ0
                have hstep1 : matchingDiff P (fun I => Φ (I ∪ J₁) ξ') = matchingDiff P (fun I => Φ (I ∪ J₁') ξ') := by
                  have hsub0 := sub_eq_zero.mp hQ0
                  have heq_a : ∀ I, insert a I ∪ J₀ = I ∪ J₁ := fun I => by
                    ext y; simp only [mem_union, mem_insert, J₀, mem_erase]
                    exact ⟨fun h => by rcases h with (rfl | h) | ⟨_, h⟩ <;> simp [*, ha1],
                           fun h => by rcases h with h | h; exact Or.inl (Or.inr h)
                                       by_cases hya : y = a; exact Or.inl (Or.inl hya); exact Or.inr ⟨hya, h⟩⟩
                  have heq_b : ∀ I, insert b I ∪ J₀ = I ∪ J₁' := fun I => by ext y; simp only [mem_union, mem_insert, J₁']; tauto
                  simpa only [heq_a, heq_b] using hsub0
                have hdiff' : (J₁' \ J₂).card ≤ k := by
                  have hsub : J₁' \ J₂ ⊆ (J₁ \ J₂).erase a := fun y hy => by
                    simp only [J₁', J₀, mem_sdiff, mem_insert, mem_erase] at hy ⊢
                    rcases hy.1 with rfl | ⟨hya, hy1⟩; exacts [absurd hb2 hy.2, ⟨hya, hy1, hy.2⟩]
                  have := card_le_card hsub; rw [card_erase_of_mem ha] at this; omega
                rw [hstep1]
                exact ihk J₁' J₂ (insert_subset (h2 hb2) ((erase_subset _ _).trans h1)) h2
                  (by rw [card_insert_of_notMem (fun h => hb1 (erase_subset _ _ h)), card_erase_of_mem ha1, hc1]; omega) hc2 hdiff'
          obtain ⟨c, hc⟩ := exists_arc_span hvY hYcard (ξ ⟨0, by omega⟩)
          rw [show ξ = Function.update ξ ⟨0, by omega⟩ (∑ y ∈ Y, c y • v y) by rw [← hc, Function.update_eq_self],
              multilinear_sum_update (fun ξ' => matchingDiff P (fun I => Φ (I ∪ J) ξ')) (hmd_add P J) (hmd_smul P J)]
          refine sum_eq_zero fun y hy => ?_
          rw [hmd_smul]
          obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := exists_subset_card_eq (by rw [card_erase_of_mem hy]; omega : (r - s) - 1 ≤ (Y.erase y).card)
          let Jy := insert y J₀
          have hJysub : Jy ⊆ Y := insert_subset hy (hJ₀sub.trans (erase_subset _ _))
          have hJycard : Jy.card = r - s := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hJ₀sub h)).1 rfl), hJ₀card]; omega
          rw [hconst _ (J \ Jy).card J Jy hJsub hJysub hJcard hJycard le_rfl]
          have hJy0 : matchingDiff P (fun I => Φ (I ∪ Jy) (Function.update ξ ⟨0, by omega⟩ (v y))) = 0 := by
            unfold matchingDiff; refine sum_eq_zero fun ε _ => ?_
            have hIsub := transversal_subset_support P ε
            dsimp only; rw [hΦ_van _ (union_subset (hIsub.trans hPsub) (hJysub.trans sdiff_subset))
              (by rw [card_union_of_disjoint (disjoint_sdiff.mono hIsub hJysub), transversal_card hP ε, hJycard]; omega)
              _ ⟨⟨0, by omega⟩, y, mem_union_right _ (mem_insert_self y J₀), by simp⟩, smul_zero]
          rw [hJy0, mul_zero]
    intro C hCsub hCcard
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_sdiff_of_subset hCsub, hCcard]; omega : 0 < (X₀ \ C).card)
    have h0 := hdesc s₀ 0 (Nat.zero_le _) le_rfl Fin.elim0 (fun ⟨i, _⟩ => Fin.elim0 i)
      (by intro y hy; simp [matchingSupport] at hy) C
      (by rw [show matchingSupport (Fin.elim0 : Fin 0 → X × X) = ∅ by ext y; simp [matchingSupport], sdiff_empty]; exact hCsub)
      (by omega) (fun _ => v u)
    rw [matchingDiff_empty] at h0
    simp only [Φ, empty_union, prod_const, card_univ, Fintype.card_fin] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero e (hα_ne C hCsub hCcard u hu))

/-- **Conjecture 4.3.D (Unconditionally Proved)**:
    At the exact `+1` boundary `r = e * (p - 2) + 1`, EVERY arc `v : X₀ → F^{r + 1}` of size
    `2 * r + e + (p - 1) ≤ |X₀|` satisfies `ker D_r^{(e)}(v) = {0}` in every odd characteristic `p ≥ 3`. -/
theorem theorem_4_3_D_boundary_plus_one_vanishing {e p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (he2 : 2 ≤ e)
    {X₀ : Finset X} {v : X → (Fin (e * (p - 2) + 1 + 1) → F)} (hv : IsArcOn X₀ v)
    (hX₀ : 2 * (e * (p - 2) + 1) + e + (p - 1) ≤ X₀.card)
    (α : Finset X → (Fin (e * (p - 2) + 1 + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = e * (p - 2) + 1 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = e * (p - 2) + 1 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = e →
      ∀ P : Fin (e * (p - 2) + 1) → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) :
    ∀ C, C ⊆ X₀ → C.card = e * (p - 2) + 1 → x C = 0 := by
  have heq_mul : e * (p - 2) = (e - 1) * (p - 2) + (p - 2) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    ring
  have hmin : min (e * (p - 2) + 1) ((e - 1) * (p - 2)) = (e - 1) * (p - 2) :=
    min_eq_right (by omega)
  exact theorem_4_2_ker_Dr_eq_zero_unbounded_r hp hp3 he2 hv (by rw [hmin]; omega) α hα_van hα_ne x hker

end UnboundedKernelVanishing

section BoundaryWitnessAndReductions

/-- **Unconditional Boundary Kernel Witness (NO `k ≤ B(p, q)` Assumption!)**:
    For EVERY odd-characteristic `[q + 2, k]_q` MDS code with `2p - 1 ≤ k ≤ (q + 3) / 2`,
    letting `r = k - p` and `e = q + 5 - 2k ≥ 2`, projecting away any `(p - 1)`-subset yields
    an arc `w : X₁ → K^{r + 1}` of exact size `|X₁| = 2 * r + e + (p - 2)` admitting an
    everywhere-nonzero vector `x ∈ ker D_r^{(e)}(w)`. -/
theorem extension_obstruction_boundary_ker_witness {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [LinearOrder ι]
    (hodd : 3 ≤ ringChar K) (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : 2 * ringChar K - 1 ≤ k) (h2k_le : 2 * k ≤ Fintype.card K + 3)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) :
    let p := ringChar K
    let r := k - p
    let e := Fintype.card K + 5 - 2 * k
    ∃ (X₁ : Finset ι) (w : ι → (Fin (r + 1) → K))
      (α : Finset ι → (Fin (r + 1) → K) →ₗ[K] K) (x : Finset ι → K),
      X₁.card = 2 * r + e + (p - 2) ∧
      IsArcOn X₁ w ∧
      (∀ B, B ⊆ X₁ → B.card = r → ∀ c ∈ B, α B (w c) = 0) ∧
      (∀ B, B ⊆ X₁ → B.card = r → ∀ u ∈ X₁ \ B, α B (w u) ≠ 0) ∧
      (∀ B, B ⊆ X₁ → B.card = r → x B ≠ 0) ∧
      (∀ U, U ⊆ X₁ → U.card = e →
        ∀ P : Fin r → ι × ι, IsPresentedMatching P → matchingSupport P ⊆ X₁ \ U →
          matchingDiff P (fun B => x B * ∏ u ∈ U, α B (w u)) = 0) := by
  intro p r e
  have : CharP K p := ringChar.charP K
  have hp_prime : Nat.Prime p := (finite_field_char_prime_and_card K).1
  have hkr : p + r = k := by omega
  have he2 : 2 ≤ e := by omega
  have hr2 : 2 ≤ r := by omega
  have hX₀ : (univ : Finset ι).card = 2 * (p + r) - 3 + e := by rw [card_univ, hN]; omega
  obtain ⟨G, hG⟩ := exists_mds_generator_matrix C (p + r) (by rw [hC_dim, hkr]) hmds
  let v : ι → (Fin (p + r) → K) := fun y i => G i y
  have hv : IsArcOn (univ : Finset ι) v := fun S hS _ =>
    isUnit_iff_ne_zero.mpr (hG (fun j => S.orderEmbOfFin hS j) (S.orderEmbOfFin hS).injective)
  have hk1 : 1 ≤ p + r := by omega
  let a : Finset ι → K := fun B => (∏ w ∈ univ \ B, detFunVal hk1 v B w)⁻¹ ^ 2
  have hdet_eq : ∀ (B : Finset ι) (hB : B.card = p + r - 1) (u : ι),
      detFunVal hk1 v B u = detH G B hB u := by
    intro B hB u; unfold detFunVal detFunctional detH detCols colsH
    rw [dif_pos hB]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hdim_k : (p + r - 1) + 1 = p + r := by omega
    rw [show (Matrix.of fun (i j : Fin (p + r - 1 + 1)) =>
        if hj : j.1 < p + r - 1 then (v (B.orderEmbOfFin hB ⟨j.1, hj⟩) ∘ Fin.cast hdim_k) i
        else (v u ∘ Fin.cast hdim_k) i) =
      Matrix.reindex (finCongr hdim_k.symm) (finCongr hdim_k.symm)
        (Matrix.of fun (i j : Fin (p + r)) => G i (if hj : j.1 < p + r - 1 then B.orderEmbOfFin hB ⟨j.1, hj⟩ else u)) by
      ext i j; simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        finCongr_symm, finCongr_apply, v, Function.comp, Fin.val_cast]; split_ifs <;> rfl,
      Matrix.det_reindex_self]
  have ha_ne : ∀ B, B ⊆ univ → B.card = p + r - 1 → a B ≠ 0 := fun B _ hB =>
    pow_ne_zero 2 (inv_ne_zero (prod_ne_zero_iff.mpr fun w hw => by
      rw [hdet_eq B hB w]; exact hG _ (colsH_injective B hB w (mem_sdiff.mp hw).2)))
  have hsum : ∀ U, U ⊆ (univ : Finset ι) → U.card = e → ∀ S, S ⊆ (univ : Finset ι) \ U → S.card = p + r - 2 →
      ∑ z ∈ (univ : Finset ι) \ (U ∪ S), a (insert z S) * ∏ u ∈ U, detFunVal hk1 v (insert z S) u = 0 := by
    intro U _ hUcard S hSsub hScard
    let A : Finset ι := univ \ U
    have hball := ball_simplex_zero_sum G (by omega : 3 ≤ p + r) hG (by omega) (p + r - 3) (by omega) (by omega)
      A S (by rw [card_sdiff_of_subset (subset_univ U), card_univ, hN, hUcard]; omega) hSsub hScard
    rw [show (univ : Finset ι) \ (U ∪ S) = A \ S by ext z; simp only [A, mem_sdiff, mem_union, mem_univ, true_and, not_or],
        ← hball]
    refine sum_congr rfl fun z hz => ?_
    have hBcard : (insert z S).card = p + r - 1 := by rw [card_insert_of_notMem (mem_sdiff.mp hz).2, hScard]; omega
    have hBsubA : insert z S ⊆ A := insert_subset (mem_sdiff.mp hz).1 hSsub
    unfold ballWeight; rw [dif_pos hBcard]; dsimp only [a]
    have hsplit : univ \ insert z S = (A \ insert z S) ∪ U := by
      ext y; simp only [A, mem_sdiff, mem_union, mem_univ, true_and]
      exact ⟨fun hy => if hyU : y ∈ U then Or.inr hyU else Or.inl ⟨hyU, hy⟩,
             fun h => h.elim And.right fun hyU hB => (mem_sdiff.mp (hBsubA hB)).2 hyU⟩
    have hdisj_AU : Disjoint (A \ insert z S) U := disjoint_left.mpr fun _ hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    have hne_U : (∏ u ∈ U, detH G (insert z S) hBcard u) ≠ 0 :=
      prod_ne_zero_iff.mpr fun u hu => hG _ (colsH_injective _ hBcard u (fun hB => (mem_sdiff.mp (hBsubA hB)).2 hu))
    have hne_A : (∏ w ∈ A \ insert z S, detH G (insert z S) hBcard w) ≠ 0 :=
      prod_ne_zero_iff.mpr fun w hw => hG _ (colsH_injective _ hBcard w (mem_sdiff.mp hw).2)
    rw [prod_congr rfl fun w _ => hdet_eq _ hBcard w, prod_congr rfl fun u _ => hdet_eq _ hBcard u,
        hsplit, prod_union hdisj_AU]
    field_simp [hne_U, hne_A]
  have hdim_eq : p + r = (r + 1) + (p - 1) := by omega
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq (by omega : p - 1 ≤ (univ : Finset ι).card)
  let v_cast : ι → (Fin ((r + 1) + (p - 1)) → K) := fun y => v y ∘ Fin.cast hdim_eq.symm
  obtain ⟨Q, hQD, hw⟩ := exists_arc_quotient_proj_finset (r := r) (p - 1) (isArcOn_cast hdim_eq hv) (by omega) D hDsub hDcard
  let X₁ : Finset ι := univ \ D
  let w : ι → (Fin (r + 1) → K) := fun y => Q.mulVec (v_cast y)
  have hX₁card : X₁.card = 2 * r + e + (p - 2) := by rw [card_sdiff_of_subset hDsub, hX₀, hDcard]; omega
  let α : Finset ι → (Fin (r + 1) → K) →ₗ[K] K := fun B => if hB : B.card = r then detFunctional w B hB else 0
  have hα_van : ∀ B, B ⊆ X₁ → B.card = r → ∀ c ∈ B, α B (w c) = 0 := fun B _ hB c hc => by
    simp only [α, dif_pos hB]; exact detFunctional_vanish_of_mem w B hB hc
  have hα_ne : ∀ B, B ⊆ X₁ → B.card = r → ∀ u ∈ X₁ \ B, α B (w u) ≠ 0 := fun B hBs hB u hu => by
    simp only [α, dif_pos hB]; exact detFunctional_ne_zero_of_isArcOn hw hBs hB hu
  have hratio_exists : ∀ B, B ⊆ X₁ → B.card = r →
      ∃ c : K, c ≠ 0 ∧ ∀ u ∈ X₁, detFunVal hk1 v (D ∪ B) u = c * α B (w u) := by
    intro B hBsub hBcard
    have hDBsub : D ∪ B ⊆ univ := subset_univ _
    have hDBcard : (D ∪ B).card = p + r - 1 := by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hBsub), hDcard, hBcard]; omega
    obtain ⟨u₀, hu₀⟩ := card_pos.mp (by rw [card_sdiff_of_subset hBsub, hX₁card, hBcard]; omega : 0 < (X₁ \ B).card)
    have hu₀DB : u₀ ∈ univ \ (D ∪ B) :=
      mem_sdiff.mpr ⟨mem_univ _, by simp [(mem_sdiff.mp (mem_sdiff.mp hu₀).1).2, (mem_sdiff.mp hu₀).2]⟩
    have hdim1 : (p + r - 1) + 1 = p + r := by omega
    let cast1 : (Fin (p + r) → K) →ₗ[K] (Fin ((p + r - 1) + 1) → K) := ⟨⟨(· ∘ Fin.cast hdim1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let cast2 : (Fin (p + r) → K) →ₗ[K] (Fin ((r + 1) + (p - 1)) → K) := ⟨⟨(· ∘ Fin.cast hdim_eq.symm), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let ℓ₁ := (detFunctional (fun y => v y ∘ Fin.cast hdim1) (D ∪ B) hDBcard).comp cast1
    let ℓ₂ := (α B).comp ((Matrix.mulVecLin Q).comp cast2)
    obtain ⟨c, hc_ne, hc_eq⟩ := linearMap_eq_smul_of_vanish_on_hyperplane hv hDBsub hDBcard hu₀DB hk1 ℓ₁ ℓ₂
      (fun b hb => detFunctional_vanish_of_mem (fun y => v y ∘ Fin.cast hdim1) (D ∪ B) hDBcard hb)
      (fun b hb => (mem_union.mp hb).elim (fun hbD => by change α B (Q.mulVec (v_cast b)) = 0; rw [hQD b hbD, map_zero])
        (hα_van B hBsub hBcard b))
      (detFunctional_ne_zero_of_isArcOn (isArcOn_cast hdim1.symm hv) hDBsub hDBcard hu₀DB)
      (hα_ne B hBsub hBcard u₀ hu₀)
    exact ⟨c, hc_ne, fun u _ => by unfold detFunVal; rw [dif_pos hDBcard]; exact hc_eq (v u)⟩
  let cRatio : Finset ι → K := fun B => if h : B ⊆ X₁ ∧ B.card = r then (hratio_exists B h.1 h.2).choose else 0
  have hcRatio_ne : ∀ B, B ⊆ X₁ → B.card = r → cRatio B ≠ 0 := fun B hBs hBc => by
    dsimp only [cRatio]; rw [dif_pos ⟨hBs, hBc⟩]; exact (hratio_exists B hBs hBc).choose_spec.1
  have hcRatio_eq : ∀ B, B ⊆ X₁ → B.card = r → ∀ u ∈ X₁, detFunVal hk1 v (D ∪ B) u = cRatio B * α B (w u) := fun B hBs hBc => by
    dsimp only [cRatio]; rw [dif_pos ⟨hBs, hBc⟩]; exact (hratio_exists B hBs hBc).choose_spec.2
  let x : Finset ι → K := fun B => a (D ∪ B) * (cRatio B) ^ e
  have hx_ne : ∀ B, B ⊆ X₁ → B.card = r → x B ≠ 0 := fun B hBs hBc =>
    mul_ne_zero (ha_ne (D ∪ B) (subset_univ _)
      (by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hBs), hDcard, hBc]; omega))
      (pow_ne_zero e (hcRatio_ne B hBs hBc))
  have hker : ∀ U, U ⊆ X₁ → U.card = e → ∀ P : Fin r → ι × ι, IsPresentedMatching P → matchingSupport P ⊆ X₁ \ U →
      matchingDiff P (fun B => x B * ∏ u ∈ U, α B (w u)) = 0 := by
    intro U hUsub hUcard P hP hPsupp
    let W : Finset ι := univ \ U
    have hUsub0 : U ⊆ univ := subset_univ _
    have hWcard : W.card = 2 * (p + r) - 3 := by rw [card_sdiff_of_subset hUsub0, hX₀, hUcard]; omega
    let embW := W.orderEmbOfFin hWcard
    let eW : Fin (2 * (p + r) - 3) ≃ {y // y ∈ W} := (W.orderIsoOfFin hWcard).toEquiv
    let aW : Finset (Fin (2 * (p + r) - 3)) → K := fun B => a (B.image embW) * ∏ u ∈ U, detFunVal hk1 v (B.image embW) u
    have haW_sum : ∀ A : Finset (Fin (2 * (p + r) - 3)), A.card = p + r - 2 →
        (∑ B ∈ (univ : Finset (Fin (2 * (p + r) - 3))).powersetCard (p + r - 1), if A ⊆ B then aW B else 0) = 0 := by
      intro A hAcard
      let S := A.image embW
      have h0 := hsum U hUsub0 hUcard S (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact orderEmbOfFin_mem W hWcard i)
        (by rw [card_image_of_injective _ embW.injective, hAcard])
      rw [← sum_filter, ← h0]; symm
      have hbij : ∀ z ∈ (univ : Finset ι) \ (U ∪ S), ∃ i : Fin (2 * (p + r) - 3), embW i = z ∧ i ∉ A := fun z hz => by
        obtain ⟨i, hi⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin W hWcard]
                                               exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, fun h => (mem_sdiff.mp hz).2 (mem_union_left S h)⟩)
        exact ⟨i, hi, fun hiA => (mem_sdiff.mp hz).2 (mem_union_right U (mem_image.mpr ⟨i, hiA, hi⟩))⟩
      refine Finset.sum_nbij (fun z => if hz : z ∈ (univ : Finset ι) \ (U ∪ S) then insert (hbij z hz).choose A else ∅)
        (fun z hz => by
          rw [dif_pos hz]
          simp only [Finset.mem_filter, mem_powersetCard, subset_univ, true_and]
          exact ⟨by rw [card_insert_of_notMem (hbij z hz).choose_spec.2, hAcard]; omega, subset_insert _ _⟩)
        (fun z₁ hz₁ z₂ hz₂ heq => by
          rw [Finset.mem_coe] at hz₁ hz₂; dsimp only at heq
          rw [dif_pos hz₁, dif_pos hz₂] at heq
          rcases mem_insert.mp (heq ▸ mem_insert_self _ _) with h12 | h1A
          · rw [← (hbij z₁ hz₁).choose_spec.1, ← (hbij z₂ hz₂).choose_spec.1, h12]
          · exact absurd h1A (hbij z₁ hz₁).choose_spec.2)
        (fun B hB => by
          simp only [Finset.mem_coe, Finset.mem_filter, mem_powersetCard, subset_univ, true_and] at hB
          obtain ⟨i, hi_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hB.2, hB.1, hAcard]; omega : (B \ A).card = 1)
          have hiB := (mem_sdiff.mp (hi_eq ▸ mem_singleton_self i)).1
          have hiA := (mem_sdiff.mp (hi_eq ▸ mem_singleton_self i)).2
          have hzW := orderEmbOfFin_mem W hWcard i
          have hz_in : embW i ∈ (univ : Finset ι) \ (U ∪ S) := mem_sdiff.mpr ⟨(mem_sdiff.mp hzW).1, fun h =>
            (mem_union.mp h).elim (mem_sdiff.mp hzW).2 fun hS => by
              obtain ⟨j, hjA, hji⟩ := mem_image.mp hS; exact hiA (embW.injective hji ▸ hjA)⟩
          refine ⟨embW i, hz_in, ?_⟩
          dsimp only; rw [dif_pos hz_in,
            show (hbij (embW i) hz_in).choose = i from embW.injective (hbij (embW i) hz_in).choose_spec.1]
          ext j; simp only [mem_insert]
          exact ⟨fun h => by rcases h with rfl | hj; exacts [hiB, hB.2 hj],
                 fun hjB => if hjA : j ∈ A then Or.inr hjA else Or.inl (mem_singleton.mp (hi_eq ▸ mem_sdiff.mpr ⟨hjB, hjA⟩))⟩)
        (fun z hz => by dsimp only [aW]; rw [dif_pos hz, image_insert, (hbij z hz).choose_spec.1])
    let DW := univ.filter (fun i : Fin (2 * (p + r) - 3) => embW i ∈ D)
    have hDW_img : DW.image embW = D := by
      ext y; simp only [mem_image, DW, Finset.mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, hi, h⟩ => h ▸ hi, fun hy => by
        obtain ⟨i, hi⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin W hWcard]
                                               exact mem_sdiff.mpr ⟨hDsub hy, fun hyU => (mem_sdiff.mp (hUsub hyU)).2 hy⟩)
        exact ⟨i, by rwa [hi], hi⟩⟩
    have hPsuppW : matchingSupport P ⊆ W := fun y hy =>
      mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hPsupp hy)).2⟩
    let PW : Fin r → Fin (2 * (p + r) - 3) × Fin (2 * (p + r) - 3) := fun k =>
      (eW.symm ⟨(P k).1, hPsuppW (mem_image.mpr ⟨(k, false), mem_univ _, rfl⟩)⟩,
       eW.symm ⟨(P k).2, hPsuppW (mem_image.mpr ⟨(k, true), mem_univ _, rfl⟩)⟩)
    have heval : ∀ (k : Fin r) (b : Bool), embW (if b then (PW k).2 else (PW k).1) = (if b then (P k).2 else (P k).1) :=
      fun k b => by cases b <;> change (eW (eW.symm _) : ι) = _ <;> simp
    have hPW : IsPresentedMatching PW := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h =>
      @hP (i₁, b₁) (i₂, b₂) (by dsimp only; rw [← heval i₁ b₁, ← heval i₂ b₂]; exact congrArg embW h)
    have hPW_disj : Disjoint (matchingSupport PW) DW := disjoint_left.mpr fun i hiP hiD => by
      obtain ⟨⟨k, b⟩, _, rfl⟩ := mem_image.mp hiP
      exact (mem_sdiff.mp (mem_sdiff.mp (hPsupp (mem_image.mpr ⟨(k, b), mem_univ _, rfl⟩))).1).2
        (heval k b ▸ (Finset.mem_filter.mp hiD).2)
    rw [← lemma_2_4_complement_matching (F := K) hp_prime aW haW_sum DW
      (by rw [← hDcard, ← hDW_img, card_image_of_injective _ embW.injective]) PW hPW hPW_disj]
    unfold matchingDiff; refine sum_congr rfl fun ε _ => congrArg _ ?_
    have htr_img : (transversal PW ε).image embW = transversal P ε := by
      ext y; simp only [mem_image, transversal, mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ => ⟨k, by rw [← h, heval k (ε k)]⟩,
             fun ⟨k, h⟩ => ⟨if ε k then (PW k).2 else (PW k).1, ⟨k, rfl⟩, by rw [heval k (ε k), h]⟩⟩
    have hCsub : transversal P ε ⊆ X₁ := (transversal_subset_support P ε).trans (hPsupp.trans sdiff_subset)
    dsimp only [aW, x]; rw [image_union, hDW_img, htr_img]
    have hprod_eq : ∏ u ∈ U, detFunVal hk1 v (D ∪ transversal P ε) u =
        (cRatio (transversal P ε)) ^ e * ∏ u ∈ U, α (transversal P ε) (w u) := by
      rw [prod_congr rfl fun u hu => hcRatio_eq _ hCsub (transversal_card hP ε) u (hUsub hu),
          prod_mul_distrib, prod_const, hUcard]
    rw [hprod_eq]; ring
  exact ⟨X₁, w, α, x, hX₁card, hw, hα_van, hα_ne, hx_ne, hker⟩

/-- **Characteristic-3 Exact `+1` Gap Identity**:
    For EVERY `h ≥ 3` (`q = 3^h`), `B(3, 3^h) = 3^(h - 1) + 2`, and at `k = B(3, 3^h) + 1`,
    the projection parameters `r = k - 3` and `e = 3^h + 5 - 2 * k` satisfy `r = e * (3 - 2) + 1`
    identically! -/
theorem char3_B_plus_one_exact_gap_one (h : ℕ) (hh : 3 ≤ h) :
    let q := 3 ^ h
    let k := B_bound 3 q + 1
    let r := k - 3
    let e := q + 5 - 2 * k
    B_bound 3 q = 3 ^ (h - 1) + 2 ∧ 2 * 3 - 1 ≤ k ∧ 2 * k ≤ q + 3 ∧ 2 ≤ e ∧ r = e * (3 - 2) + 1 := by
  have hpow : 3 ^ h = 3 * 3 ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
  have h3ge : 9 ≤ 3 ^ (h - 1) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : B_bound 3 (3 ^ h) = 3 ^ (h - 1) + 2 := by
    unfold B_bound
    rw [hpow]
    omega
  refine ⟨hB, by omega, by omega, by omega, by omega⟩

/-- **Stage 4.4.A Exact Open-Pair Certification over `𝔽₁₂₁`**:
    Over any finite field `K` of order `121` (`char K = 11`), every `[n, k]₁₂₁` MDS code
    with `2 ≤ k ≤ 121` and `k ∉ {61, 62}` satisfies `n ≤ 122`. Thus the MDS Conjecture over
    `𝔽₁₂₁` reduces completely to the single self-dual dimension pair `k ∈ {61, 62}`! -/
theorem mds_conjecture_F121_single_open_pair {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card K = 121)
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ 121) (hk61 : k ≠ 61) (hk62 : k ≠ 62)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    Fintype.card ι ≤ 122 := by
  obtain ⟨hp, n, hcard_eq⟩ := finite_field_char_prime_and_card K
  have hchar11 : ringChar K = 11 := by
    have h121 : ringChar K ^ (n : ℕ) = 11 ^ 2 := by rw [← hcard_eq, hcard]; norm_num
    have hn1 : 1 ≤ (n : ℕ) := n.pos
    have hdvd : ringChar K ∣ 11 ^ 2 := ⟨ringChar K ^ ((n : ℕ) - 1), by
      rw [← pow_succ', show (n : ℕ) - 1 + 1 = (n : ℕ) by omega, h121]⟩
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hdvd)
  have hB : B_bound (ringChar K) (Fintype.card K) = 60 := by
    rw [hchar11, hcard]; decide
  by_cases hle60 : k ≤ 60
  · have := linear_range_mds_conjecture (by omega : 3 ≤ ringChar K) C k hk_lo (by omega) hC_dim hmds
    omega
  · have := linear_range_mds_conjecture_dual (by omega : 3 ≤ ringChar K) C k (by omega) (by omega) hC_dim hmds
    omega

/-- **Conjecture 4.3.B' (Boundary Kernel Vanishing for Projection Arcs of `[q + 2, k]_q` Codes)**:
    At the exact `+1` boundary `r = e * (p - 2) + 1`, no `(r + 1, 2r + e + (p - 2))`-arc `w`
    arising from a `[q + 2, k]_q` MDS code admits an everywhere-nonzero vector in `ker D_r^{(e)}(w)`. -/
def Conjecture43B_BoundaryKerVanishing.{u, v} : Prop :=
  ∀ {K : Type u} {ι : Type v} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [LinearOrder ι]
    (_hodd : 3 ≤ ringChar K) (C : Submodule K (ι → K)) (k : ℕ),
    2 * ringChar K - 1 ≤ k → 2 * k ≤ Fintype.card K + 3 →
    k - ringChar K = (Fintype.card K + 5 - 2 * k) * (ringChar K - 2) + 1 →
    Module.finrank K C = k → IsMDS C → Fintype.card ι = Fintype.card K + 2 →
    ¬ ∃ (X₁ : Finset ι) (w : ι → (Fin (k - ringChar K + 1) → K))
        (α : Finset ι → (Fin (k - ringChar K + 1) → K) →ₗ[K] K) (x : Finset ι → K),
        X₁.card = 2 * (k - ringChar K) + (Fintype.card K + 5 - 2 * k) + (ringChar K - 2) ∧
        IsArcOn X₁ w ∧
        (∀ B, B ⊆ X₁ → B.card = k - ringChar K → ∀ c ∈ B, α B (w c) = 0) ∧
        (∀ B, B ⊆ X₁ → B.card = k - ringChar K → ∀ u ∈ X₁ \ B, α B (w u) ≠ 0) ∧
        (∀ B, B ⊆ X₁ → B.card = k - ringChar K → x B ≠ 0) ∧
        (∀ U, U ⊆ X₁ → U.card = Fintype.card K + 5 - 2 * k →
          ∀ P : Fin (k - ringChar K) → ι × ι, IsPresentedMatching P → matchingSupport P ⊆ X₁ \ U →
            matchingDiff P (fun B => x B * ∏ u ∈ U, α B (w u)) = 0)

/-- **Stage 4.4.B Characteristic-3 Infinite-Family Reduction**:
    Assuming `Conjecture43B_BoundaryKerVanishing`, for EVERY `h ≥ 3` (`q = 3^h`: `𝔽₂₇, 𝔽₈₁, 𝔽₂₄₃, ...`),
    the MDS Conjecture holds strictly beyond Fan's bound at `k = B(3, 3^h) + 1` (and by duality
    at `k = 3^h + 1 - B(3, 3^h)`). -/
theorem mds_conjecture_char3_B_plus_one_from_43B.{u, v}
    (h43B : Conjecture43B_BoundaryKerVanishing.{u, v})
    {K : Type u} {ι : Type v} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (h : ℕ) (hh : 3 ≤ h) (hcard : Fintype.card K = 3 ^ h)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = B_bound 3 (3 ^ h) + 1) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  obtain ⟨hp, n, hcard_eq⟩ := finite_field_char_prime_and_card K
  have hchar3 : ringChar K = 3 := by
    have h3 : ringChar K ^ (n : ℕ) = 3 ^ h := by rw [← hcard_eq, hcard]
    have hn1 : 1 ≤ (n : ℕ) := n.pos
    have hdvd : ringChar K ∣ 3 ^ h := ⟨ringChar K ^ ((n : ℕ) - 1), by
      rw [← pow_succ', show (n : ℕ) - 1 + 1 = (n : ℕ) by omega, h3]⟩
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hdvd)
  obtain ⟨_, hk_lo, h2k_le, _, hgap1⟩ := char3_B_plus_one_exact_gap_one h hh
  by_contra hgt; push Not at hgt
  obtain ⟨S, _, hScard⟩ := exists_subset_card_eq
    (by rw [card_univ]; omega : Fintype.card K + 2 ≤ (univ : Finset ι).card)
  obtain ⟨hCS_dim, hCS_mds⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hScard, hcard]; omega)
  let _ : LinearOrder S := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  let CS := C.map (PermSlices.WeightedFermatBounds.restrictLM (Subtype.val : S → ι))
  have hwit := extension_obstruction_boundary_ker_witness (by omega : 3 ≤ ringChar K) CS
    (B_bound 3 (3 ^ h) + 1) (by rw [hchar3]; exact hk_lo) (by rw [hcard]; exact h2k_le)
    (by rw [hCS_dim, hC_dim]) hCS_mds (by rw [Fintype.card_coe, hScard])
  exact h43B (K := K) (by omega) CS (B_bound 3 (3 ^ h) + 1)
    (by rw [hchar3]; exact hk_lo) (by rw [hcard]; exact h2k_le)
    (by rw [hchar3, hcard]; exact hgap1) (by rw [hCS_dim, hC_dim]) hCS_mds
    (by rw [Fintype.card_coe, hScard]) hwit

end BoundaryWitnessAndReductions

end FiniteFieldFermat.Stage4FanBoundary
