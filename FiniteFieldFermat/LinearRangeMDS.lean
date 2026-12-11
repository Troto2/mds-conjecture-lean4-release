import FiniteFieldFermat.LocalMatchingTheorem
import FiniteFieldFermat.BallDeBeuleMDS

/-!
# Linear-in-q MDS Conjecture in Odd Characteristic (Sections 4–5 of arXiv:2610.03740)

Pure-kernel Lean 4 formalization of Xiang Fan's odd-characteristic linear-in-`q`
MDS conjecture bound `2 ≤ k ≤ B(p, q)` and `q + 2 - B(p, q) ≤ k ≤ q`,
where `B(p, q) = ((p - 2) * q + 6 * p - 10) / (2 * p - 3)`.
-/

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.LocalMatchingTheorem FiniteFieldFermat.BallMDSConjecture
  FiniteFieldFermat.BallDeBeuleMDS FiniteFieldFermat.MDSDualAndBallLemma

namespace FiniteFieldFermat

section Section4Helpers

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- The unique `0`-form with value `1` on `∅`. -/
def extUnit (D : ℕ) (F : Type*) [Field F] : ExtPower D 0 F := fun _ => 1

lemma extEval_extUnit (D : ℕ) (K : Finset (Fin D)) :
    extEval (extUnit D F) K = if K = ∅ then 1 else 0 := by
  unfold extEval extUnit
  by_cases h : K.card = 0
  · rw [dif_pos h, if_pos (card_eq_zero.mp h)]
  · rw [dif_neg h, if_neg (fun h0 => h (by simp [h0]))]

lemma wedgeVec_sum_left {D e : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin D → F)
    (ω : ExtPower D e F) :
    wedgeVec (∑ i ∈ s, v i) ω = ∑ i ∈ s, wedgeVec (v i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => ext K; simp [wedgeVec]
  | insert a s ha ih => rw [sum_insert ha, wedgeVec_add_left, ih, sum_insert ha]

lemma wedgeVec_zero_left {D e : ℕ} (ω : ExtPower D e F) :
    wedgeVec (0 : Fin D → F) ω = 0 := by ext K; simp [wedgeVec]

/-- Casting an `ExtPower D m F` along `m = n`. -/
def extCast {D m n : ℕ} (h : m = n) (ω : ExtPower D m F) : ExtPower D n F :=
  fun K => ω ⟨K.1, K.2.trans h.symm⟩

@[simp] lemma extEval_extCast {D m n : ℕ} (h : m = n) (ω : ExtPower D m F) (K : Finset (Fin D)) :
    extEval (extCast h ω) K = extEval ω K := by subst h; rfl

lemma extCast_eq_zero_iff {D m n : ℕ} (h : m = n) (ω : ExtPower D m F) :
    extCast h ω = 0 ↔ ω = 0 := by subst h; rfl

lemma wedgeVec_extCast {D m n : ℕ} (h : m = n) (v : Fin D → F) (ω : ExtPower D m F) :
    wedgeVec v (extCast h ω) = extCast (congrArg (· + 1) h) (wedgeVec v ω) := by subst h; rfl

lemma extEval_extMap_extCast {D D' m n : ℕ} (h : m = n) (M : Matrix (Fin D') (Fin D) F)
    (ω : ExtPower D m F) (K : Finset (Fin D')) :
    extEval (extMap M (extCast h ω)) K = extEval (extMap M ω) K := by subst h; rfl

lemma extEval_wedgeList_extCast {D m n : ℕ} (h : m = n) (vs : List (Fin D → F))
    (ω : ExtPower D m F) (K : Finset (Fin D)) :
    extEval (wedgeList vs (extCast h ω)) K = extEval (wedgeList vs ω) K := by subst h; rfl

/-- Ordered wedge product `w_{x₁} ∧ ⋯ ∧ w_{xₑ} ∈ ExtPower D e F` for an `e`-subset `E`. -/
def wedgeSet {D e : ℕ} (w : X → (Fin D → F)) (E : Finset X) (hE : E.card = e) :
    ExtPower D e F :=
  extCast (by simp [length_sort, hE]) (wedgeList ((E.sort (· ≤ ·)).map w) (extUnit D F))

lemma wedgeSet_congr {D e₁ e₂ : ℕ} (he : e₁ = e₂) (w : X → (Fin D → F))
    {E₁ E₂ : Finset X} (hE : E₁ = E₂) (h₁ : E₁.card = e₁) (h₂ : E₂.card = e₂) :
    extCast he (wedgeSet w E₁ h₁) = wedgeSet w E₂ h₂ := by subst he; subst hE; rfl

lemma wedgeSet_mem_extWedgeSubspace {D e : ℕ} (w : X → (Fin D → F)) (E : Finset X)
    (hE : E.card = e) : wedgeSet w E hE ∈ extWedgeSubspace w E e := by
  unfold extWedgeSubspace
  rw [dif_pos hE.le]
  refine ⟨extCast (by omega : 0 = e - E.card) (extUnit D F), fun K => ?_⟩
  have h1 : wedgeSet w E hE K = extEval (wedgeSet w E hE) K.1 := (extEval_eq _ K.1 K.2).symm
  have h2 : wedgeList ((E.sort (· ≤ ·)).map w) (extCast (by omega : 0 = e - E.card) (extUnit D F))
      ⟨K.1, by simp [length_sort, K.2]; omega⟩ =
      extEval (wedgeList ((E.sort (· ≤ ·)).map w)
        (extCast (by omega : 0 = e - E.card) (extUnit D F))) K.1 :=
    (extEval_eq _ K.1 (by simp [length_sort, K.2]; omega)).symm
  rw [h1, h2, wedgeSet, extEval_extCast, extEval_wedgeList_extCast]

lemma wedgeVec_wedgeList_eq_zero_of_mem {D m : ℕ} (v : Fin D → F) (vs : List (Fin D → F))
    (ω : ExtPower D m F) (hv : v ∈ vs) : wedgeVec v (wedgeList vs ω) = 0 := by
  induction vs with
  | nil => simp at hv
  | cons u us ih =>
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact wedgeVec_self_eq_zero v _
    · simp only [wedgeList]; rw [wedgeVec_anticomm, ih hmem]; ext K; simp [wedgeVec, extEval]

lemma wedgeVec_wedgeSet_eq_zero_of_mem {D e : ℕ} (w : X → (Fin D → F)) (E : Finset X)
    (hE : E.card = e) {z : X} (hz : z ∈ E) : wedgeVec (w z) (wedgeSet w E hE) = 0 := by
  rw [wedgeSet, wedgeVec_extCast, extCast_eq_zero_iff]
  exact wedgeVec_wedgeList_eq_zero_of_mem _ _ _ (List.mem_map.mpr ⟨z, (mem_sort (· ≤ ·)).mpr hz, rfl⟩)

lemma wedgeList_insert_append {D m : ℕ} (v : Fin D → F) (l₁ l₂ : List (Fin D → F))
    (ω : ExtPower D m F) :
    extEval (wedgeList (l₁ ++ v :: l₂) ω) =
      ((-1 : F) ^ l₁.length) • extEval (wedgeVec v (wedgeList (l₁ ++ l₂) ω)) := by
  induction l₁ with
  | nil => ext K; simp [wedgeList]
  | cons u us ih =>
    ext K
    simp only [List.cons_append, wedgeList, List.length_cons, pow_succ', Pi.smul_apply, smul_eq_mul]
    have hK_ext : ∀ α β : ExtPower D (m + (us.length + l₂.length) + 1) F,
        (∀ S, extEval α S = ((-1 : F) ^ us.length) * extEval β S) →
        extEval (wedgeVec u α) K = ((-1 : F) ^ us.length) * extEval (wedgeVec u β) K := by
      intro α β hαβ
      by_cases hcard : K.card = m + (us.length + l₂.length) + 1 + 1
      · rw [extEval_eq _ K hcard, extEval_eq _ K hcard]; simp only [wedgeVec, mul_sum]
        exact sum_congr rfl fun x _ => by rw [hαβ (K.erase x)]; ring
      · rw [extEval, dif_neg hcard,
            extEval, dif_neg hcard, mul_zero]
    have hlen1 : m + (us ++ v :: l₂).length = m + (us.length + l₂.length) + 1 := by
      simp only [List.length_append, List.length_cons]; omega
    have hlen2 : m + (us ++ l₂).length + 1 = m + (us.length + l₂.length) + 1 := by
      simp only [List.length_append]
    have h1 := hK_ext (extCast hlen1 (wedgeList (us ++ v :: l₂) ω))
      (extCast hlen2 (wedgeVec v (wedgeList (us ++ l₂) ω)))
      (fun S => by rw [extEval_extCast, extEval_extCast]; simpa [Pi.smul_apply, smul_eq_mul] using congr_fun ih S)
    rw [show extEval (wedgeVec u (wedgeList (us ++ v :: l₂) ω)) K =
          extEval (wedgeVec u (extCast hlen1 (wedgeList (us ++ v :: l₂) ω))) K by
          rw [wedgeVec_extCast, extEval_extCast],
        h1, wedgeVec_extCast, extEval_extCast, wedgeVec_anticomm]
    by_cases hcard : K.card = m + (us.length + l₂.length) + 1 + 1
    · have hcard' : K.card = m + (us ++ l₂).length + 1 + 1 := by simp only [List.length_append]; omega
      rw [extEval_eq _ K hcard', Pi.neg_apply,
          ← extEval_eq (wedgeVec v (wedgeVec u (wedgeList (us ++ l₂) ω))) K hcard']; ring
    · have hcard1 : K.card ≠ m + (us ++ l₂).length + 1 + 1 := by simp only [List.length_append]; omega
      have hcard2 : K.card ≠ m + ((us ++ l₂).length + 1) + 1 := by simp only [List.length_append]; omega
      rw [extEval, dif_neg hcard1,
          extEval, dif_neg hcard2]; ring

lemma sort_insert_split (E : Finset X) {z : X} (hz : z ∉ E) :
    ∃ l₁ l₂ : List X,
      E.sort (· ≤ ·) = l₁ ++ l₂ ∧ (insert z E).sort (· ≤ ·) = l₁ ++ z :: l₂ ∧
      l₁.length = (E.filter (fun x => x < z)).card := by
  let l₁ := (E.filter (fun x => x < z)).sort (· ≤ ·)
  let l₂ := (E.filter (fun x => z < x)).sort (· ≤ ·)
  have hm₁ : ∀ x ∈ l₁, x ∈ E ∧ x < z := fun x hx => Finset.mem_filter.mp ((mem_sort (· ≤ ·)).mp hx)
  have hm₂ : ∀ x ∈ l₂, x ∈ E ∧ z < x := fun x hx => Finset.mem_filter.mp ((mem_sort (· ≤ ·)).mp hx)
  have hE_eq : E.sort (· ≤ ·) = l₁ ++ l₂ := by
    refine ((List.perm_ext_iff_of_nodup (sort_nodup _ _) (List.nodup_append.mpr
      ⟨sort_nodup _ _, sort_nodup _ _, fun a ha b hb hab => by
        subst hab; exact lt_asymm (hm₁ a ha).2 (hm₂ a hb).2⟩)).mpr fun x => by
      simp only [mem_sort, List.mem_append, l₁, l₂, Finset.mem_filter]
      exact ⟨fun hx => by rcases lt_trichotomy x z with h | rfl | h
                          · exact Or.inl ⟨hx, h⟩
                          · exact absurd hx hz
                          · exact Or.inr ⟨hx, h⟩,
        fun h => h.elim And.left And.left⟩).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) (pairwise_sort _ _)
      (List.pairwise_append.mpr ⟨pairwise_sort _ _, pairwise_sort _ _,
        fun a ha b hb => le_of_lt (lt_trans (hm₁ a ha).2 (hm₂ b hb).2)⟩)
  have hins_eq : (insert z E).sort (· ≤ ·) = l₁ ++ z :: l₂ := by
    refine ((List.perm_ext_iff_of_nodup (sort_nodup _ _) (List.nodup_append.mpr
      ⟨sort_nodup _ _, List.nodup_cons.mpr ⟨fun h => lt_irrefl z (hm₂ z h).2, sort_nodup _ _⟩,
       fun a ha b hb hab => by
        subst hab; rcases List.mem_cons.mp hb with rfl | hb
        · exact lt_irrefl _ (hm₁ a ha).2
        · exact lt_asymm (hm₁ a ha).2 (hm₂ a hb).2⟩)).mpr fun x => by
      simp only [mem_sort, mem_insert, List.mem_append, List.mem_cons, l₁, l₂, Finset.mem_filter]
      exact ⟨fun h => h.elim (fun rfl => Or.inr (Or.inl rfl)) (fun hx => by
          rcases lt_trichotomy x z with h | rfl | h
          · exact Or.inl ⟨hx, h⟩
          · exact absurd hx hz
          · exact Or.inr (Or.inr ⟨hx, h⟩)),
        fun h => by rcases h with ⟨hx, _⟩ | rfl | ⟨hx, _⟩ <;> simp [*]⟩).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) (pairwise_sort _ _)
      (List.pairwise_append.mpr ⟨pairwise_sort _ _,
        List.pairwise_cons.mpr ⟨fun b hb => le_of_lt (hm₂ b hb).2, pairwise_sort _ _⟩,
        fun a ha b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact le_of_lt (hm₁ a ha).2
          · exact le_of_lt (lt_trans (hm₁ a ha).2 (hm₂ b hb).2)⟩)
  exact ⟨l₁, l₂, hE_eq, hins_eq, by simp [l₁, length_sort]⟩

lemma wedgeSet_insert {D e : ℕ} (w : X → (Fin D → F)) (E : Finset X) (hE : E.card = e)
    {z : X} (hz : z ∉ E) :
    wedgeSet w (insert z E) (by rw [card_insert_of_notMem hz, hE]) =
      simpPosSign (F := F) E z • wedgeVec (w z) (wedgeSet w E hE) := by
  obtain ⟨l₁, l₂, hE_sort, hins_sort, hlen₁⟩ := sort_insert_split E hz
  ext K
  rw [← extEval_eq (wedgeSet w (insert z E) _) K.1 K.2, Pi.smul_apply, smul_eq_mul,
      ← extEval_eq (wedgeVec (w z) (wedgeSet w E hE)) K.1 K.2,
      wedgeSet, extEval_extCast, wedgeSet, wedgeVec_extCast, extEval_extCast,
      hins_sort, hE_sort, List.map_append, List.map_cons, List.map_append]
  simpa [simpPosSign, Pi.smul_apply, smul_eq_mul, List.length_map, hlen₁] using
    congr_fun (wedgeList_insert_append (w z) (l₁.map w) (l₂.map w) (extUnit D F)) K.1

lemma simpPosSign_mul_self (E : Finset X) (z : X) :
    simpPosSign (F := F) E z * simpPosSign (F := F) E z = 1 := by
  unfold simpPosSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma extEval_wedgeList_stdBasis_sorted {D : ℕ} (ls : List (Fin D))
    (hpair : ls.Pairwise (· < ·)) :
    extEval (wedgeList (ls.map (stdBasis D F)) (extUnit D F)) ls.toFinset = 1 := by
  induction ls with
  | nil => change extEval (extUnit D F) ∅ = 1; simp [extEval_extUnit]
  | cons i rest ih =>
    rw [List.pairwise_cons] at hpair
    have hi_not : i ∉ rest.toFinset := fun h => lt_irrefl i (hpair.1 i (List.mem_toFinset.mp h))
    have hcard_eq : (insert i rest.toFinset).card = 0 + (rest.map (stdBasis D F)).length + 1 := by
      rw [card_insert_of_notMem hi_not, List.toFinset_card_of_nodup (hpair.2.imp ne_of_lt)]; simp
    rw [List.toFinset_cons]
    change extEval (wedgeVec (stdBasis D F i) (wedgeList (rest.map (stdBasis D F)) (extUnit D F)))
      (insert i rest.toFinset) = 1
    rw [extEval_eq _ _ hcard_eq, wedgeVec_stdBasis, if_pos (mem_insert_self i _), erase_insert hi_not]
    have hflt : ((insert i rest.toFinset).filter (fun x => x < i)) = ∅ := by
      ext x; simp only [Finset.mem_filter, mem_insert, notMem_empty, iff_false, not_and]
      rintro (rfl | hx)
      · exact lt_irrefl x
      · exact not_lt.mpr (le_of_lt (hpair.1 x (List.mem_toFinset.mp hx)))
    have hps : posSign (F := F) (insert i rest.toFinset) i = 1 := by unfold posSign posIn; rw [hflt]; simp
    rw [hps, one_mul]; exact ih hpair.2

lemma wedgeSet_ne_zero_of_isArcOn {D e : ℕ} {Y : Finset X} {w : X → (Fin D → F)}
    (hw : IsArcOn Y w) (hDY : D ≤ Y.card) {E : Finset X} (hEY : E ⊆ Y)
    (hE : E.card = e) (heD : e ≤ D) : wedgeSet w E hE ≠ 0 := by
  obtain ⟨E', hE'sub, hE'card⟩ := exists_subset_card_eq (by rw [card_sdiff_of_subset hEY, hE]; omega : D - e ≤ (Y \ E).card)
  let B : Finset X := E ∪ E'
  have hBcard : B.card = D := by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hE'sub), hE, hE'card]; omega
  let A : Matrix (Fin D) (Fin D) F := (arcCols w B hBcard)⁻¹
  have hAw : ∀ j : Fin D, A.mulVec (w (B.orderEmbOfFin hBcard j)) = stdBasis D F j := by
    intro j; ext i
    have hmul : A * arcCols w B hBcard = 1 :=
      Matrix.nonsing_inv_mul _ (hw B hBcard (union_subset hEY (hE'sub.trans sdiff_subset)))
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, arcCols, stdBasis, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congr_fun (congr_fun hmul i) j
  let idxE : Finset (Fin D) := univ.filter (fun j : Fin D => B.orderEmbOfFin hBcard j ∈ E)
  have himg_idx : idxE.image (B.orderEmbOfFin hBcard) = E := by
    ext x; simp only [mem_image, idxE, Finset.mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hj, h⟩ => h ▸ hj, fun hx => by
      obtain ⟨j, hj⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin B hBcard]; exact mem_union_left E' hx)
      exact ⟨j, by rwa [hj], hj⟩⟩
  have hsort_eq : E.sort (· ≤ ·) = (idxE.sort (· ≤ ·)).map (B.orderEmbOfFin hBcard) :=
    ((List.perm_ext_iff_of_nodup (sort_nodup _ _)
      ((sort_nodup _ _).map (B.orderEmbOfFin hBcard).injective)).mpr fun x => by
      simp only [mem_sort, List.mem_map]; rw [← himg_idx, mem_image]).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) (pairwise_sort _ _)
      ((pairwise_sort _ _).map _ fun _ _ h => (B.orderEmbOfFin hBcard).monotone h)
  have hmap_w : ((E.sort (· ≤ ·)).map w).map A.mulVec = (idxE.sort (· ≤ ·)).map (stdBasis D F) := by
    rw [hsort_eq, List.map_map, List.map_map]
    exact List.map_congr_left fun j _ => by simp [Function.comp, hAw j]
  have hextMap_unit : extMap A (extUnit D F) = extUnit D F := by
    ext ⟨K, hK⟩; obtain rfl := card_eq_zero.mp hK; simp [extMap, extUnit]
  intro hzero
  have hmap0 : extEval (extMap A (wedgeSet w E hE)) idxE = 0 := by rw [hzero, map_zero]; simp [extEval]
  rw [wedgeSet, extEval_extMap_extCast, extMap_wedgeList, hmap_w, hextMap_unit] at hmap0
  have hpair_lt : (idxE.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((pairwise_sort idxE (· ≤ ·)).and (sort_nodup idxE (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hval := extEval_wedgeList_stdBasis_sorted (F := F) (idxE.sort (· ≤ ·)) hpair_lt
  rw [show (idxE.sort (· ≤ ·)).toFinset = idxE by ext j; simp [mem_sort]] at hval
  exact one_ne_zero (hval.symm.trans hmap0)

/-- Reindexing a sum over `B` via `B.orderEmbOfFin hB`. -/
lemma sum_orderEmbOfFin {M : Type*} [AddCommMonoid M] {m : ℕ} (B : Finset X) (hB : B.card = m)
    (f : X → M) : ∑ j : Fin m, f (B.orderEmbOfFin hB j) = ∑ x ∈ B, f x := by
  rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp (B.orderIsoOfFin hB).toEquiv]; rfl

/-- Linear independence of any `≤ D` vectors of a `D`-dimensional arc `w` on `X₀`. -/
lemma arc_linearIndependent_on {D : ℕ} {X₀ : Finset X} {w : X → (Fin D → F)}
    (hw : IsArcOn X₀ w) (hDX : D ≤ X₀.card) {S : Finset X} (hSsub : S ⊆ X₀) (hScard : S.card ≤ D)
    (c : X → F) (hsum : ∑ x ∈ S, c x • w x = 0) : ∀ x ∈ S, c x = 0 := by
  obtain ⟨S', hS'sub, hS'card⟩ :=
    exists_subset_card_eq (by rw [card_sdiff_of_subset hSsub]; omega : D - S.card ≤ (X₀ \ S).card)
  let B : Finset X := S ∪ S'
  have hBcard : B.card = D := by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hS'sub), hS'card]; omega
  let cB : Fin D → F := fun j => if B.orderEmbOfFin hBcard j ∈ S then c (B.orderEmbOfFin hBcard j) else 0
  have hmul0 : (arcCols w B hBcard).mulVec cB = 0 := by
    ext r
    have hr := congr_fun hsum r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    simp only [Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply, Pi.zero_apply]
    have hbij : ∑ j : Fin D, w (B.orderEmbOfFin hBcard j) r * cB j =
        ∑ y ∈ B, if y ∈ S then c y * w y r else 0 := by
      rw [← sum_orderEmbOfFin B hBcard]
      exact sum_congr rfl fun j _ => by dsimp only [cB]; split_ifs <;> ring
    rw [hbij, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr subset_union_left, hr]
  have hcB0 : cB = 0 := by
    have := congrArg (arcCols w B hBcard)⁻¹.mulVec hmul0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hw B hBcard (union_subset hSsub (hS'sub.trans sdiff_subset))),
         Matrix.one_mulVec, Matrix.mulVec_zero] at this
  intro x hxS
  obtain ⟨j, hj⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin B hBcard]; exact mem_union_left S' hxS)
  simpa [cB, hj, hxS] using congr_fun hcB0 j

lemma card_matchingSupport {a : ℕ} {P : Fin a → X × X} (hP : IsPresentedMatching P) :
    (matchingSupport P).card = 2 * a := by
  unfold matchingSupport
  rw [card_image_of_injective _ hP, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

lemma matchingDiff_empty {H : Type*} [AddCommGroup H] (P : Fin 0 → X × X) (f : Finset X → H) :
    matchingDiff P f = f ∅ := by
  unfold matchingDiff
  have htr : ∀ ε : Fin 0 → Bool, transversal P ε = ∅ := fun ε => by ext y; simp [transversal]
  have hsg : ∀ ε : Fin 0 → Bool, matchingSign ε = 1 := fun ε => by unfold matchingSign; simp
  simp [htr, hsg]

lemma matchingDiff_comp_supp {H : Type*} [AddCommGroup H]
    {a : ℕ} (P : Fin a → X × X) (hP : IsPresentedMatching P) (f : Finset X → H) :
    matchingDiff P (fun T => f (matchingSupport P \ T)) = ((-1 : ℤ) ^ a) • matchingDiff P f := by
  unfold matchingDiff
  rw [smul_sum]
  let inv : (Fin a → Bool) ≃ (Fin a → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  rw [← Equiv.sum_comp inv]
  apply sum_congr rfl
  intro ε _
  have htrans : matchingSupport P \ transversal P (inv ε) = transversal P ε := by
    ext x; simp only [mem_sdiff, matchingSupport, transversal, mem_image, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨⟨i, b, rfl⟩, hnot⟩
      refine ⟨i, ?_⟩
      cases hb : b <;> cases hε : ε i
      · simp [hε]
      · exfalso; exact hnot ⟨i, by
          have : inv ε i = !ε i := rfl; rw [this, hε, hb]; rfl⟩
      · exfalso; exact hnot ⟨i, by
          have : inv ε i = !ε i := rfl; rw [this, hε, hb]; rfl⟩
      · simp [hε]
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i, ε i, rfl⟩, fun ⟨j, hj⟩ => ?_⟩
      have hpair := @hP (j, !(ε j)) (i, ε i) (by simpa [inv] using hj)
      have hij : j = i := congrArg Prod.fst hpair
      have hbool := congrArg Prod.snd hpair; dsimp at hbool; subst hij
      cases hε : ε j <;> simp [hε] at hbool
  have hsign : matchingSign (inv ε) = (-1 : ℤ) ^ a * matchingSign ε := by
    unfold matchingSign
    have hdisj : Disjoint (univ.filter (fun i : Fin a => (inv ε) i = true))
        (univ.filter (fun i : Fin a => ε i = true)) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => by simp [inv, h2] at h1
    have hunion : (univ.filter (fun i : Fin a => (inv ε) i = true)) ∪
        (univ.filter (fun i : Fin a => ε i = true)) = univ := by
      ext i; simp only [mem_union, Finset.mem_filter, mem_univ, true_and, iff_true, inv,
        Equiv.piCongrRight_apply, Equiv.boolNot_apply]
      cases h : ε i <;> simp [h]
    have hsum_card : (univ.filter (fun i : Fin a => (inv ε) i = true)).card +
        (univ.filter (fun i : Fin a => ε i = true)).card = a := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have hsq : ((-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc (-1 : ℤ) ^ (univ.filter (fun i : Fin a => (inv ε) i = true)).card
        = ((-1 : ℤ) ^ (univ.filter (fun i : Fin a => (inv ε) i = true)).card *
           (-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card) *
          (-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card := by
            rw [mul_assoc, ← sq, hsq, mul_one]
      _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ (univ.filter (fun i : Fin a => ε i = true)).card := by
            rw [← pow_add, hsum_card]
  dsimp only; rw [htrans, hsign, mul_smul]

lemma matchingDiff_smul_const {H : Type*} [AddCommGroup H] [Module F H]
    {a : ℕ} (P : Fin a → X × X) (c : Finset X → F) (v : H) :
    matchingDiff P (fun T => c T • v) = matchingDiff P c • v := by
  unfold matchingDiff; rw [sum_smul]; exact sum_congr rfl fun _ _ => (smul_assoc _ _ _).symm

lemma matchingDiff_sum {H : Type*} [AddCommGroup H]
    {a : ℕ} {ι : Type*} (s : Finset ι) (P : Fin a → X × X) (f : ι → Finset X → H) :
    matchingDiff P (fun T => ∑ i ∈ s, f i T) = ∑ i ∈ s, matchingDiff P (f i) := by
  unfold matchingDiff; simp_rw [smul_sum]; exact sum_comm

lemma matchingDiff_neg {H : Type*} [AddCommGroup H]
    {a : ℕ} (P : Fin a → X × X) (f : Finset X → H) :
    matchingDiff P (fun T => - f T) = - matchingDiff P f := by
  unfold matchingDiff; simp only [smul_neg, sum_neg_distrib]

/-- Symmetric evaluation of `E : (Fin e → X) → F` on an `e`-subset `U`. -/
def evalSet {e : ℕ} (E : (Fin e → X) → F) (U : Finset X) : F :=
  if hU : U.card = e then E (fun i => U.orderEmbOfFin hU i) else 0

lemma evalSet_eq_of_bij {e : ℕ} {E : (Fin e → X) → F}
    (hsym : ∀ (u : Fin e → X) (σ : Equiv.Perm (Fin e)), E (u ∘ σ) = E u)
    {U : Finset X} (hU : U.card = e) (u : Fin e → X)
    (hinj : Function.Injective u) (hrange : univ.image u = U) : evalSet E U = E u := by
  unfold evalSet; rw [dif_pos hU]
  have hmem : ∀ i : Fin e, U.orderEmbOfFin hU i ∈ univ.image u := fun i => hrange.symm ▸ orderEmbOfFin_mem U hU i
  choose f hf using fun i => mem_image.mp (hmem i)
  have hfinj : Function.Injective f := fun i j hij =>
    (U.orderEmbOfFin hU).injective (by rw [← (hf i).2, ← (hf j).2, hij])
  let σ : Equiv.Perm (Fin e) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hcomp : (fun i => U.orderEmbOfFin hU i) = u ∘ σ := funext fun i => (hf i).2.symm
  rw [hcomp, hsym u σ]

lemma evalSet_insert_eq {e : ℕ} (he : 1 ≤ e) {E : (Fin e → X) → F}
    (hsym : ∀ (u : Fin e → X) (σ : Equiv.Perm (Fin e)), E (u ∘ σ) = E u)
    {E' : Finset X} (hE' : E'.card = e - 1) {z : X} (hz : z ∉ E') (u₀ : Fin e → X)
    (hu₀_tail : ∀ i : Fin e, (hi : i.1 ≠ 0) → u₀ i = E'.orderEmbOfFin hE' ⟨i.1 - 1, by omega⟩) :
    evalSet E (insert z E') = E (Function.update u₀ ⟨0, he⟩ z) := by
  apply evalSet_eq_of_bij hsym (by rw [card_insert_of_notMem hz, hE']; omega)
  · intro i j hij
    by_cases hi : i = ⟨0, he⟩ <;> by_cases hj : j = ⟨0, he⟩
    · rw [hi, hj]
    · subst hi; rw [Function.update_self, Function.update_of_ne hj,
        hu₀_tail j (fun h => hj (Fin.ext h))] at hij
      exact absurd (hij ▸ orderEmbOfFin_mem E' hE' _) hz
    · subst hj; rw [Function.update_of_ne hi, Function.update_self,
        hu₀_tail i (fun h => hi (Fin.ext h))] at hij
      exact absurd (hij.symm ▸ orderEmbOfFin_mem E' hE' _) hz
    · rw [Function.update_of_ne hi, Function.update_of_ne hj,
          hu₀_tail i (fun h => hi (Fin.ext h)), hu₀_tail j (fun h => hj (Fin.ext h))] at hij
      have hidx := congrArg Fin.val ((E'.orderEmbOfFin hE').injective hij)
      exact Fin.ext (by have : i.1 ≠ 0 := fun h => hi (Fin.ext h); have : j.1 ≠ 0 := fun h => hj (Fin.ext h); dsimp at hidx; omega)
  · ext x; simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, hi⟩
      subst hi; by_cases hi : i = ⟨0, he⟩
      · left; simp [hi]
      · right; rw [Function.update_of_ne hi, hu₀_tail i (fun h => hi (Fin.ext h))]
        exact orderEmbOfFin_mem E' hE' _
    · rintro (rfl | hx)
      · exact ⟨⟨0, he⟩, by simp⟩
      · obtain ⟨j, hj⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin E' hE']; exact hx)
        refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        rw [Function.update_of_ne (show (⟨j.1 + 1, by omega⟩ : Fin e) ≠ ⟨0, he⟩ by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            hu₀_tail ⟨j.1 + 1, by omega⟩ (by simp)]
        simpa using hj

def tupleWithTail {e : ℕ} (E' : Finset X) (hE' : E'.card = e - 1) (d : X) : Fin e → X :=
  fun i => if hi : i.1 = 0 then d else E'.orderEmbOfFin hE' ⟨i.1 - 1, by omega⟩

lemma tupleWithTail_mem {e : ℕ} {X₀ E' : Finset X} (hE'sub : E' ⊆ X₀)
    (hE' : E'.card = e - 1) {d : X} (hd : d ∈ X₀) (i : Fin e) :
    tupleWithTail E' hE' d i ∈ X₀ := by
  unfold tupleWithTail; split_ifs; exacts [hd, hE'sub (orderEmbOfFin_mem E' hE' _)]

lemma isArcOn_cast {D₁ D₂ : ℕ} (hD : D₁ = D₂) {Y : Finset X} {w : X → (Fin D₁ → F)}
    (hw : IsArcOn Y w) : IsArcOn Y (fun x => w x ∘ Fin.cast hD.symm) := by subst hD; simpa using hw

end Section4Helpers

/-! ## Section 4.1: Lemma 4.1 (Multilinear Descent) -/

section MultilinearDescent

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

lemma symmetric_vanish_all_tuples_of_injective {D e : ℕ} (he : 1 ≤ e) (heD : e ≤ D)
    {X₀ : Finset X} {w : X → (Fin D → F)} (hw : IsArcOn X₀ w) (hDX : D ≤ X₀.card)
    {f : (Fin e → X) → F}
    (hsym : ∀ (u : Fin e → X) (σ : Equiv.Perm (Fin e)), f (u ∘ σ) = f u)
    (hrel : ∀ u : Fin e → X, (∀ m, u m ∈ X₀) →
      ∑ x ∈ X₀, f (Function.update u ⟨0, he⟩ x) • w x = 0)
    (hinj0 : ∀ u : Fin e → X, (∀ m, u m ∈ X₀) → Function.Injective u → f u = 0) :
    ∀ u : Fin e → X, (∀ m, u m ∈ X₀) → f u = 0 := by
  suffices h : ∀ (d : ℕ) (u : Fin e → X), (∀ m, u m ∈ X₀) → e - (univ.image u).card ≤ d → f u = 0 by
    intro u hu; exact h e u hu (Nat.sub_le _ _)
  intro d; induction d with
  | zero =>
    intro u hu hd
    have hcard_le : (univ.image u).card ≤ e := by
      calc (univ.image u).card ≤ (univ : Finset (Fin e)).card := card_image_le
        _ = e := by simp
    exact hinj0 u hu fun i j hij =>
      (card_image_iff.mp (by simpa using (by omega : (univ.image u).card = e))) (mem_univ i) (mem_univ j) hij
  | succ d ih =>
    intro u hu hd
    by_cases hle : e - (univ.image u).card ≤ d
    · exact ih u hu hle
    · have hnot_inj : ¬ Function.Injective u := fun hinj => by
        have := card_image_of_injective (univ : Finset (Fin e)) hinj; simp at this; omega
      simp only [Function.Injective, not_forall] at hnot_inj
      obtain ⟨i₁, i₂, heq, hne⟩ := hnot_inj
      let σ : Equiv.Perm (Fin e) := Equiv.swap ⟨0, he⟩ i₁
      let u' : Fin e → X := u ∘ σ
      have hu' : ∀ m, u' m ∈ X₀ := fun m => hu (σ m)
      have himg_eq : univ.image u' = univ.image u := by
        ext x; simp only [mem_image, mem_univ, true_and, u']
        exact ⟨fun ⟨m, hm⟩ => ⟨σ m, hm⟩, fun ⟨m, hm⟩ => ⟨σ⁻¹ m, by simp [hm]⟩⟩
      let j₀ : Fin e := σ⁻¹ i₂
      have hj₀_ne : j₀ ≠ ⟨0, he⟩ := fun h0 => hne (by
        have : i₂ = σ ⟨0, he⟩ := by rw [← h0]; exact (Equiv.apply_symm_apply σ i₂).symm
        simpa [σ, Equiv.swap_apply_left] using this.symm)
      have hj₀_eq : u' j₀ = u' ⟨0, he⟩ := by simp [u', j₀, σ, heq]
      let S : Finset X := univ.image u'
      have hSsub : S ⊆ X₀ := fun x hx => by obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact hu' m
      have hout : ∀ x ∈ X₀, x ∉ S → f (Function.update u' ⟨0, he⟩ x) = 0 := by
        intro x hx hxS
        have hSsub_img : S ⊆ univ.image (Function.update u' ⟨0, he⟩ x) := fun y hy => by
          obtain ⟨m, _, rfl⟩ := mem_image.mp hy
          by_cases hm : m = ⟨0, he⟩
          · exact mem_image.mpr ⟨j₀, mem_univ _, by simp [Function.update, hj₀_ne, hj₀_eq, hm]⟩
          · exact mem_image.mpr ⟨m, mem_univ _, by simp [Function.update, hm]⟩
        have hgt : S.card < (univ.image (Function.update u' ⟨0, he⟩ x)).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub_img, fun h => hxS (h ▸ mem_image.mpr ⟨⟨0, he⟩, mem_univ _, by simp⟩)⟩)
        apply ih (Function.update u' ⟨0, he⟩ x) (fun m => by by_cases hm : m = ⟨0, he⟩ <;> simp [hm, hx, hu'])
        have : S.card = (univ.image u).card := by simp [S, himg_eq]
        omega
      have hsumS : ∑ x ∈ S, f (Function.update u' ⟨0, he⟩ x) • w x = 0 := by
        rw [← hrel u' hu']; exact sum_subset hSsub fun x hx hxS => by rw [hout x hx hxS, zero_smul]
      have h0 := arc_linearIndependent_on hw hDX hSsub
        (by show (univ.image u').card ≤ D; rw [himg_eq]; omega) _ hsumS (u' ⟨0, he⟩)
        (mem_image.mpr ⟨⟨0, he⟩, mem_univ _, rfl⟩)
      rw [Function.update_eq_self] at h0; rw [← hsym u σ]; exact h0

/-- Base case `T = 1` of Lemma 4.1 (`(2 : F) ≠ 0`, `e ≥ 2`, `D = e`, `|X₀| ≥ e + 2`). -/
lemma lemma_4_1_base_case {e : ℕ} (he2 : 2 ≤ e) (h2 : (2 : F) ≠ 0)
    {X₀ : Finset X} {w : X → (Fin e → F)} (hw : IsArcOn X₀ w) (hX₀ : e + 2 ≤ X₀.card)
    (E : Finset X → (Fin e → X) → F)
    (hsym : ∀ J, J ⊆ X₀ → J.card = 1 → ∀ (u : Fin e → X) (σ : Equiv.Perm (Fin e)), E J (u ∘ σ) = E J u)
    (hvan : ∀ J, J ⊆ X₀ → J.card = 1 → ∀ u : Fin e → X, (∃ m, u m ∈ J) → E J u = 0)
    (hrel : ∀ J, J ⊆ X₀ → J.card = 1 → ∀ u : Fin e → X, (∀ m, u m ∈ X₀) →
        ∑ x ∈ X₀, E J (Function.update u ⟨0, by omega⟩ x) • w x = 0)
    (hmatch : ∀ U, U ⊆ X₀ → U.card = e →
      ∀ P : Fin 1 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun J => evalSet (E J) U) = 0) :
    ∀ J, J ⊆ X₀ → J.card = 1 → ∀ u : Fin e → X, (∀ m, u m ∈ X₀) → E J u = 0 := by
  have he1 : 1 ≤ e := by omega
  have hconst_U : ∀ U, U ⊆ X₀ → U.card = e → ∀ a ∈ X₀ \ U, ∀ b ∈ X₀ \ U,
      evalSet (E {a}) U = evalSet (E {b}) U := by
    intro U hUsub hUcard a ha b hb
    by_cases hab : a = b
    · subst hab; rfl
    · let P : Fin 1 → X × X := fun _ => (a, b)
      have hP : IsPresentedMatching P := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h => by
        have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂; subst hi; cases b₁ <;> cases b₂ <;> simp [P] at h ⊢
        exacts [absurd h hab, absurd h.symm hab]
      have hPsupp : matchingSupport P ⊆ X₀ \ U := fun x hx => by
        obtain ⟨⟨_, b'⟩, _, rfl⟩ := mem_image.mp hx; cases b' <;> assumption
      have hmd := hmatch U hUsub hUcard P hP hPsupp
      have hmd_eq : matchingDiff P (fun J => evalSet (E J) U) = evalSet (E {a}) U - evalSet (E {b}) U := by
        unfold matchingDiff
        have hsum_bool : (univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
          ext ε; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          cases hε : ε 0 <;> [left; right] <;> (ext i; rw [Subsingleton.elim i 0]; exact hε)
        rw [hsum_bool, sum_pair (fun h => by simpa using congr_fun h 0)]
        have ht0 : transversal P (fun _ => false) = {a} := by ext x; simp [transversal, P]
        have ht1 : transversal P (fun _ => true) = {b} := by ext x; simp [transversal, P]
        have hs0 : matchingSign (fun _ : Fin 1 => false) = 1 := by unfold matchingSign; simp
        have hs1 : matchingSign (fun _ : Fin 1 => true) = -1 := by unfold matchingSign; simp
        rw [ht0, ht1, hs0, hs1]; simp [sub_eq_add_neg]
      exact sub_eq_zero.mp (hmd_eq ▸ hmd)
  have hswap_eq : ∀ (E' : Finset X) (hE'sub : E' ⊆ X₀) (hE' : E'.card = e - 1),
      ∀ a ∈ X₀ \ E', ∀ b ∈ X₀ \ E', a ≠ b →
        evalSet (E {a}) (insert b E') • wedgeVec (w b) (wedgeSet w E' hE') =
        evalSet (E {b}) (insert a E') • wedgeVec (w a) (wedgeSet w E' hE') := by
    intro E' hE'sub hE' a ha b hb hab
    have haX := (mem_sdiff.mp ha).1
    have hbX := (mem_sdiff.mp hb).1
    have haE' := (mem_sdiff.mp ha).2
    have hbE' := (mem_sdiff.mp hb).2
    have hwedge_sum : ∀ j ∈ X₀ \ E',
        ∑ x ∈ X₀ \ insert j E', evalSet (E {j}) (insert x E') • wedgeVec (w x) (wedgeSet w E' hE') = 0 := by
      intro j hj
      have hjX := (mem_sdiff.mp hj).1
      let u₀ := tupleWithTail E' hE' j
      have hw0 : ∑ x ∈ X₀, E {j} (Function.update u₀ ⟨0, he1⟩ x) • wedgeVec (w x) (wedgeSet w E' hE') = 0 := by
        simpa [wedgeVec_sum_left, wedgeVec_smul_left, wedgeVec_zero_left] using
          congrArg (fun v => wedgeVec v (wedgeSet w E' hE'))
            (hrel {j} (singleton_subset_iff.mpr hjX) (card_singleton j) u₀ (tupleWithTail_mem hE'sub hE' hjX))
      rw [← hw0]
      trans ∑ x ∈ X₀ \ insert j E', E {j} (Function.update u₀ ⟨0, he1⟩ x) • wedgeVec (w x) (wedgeSet w E' hE')
      · exact sum_congr rfl fun x hx => by
          rw [evalSet_insert_eq he1 (hsym {j} (singleton_subset_iff.mpr hjX) (card_singleton j)) hE'
            (fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem h)) u₀ (fun i hi => by simp [u₀, tupleWithTail, hi])]
      · refine sum_subset sdiff_subset fun x hx hxnot => ?_
        simp only [mem_sdiff, mem_insert, not_and, not_not] at hxnot
        rcases hxnot hx with rfl | hxE'
        · rw [hvan {x} (singleton_subset_iff.mpr hx) (card_singleton x) _
            ⟨⟨0, he1⟩, by rw [Function.update_self]; exact mem_singleton_self x⟩, zero_smul]
        · rw [wedgeVec_wedgeSet_eq_zero_of_mem w E' hE' hxE', smul_zero]
    let R := X₀ \ insert a (insert b E')
    have hsplit_a : X₀ \ insert a E' = insert b R := by
      ext x; simp only [R, mem_sdiff, mem_insert, not_or]
      exact ⟨fun ⟨h1, h2, h3⟩ => if hxb : x = b then Or.inl hxb else Or.inr ⟨h1, h2, hxb, h3⟩,
             fun h => by rcases h with rfl | ⟨h1, h2, _, h4⟩; exacts [⟨hbX, hab.symm, hbE'⟩, ⟨h1, h2, h4⟩]⟩
    have hsplit_b : X₀ \ insert b E' = insert a R := by
      ext x; simp only [R, mem_sdiff, mem_insert, not_or]
      exact ⟨fun ⟨h1, h2, h3⟩ => if hxa : x = a then Or.inl hxa else Or.inr ⟨h1, hxa, h2, h3⟩,
             fun h => by rcases h with rfl | ⟨h1, _, h3, h4⟩; exacts [⟨haX, hab, haE'⟩, ⟨h1, h3, h4⟩]⟩
    have hRa := hwedge_sum a ha; rw [hsplit_a, sum_insert (by simp [R])] at hRa
    have hRb := hwedge_sum b hb; rw [hsplit_b, sum_insert (by simp [R])] at hRb
    have hR_eq : ∑ x ∈ R, evalSet (E {a}) (insert x E') • wedgeVec (w x) (wedgeSet w E' hE') =
        ∑ x ∈ R, evalSet (E {b}) (insert x E') • wedgeVec (w x) (wedgeSet w E' hE') :=
      sum_congr rfl fun x hx => by
        simp only [R, mem_sdiff, mem_insert, not_or] at hx
        rw [hconst_U (insert x E') (insert_subset hx.1 hE'sub) (by rw [card_insert_of_notMem hx.2.2.2, hE']; omega)
          a (mem_sdiff.mpr ⟨haX, by simp [Ne.symm hx.2.1, haE']⟩)
          b (mem_sdiff.mpr ⟨hbX, by simp [Ne.symm hx.2.2.1, hbE']⟩)]
    exact add_right_cancel ((hR_eq ▸ hRa).trans hRb.symm)
  have hvan_set : ∀ U, U ⊆ X₀ → U.card = e → ∀ j ∈ X₀ \ U, evalSet (E {j}) U = 0 := by
    intro U hUsub hUcard j hj
    have hjX := (mem_sdiff.mp hj).1
    have hjU := (mem_sdiff.mp hj).2
    obtain ⟨a, haU⟩ := card_pos.mp (by omega : 0 < U.card)
    obtain ⟨b, hbU⟩ := card_pos.mp (by rw [card_erase_of_mem haU]; omega : 0 < (U.erase a).card)
    have hba : b ≠ a := (mem_erase.mp hbU).1
    have hbU' : b ∈ U := (mem_erase.mp hbU).2
    let E'' : Finset X := (U.erase a).erase b
    have hE''sub : E'' ⊆ X₀ := (erase_subset _ _).trans ((erase_subset _ _).trans hUsub)
    have hE''card : E''.card = e - 2 := by rw [card_erase_of_mem hbU, card_erase_of_mem haU, hUcard]; omega
    have haE'' : a ∉ E'' := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
    have hbE'' : b ∉ E'' := fun h => (mem_erase.mp h).1 rfl
    have hjE'' : j ∉ E'' := fun h => hjU ((erase_subset _ _).trans (erase_subset _ _) h)
    have hja : j ≠ a := fun h => hjU (h ▸ haU)
    have hjb : j ≠ b := fun h => hjU (h ▸ hbU')
    obtain ⟨d, hd⟩ := card_pos.mp (by rw [card_sdiff_of_subset (insert_subset hjX hUsub), card_insert_of_notMem hjU, hUcard]; omega : 0 < (X₀ \ insert j U).card)
    have hdX := (mem_sdiff.mp hd).1
    have hdU : d ∉ U := fun h => (mem_sdiff.mp hd).2 (mem_insert_of_mem h)
    have hdj : d ≠ j := fun h => (mem_sdiff.mp hd).2 (by simp [h])
    have hda : d ≠ a := fun h => hdU (h ▸ haU)
    have hdb : d ≠ b := fun h => hdU (h ▸ hbU')
    have hdE'' : d ∉ E'' := fun h => hdU ((erase_subset _ _).trans (erase_subset _ _) h)
    have hU_eq : insert a (insert b E'') = U := by
      ext x; simp only [E'', mem_insert, mem_erase]
      exact ⟨fun h => by rcases h with rfl | rfl | ⟨_, _, hx⟩ <;> assumption,
             fun hx => if h1 : x = a then Or.inl h1 else if h2 : x = b then Or.inr (Or.inl h2) else Or.inr (Or.inr ⟨h2, h1, hx⟩)⟩
    let ω₀ := wedgeSet w E'' hE''card
    let τ : X → X → ExtPower e (e - 2 + 1 + 1) F := fun x y =>
      evalSet (E {d}) (insert x (insert y E'')) • wedgeVec (w x) (wedgeVec (w y) ω₀)
    have hτ_anti : ∀ x y, τ x y = - τ y x := fun x y => by
      dsimp only [τ]; rw [insert_comm x y, wedgeVec_anticomm, smul_neg]
    have hτ_eq : ∀ {x y z : X}, x ∈ X₀ → y ∈ X₀ → z ∈ X₀ →
        x ∉ E'' → y ∉ E'' → z ∉ E'' → x ≠ y → x ≠ z → y ≠ z →
        x ≠ d → y ≠ d → z ≠ d → τ z x = τ y x := by
      intro x y z hxX hyX hzX hxE hyE hzE hxy hxz hyz hxd hyd hzd
      have hcard_x : (insert x E'').card = e - 1 := by rw [card_insert_of_notMem hxE, hE''card]; omega
      have hsw := hswap_eq (insert x E'') (insert_subset hxX hE''sub) hcard_x
        y (mem_sdiff.mpr ⟨hyX, by simp [hxy.symm, hyE]⟩) z (mem_sdiff.mpr ⟨hzX, by simp [hxz.symm, hzE]⟩) hyz
      have hdim_e : e - 2 + 1 = e - 1 := by omega
      have hws_eq : wedgeSet w (insert x E'') hcard_x = extCast hdim_e (simpPosSign (F := F) E'' x • wedgeVec (w x) ω₀) := by
        rw [← wedgeSet_insert w E'' hE''card hxE]; exact (wedgeSet_congr hdim_e w rfl _ _).symm
      rw [hws_eq, wedgeVec_extCast, wedgeVec_extCast] at hsw
      have hsw' : evalSet (E {y}) (insert z (insert x E'')) • wedgeVec (w z) (simpPosSign (F := F) E'' x • wedgeVec (w x) ω₀) =
          evalSet (E {z}) (insert y (insert x E'')) • wedgeVec (w y) (simpPosSign (F := F) E'' x • wedgeVec (w x) ω₀) := by
        ext K; simpa [extCast] using congr_fun hsw ⟨K.1, by rw [K.2, hdim_e]⟩
      have pull : ∀ v : Fin e → F, wedgeVec v (simpPosSign (F := F) E'' x • wedgeVec (w x) ω₀) =
          simpPosSign (F := F) E'' x • wedgeVec v (wedgeVec (w x) ω₀) := fun v => (wedgeVecLin v).map_smul _ _
      rw [pull, pull, smul_comm, smul_comm (evalSet (E {z}) _)] at hsw'
      have hr := smul_right_injective _ (pow_ne_zero _ (by norm_num) : simpPosSign (F := F) E'' x ≠ 0) hsw'
      have hcz := hconst_U (insert z (insert x E'')) (insert_subset hzX (insert_subset hxX hE''sub))
        (by rw [card_insert_of_notMem (by simp [hxz.symm, hzE]), hcard_x]; omega)
        y (mem_sdiff.mpr ⟨hyX, by simp [hyz, hxy.symm, hyE]⟩) d (mem_sdiff.mpr ⟨hdX, by simp [hzd.symm, hxd.symm, hdE'']⟩)
      have hcy := hconst_U (insert y (insert x E'')) (insert_subset hyX (insert_subset hxX hE''sub))
        (by rw [card_insert_of_notMem (by simp [hxy.symm, hyE]), hcard_x]; omega)
        z (mem_sdiff.mpr ⟨hzX, by simp [hyz.symm, hxz.symm, hzE]⟩) d (mem_sdiff.mpr ⟨hdX, by simp [hyd.symm, hxd.symm, hdE'']⟩)
      simpa only [τ, hcz, hcy] using hr
    have hneg : τ a b = - τ a b := by
      calc τ a b = τ j b := hτ_eq (hUsub hbU') hjX (hUsub haU) hbE'' hjE'' haE'' hjb.symm hba hja hdb.symm hdj.symm hda.symm
        _ = - τ b j := hτ_anti j b
        _ = - τ a j := by rw [hτ_eq hjX (hUsub haU) (hUsub hbU') hjE'' haE'' hbE'' hja hjb hba.symm hdj.symm hda.symm hdb.symm]
        _ = τ j a := by rw [hτ_anti a j, neg_neg]
        _ = τ b a := hτ_eq (hUsub haU) (hUsub hbU') hjX haE'' hbE'' hjE'' hba.symm hja.symm hjb.symm hda.symm hdb.symm hdj.symm
        _ = - τ a b := hτ_anti b a
    have hτ0 : τ a b = 0 := (smul_eq_zero.mp (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg)).resolve_left h2
    have hw_ab_ne : wedgeVec (w a) (wedgeVec (w b) ω₀) ≠ 0 := by
      intro h0
      apply wedgeSet_ne_zero_of_isArcOn hw (by omega) hUsub hUcard le_rfl
      have hcard_bE : (insert b E'').card = e - 2 + 1 := by rw [card_insert_of_notMem hbE'', hE''card]
      have ha_not : a ∉ insert b E'' := by simp [hba.symm, haE'']
      have hpull : wedgeVec (w a) (simpPosSign (F := F) E'' b • wedgeVec (w b) ω₀) =
          simpPosSign (F := F) E'' b • wedgeVec (w a) (wedgeVec (w b) ω₀) := (wedgeVecLin (w a)).map_smul _ _
      rw [← wedgeSet_congr (by omega : e - 2 + 1 + 1 = e) w hU_eq (by rw [card_insert_of_notMem ha_not, hcard_bE]) hUcard,
          extCast_eq_zero_iff, wedgeSet_insert w (insert b E'') hcard_bE ha_not,
          wedgeSet_insert w E'' hE''card hbE'', hpull, h0, smul_zero, smul_zero]
    rw [hconst_U U hUsub hUcard j hj d (mem_sdiff.mpr ⟨hdX, hdU⟩)]
    exact (smul_eq_zero.mp (by simpa [τ, hU_eq] using hτ0)).resolve_right hw_ab_ne
  intro J hJsub hJcard
  obtain ⟨j, rfl⟩ := card_eq_one.mp hJcard
  apply symmetric_vanish_all_tuples_of_injective he1 le_rfl hw (by omega)
    (hsym {j} hJsub (card_singleton j)) (hrel {j} hJsub (card_singleton j))
  intro u hu hinj
  by_cases hj_in : ∃ m, u m = j
  · obtain ⟨m, hm⟩ := hj_in; exact hvan {j} hJsub (card_singleton j) u ⟨m, by simp [hm]⟩
  · push Not at hj_in
    rw [← evalSet_eq_of_bij (hsym {j} hJsub (card_singleton j))
          (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]) u hinj rfl]
    exact hvan_set (univ.image u) (fun x hx => by obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact hu m)
      (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]) j
      (mem_sdiff.mpr ⟨singleton_subset_iff.mp hJsub, fun h => by obtain ⟨m, _, hm⟩ := mem_image.mp h; exact hj_in m hm⟩)

/-- **Lemma 4.1 (Multilinear Descent, arXiv:2610.03740)**. -/
theorem lemma_4_1_multilinear_descent {e p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (he2 : 2 ≤ e) :
    ∀ (T : ℕ), 1 ≤ T → T ≤ (e - 1) * (p - 2) →
      ∀ (X₀ : Finset X) (w : X → (Fin (T + e - 1) → F)),
        IsArcOn X₀ w → 2 * T + e ≤ X₀.card →
        ∀ (E : Finset X → (Fin e → X) → F),
          (∀ J, J ⊆ X₀ → J.card = T → ∀ (u : Fin e → X) (σ : Equiv.Perm (Fin e)), E J (u ∘ σ) = E J u) →
          (∀ J, J ⊆ X₀ → J.card = T → ∀ u : Fin e → X, (∃ m, u m ∈ J) → E J u = 0) →
          (∀ J, J ⊆ X₀ → J.card = T → ∀ u : Fin e → X, (∀ m, u m ∈ X₀) →
              ∑ x ∈ X₀, E J (Function.update u ⟨0, by omega⟩ x) • w x = 0) →
          (∀ U, U ⊆ X₀ → U.card = e →
            ∀ P : Fin T → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
              matchingDiff P (fun J => evalSet (E J) U) = 0) →
          ∀ J, J ⊆ X₀ → J.card = T → ∀ u : Fin e → X, (∀ m, u m ∈ X₀) → E J u = 0 := by
  have h2_ne : (2 : F) ≠ 0 := fun h2 => by
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)); omega
  intro T; induction T with
  | zero => intro hT; omega
  | succ T ih =>
    intro _ hT_bound X₀ w hw hX₀ E hsym hvan hrel hmatch
    by_cases hT0 : T = 0
    · subst hT0
      have hdim : 1 + e - 1 = e := by omega
      exact lemma_4_1_base_case he2 h2_ne (isArcOn_cast hdim hw) (by omega) E hsym hvan
        (fun J hJ hJc u hu => by ext i; simpa [Finset.sum_apply] using congr_fun (hrel J hJ hJc u hu) (Fin.cast hdim.symm i))
        hmatch
    · have hT1 : 1 ≤ T := by omega
      have he1 : 1 ≤ e := by omega
      intro J hJsub hJcard u hu
      obtain ⟨xstar, hxstarJ⟩ := card_pos.mp (by omega : 0 < J.card)
      have hxstarX : xstar ∈ X₀ := hJsub hxstarJ
      by_cases hxstar_in_u : ∃ m, u m = xstar
      · obtain ⟨m, hm⟩ := hxstar_in_u; exact hvan J hJsub hJcard u ⟨m, hm ▸ hxstarJ⟩
      · push Not at hxstar_in_u
        let X' : Finset X := X₀.erase xstar
        have hdim_succ : T + 1 + e - 1 = T + e - 1 + 1 := by omega
        let w_cast : X → (Fin (T + e - 1 + 1) → F) := fun x => w x ∘ Fin.cast hdim_succ.symm
        obtain ⟨Q, _, _, _, hw', _⟩ := exists_arc_quotient_proj (isArcOn_cast hdim_succ hw) (by omega) hxstarX
        let w' : X → (Fin (T + e - 1) → F) := fun y => Q.mulVec (w_cast y)
        let E' : Finset X → (Fin e → X) → F := fun J' v => E (insert xstar J') v
        have hins_ok : ∀ {J'}, J' ⊆ X' → J'.card = T →
            insert xstar J' ⊆ X₀ ∧ (insert xstar J').card = T + 1 := fun hJ'sub hJ'c =>
          ⟨insert_subset hxstarX (hJ'sub.trans (erase_subset _ _)),
           by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hJ'sub h)).1 rfl), hJ'c]⟩
        have hrel' : ∀ J', J' ⊆ X' → J'.card = T → ∀ v : Fin e → X, (∀ m, v m ∈ X') →
            ∑ x ∈ X', E' J' (Function.update v ⟨0, he1⟩ x) • w' x = 0 := by
          intro J' hJ'sub hJ'c v hv
          obtain ⟨hins_sub, hins_card⟩ := hins_ok hJ'sub hJ'c
          have h0_cast : ∑ x ∈ X₀, E' J' (Function.update v ⟨0, he1⟩ x) • w_cast x = 0 := by
            ext i; simpa [w_cast, E', Finset.sum_apply] using
              congr_fun (hrel (insert xstar J') hins_sub hins_card v (fun m => (erase_subset _ _) (hv m))) (Fin.cast hdim_succ.symm i)
          have hQ_sum : ∑ x ∈ X₀, E' J' (Function.update v ⟨0, he1⟩ x) • w' x = 0 := by
            have := congrArg Q.mulVec h0_cast
            simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] using this
          rw [← hQ_sum]
          refine sum_subset (erase_subset xstar X₀) fun x hx hxnot' => ?_
          have hxeq : x = xstar := by by_contra hne; exact hxnot' (mem_erase.mpr ⟨hne, hx⟩)
          rw [hxeq]; change E (insert xstar J') (Function.update v ⟨0, he1⟩ xstar) • w' xstar = 0
          rw [hvan (insert xstar J') hins_sub hins_card _ ⟨⟨0, he1⟩, by rw [Function.update_self]; exact mem_insert_self _ _⟩, zero_smul]
        have hmatch' : ∀ U, U ⊆ X' → U.card = e →
            ∀ P : Fin T → X × X, IsPresentedMatching P → matchingSupport P ⊆ X' \ U →
              matchingDiff P (fun J' => evalSet (E' J') U) = 0 := by
          intro U hUsub hUcard P hP hPsupp
          have hdisj_UP : Disjoint U (matchingSupport P) :=
            disjoint_sdiff.mono_right (hPsupp.trans (sdiff_subset_sdiff (erase_subset _ _) Subset.rfl))
          have hx_not_U : xstar ∉ U := fun h => (mem_erase.mp (hUsub h)).1 rfl
          have hx_not_P : xstar ∉ matchingSupport P := fun h => (mem_erase.mp (sdiff_subset (hPsupp h))).1 rfl
          let Y : Finset X := insert xstar (U ∪ matchingSupport P)
          have hYsub : Y ⊆ X₀ := insert_subset hxstarX
            (union_subset (hUsub.trans (erase_subset _ _)) (hPsupp.trans (sdiff_subset.trans (erase_subset _ _))))
          have hYcard : Y.card = 2 * (T + 1) + (e - 1) := by
            rw [card_insert_of_notMem (by simp [hx_not_U, hx_not_P]),
                card_union_of_disjoint hdisj_UP, hUcard, card_matchingSupport hP]; omega
          have hD_eq : T + 1 + e - 1 = (T + 1) + (e - 1) := by omega
          let wY : X → (Fin ((T + 1) + (e - 1)) → F) := fun x => w x ∘ Fin.cast hD_eq.symm
          have hwY : IsArcOn Y wY := fun S hS hSY => isArcOn_cast hD_eq hw S hS (hSY.trans hYsub)
          let G : Finset X → Finset X → ExtPower ((T + 1) + (e - 1)) ((e - 1) + 1) F := fun E₀ K =>
            if hE₀ : E₀ ⊆ Y ∧ E₀.card = (e - 1) + 1 ∧ K ⊆ Y \ E₀ ∧ K.card = T then
              evalSet (E (Y \ (E₀ ∪ K))) E₀ • wedgeSet wY E₀ hE₀.2.1
            else 0
          have hG : IsAltExtArray Y wY ((e - 1) + 1) ((e - 1) + 1) ((T + 1) - 1) G := by
            intro E₀ K hE₀Y hKY hdisj hE₀c hKc
            have hcond : E₀ ⊆ Y ∧ E₀.card = (e - 1) + 1 ∧ K ⊆ Y \ E₀ ∧ K.card = T :=
              ⟨hE₀Y, hE₀c, subset_sdiff.mpr ⟨hKY, hdisj.symm⟩, by omega⟩
            dsimp only [G]; rw [dif_pos hcond]
            exact Submodule.smul_mem _ _ (wedgeSet_mem_extWedgeSubspace wY E₀ hE₀c)
          have hGL : ∀ E₁, E₁ ⊆ Y → E₁.card = e - 1 →
              ∀ P₁ : Fin (T + 1) → X × X, IsPresentedMatching P₁ → matchingSupport P₁ ⊆ Y \ E₁ →
                matchingDiff P₁ (extBdry G E₁) = 0 := by
            intro E₁ hE₁Y hE₁c P₁ hP₁ hP₁supp
            have hbdry_eq : ∀ L, L ⊆ Y \ E₁ → L.card = T + 1 →
                extBdry (F := F) G E₁ L =
                  - ∑ z ∈ X₀ \ Y, evalSet (E (Y \ (E₁ ∪ L))) (insert z E₁) •
                      wedgeVec (wY z) (wedgeSet wY E₁ hE₁c) := by
              intro L hLsub hLcard
              let J₁ : Finset X := Y \ (E₁ ∪ L)
              have hJ₁sub : J₁ ⊆ X₀ := sdiff_subset.trans hYsub
              have hJ₁card : J₁.card = T + 1 := by
                rw [card_sdiff_of_subset (union_subset hE₁Y (hLsub.trans sdiff_subset)),
                    card_union_of_disjoint (disjoint_sdiff.mono_right hLsub), hYcard, hE₁c, hLcard]; omega
              have hA : extBdry (F := F) G E₁ L =
                  ∑ z ∈ L, evalSet (E J₁) (insert z E₁) • wedgeVec (wY z) (wedgeSet wY E₁ hE₁c) := by
                unfold extBdry; refine sum_congr rfl fun z hzL => ?_
                have hzY := (mem_sdiff.mp (hLsub hzL)).1
                have hzE₁ := (mem_sdiff.mp (hLsub hzL)).2
                have hcond : insert z E₁ ⊆ Y ∧ (insert z E₁).card = (e - 1) + 1 ∧
                    L.erase z ⊆ Y \ insert z E₁ ∧ (L.erase z).card = T :=
                  ⟨insert_subset hzY hE₁Y, by rw [card_insert_of_notMem hzE₁, hE₁c],
                   fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp (hLsub (mem_erase.mp hy).2)).1,
                     by simp [(mem_erase.mp hy).1, (mem_sdiff.mp (hLsub (mem_erase.mp hy).2)).2]⟩,
                   by rw [card_erase_of_mem hzL, hLcard]; omega⟩
                have hunion_eq : insert z E₁ ∪ L.erase z = E₁ ∪ L := by
                  ext y; simp only [mem_union, mem_insert, mem_erase]
                  exact ⟨fun h => by rcases h with (rfl | h) | ⟨_, h⟩ <;> simp [*, hzL],
                         fun h => by rcases h with h | h; exact Or.inl (Or.inr h)
                                     by_cases hyz : y = z; exact Or.inl (Or.inl hyz); exact Or.inr ⟨hyz, h⟩⟩
                dsimp only [G]; rw [dif_pos hcond, hunion_eq,
                  wedgeSet_insert wY E₁ hE₁c hzE₁, smul_comm (evalSet _ _), ← mul_smul, simpPosSign_mul_self, one_smul]
              obtain ⟨d₀, hd₀⟩ := card_pos.mp (by omega : 0 < X₀.card)
              let u₀ := tupleWithTail E₁ hE₁c d₀
              have hrel_wY : ∑ z ∈ X₀, E J₁ (Function.update u₀ ⟨0, he1⟩ z) • wY z = 0 := by
                ext i; simpa [wY, Finset.sum_apply] using
                  congr_fun (hrel J₁ hJ₁sub hJ₁card u₀ (tupleWithTail_mem (hE₁Y.trans hYsub) hE₁c hd₀)) (Fin.cast hD_eq.symm i)
              have hwedge0 : ∑ z ∈ Y, E J₁ (Function.update u₀ ⟨0, he1⟩ z) • wedgeVec (wY z) (wedgeSet wY E₁ hE₁c) +
                  ∑ z ∈ X₀ \ Y, E J₁ (Function.update u₀ ⟨0, he1⟩ z) • wedgeVec (wY z) (wedgeSet wY E₁ hE₁c) = 0 := by
                rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hYsub]
                simpa [wedgeVec_sum_left, wedgeVec_smul_left, wedgeVec_zero_left] using
                  congrArg (fun v => wedgeVec v (wedgeSet wY E₁ hE₁c)) hrel_wY
              have hY_eq_L : ∑ z ∈ Y, E J₁ (Function.update u₀ ⟨0, he1⟩ z) • wedgeVec (wY z) (wedgeSet wY E₁ hE₁c) =
                  ∑ z ∈ L, evalSet (E J₁) (insert z E₁) • wedgeVec (wY z) (wedgeSet wY E₁ hE₁c) := by
                rw [← sum_subset (hLsub.trans sdiff_subset) fun z hzY hzL => by
                  by_cases hzE₁ : z ∈ E₁
                  · rw [wedgeVec_wedgeSet_eq_zero_of_mem wY E₁ hE₁c hzE₁, smul_zero]
                  · rw [hvan J₁ hJ₁sub hJ₁card _ ⟨⟨0, he1⟩, by simp [J₁, hzY, hzE₁, hzL]⟩, zero_smul]]
                exact sum_congr rfl fun z hzL => by
                  rw [evalSet_insert_eq he1 (hsym J₁ hJ₁sub hJ₁card) hE₁c (mem_sdiff.mp (hLsub hzL)).2 u₀
                    (fun i hi => by simp [u₀, tupleWithTail, hi])]
              have hXY_eq : ∑ z ∈ X₀ \ Y, E J₁ (Function.update u₀ ⟨0, he1⟩ z) • wedgeVec (wY z) (wedgeSet wY E₁ hE₁c) =
                  ∑ z ∈ X₀ \ Y, evalSet (E J₁) (insert z E₁) • wedgeVec (wY z) (wedgeSet wY E₁ hE₁c) :=
                sum_congr rfl fun z hz => by
                  rw [evalSet_insert_eq he1 (hsym J₁ hJ₁sub hJ₁card) hE₁c (fun h => (mem_sdiff.mp hz).2 (hE₁Y h)) u₀
                    (fun i hi => by simp [u₀, tupleWithTail, hi])]
              rw [hA]; exact eq_neg_iff_add_eq_zero.mpr (by rw [← hY_eq_L, ← hXY_eq]; exact hwedge0)
            have hP₁_eq : matchingSupport P₁ = Y \ E₁ := eq_of_subset_of_card_le hP₁supp
              (by rw [card_sdiff_of_subset hE₁Y, hYcard, hE₁c, card_matchingSupport hP₁]; omega)
            have hmd_eq : matchingDiff P₁ (extBdry G E₁) =
                matchingDiff P₁ (fun L => - ∑ z ∈ X₀ \ Y, evalSet (E (matchingSupport P₁ \ L)) (insert z E₁) •
                  wedgeVec (wY z) (wedgeSet wY E₁ hE₁c)) := by
              unfold matchingDiff; refine sum_congr rfl fun ε _ => ?_
              rw [hbdry_eq _ ((transversal_subset_support P₁ ε).trans hP₁supp) (transversal_card hP₁ ε),
                  show Y \ (E₁ ∪ transversal P₁ ε) = matchingSupport P₁ \ transversal P₁ ε by
                    rw [hP₁_eq]; ext y; simp only [mem_sdiff, mem_union, not_or]; tauto]
            rw [hmd_eq, matchingDiff_neg, matchingDiff_sum, neg_eq_zero]
            refine sum_eq_zero fun z hz => ?_
            rw [matchingDiff_smul_const, matchingDiff_comp_supp P₁ hP₁ (fun J => evalSet (E J) (insert z E₁))]
            have hzX := (mem_sdiff.mp hz).1
            have hzY := (mem_sdiff.mp hz).2
            have hzE₁ : z ∉ E₁ := fun h => hzY (hE₁Y h)
            have hP₁_disj : matchingSupport P₁ ⊆ X₀ \ insert z E₁ := fun y hy => by
              have hy' := hP₁supp hy
              exact mem_sdiff.mpr ⟨hYsub (mem_sdiff.mp hy').1, fun h => by
                rcases mem_insert.mp h with rfl | h
                exacts [hzY (mem_sdiff.mp hy').1, (mem_sdiff.mp hy').2 h]⟩
            rw [hmatch (insert z E₁) (insert_subset hzX (hE₁Y.trans hYsub))
                  (by rw [card_insert_of_notMem hzE₁, hE₁c]; omega) P₁ hP₁ hP₁_disj, smul_zero, zero_smul]
          have hUY : U ⊆ Y := subset_union_left.trans (subset_insert xstar _)
          have hUc' : U.card = (e - 1) + 1 := by omega
          have hP_in_YU : matchingSupport P ⊆ Y \ U := fun y hy =>
            mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_right U hy), disjoint_right.mp hdisj_UP hy⟩
          have hG_P0 := local_matching_theorem (e := e - 1) (t := T + 1) (p := p) hp
            (by omega) hT_bound hwY (by omega) G hG hGL U hUY hUc' P hP hP_in_YU
          have hG_eq : matchingDiff P (G U) =
              matchingDiff P (fun K => evalSet (E' (matchingSupport P \ K)) U • wedgeSet wY U hUc') := by
            unfold matchingDiff; refine sum_congr rfl fun ε _ => ?_
            have hcond : U ⊆ Y ∧ U.card = (e - 1) + 1 ∧ transversal P ε ⊆ Y \ U ∧ (transversal P ε).card = T :=
              ⟨hUY, hUc', (transversal_subset_support P ε).trans hP_in_YU, transversal_card hP ε⟩
            have hY_sdiff : Y \ (U ∪ transversal P ε) = insert xstar (matchingSupport P \ transversal P ε) := by
              ext y; simp only [Y, mem_sdiff, mem_insert, mem_union, not_or]
              exact ⟨fun ⟨h1, h2, h3⟩ => by rcases h1 with rfl | hU | hP'
                                            exacts [Or.inl rfl, absurd hU h2, Or.inr ⟨hP', h3⟩],
                     fun h => by rcases h with rfl | ⟨hP', h3⟩
                                 · exact ⟨Or.inl rfl, hx_not_U, fun h => hx_not_P (transversal_subset_support P ε h)⟩
                                 · exact ⟨Or.inr (Or.inr hP'), disjoint_right.mp hdisj_UP hP', h3⟩⟩
            dsimp only [G]; rw [dif_pos hcond, hY_sdiff]
          rw [hG_eq, matchingDiff_smul_const, matchingDiff_comp_supp P hP (fun J' => evalSet (E' J') U)] at hG_P0
          have hsc0 := (smul_eq_zero.mp hG_P0).resolve_right (wedgeSet_ne_zero_of_isArcOn hwY (by omega) hUY hUc' (by omega))
          rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hsc0
          exact (mul_eq_zero.mp hsc0).resolve_left (pow_ne_zero T (by norm_num))
        have hres := ih hT1 (le_trans (Nat.le_succ T) hT_bound) X' w' hw'
          (by rw [card_erase_of_mem hxstarX]; omega) E'
          (fun J' hJ's hJ'c => hsym _ (hins_ok hJ's hJ'c).1 (hins_ok hJ's hJ'c).2)
          (fun J' hJ's hJ'c v ⟨m, hm⟩ => hvan _ (hins_ok hJ's hJ'c).1 (hins_ok hJ's hJ'c).2 v ⟨m, mem_insert_of_mem hm⟩)
          hrel' hmatch' (J.erase xstar) (erase_subset_erase xstar hJsub)
          (by rw [card_erase_of_mem hxstarJ, hJcard]; omega) u (fun m => mem_erase.mpr ⟨hxstar_in_u m, hu m⟩)
        simpa [E', insert_erase hxstarJ] using hres

end MultilinearDescent

/-! ## Section 4.2–4.3: Gale Duality, Theorem 4.2, and Theorem 4.3 -/

section GlobalVanishingAndObstruction

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Gale Duality on Arcs**: given an `m`-dimensional arc `v` on `X₀` with `|X₀| = m + D`,
there exists a `D`-dimensional arc `w` on `X₀` orthogonal to every linear functional of `v`. -/
lemma exists_gale_dual_arc {m D : ℕ} {X₀ : Finset X} {v : X → (Fin m → F)}
    (hv : IsArcOn X₀ v) (hcard : X₀.card = m + D) :
    ∃ w : X → (Fin D → F), IsArcOn X₀ w ∧
      ∀ (ℓ : (Fin m → F) →ₗ[F] F), ∑ x ∈ X₀, ℓ (v x) • w x = 0 := by
  let emb : Fin (m + D) ↪o X := X₀.orderEmbOfFin hcard
  let B : Finset X := univ.image (fun i : Fin m => emb ⟨i.1, by omega⟩)
  have hBsub : B ⊆ X₀ := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact orderEmbOfFin_mem X₀ hcard _
  have hBcard : B.card = m := by
    rw [card_image_of_injective _ (fun i j h => Fin.ext (by simpa using congrArg Fin.val (emb.injective h)))]; simp
  have hB_emb : ∀ i : Fin m, B.orderEmbOfFin hBcard i = emb ⟨i.1, by omega⟩ := by
    let f : Fin m ↪o X := ⟨⟨fun i => emb ⟨i.1, by omega⟩,
      fun i j h => Fin.ext (by simpa using congrArg Fin.val (emb.injective h))⟩, fun {_ _} => emb.le_iff_le⟩
    have hEq : f = B.orderEmbOfFin hBcard :=
      Finset.orderEmbOfFin_unique' hBcard (fun i => mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    intro i; exact (congr_fun (congrArg DFunLike.coe hEq) i).symm
  have hunit : IsUnit (arcCols v B hBcard).det := hv B hBcard hBsub
  let MB : Matrix (Fin m) (Fin m) F := arcCols v B hBcard
  let Vstd : Fin (m + D) → (Fin m → F) := fun j => MB⁻¹.mulVec (v (emb j))
  have hVstd_left : ∀ j : Fin m, Vstd ⟨j.1, by omega⟩ = stdBasis m F j := fun j => by
    ext i; simpa [Vstd, Matrix.mulVec, dotProduct, Matrix.mul_apply, MB, arcCols, hB_emb,
      stdBasis, Matrix.one_apply, Pi.single_apply, eq_comm] using
      congr_fun (congr_fun (Matrix.nonsing_inv_mul _ hunit) i) j
  let w₀ : Fin (m + D) → (Fin D → F) := fun j k =>
    if hj : j.1 < m then - Vstd ⟨m + k.1, by omega⟩ ⟨j.1, hj⟩ else if j.1 - m = k.1 then 1 else 0
  have horth : ∀ (i : Fin m) (k : Fin D), ∑ j : Fin (m + D), Vstd j i * w₀ j k = 0 := by
    intro i k
    let sL := univ.filter (fun j : Fin (m + D) => j.1 < m)
    let sR := univ.filter (fun j : Fin (m + D) => ¬ j.1 < m)
    rw [← show sL ∪ sR = univ by ext j; simp only [mem_union, Finset.mem_filter, mem_univ, true_and, iff_true, sL, sR]; exact em _,
        sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hL : ∑ j ∈ sL, Vstd j i * w₀ j k = - Vstd ⟨m + k.1, by omega⟩ i := by
      rw [sum_eq_single ⟨i.1, by omega⟩]
      · simp [hVstd_left i, stdBasis, w₀, i.2]
      · intro j hj hne
        have hlt := (Finset.mem_filter.mp hj).2
        have hne' : (⟨j.1, hlt⟩ : Fin m) ≠ i := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
        have hv0 : Vstd j i = 0 := by
          have := hVstd_left ⟨j.1, hlt⟩
          rw [show (⟨j.1, by omega⟩ : Fin (m + D)) = j from Fin.ext rfl] at this
          rw [this]; simp [stdBasis, Pi.single_apply, hne'.symm]
        rw [hv0, zero_mul]
      · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨mem_univ _, i.2⟩)
    have hR : ∑ j ∈ sR, Vstd j i * w₀ j k = Vstd ⟨m + k.1, by omega⟩ i := by
      rw [sum_eq_single ⟨m + k.1, by omega⟩]
      · simp [w₀, show ¬ m + k.1 < m by omega, show m + k.1 - m = k.1 by omega]
      · intro j hj hne
        have hnotlt := (Finset.mem_filter.mp hj).2
        have hne' : j.1 - m ≠ k.1 := fun h => hne (Fin.ext (by have hjm := not_lt.mp hnotlt; dsimp; omega))
        simp [w₀, hnotlt, hne']
      · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
    rw [hL, hR, neg_add_cancel]
  let eX : Fin (m + D) ≃ {x // x ∈ X₀} := (X₀.orderIsoOfFin hcard).toEquiv
  let w : X → (Fin D → F) := fun x => if hx : x ∈ X₀ then w₀ (eX.symm ⟨x, hx⟩) else 0
  have hw_emb : ∀ j : Fin (m + D), w (emb j) = w₀ j := fun j => by
    have hmem := orderEmbOfFin_mem X₀ hcard j
    have heq : (⟨emb j, hmem⟩ : {x // x ∈ X₀}) = eX j := rfl
    dsimp only [w]; rw [dif_pos hmem, heq, Equiv.symm_apply_apply]
  refine ⟨w, ?_, ?_⟩
  · intro S hS hSX
    rw [isUnit_iff_ne_zero]; intro hdet0
    have hdetT0 : (arcCols w S hS).transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
    let z : Fin (m + D) → F := fun j => ∑ k : Fin D, u k * w₀ j k
    have hz_S : ∀ j, emb j ∈ S → z j = 0 := fun j hjS => by
      obtain ⟨c, hc⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin S hS]; exact hjS)
      have hcu := congr_fun hu0 c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, arcCols, Matrix.of_apply, Pi.zero_apply] at hcu
      rw [hc, hw_emb j] at hcu; simpa [z, mul_comm] using hcu
    have hzV : ∑ j : Fin (m + D), z j • Vstd j = 0 := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, z, sum_mul]
      rw [Finset.sum_comm]
      exact sum_eq_zero fun k _ => by
        rw [show ∑ j, u k * w₀ j k * Vstd j i = u k * ∑ j, Vstd j i * w₀ j k by
              rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, horth i k, mul_zero]
    have hzv : ∑ j : Fin (m + D), z j • v (emb j) = 0 := by
      have hMB0 : ∑ j, z j • MB.mulVec (Vstd j) = 0 := by
        simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] using congrArg MB.mulVec hzV
      rw [← hMB0]; exact sum_congr rfl fun j _ => by
        dsimp only [Vstd]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    let zX : X → F := fun x => if hx : x ∈ X₀ then z (eX.symm ⟨x, hx⟩) else 0
    have hzv_Sc : ∑ x ∈ X₀ \ S, zX x • v x = 0 := by
      rw [← hzv]; symm
      calc ∑ j : Fin (m + D), z j • v (emb j)
          = ∑ j : Fin (m + D), zX (emb j) • v (emb j) := sum_congr rfl fun j _ => by
              have hmem := orderEmbOfFin_mem X₀ hcard j
              have heq : (⟨emb j, hmem⟩ : {x // x ∈ X₀}) = eX j := rfl
              dsimp only [zX]; rw [dif_pos hmem, heq, Equiv.symm_apply_apply]
        _ = ∑ x ∈ X₀, zX x • v x := sum_orderEmbOfFin X₀ hcard (fun x => zX x • v x)
        _ = ∑ x ∈ X₀ \ S, zX x • v x := (sum_subset sdiff_subset fun x hx hxSc => by
              have hxS : x ∈ S := by by_contra h; exact hxSc (mem_sdiff.mpr ⟨hx, h⟩)
              simp only [zX, dif_pos hx]
              have heq : emb (eX.symm ⟨x, hx⟩) = x := by change (eX (eX.symm ⟨x, hx⟩) : X) = x; simp
              rw [hz_S _ (heq.symm ▸ hxS), zero_smul]).symm
    have hzX0 := arc_linearIndependent_on hv (by omega) sdiff_subset
      (by rw [card_sdiff_of_subset hSX, hcard, hS]; omega) zX hzv_Sc
    have hz_all : ∀ j : Fin (m + D), z j = 0 := fun j => by
      by_cases hjS : emb j ∈ S
      · exact hz_S j hjS
      · have hmem := orderEmbOfFin_mem X₀ hcard j
        have h0 := hzX0 (emb j) (mem_sdiff.mpr ⟨hmem, hjS⟩)
        have heq : (⟨emb j, hmem⟩ : {x // x ∈ X₀}) = eX j := rfl
        dsimp only [zX] at h0; rwa [dif_pos hmem, heq, Equiv.symm_apply_apply] at h0
    apply hu_ne; ext k
    have hzk := hz_all ⟨m + k.1, by omega⟩
    have hzk_eq : z ⟨m + k.1, by omega⟩ = u k := by
      dsimp only [z]; rw [sum_eq_single k]
      · have hnotlt : ¬ (⟨m + k.1, by omega⟩ : Fin (m + D)).1 < m := by dsimp; omega
        have hsub : (⟨m + k.1, by omega⟩ : Fin (m + D)).1 - m = k.1 := by dsimp; omega
        dsimp only [w₀]; rw [dif_neg hnotlt, if_pos hsub, mul_one]
      · intro k' _ hne
        have hnotlt : ¬ (⟨m + k.1, by omega⟩ : Fin (m + D)).1 < m := by dsimp; omega
        have hne' : (⟨m + k.1, by omega⟩ : Fin (m + D)).1 - m ≠ k'.1 := fun h => hne (Fin.ext (by dsimp at h; omega))
        dsimp only [w₀]; rw [dif_neg hnotlt, if_neg hne', mul_zero]
      · intro h; exact absurd (mem_univ k) h
    rw [← hzk_eq, hzk]; rfl
  · intro ℓ; ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← sum_orderEmbOfFin X₀ hcard (fun x => ℓ (v x) * w x k)]
    have hterm : ∀ j : Fin (m + D),
        ℓ (v (emb j)) * w (emb j) k = (∑ i : Fin m, ℓ (MB.mulVec (stdBasis m F i)) * Vstd j i) * w₀ j k := by
      intro j
      have hv_decomp : v (emb j) = ∑ i : Fin m, Vstd j i • MB.mulVec (stdBasis m F i) := by
        rw [← show MB.mulVec (Vstd j) = v (emb j) by
          dsimp only [Vstd]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]]
        ext r; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          stdBasis, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [hw_emb j]; congr 1
      conv_lhs => rw [hv_decomp]
      rw [map_sum]; exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    calc ∑ j : Fin (m + D), ℓ (v (emb j)) * w (emb j) k
        = ∑ j : Fin (m + D), (∑ i : Fin m, ℓ (MB.mulVec (stdBasis m F i)) * Vstd j i) * w₀ j k :=
          sum_congr rfl fun j _ => hterm j
      _ = ∑ i : Fin m, ℓ (MB.mulVec (stdBasis m F i)) * ∑ j : Fin (m + D), Vstd j i * w₀ j k := by
          simp_rw [sum_mul]; rw [Finset.sum_comm]
          exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := sum_eq_zero fun i _ => by rw [horth i k, mul_zero]

lemma isPresentedMatching_snoc {s : ℕ}
    (P : Fin s → X × X) (hP : IsPresentedMatching P) {a b : X}
    (hab : a ≠ b) (ha : a ∉ matchingSupport P) (hb : b ∉ matchingSupport P) :
    IsPresentedMatching (Fin.snoc (α := fun _ => X × X) P (a, b)) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ => ?_) i₂ <;> intro heq
  · simp only [Fin.snoc_last] at heq; cases b₁ <;> cases b₂ <;> simp at heq ⊢
    exacts [absurd heq hab, absurd heq.symm hab]
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
    have hm : (if b₂ then (P j₂).2 else (P j₂).1) ∈ matchingSupport P := mem_image.mpr ⟨(j₂, b₂), mem_univ _, rfl⟩
    cases b₁ <;> simp at heq; exacts [absurd (heq ▸ hm) ha, absurd (heq ▸ hm) hb]
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
    have hm : (if b₁ then (P j₁).2 else (P j₁).1) ∈ matchingSupport P := mem_image.mpr ⟨(j₁, b₁), mem_univ _, rfl⟩
    cases b₂ <;> simp at heq; exacts [absurd (heq.symm ▸ hm) ha, absurd (heq.symm ▸ hm) hb]
  · simp only [Fin.snoc_castSucc] at heq
    have hp := @hP (j₁, b₁) (j₂, b₂) heq
    exact Prod.ext (congrArg Fin.castSucc (Prod.mk.inj hp).1) (Prod.mk.inj hp).2

lemma matchingSupport_snoc {s : ℕ} (P : Fin s → X × X) (a b : X) :
    matchingSupport (Fin.snoc (α := fun _ => X × X) P (a, b)) = insert a (insert b (matchingSupport P)) := by
  ext x; simp only [matchingSupport, mem_image, mem_univ, true_and, Prod.exists, mem_insert]
  refine ⟨fun ⟨i, b₀, hi⟩ => ?_, fun h => ?_⟩
  · subst hi; refine Fin.lastCases ?_ (fun j => Or.inr (Or.inr ⟨j, b₀, by simp⟩)) i
    cases b₀ <;> simp
  · rcases h with rfl | rfl | ⟨j, b₀, rfl⟩
    exacts [⟨Fin.last s, false, by simp⟩, ⟨Fin.last s, true, by simp⟩, ⟨j.castSucc, b₀, by simp⟩]

lemma matchingDiff_snoc_eq {H : Type*} [AddCommGroup H] {s : ℕ}
    (P : Fin s → X × X) (a b : X) (f : Finset X → H) :
    matchingDiff (Fin.snoc (α := fun _ => X × X) P (a, b)) f =
      matchingDiff P (fun I => f (insert a I)) - matchingDiff P (fun I => f (insert b I)) := by
  let Q : Fin (s + 1) → X × X := Fin.snoc P (a, b)
  unfold matchingDiff
  let eBool : (Fin (s + 1) → Bool) ≃ (Fin s → Bool) × Bool :=
    { toFun := fun ε => (fun j => ε j.castSucc, ε (Fin.last s))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun ε => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun ⟨_, _⟩ => by ext <;> simp }
  have htr : ∀ (ε' : Fin s → Bool) (c : Bool),
      transversal Q (eBool.symm (ε', c)) = insert (if c then b else a) (transversal P ε') := fun ε' c => by
    ext x; simp only [transversal, mem_image, mem_univ, true_and, mem_insert, eBool, Equiv.coe_fn_symm_mk]
    refine ⟨fun ⟨i, hi⟩ => ?_, fun h => by rcases h with rfl | ⟨j, hj⟩; exacts [⟨Fin.last s, by simp [Q]⟩, ⟨j.castSucc, by simp [Q, hj]⟩]⟩
    subst hi; refine Fin.lastCases (Or.inl (by simp [Q])) (fun j => Or.inr ⟨j, by simp [Q]⟩) i
  have hbij : ∀ (ε' : Fin s → Bool) (c : Bool),
      (univ.filter (fun i : Fin (s + 1) => eBool.symm (ε', c) i = true)).card =
        (if c then 1 else 0) + (univ.filter (fun j : Fin s => ε' j = true)).card := by
    intro ε' c
    let img := (univ.filter (fun j : Fin s => ε' j = true)).image Fin.castSucc
    have himg_card : img.card = (univ.filter (fun j : Fin s => ε' j = true)).card :=
      card_image_of_injective _ (Fin.castSucc_injective s)
    cases c
    · rw [show univ.filter (fun i : Fin (s + 1) => eBool.symm (ε', false) i = true) = img by
        ext i; simp only [Finset.mem_filter, mem_univ, true_and, img, mem_image, eBool, Equiv.coe_fn_symm_mk]
        refine Fin.lastCases (by simp) (fun j => by
          simp only [Fin.snoc_castSucc]
          exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨j', hj', h⟩ => by rwa [← Fin.castSucc_injective s h]⟩) i, himg_card]; simp
    · rw [show univ.filter (fun i : Fin (s + 1) => eBool.symm (ε', true) i = true) = insert (Fin.last s) img by
        ext i; simp only [Finset.mem_filter, mem_univ, true_and, mem_insert, img, mem_image, eBool, Equiv.coe_fn_symm_mk]
        refine Fin.lastCases (by simp) (fun j => by
          simp only [Fin.snoc_castSucc, Fin.castSucc_ne_last, false_or]
          exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨j', hj', h⟩ => by rwa [← Fin.castSucc_injective s h]⟩) i,
        card_insert_of_notMem (by simp [img, Fin.castSucc_ne_last]), himg_card]; simp [add_comm]
  rw [← Equiv.sum_comp eBool.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rw [sum_add_distrib, sub_eq_add_neg, add_comm, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun ε' _ => by
      rw [htr ε' false]; unfold matchingSign; rw [hbij ε' false]; simp
  · exact sum_congr rfl fun ε' _ => by
      rw [htr ε' true]; unfold matchingSign; rw [hbij ε' true]
      simp [pow_add, neg_smul]

lemma matchingDiff_append_gen {H : Type*} [AddCommGroup H] {a b : ℕ}
    (P₁ : Fin a → X × X) (hP₁ : IsPresentedMatching P₁)
    (P₂ : Fin b → X × X) (hP₂ : IsPresentedMatching P₂)
    (hdisj : Disjoint (matchingSupport P₁) (matchingSupport P₂)) :
    ∃ Q : Fin (a + b) → X × X,
      IsPresentedMatching Q ∧ matchingSupport Q = matchingSupport P₁ ∪ matchingSupport P₂ ∧
      ∀ f : Finset X → H, matchingDiff Q f = matchingDiff P₂ (fun J => matchingDiff P₁ (fun I => f (I ∪ J))) := by
  induction b with
  | zero =>
    refine ⟨P₁, hP₁, by rw [show matchingSupport P₂ = ∅ by ext x; simp [matchingSupport], union_empty],
      fun f => by rw [matchingDiff_empty]; simp⟩
  | succ b ih =>
    let P₂' : Fin b → X × X := fun i => P₂ i.castSucc
    let ab := P₂ (Fin.last b)
    have hP₂_snoc : Fin.snoc (α := fun _ => X × X) P₂' (ab.1, ab.2) = P₂ := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [P₂', ab]
    have hP₂' : IsPresentedMatching P₂' := fun ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h => by
      have hp := @hP₂ (i₁.castSucc, c₁) (i₂.castSucc, c₂) h
      exact Prod.ext (Fin.castSucc_injective b (Prod.mk.inj hp).1) (Prod.mk.inj hp).2
    have hsupp_sub : matchingSupport P₂' ⊆ matchingSupport P₂ := fun x hx => by
      obtain ⟨⟨i, c⟩, _, rfl⟩ := mem_image.mp hx; exact mem_image.mpr ⟨(i.castSucc, c), mem_univ _, rfl⟩
    have hab_ne : ab.1 ≠ ab.2 := fun h => by
      have := congrArg Prod.snd (@hP₂ (Fin.last b, false) (Fin.last b, true) (by simpa [ab] using h)); simp at this
    have hnot_P₂' : ∀ c : Bool, (if c then ab.2 else ab.1) ∉ matchingSupport P₂' := fun c h => by
      obtain ⟨⟨i, c'⟩, _, hi⟩ := mem_image.mp h
      exact Fin.castSucc_ne_last i (congrArg Prod.fst (@hP₂ (i.castSucc, c') (Fin.last b, c) (by simpa [ab, P₂'] using hi)))
    obtain ⟨Q', hQ', hQ'supp, hQ'diff⟩ := ih P₂' hP₂' (hdisj.mono_right hsupp_sub)
    have ha_not_Q' : ab.1 ∉ matchingSupport Q' := by
      rw [hQ'supp, mem_union, not_or]
      exact ⟨disjoint_right.mp hdisj (mem_image.mpr ⟨(Fin.last b, false), mem_univ _, rfl⟩), hnot_P₂' false⟩
    have hb_not_Q' : ab.2 ∉ matchingSupport Q' := by
      rw [hQ'supp, mem_union, not_or]
      exact ⟨disjoint_right.mp hdisj (mem_image.mpr ⟨(Fin.last b, true), mem_univ _, rfl⟩), hnot_P₂' true⟩
    refine ⟨Fin.snoc Q' (ab.1, ab.2), isPresentedMatching_snoc Q' hQ' hab_ne ha_not_Q' hb_not_Q', ?_, fun f => ?_⟩
    · rw [matchingSupport_snoc, hQ'supp, ← hP₂_snoc, matchingSupport_snoc]; ext x; simp only [mem_insert, mem_union]; tauto
    · rw [matchingDiff_snoc_eq, hQ'diff, hQ'diff, ← hP₂_snoc, matchingDiff_snoc_eq]
      congr 1 <;> (apply congrArg (matchingDiff P₂'); funext J; apply congrArg (matchingDiff P₁); funext I; rw [union_insert])

lemma matchingDiff_cast {H : Type*} [AddCommGroup H] {a b : ℕ} (hab : a = b)
    (P : Fin a → X × X) (hP : IsPresentedMatching P) :
    ∃ Q : Fin b → X × X, IsPresentedMatching Q ∧ matchingSupport Q = matchingSupport P ∧
      ∀ f : Finset X → H, matchingDiff Q f = matchingDiff P f := by
  subst hab; exact ⟨P, hP, rfl, fun _ => rfl⟩

lemma exists_arc_span {m : ℕ} {Y : Finset X} {v : X → (Fin m → F)}
    (hv : IsArcOn Y v) (hmY : m ≤ Y.card) (ξ : Fin m → F) :
    ∃ c : X → F, ξ = ∑ y ∈ Y, c y • v y := by
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hmY
  let d : Fin m → F := (arcCols v B hBcard)⁻¹.mulVec ξ
  let eB : Fin m ≃ {y // y ∈ B} := (B.orderIsoOfFin hBcard).toEquiv
  let c : X → F := fun y => if hy : y ∈ B then d (eB.symm ⟨y, hy⟩) else 0
  refine ⟨c, ?_⟩
  rw [← show (arcCols v B hBcard).mulVec d = ξ by
    dsimp only [d]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hv B hBcard hBsub), Matrix.one_mulVec]]
  ext r; simp only [Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sum_subset hBsub fun y _ hyB => by simp [c, hyB], ← sum_orderEmbOfFin B hBcard (fun y => c y * v y r)]
  refine sum_congr rfl fun j _ => ?_
  have hmem := orderEmbOfFin_mem B hBcard j
  have heq : (⟨B.orderEmbOfFin hBcard j, hmem⟩ : {y // y ∈ B}) = eB j := rfl
  simp only [c, dif_pos hmem, heq, Equiv.symm_apply_apply, mul_comm]

lemma multilinear_sum_update {m e : ℕ} (Z : (Fin e → (Fin m → F)) → F)
    (hadd : ∀ (ξ : Fin e → (Fin m → F)) (i : Fin e) (a b : Fin m → F),
      Z (Function.update ξ i (a + b)) = Z (Function.update ξ i a) + Z (Function.update ξ i b))
    (hsmul : ∀ (ξ : Fin e → (Fin m → F)) (i : Fin e) (c : F) (a : Fin m → F),
      Z (Function.update ξ i (c • a)) = c * Z (Function.update ξ i a))
    (ξ : Fin e → (Fin m → F)) (i : Fin e) (s : Finset X) (f : X → (Fin m → F)) :
    Z (Function.update ξ i (∑ y ∈ s, f y)) = ∑ y ∈ s, Z (Function.update ξ i (f y)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hsmul ξ i 0 0
  | insert a s ha ih => rw [sum_insert ha, hadd, ih, sum_insert ha]

lemma multilinear_vanish_of_arc_eval {m e : ℕ} {Y : Finset X} {v : X → (Fin m → F)}
    (hv : IsArcOn Y v) (hmY : m ≤ Y.card) (Z : (Fin e → (Fin m → F)) → F)
    (hadd : ∀ (ξ : Fin e → (Fin m → F)) (i : Fin e) (a b : Fin m → F),
      Z (Function.update ξ i (a + b)) = Z (Function.update ξ i a) + Z (Function.update ξ i b))
    (hsmul : ∀ (ξ : Fin e → (Fin m → F)) (i : Fin e) (c : F) (a : Fin m → F),
      Z (Function.update ξ i (c • a)) = c * Z (Function.update ξ i a))
    (hzero : ∀ u : Fin e → X, (∀ j, u j ∈ Y) → Z (fun j => v (u j)) = 0) :
    ∀ ξ : Fin e → (Fin m → F), Z ξ = 0 := by
  suffices h : ∀ (k : ℕ), k ≤ e → ∀ ξ : Fin e → (Fin m → F),
      (∀ i : Fin e, k ≤ i.1 → ∃ y ∈ Y, ξ i = v y) → Z ξ = 0 by
    intro ξ; exact h e le_rfl ξ (fun i hi => by omega)
  intro k; induction k with
  | zero =>
    intro _ ξ hξ; choose u huY hu_eq using fun i => hξ i (Nat.zero_le _)
    rw [show ξ = fun i => v (u i) from funext hu_eq]; exact hzero u huY
  | succ k ih =>
    intro hk ξ hξ
    let i₀ : Fin e := ⟨k, hk⟩
    obtain ⟨c, hc⟩ := exists_arc_span hv hmY (ξ i₀)
    rw [show ξ = Function.update ξ i₀ (∑ y ∈ Y, c y • v y) by rw [← hc, Function.update_eq_self],
        multilinear_sum_update Z hadd hsmul]
    refine sum_eq_zero fun y hy => ?_
    rw [hsmul, ih (by omega) _ (fun i hi => by
      by_cases heq : i = i₀
      · subst heq; exact ⟨y, hy, by simp⟩
      · obtain ⟨y', hy', hξ'⟩ := hξ i (by have : i.1 ≠ k := fun h => heq (Fin.ext h); omega)
        exact ⟨y', hy', by rw [Function.update_of_ne heq]; exact hξ'⟩), mul_zero]

/-- **Theorem 4.2 (`ker D_r^{(e)}(H) = {0}`, arXiv:2610.03740)**. -/
theorem theorem_4_2_ker_Dr_eq_zero {e r p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (he2 : 2 ≤ e) (hr_bound : r ≤ e * (p - 2))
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
    have h0 := hker U hUsub hUcard Fin.elim0 (fun ⟨i, _⟩ => Fin.elim0 i) (by intro y hy; simp [matchingSupport] at hy)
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
    -- Step 1: `Δ_{s₀} Φ = 0` via Gale duality + Lemma 4.1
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
    -- Step 2: Descend matching degree `s` from `s₀` down to `0`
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
    -- Step 3: At `s = 0`, `Φ C (const (v u)) = 0`, hence `x C = 0`!
    intro C hCsub hCcard
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_sdiff_of_subset hCsub, hCcard]; omega : 0 < (X₀ \ C).card)
    have h0 := hdesc s₀ 0 (Nat.zero_le _) le_rfl Fin.elim0 (fun ⟨i, _⟩ => Fin.elim0 i)
      (by intro y hy; simp [matchingSupport] at hy) C
      (by rw [show matchingSupport (Fin.elim0 : Fin 0 → X × X) = ∅ by ext y; simp [matchingSupport], sdiff_empty]; exact hCsub)
      (by omega) (fun _ => v u)
    rw [matchingDiff_empty] at h0
    simp only [Φ, empty_union, prod_const, card_univ, Fintype.card_fin] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero e (hα_ne C hCsub hCcard u hu))

/-- Iterated arc quotient projection modulo a `d`-subset `D ⊆ X₀`. -/
lemma exists_arc_quotient_proj_finset {r : ℕ} :
    ∀ (d : ℕ) {X₀ : Finset X} {v : X → (Fin (r + 1 + d) → F)},
      IsArcOn X₀ v → r + 1 + d ≤ X₀.card →
      ∀ D, D ⊆ X₀ → D.card = d →
        ∃ Q : Matrix (Fin (r + 1)) (Fin (r + 1 + d)) F,
          (∀ y ∈ D, Q.mulVec (v y) = 0) ∧ IsArcOn (X₀ \ D) (fun y => Q.mulVec (v y)) := by
  intro d; induction d with
  | zero =>
    intro X₀ v hv _ D _ hDc; obtain rfl := card_eq_zero.mp hDc
    exact ⟨1, fun _ h => absurd h (notMem_empty _), by simpa [sdiff_empty] using hv⟩
  | succ d ih =>
    intro X₀ v hv hcard D hDsub hDc
    obtain ⟨x, hxD⟩ := card_pos.mp (by omega : 0 < D.card)
    obtain ⟨Q₁, _, _, hQ₁x, hv₁, _⟩ := exists_arc_quotient_proj hv hcard (hDsub hxD)
    obtain ⟨Q₂, hQ₂D', hv₂⟩ := ih hv₁ (by rw [card_erase_of_mem (hDsub hxD)]; omega)
      (D.erase x) (erase_subset_erase x hDsub) (by rw [card_erase_of_mem hxD, hDc]; omega)
    refine ⟨Q₂ * Q₁, fun y hyD => ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec]; by_cases hyx : y = x
      · subst hyx; rw [hQ₁x, Matrix.mulVec_zero]
      · exact hQ₂D' y (mem_erase.mpr ⟨hyx, hyD⟩)
    · rw [show X₀ \ D = X₀.erase x \ D.erase x by
        ext y; simp only [mem_sdiff, mem_erase]
        exact ⟨fun ⟨hX, hD⟩ => ⟨⟨fun h => hD (h ▸ hxD), hX⟩, fun h => hD h.2⟩,
               fun ⟨⟨hyx, hX⟩, hnot⟩ => ⟨hX, fun hD => hnot ⟨hyx, hD⟩⟩⟩]
      simpa only [Matrix.mulVec_mulVec] using hv₂

/-- Determinant linear functional `ξ ↦ det(v_C, ξ)` for an `r`-subset `C` in `Fin (r + 1) → F`. -/
def detFunctional {r : ℕ} (v : X → (Fin (r + 1) → F)) (C : Finset X) (hC : C.card = r) :
    (Fin (r + 1) → F) →ₗ[F] F :=
  let M : (Fin (r + 1) → F) → Matrix (Fin (r + 1)) (Fin (r + 1)) F := fun ξ =>
    Matrix.of fun i j => if hj : j.1 < r then v (C.orderEmbOfFin hC ⟨j.1, hj⟩) i else ξ i
  have hupd : ∀ ξ, M ξ = (M 0).updateCol (Fin.last r) ξ := fun ξ => by
    ext i j; by_cases hj : j = Fin.last r
    · subst hj; simp [M, Matrix.updateCol_self]
    · simp [M, Matrix.updateCol_ne hj, show j.1 < r by have := j.2; have : j.1 ≠ r := fun h => hj (Fin.ext h); omega]
  { toFun := fun ξ => (M ξ).det
    map_add' := fun ξ₁ ξ₂ => by rw [hupd (ξ₁ + ξ₂), hupd ξ₁, hupd ξ₂, Matrix.det_updateCol_add]
    map_smul' := fun c ξ => by rw [hupd (c • ξ), hupd ξ, Matrix.det_updateCol_smul, smul_eq_mul, RingHom.id_apply] }

lemma detFunctional_vanish_of_mem {r : ℕ} (v : X → (Fin (r + 1) → F)) (C : Finset X)
    (hC : C.card = r) {c : X} (hc : c ∈ C) : detFunctional v C hC (v c) = 0 := by
  obtain ⟨j₀, hj₀⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin C hC]; exact hc)
  apply Matrix.det_zero_of_column_eq (show (⟨j₀.1, by omega⟩ : Fin (r + 1)) ≠ Fin.last r from fun h => by
    have := congrArg Fin.val h; dsimp at this; omega)
  intro i; simp only [Matrix.of_apply, j₀.2, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
  exact congrFun (congrArg v hj₀) i

lemma detFunctional_ne_zero_of_isArcOn {r : ℕ} {X₀ : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn X₀ v) {C : Finset X} (hCsub : C ⊆ X₀) (hC : C.card = r) {u : X} (hu : u ∈ X₀ \ C) :
    detFunctional v C hC (v u) ≠ 0 := by
  have huC := (mem_sdiff.mp hu).2
  have hins_card : (insert u C).card = r + 1 := by rw [card_insert_of_notMem huC, hC]
  have hunit := isUnit_iff_ne_zero.mp (hv (insert u C) hins_card (insert_subset (mem_sdiff.mp hu).1 hCsub))
  let f : Fin (r + 1) → X := fun j => if hj : j.1 < r then C.orderEmbOfFin hC ⟨j.1, hj⟩ else u
  have hf_mem : ∀ j, f j ∈ insert u C := fun j => by
    dsimp only [f]; split_ifs; exacts [mem_insert_of_mem (orderEmbOfFin_mem C hC _), mem_insert_self u C]
  have hf_inj : Function.Injective f := fun j₁ j₂ hij => by
    dsimp only [f] at hij; by_cases h1 : j₁.1 < r <;> by_cases h2 : j₂.1 < r
    · simp only [h1, h2, ↓reduceDIte] at hij
      exact Fin.ext (by simpa using congrArg Fin.val ((C.orderEmbOfFin hC).injective hij))
    · simp only [h1, h2, ↓reduceDIte] at hij; exact absurd (hij ▸ orderEmbOfFin_mem C hC _) huC
    · simp only [h1, h2, ↓reduceDIte] at hij; exact absurd (hij.symm ▸ orderEmbOfFin_mem C hC _) huC
    · exact Fin.ext (by have := j₁.2; have := j₂.2; omega)
  let eIns : Fin (r + 1) ≃ {x // x ∈ insert u C} := ((insert u C).orderIsoOfFin hins_card).toEquiv
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.ofBijective (fun j => eIns.symm ⟨f j, hf_mem j⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => hf_inj (congrArg Subtype.val (eIns.symm.injective h)))
  have hmat : (Matrix.of fun (i j : Fin (r + 1)) => if hj : j.1 < r then v (C.orderEmbOfFin hC ⟨j.1, hj⟩) i else v u i) =
      (arcCols v (insert u C) hins_card).submatrix id σ := by
    ext i j; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, arcCols]
    rw [show (insert u C).orderEmbOfFin hins_card (σ j) = f j by change (eIns (eIns.symm ⟨f j, hf_mem j⟩) : X) = f j; simp]
    dsimp only [f]; split_ifs <;> rfl
  change (Matrix.of fun (i j : Fin (r + 1)) => if hj : j.1 < r then v (C.orderEmbOfFin hC ⟨j.1, hj⟩) i else v u i).det ≠ 0
  rw [hmat, Matrix.det_permute']
  exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) hunit

lemma linearMap_eq_smul_of_vanish_on_hyperplane {k : ℕ} {X₀ : Finset X} {v : X → (Fin k → F)}
    (hv : IsArcOn X₀ v) {B : Finset X} (hBsub : B ⊆ X₀) (hB : B.card = k - 1)
    {u₀ : X} (hu₀ : u₀ ∈ X₀ \ B) (hk1 : 1 ≤ k) (ℓ₁ ℓ₂ : (Fin k → F) →ₗ[F] F)
    (hℓ₁ : ∀ b ∈ B, ℓ₁ (v b) = 0) (hℓ₂ : ∀ b ∈ B, ℓ₂ (v b) = 0)
    (hℓ₁_ne : ℓ₁ (v u₀) ≠ 0) (hℓ₂_ne : ℓ₂ (v u₀) ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ ξ : Fin k → F, ℓ₁ ξ = c * ℓ₂ ξ := by
  refine ⟨ℓ₁ (v u₀) / ℓ₂ (v u₀), div_ne_zero hℓ₁_ne hℓ₂_ne, fun ξ => ?_⟩
  have hu₀B := (mem_sdiff.mp hu₀).2
  have hins_sub : insert u₀ B ⊆ X₀ := insert_subset (mem_sdiff.mp hu₀).1 hBsub
  obtain ⟨coeff, hcoeff⟩ := exists_arc_span (fun S hS h => hv S hS (h.trans hins_sub))
    (by rw [card_insert_of_notMem hu₀B, hB]; omega) ξ
  rw [hcoeff, map_sum, map_sum, sum_insert hu₀B, sum_insert hu₀B,
      sum_eq_zero fun b hb => by rw [map_smul, hℓ₁ b hb, smul_zero],
      sum_eq_zero fun b hb => by rw [map_smul, hℓ₂ b hb, smul_zero],
      add_zero, add_zero, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp [hℓ₂_ne]

/-- Totalized determinant functional value `det(v_B, v_u)` for `|B| = k - 1` (and `0` otherwise). -/
def detFunVal {k : ℕ} (hk : 1 ≤ k) (v : X → (Fin k → F)) (B : Finset X) (u : X) : F :=
  if hB : B.card = k - 1 then
    detFunctional (fun y => v y ∘ Fin.cast (by omega : (k - 1) + 1 = k)) B hB
      (v u ∘ Fin.cast (by omega : (k - 1) + 1 = k))
  else 0

/-- **Theorem 4.3 (Extension Obstruction, arXiv:2610.03740)**. -/
theorem theorem_4_3_extension_obstruction {e r p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (he2 : 2 ≤ e) (hr2 : 2 ≤ r) (hr_bound : r ≤ e * (p - 2))
    {X₀ : Finset X} (hX₀ : X₀.card = 2 * (p + r) - 3 + e)
    {v : X → (Fin (p + r) → F)} (hv : IsArcOn X₀ v) (a : Finset X → F)
    (ha_ne : ∀ B, B ⊆ X₀ → B.card = p + r - 1 → a B ≠ 0)
    (hsum : ∀ U, U ⊆ X₀ → U.card = e → ∀ S, S ⊆ X₀ \ U → S.card = p + r - 2 →
        ∑ z ∈ X₀ \ (U ∪ S), a (insert z S) * ∏ u ∈ U, detFunVal (by omega : 1 ≤ p + r) v (insert z S) u = 0) :
    False := by
  have hk1 : 1 ≤ p + r := by omega
  have hdim_eq : p + r = (r + 1) + (p - 1) := by omega
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq (by omega : p - 1 ≤ X₀.card)
  let v_cast : X → (Fin ((r + 1) + (p - 1)) → F) := fun y => v y ∘ Fin.cast hdim_eq.symm
  obtain ⟨Q, hQD, hw⟩ := exists_arc_quotient_proj_finset (r := r) (p - 1) (isArcOn_cast hdim_eq hv) (by omega) D hDsub hDcard
  let X₁ : Finset X := X₀ \ D
  let w : X → (Fin (r + 1) → F) := fun y => Q.mulVec (v_cast y)
  have hX₁card : X₁.card = 2 * r + e + (p - 2) := by rw [card_sdiff_of_subset hDsub, hX₀, hDcard]; omega
  let α : Finset X → (Fin (r + 1) → F) →ₗ[F] F := fun C => if hC : C.card = r then detFunctional w C hC else 0
  have hα_van : ∀ C, C ⊆ X₁ → C.card = r → ∀ c ∈ C, α C (w c) = 0 := fun C _ hC c hc => by
    simp only [α, dif_pos hC]; exact detFunctional_vanish_of_mem w C hC hc
  have hα_ne : ∀ C, C ⊆ X₁ → C.card = r → ∀ u ∈ X₁ \ C, α C (w u) ≠ 0 := fun C hCs hC u hu => by
    simp only [α, dif_pos hC]; exact detFunctional_ne_zero_of_isArcOn hw hCs hC hu
  have hratio_exists : ∀ C, C ⊆ X₁ → C.card = r →
      ∃ c : F, c ≠ 0 ∧ ∀ u ∈ X₁, detFunVal hk1 v (D ∪ C) u = c * α C (w u) := by
    intro C hCsub hCcard
    have hDCsub : D ∪ C ⊆ X₀ := union_subset hDsub (hCsub.trans sdiff_subset)
    have hDCcard : (D ∪ C).card = p + r - 1 := by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hCsub), hDcard, hCcard]; omega
    obtain ⟨u₀, hu₀⟩ := card_pos.mp (by rw [card_sdiff_of_subset hCsub, hX₁card, hCcard]; omega : 0 < (X₁ \ C).card)
    have hu₀DC : u₀ ∈ X₀ \ (D ∪ C) :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hu₀).1).1, by simp [(mem_sdiff.mp (mem_sdiff.mp hu₀).1).2, (mem_sdiff.mp hu₀).2]⟩
    have hdim1 : (p + r - 1) + 1 = p + r := by omega
    let cast1 : (Fin (p + r) → F) →ₗ[F] (Fin ((p + r - 1) + 1) → F) := ⟨⟨(· ∘ Fin.cast hdim1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let cast2 : (Fin (p + r) → F) →ₗ[F] (Fin ((r + 1) + (p - 1)) → F) := ⟨⟨(· ∘ Fin.cast hdim_eq.symm), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let ℓ₁ := (detFunctional (fun y => v y ∘ Fin.cast hdim1) (D ∪ C) hDCcard).comp cast1
    let ℓ₂ := (α C).comp ((Matrix.mulVecLin Q).comp cast2)
    obtain ⟨c, hc_ne, hc_eq⟩ := linearMap_eq_smul_of_vanish_on_hyperplane hv hDCsub hDCcard hu₀DC hk1 ℓ₁ ℓ₂
      (fun b hb => detFunctional_vanish_of_mem (fun y => v y ∘ Fin.cast hdim1) (D ∪ C) hDCcard hb)
      (fun b hb => (mem_union.mp hb).elim (fun hbD => by change α C (Q.mulVec (v_cast b)) = 0; rw [hQD b hbD, map_zero])
        (hα_van C hCsub hCcard b))
      (detFunctional_ne_zero_of_isArcOn (isArcOn_cast hdim1.symm hv) hDCsub hDCcard hu₀DC)
      (hα_ne C hCsub hCcard u₀ hu₀)
    exact ⟨c, hc_ne, fun u _ => by unfold detFunVal; rw [dif_pos hDCcard]; exact hc_eq (v u)⟩
  let cRatio : Finset X → F := fun C => if h : C ⊆ X₁ ∧ C.card = r then (hratio_exists C h.1 h.2).choose else 0
  have hcRatio_ne : ∀ C, C ⊆ X₁ → C.card = r → cRatio C ≠ 0 := fun C hCs hCc => by
    dsimp only [cRatio]; rw [dif_pos ⟨hCs, hCc⟩]; exact (hratio_exists C hCs hCc).choose_spec.1
  have hcRatio_eq : ∀ C, C ⊆ X₁ → C.card = r → ∀ u ∈ X₁, detFunVal hk1 v (D ∪ C) u = cRatio C * α C (w u) := fun C hCs hCc => by
    dsimp only [cRatio]; rw [dif_pos ⟨hCs, hCc⟩]; exact (hratio_exists C hCs hCc).choose_spec.2
  let x : Finset X → F := fun C => a (D ∪ C) * (cRatio C) ^ e
  have hker : ∀ U, U ⊆ X₁ → U.card = e → ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₁ \ U →
      matchingDiff P (fun C => x C * ∏ u ∈ U, α C (w u)) = 0 := by
    intro U hUsub hUcard P hP hPsupp
    let W : Finset X := X₀ \ U
    have hUsub0 : U ⊆ X₀ := hUsub.trans sdiff_subset
    have hWcard : W.card = 2 * (p + r) - 3 := by rw [card_sdiff_of_subset hUsub0, hX₀, hUcard]; omega
    let embW := W.orderEmbOfFin hWcard
    let eW : Fin (2 * (p + r) - 3) ≃ {y // y ∈ W} := (W.orderIsoOfFin hWcard).toEquiv
    let aW : Finset (Fin (2 * (p + r) - 3)) → F := fun B => a (B.image embW) * ∏ u ∈ U, detFunVal hk1 v (B.image embW) u
    have haW_sum : ∀ A : Finset (Fin (2 * (p + r) - 3)), A.card = p + r - 2 →
        (∑ B ∈ (univ : Finset (Fin (2 * (p + r) - 3))).powersetCard (p + r - 1), if A ⊆ B then aW B else 0) = 0 := by
      intro A hAcard
      let S := A.image embW
      have h0 := hsum U hUsub0 hUcard S (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact orderEmbOfFin_mem W hWcard i)
        (by rw [card_image_of_injective _ embW.injective, hAcard])
      rw [← sum_filter, ← h0]; symm
      have hbij : ∀ z ∈ X₀ \ (U ∪ S), ∃ i : Fin (2 * (p + r) - 3), embW i = z ∧ i ∉ A := fun z hz => by
        obtain ⟨i, hi⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin W hWcard]
                                               exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, fun h => (mem_sdiff.mp hz).2 (mem_union_left S h)⟩)
        exact ⟨i, hi, fun hiA => (mem_sdiff.mp hz).2 (mem_union_right U (mem_image.mpr ⟨i, hiA, hi⟩))⟩
      refine Finset.sum_nbij (fun z => if hz : z ∈ X₀ \ (U ∪ S) then insert (hbij z hz).choose A else ∅)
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
          have hz_in : embW i ∈ X₀ \ (U ∪ S) := mem_sdiff.mpr ⟨(mem_sdiff.mp hzW).1, fun h =>
            (mem_union.mp h).elim (mem_sdiff.mp hzW).2 fun hS => by
              obtain ⟨j, hjA, hji⟩ := mem_image.mp hS; exact hiA (embW.injective hji ▸ hjA)⟩
          refine ⟨embW i, hz_in, ?_⟩
          dsimp only; rw [dif_pos hz_in,
            show (hbij (embW i) hz_in).choose = i from embW.injective (hbij (embW i) hz_in).choose_spec.1]
          ext j; simp only [mem_insert]
          exact ⟨fun h => by rcases h with rfl | hj; exacts [hiB, hB.2 hj],
                 fun hjB => if hjA : j ∈ A then Or.inr hjA else Or.inl (mem_singleton.mp (hi_eq ▸ mem_sdiff.mpr ⟨hjB, hjA⟩))⟩)
        (fun z hz => by
          dsimp only [aW]; rw [dif_pos hz, image_insert, (hbij z hz).choose_spec.1])
    let DW := univ.filter (fun i : Fin (2 * (p + r) - 3) => embW i ∈ D)
    have hDW_img : DW.image embW = D := by
      ext y; simp only [mem_image, DW, Finset.mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, hi, h⟩ => h ▸ hi, fun hy => by
        obtain ⟨i, hi⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin W hWcard]
                                               exact mem_sdiff.mpr ⟨hDsub hy, fun hyU => (mem_sdiff.mp (hUsub hyU)).2 hy⟩)
        exact ⟨i, by rwa [hi], hi⟩⟩
    have hPsuppW : matchingSupport P ⊆ W := fun y hy =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (hPsupp hy)).1).1, (mem_sdiff.mp (hPsupp hy)).2⟩
    let PW : Fin r → Fin (2 * (p + r) - 3) × Fin (2 * (p + r) - 3) := fun k =>
      (eW.symm ⟨(P k).1, hPsuppW (mem_image.mpr ⟨(k, false), mem_univ _, rfl⟩)⟩,
       eW.symm ⟨(P k).2, hPsuppW (mem_image.mpr ⟨(k, true), mem_univ _, rfl⟩)⟩)
    have heval : ∀ (k : Fin r) (b : Bool), embW (if b then (PW k).2 else (PW k).1) = (if b then (P k).2 else (P k).1) :=
      fun k b => by cases b <;> change (eW (eW.symm _) : X) = _ <;> simp
    have hPW : IsPresentedMatching PW := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h =>
      @hP (i₁, b₁) (i₂, b₂) (by dsimp only; rw [← heval i₁ b₁, ← heval i₂ b₂]; exact congrArg embW h)
    have hPW_disj : Disjoint (matchingSupport PW) DW := disjoint_left.mpr fun i hiP hiD => by
      obtain ⟨⟨k, b⟩, _, rfl⟩ := mem_image.mp hiP
      exact (mem_sdiff.mp (mem_sdiff.mp (hPsupp (mem_image.mpr ⟨(k, b), mem_univ _, rfl⟩))).1).2
        (heval k b ▸ (Finset.mem_filter.mp hiD).2)
    rw [← lemma_2_4_complement_matching (F := F) hp aW haW_sum DW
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
  have hX₁_ge : 2 * r + e + (r - min r ((e - 1) * (p - 2))) ≤ X₁.card := by
    rw [hX₁card]; by_cases h : r ≤ (e - 1) * (p - 2)
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (le_of_not_ge h)]
      have : e * (p - 2) = (e - 1) * (p - 2) + (p - 2) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega]
        ring
      omega
  obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq (by omega : r ≤ X₁.card)
  exact mul_ne_zero (ha_ne (D ∪ C) (union_subset hDsub (hCsub.trans sdiff_subset))
      (by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hCsub), hDcard, hCcard]; omega))
    (pow_ne_zero e (hcRatio_ne C hCsub hCcard))
    (theorem_4_2_ker_Dr_eq_zero hp hp3 he2 hr_bound hw hX₁_ge α hα_van hα_ne x hker C hCsub hCcard)

end GlobalVanishingAndObstruction

/-! ## Section 5: Main Theorem 1.1 (Linear-in-`q` Odd-Characteristic MDS Conjecture & Dual) -/

section MainTheorem

/-- Fan's odd-characteristic linear-in-`q` MDS dimension bound:
`B(p, q) = ⌊((p - 2) * q + 6 * p - 10) / (2 * p - 3)⌋`. -/
def B_bound (p q : ℕ) : ℕ := ((p - 2) * q + 6 * p - 10) / (2 * p - 3)

lemma B_bound_le_self {p q : ℕ} (hp3 : 3 ≤ p) (hpq : p ≤ q) : B_bound p q ≤ q := by
  unfold B_bound
  apply Nat.le_of_lt_succ; apply Nat.div_lt_of_lt_mul
  have hge10 : 10 ≤ (p - 2) * q + 6 * p := by nlinarith
  zify [show 2 ≤ p by omega, show 3 ≤ 2 * p by omega, hge10]
  have hp3z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hpqz : (p : ℤ) ≤ q := by exact_mod_cast hpq
  nlinarith

/-- Core contradiction at length `q + 2` for `2p - 1 ≤ k ≤ B(p, q)` over odd-characteristic `𝔽_q`. -/
theorem no_mds_q_plus_2_of_linear_range {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι]
    (hodd : 3 ≤ ringChar K) (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : 2 * ringChar K - 1 ≤ k) (hk_hi : k ≤ B_bound (ringChar K) (Fintype.card K))
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False := by
  let p := ringChar K
  let q := Fintype.card K
  have : CharP K p := ringChar.charP K
  have hp_prime : Nat.Prime p := (finite_field_char_prime_and_card K).1
  have hmul_le : (2 * p - 3) * k ≤ (p - 2) * q + 6 * p - 10 :=
    le_trans (Nat.mul_le_mul_left (2 * p - 3) hk_hi) (Nat.mul_div_le _ _)
  let r := k - p
  have hkr : p + r = k := by omega
  have h2k_le : 2 * k ≤ q + 3 := by
    have h1 : (2 * p - 3) * k = (p - 2) * (2 * k) + k := by
      rw [show 2 * p - 3 = 2 * (p - 2) + 1 by omega]; ring
    have h3 : (p - 2) * (2 * k) < (p - 2) * (q + 4) := by
      have hexp : (p - 2) * (q + 4) = (p - 2) * q + 4 * p - 8 := by
        rw [mul_add, show (p - 2) * 4 = 4 * p - 8 by omega]; omega
      omega
    have := lt_of_mul_lt_mul_left h3 (Nat.zero_le _); omega
  let e := q + 5 - 2 * k
  have hr_bound : r ≤ e * (p - 2) := by
    have h1 : (2 * p - 3) * k = (2 * k) * (p - 2) + k := by
      rw [show 2 * p - 3 = 2 * (p - 2) + 1 by omega]; ring
    have h2 : e * (p - 2) + (2 * k) * (p - 2) = (q + 5) * (p - 2) := by rw [← add_mul]; congr 1; omega
    have h3 : (q + 5) * (p - 2) = (p - 2) * q + 5 * p - 10 := by
      rw [add_mul, mul_comm q (p - 2), show 5 * (p - 2) = 5 * p - 10 by omega]; omega
    omega
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨G, hG⟩ := exists_mds_generator_matrix C (p + r) (by rw [hC_dim, hkr]) hmds
  let v : ι → (Fin (p + r) → K) := fun x i => G i x
  have hv : IsArcOn (univ : Finset ι) v := fun S hS _ =>
    isUnit_iff_ne_zero.mpr (hG (fun j => S.orderEmbOfFin hS j) (S.orderEmbOfFin hS).injective)
  have hk1 : 1 ≤ p + r := by omega
  let a : Finset ι → K := fun B => (∏ w ∈ univ \ B, detFunVal hk1 v B w)⁻¹ ^ 2
  have hdet_eq : ∀ (B : Finset ι) (hB : B.card = p + r - 1) (u : ι), detFunVal hk1 v B u = detH G B hB u := by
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
  exact theorem_4_3_extension_obstruction hp_prime hodd (by omega) (by omega) hr_bound
    (by rw [card_univ, hN]; omega) hv a ha_ne hsum

/-- **Main Theorem 1.1 (Xiang Fan, arXiv:2610.03740 — Direct Linear-in-`q` Range)**. -/
theorem linear_range_mds_conjecture {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] (hodd : 3 ≤ ringChar K)
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ B_bound (ringChar K) (Fintype.card K))
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  have hp_le_q : ringChar K ≤ Fintype.card K := by
    obtain ⟨hp, n, hn⟩ := finite_field_char_prime_and_card K
    rw [hn]; exact le_self_pow₀ hp.one_le (ne_of_gt n.pos)
  have hB_le_q : B_bound (ringChar K) (Fintype.card K) ≤ Fintype.card K := B_bound_le_self hodd hp_le_q
  by_cases hprime : Fintype.card K = ringChar K
  · by_cases hkq : k ≤ Fintype.card K - 1
    · exact prime_field_mds_conjecture hprime C k hk_lo hkq hC_dim hmds
    · by_contra hgt; push Not at hgt
      obtain ⟨S, _, hScard⟩ := exists_subset_card_eq (by rw [card_univ]; omega : Fintype.card K + 2 ≤ (univ : Finset ι).card)
      obtain ⟨hCS_dim, hCS_mds⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hScard]; omega)
      let CS := C.map (PermSlices.WeightedFermatBounds.restrictLM (Subtype.val : S → ι))
      have hle := no_mds_gt_q_plus_1_dim_2 (dualCode CS)
        (by rw [dualCode_finrank_of_isMDS CS hCS_mds, hCS_dim, hC_dim, Fintype.card_coe, hScard]; omega)
        (dualCode_isMDS CS hCS_mds)
      rw [Fintype.card_coe, hScard] at hle; omega
  · by_cases hk_small : k ≤ 2 * ringChar K - 2
    · exact ball_de_beule_mds_conjecture hprime C k hk_lo hk_small hC_dim hmds
    · by_contra hgt; push Not at hgt
      obtain ⟨S, _, hScard⟩ := exists_subset_card_eq (by rw [card_univ]; omega : Fintype.card K + 2 ≤ (univ : Finset ι).card)
      obtain ⟨hCS_dim, hCS_mds⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hScard]; omega)
      exact no_mds_q_plus_2_of_linear_range hodd
        (C.map (PermSlices.WeightedFermatBounds.restrictLM (Subtype.val : S → ι))) k (by omega) hk_hi
        (by rw [hCS_dim, hC_dim]) hCS_mds (by rw [Fintype.card_coe, hScard])

/-- **Main Theorem 1.1 (Dual Range, arXiv:2610.03740)**. -/
theorem linear_range_mds_conjecture_dual {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] (hodd : 3 ≤ ringChar K)
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : Fintype.card K + 2 - B_bound (ringChar K) (Fintype.card K) ≤ k)
    (hk_hi : k ≤ Fintype.card K) (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨S, _, hScard⟩ := exists_subset_card_eq (by rw [card_univ]; omega : Fintype.card K + 2 ≤ (univ : Finset ι).card)
  obtain ⟨hCS_dim, hCS_mds⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hScard]; omega)
  let CS := C.map (PermSlices.WeightedFermatBounds.restrictLM (Subtype.val : S → ι))
  have hle := linear_range_mds_conjecture hodd (dualCode CS) (Fintype.card K + 2 - k) (by omega) (by omega)
    (by rw [dualCode_finrank_of_isMDS CS hCS_mds, hCS_dim, hC_dim, Fintype.card_coe, hScard])
    (dualCode_isMDS CS hCS_mds)
  rw [Fintype.card_coe, hScard] at hle; omega

end MainTheorem

end FiniteFieldFermat
