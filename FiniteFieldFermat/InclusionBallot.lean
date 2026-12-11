import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.CharP.Defs

/-!
# Inclusion Operators, Bier's Ballot Basis, and Characteristic-`p` Kernel Identities

Pure-kernel combinatorial and linear-algebraic foundation for extension-field MDS bounds
beyond `k ≤ 2p - 2`:

1. **Inclusion operators** `incOp b f A = ∑ B ∈ A.powersetCard b, f B` and composition
   `E_{a,b} ∘ E_{b,c} = C(a - c, b - c) · E_{a,c}`.
2. **Presented `a`-matchings** and matching differences `Δ_a f`, with `Δ_a (E_{a,b} f) = 0` (`b < a`).
3. **Bier's ballot basis** (`IsBallot` on `Fin N`): self-contained pure-kernel proof of both
   exact cardinality `|ballotIdx N a| = C(N, a)` and linear independence over every field `F`,
   yielding `ballotBasis N a ha F : Basis (ballotIdx N a) F (SubsetSpace N a F)` for all `0 ≤ a ≤ N`.
4. **Characteristic-`p` kernel identities** (Proposition 2.2 & Lemma 2.3 & Lemma 2.4):
   - Diagonal action of `incOp` on `ballotVec`,
   - `L_a(Fin N; F) = ∑_{b < a} im E_{a,b} = im U_a + ∑_{m ≥ 1} im E_{a, a - m p}` for `2a ≤ N`,
   - `ker U_j = im E_{j-1, j-p}` for `2j - 1 ≤ N`,
   - `ker E_{a+p-1, a} = im U_a` for `2a + p - 1 ≤ N`.
-/

namespace FiniteFieldFermat.InclusionBallot

open Finset BigOperators

/-! ### Part 1: Inclusion Operators and Composition Law -/

section InclusionOps

variable {X H : Type*} [DecidableEq X] [AddCommGroup H]

/-- Inclusion operator `E_{*, b}`: sums `f` over all `b`-element subsets of `A`. -/
def incOp (b : ℕ) (f : Finset X → H) (A : Finset X) : H :=
  ∑ B ∈ A.powersetCard b, f B

/-- One-step inclusion operator `U_a = E_{a, a-1}` (and `0` when `a = 0`). -/
def upOp (a : ℕ) (f : Finset X → H) (A : Finset X) : H :=
  if a = 0 then 0 else incOp (a - 1) f A

lemma incOp_zero (f : Finset X → H) (A : Finset X) : incOp 0 f A = f ∅ := by
  simp [incOp]

lemma incOp_self (f : Finset X → H) (A : Finset X) : incOp A.card f A = f A := by
  simp [incOp]

lemma incOp_add (b : ℕ) (f g : Finset X → H) (A : Finset X) :
    incOp b (fun S => f S + g S) A = incOp b f A + incOp b g A := by
  simp [incOp, Finset.sum_add_distrib]

lemma incOp_smul {R : Type*} [Ring R] [Module R H] (b : ℕ) (r : R) (f : Finset X → H)
    (A : Finset X) :
    incOp b (fun S => r • f S) A = r • incOp b f A := by
  simp [incOp, Finset.smul_sum]

lemma incOp_zero_fun (b : ℕ) (A : Finset X) : incOp b (fun _ : Finset X => (0 : H)) A = 0 := by
  simp [incOp]

/-- **Composition identity for inclusion operators**:
    For `c ≤ b ≤ A.card`, `(E_{a,b} (E_{b,c} f))(A) = C(a - c, b - c) • (E_{a,c} f)(A)`. -/
theorem incOp_comp {b c : ℕ} (hcb : c ≤ b) (f : Finset X → H) (A : Finset X)
    (hba : b ≤ A.card) :
    incOp b (incOp c f) A = ((A.card - c).choose (b - c)) • incOp c f A := by
  unfold incOp
  have h1 :
      (∑ B ∈ A.powersetCard b, ∑ C ∈ B.powersetCard c, f C) =
      ∑ C ∈ A.powersetCard c, ∑ B ∈ (A.powersetCard b).filter (fun B => C ⊆ B), f C := by
    have hinner : ∀ B ∈ A.powersetCard b,
        (∑ C ∈ B.powersetCard c, f C) =
        ∑ C ∈ A.powersetCard c, if C ⊆ B then f C else 0 := by
      intro B hB
      have hBA : B ⊆ A := (mem_powersetCard.mp hB).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext C
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hCB, hCc⟩ => ⟨⟨hCB.trans hBA, hCc⟩, hCB⟩, fun ⟨⟨_, hCc⟩, hCB⟩ => ⟨hCB, hCc⟩⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.sum_filter]
  rw [h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.sum_const]
  congr 1
  have hCA : C ⊆ A := (mem_powersetCard.mp hC).1
  have hCc : C.card = c := (mem_powersetCard.mp hC).2
  have hcard :
      ((A.powersetCard b).filter (fun B => C ⊆ B)).card =
      ((A \ C).powersetCard (b - c)).card := by
    refine Finset.card_bij (fun B _ => B \ C) ?_ ?_ ?_
    · intro B hB
      simp only [mem_filter, mem_powersetCard] at hB ⊢
      refine ⟨Finset.sdiff_subset_sdiff hB.1.1 (Subset.refl C), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB.2, hB.1.2, hCc]
    · intro B₁ hB₁ B₂ hB₂ heq
      simp only [mem_filter] at hB₁ hB₂
      rw [← Finset.sdiff_union_of_subset hB₁.2, heq, Finset.sdiff_union_of_subset hB₂.2]
    · intro D hD
      simp only [mem_powersetCard] at hD
      refine ⟨D ∪ C, ?_, ?_⟩
      · simp only [mem_filter, mem_powersetCard]
        have hdisj : Disjoint D C := Finset.disjoint_of_subset_left hD.1 disjoint_sdiff_self_left
        refine ⟨⟨Finset.union_subset (hD.1.trans sdiff_subset) hCA, ?_⟩, subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hD.2, hCc]
        omega
      · have hdisj : Disjoint D C := Finset.disjoint_of_subset_left hD.1 disjoint_sdiff_self_left
        exact Finset.union_sdiff_cancel_right hdisj
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hCA, hCc]

end InclusionOps

/-! ### Part 2: Presented `a`-Matchings and Matching Differences -/

section Matchings

variable {X H : Type*} [DecidableEq X] [AddCommGroup H]

/-- A presented `a`-matching on `X`: `a` ordered pairs whose `2a` endpoints are pairwise distinct. -/
def IsPresentedMatching {a : ℕ} (P : Fin a → X × X) : Prop :=
  Function.Injective (fun p : Fin a × Bool => if p.2 then (P p.1).2 else (P p.1).1)

/-- The `a`-element transversal selected by `ε : Fin a → Bool` from `P`. -/
def transversal {a : ℕ} (P : Fin a → X × X) (ε : Fin a → Bool) : Finset X :=
  Finset.univ.image (fun i : Fin a => if ε i then (P i).2 else (P i).1)

/-- The support of a presented matching (all `2a` endpoints). -/
def matchingSupport {a : ℕ} (P : Fin a → X × X) : Finset X :=
  Finset.univ.image (fun p : Fin a × Bool => if p.2 then (P p.1).2 else (P p.1).1)

/-- Alternating sign `(-1)^{|{i : ε i = true}|}`. -/
def matchingSign {a : ℕ} (ε : Fin a → Bool) : ℤ :=
  (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin a => ε i = true)).card

/-- Matching difference `(Δ_a f)(P) = ∑_{ε : Fin a → Bool} (-1)^{|ε|} • f(transversal P ε)`. -/
def matchingDiff {a : ℕ} (P : Fin a → X × X) (f : Finset X → H) : H :=
  ∑ ε : Fin a → Bool, matchingSign ε • f (transversal P ε)

/-- Membership in the matching-difference kernel `L_a(X; H)`. -/
def InMatchingKernel (a : ℕ) (f : Finset X → H) : Prop :=
  ∀ P : Fin a → X × X, IsPresentedMatching P → matchingDiff P f = 0

lemma transversal_card {a : ℕ} {P : Fin a → X × X} (hP : IsPresentedMatching P)
    (ε : Fin a → Bool) : (transversal P ε).card = a := by
  unfold transversal
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := hP (a₁ := (i, ε i)) (a₂ := (j, ε j)) hij
    exact congrArg Prod.fst this

lemma transversal_subset_support {a : ℕ} (P : Fin a → X × X) (ε : Fin a → Bool) :
    transversal P ε ⊆ matchingSupport P := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨(i, ε i), Finset.mem_univ _, rfl⟩

lemma matchingSupport_card {a : ℕ} {P : Fin a → X × X} (hP : IsPresentedMatching P) :
    (matchingSupport P).card = 2 * a := by
  unfold matchingSupport
  rw [Finset.card_image_of_injective _ hP]
  simp [mul_comm]

lemma matchingSign_update_not {a : ℕ} (ε : Fin a → Bool) (i₀ : Fin a) :
    matchingSign (Function.update ε i₀ (!ε i₀)) = - matchingSign ε := by
  unfold matchingSign
  let S := Finset.univ.filter (fun i : Fin a => ε i = true)
  let S' := Finset.univ.filter (fun i : Fin a => Function.update ε i₀ (!ε i₀) i = true)
  change (-1 : ℤ) ^ S'.card = - (-1 : ℤ) ^ S.card
  cases hε : ε i₀ with
  | false =>
    have hS' : S' = insert i₀ S := by
      ext i
      simp only [S', S, mem_filter, mem_univ, true_and, mem_insert]
      by_cases hi : i = i₀
      · subst hi; simp [hε]
      · simp [Function.update_of_ne hi, hi]
    have hi₀ : i₀ ∉ S := by simp [S, hε]
    rw [hS', Finset.card_insert_of_notMem hi₀, pow_succ]
    ring
  | true =>
    have hS : S = insert i₀ S' := by
      ext i
      simp only [S', S, mem_filter, mem_univ, true_and, mem_insert]
      by_cases hi : i = i₀
      · subst hi; simp [hε]
      · simp [Function.update_of_ne hi, hi]
    have hi₀ : i₀ ∉ S' := by simp [S', hε]
    rw [hS, Finset.card_insert_of_notMem hi₀, pow_succ]
    ring

lemma sum_matchingSign_indicator_eq_zero_of_miss {a : ℕ} {P : Fin a → X × X}
    (I : Finset X) (i₀ : Fin a)
    (hmiss1 : (P i₀).1 ∉ I) (hmiss2 : (P i₀).2 ∉ I) :
    (∑ ε : Fin a → Bool,
      if I ⊆ transversal P ε then matchingSign ε else 0) = 0 := by
  let flip : (Fin a → Bool) → (Fin a → Bool) := fun ε => Function.update ε i₀ (!ε i₀)
  have hinv : Function.Involutive flip := by
    intro ε; ext i
    by_cases hi : i = i₀
    · subst hi; simp [flip]
    · simp [flip, Function.update_of_ne hi]
  have hsub_iff : ∀ ε, I ⊆ transversal P (flip ε) ↔ I ⊆ transversal P ε := by
    intro ε
    constructor <;> intro hSub x hx <;> have hmem := hSub hx <;>
      obtain ⟨i, _, hxi⟩ := Finset.mem_image.mp hmem
    · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      by_cases hi : i = i₀
      · subst hi
        cases hε : ε i <;> simp [flip, hε] at hxi
        · exact absurd (hxi ▸ hx) hmiss2
        · exact absurd (hxi ▸ hx) hmiss1
      · simpa [flip, Function.update_of_ne hi] using hxi
    · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      by_cases hi : i = i₀
      · subst hi
        cases hε : ε i <;> simp [hε] at hxi
        · exact absurd (hxi ▸ hx) hmiss1
        · exact absurd (hxi ▸ hx) hmiss2
      · simpa [flip, Function.update_of_ne hi] using hxi
  let g : (Fin a → Bool) → ℤ := fun ε => if I ⊆ transversal P ε then matchingSign ε else 0
  have hneg : ∀ ε, g (flip ε) = - g ε := by
    intro ε
    by_cases h : I ⊆ transversal P ε
    · have h' : I ⊆ transversal P (flip ε) := (hsub_iff ε).mpr h
      simp only [g, h, h', ↓reduceIte, flip, matchingSign_update_not]
    · have h' : ¬ I ⊆ transversal P (flip ε) := fun hc => h ((hsub_iff ε).mp hc)
      simp only [g, h, h', ↓reduceIte, neg_zero]
  have hsum : (∑ ε, g ε) = ∑ ε, g (flip ε) :=
    (Equiv.sum_comp hinv.toPerm g).symm
  have hsum2 : (∑ ε, g (flip ε)) = - ∑ ε, g ε := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

/-- If `I.card < a`, then some pair `i₀` of `P` has neither endpoint in `I`. -/
lemma exists_missed_pair {a : ℕ} {P : Fin a → X × X} (hP : IsPresentedMatching P)
    (I : Finset X) (hIcard : I.card < a) :
    ∃ i₀ : Fin a, (P i₀).1 ∉ I ∧ (P i₀).2 ∉ I := by
  by_contra hall
  push Not at hall
  let pick : Fin a → X := fun i => if (P i).1 ∈ I then (P i).1 else (P i).2
  have hpick_mem : ∀ i, pick i ∈ I := by
    intro i
    by_cases h1 : (P i).1 ∈ I
    · simp [pick, h1]
    · simp [pick, h1, hall i h1]
  have hpick_inj : Function.Injective pick := by
    intro i j hij
    dsimp only [pick] at hij
    split_ifs at hij with hi hj hj
    · exact congrArg Prod.fst (hP (a₁ := (i, false)) (a₂ := (j, false)) hij)
    · exact congrArg Prod.fst (hP (a₁ := (i, false)) (a₂ := (j, true)) hij)
    · exact congrArg Prod.fst (hP (a₁ := (i, true)) (a₂ := (j, false)) hij)
    · exact congrArg Prod.fst (hP (a₁ := (i, true)) (a₂ := (j, true)) hij)
  have hle : a ≤ I.card := by
    calc a = (Finset.univ : Finset (Fin a)).card := by simp
      _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
      _ ≤ I.card := Finset.card_le_card (fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpick_mem i)
  omega

/-- **Every lower-inclusion image is annihilated by `Δ_a`** (`b < a`). -/
theorem matchingDiff_incOp_eq_zero {a b : ℕ} (hba : b < a)
    (P : Fin a → X × X) (hP : IsPresentedMatching P) (f : Finset X → H) :
    matchingDiff P (incOp b f) = 0 := by
  unfold matchingDiff incOp
  have hrewrite :
      (∑ ε : Fin a → Bool, matchingSign ε • ∑ I ∈ (transversal P ε).powersetCard b, f I) =
      ∑ I ∈ (matchingSupport P).powersetCard b,
        (∑ ε : Fin a → Bool, if I ⊆ transversal P ε then matchingSign ε else 0) • f I := by
    have h1 : ∀ ε : Fin a → Bool,
        matchingSign ε • (∑ I ∈ (transversal P ε).powersetCard b, f I) =
        ∑ I ∈ (matchingSupport P).powersetCard b,
          (if I ⊆ transversal P ε then matchingSign ε else 0) • f I := by
      intro ε
      rw [Finset.smul_sum]
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext I
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.trans (transversal_subset_support P ε), h2⟩, h1⟩,
        fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_smul]
  rw [hrewrite]
  refine Finset.sum_eq_zero fun I hI => ?_
  have hIcard : I.card = b := (mem_powersetCard.mp hI).2
  obtain ⟨i₀, hm1, hm2⟩ := exists_missed_pair hP I (by omega)
  rw [sum_matchingSign_indicator_eq_zero_of_miss I i₀ hm1 hm2, zero_smul]

end Matchings

/-! ### Part 3: Bier's Ballot Basis on `Fin N` (Self-Contained Pure-Kernel Proof) -/

section BallotBasis

private lemma choose_le_choose_succ {N k : ℕ} (h : 2 * k + 1 ≤ N) :
    N.choose k ≤ N.choose (k + 1) := by
  have hmul : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
    have := Nat.choose_succ_right_eq N k
    linarith
  have hle : k + 1 ≤ N - k := by omega
  nlinarith

/-- A subset `I ⊆ Fin N` is **ballot** if every prefix `{0, ..., m - 1}` contains at most
    `⌊m / 2⌋` elements of `I`. -/
def IsBallot {N : ℕ} (I : Finset (Fin N)) : Prop :=
  ∀ m : ℕ, 2 * (I.filter (fun x : Fin N => x.1 < m)).card ≤ m

noncomputable instance instDecidableIsBallot {N : ℕ} (I : Finset (Fin N)) : Decidable (IsBallot I) :=
  Classical.propDecidable _

/-- All ballot `j`-subsets of `Fin N`. -/
noncomputable def ballotSets (N j : ℕ) : Finset (Finset (Fin N)) :=
  ((Finset.univ : Finset (Fin N)).powersetCard j).filter IsBallot

lemma ballotSets_empty_of_gt {N j : ℕ} (h : N < 2 * j) : ballotSets N j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro I hI
  simp only [ballotSets, mem_filter, mem_powersetCard] at hI
  have hN := hI.2 N
  have hall : I.filter (fun x : Fin N => x.1 < N) = I :=
    Finset.filter_true_of_mem fun x _ => x.2
  rw [hall, hI.1.2] at hN
  omega

lemma ballotSets_zero (N : ℕ) : ballotSets N 0 = {∅} := by
  ext I
  simp only [ballotSets, mem_filter, mem_powersetCard, Finset.card_eq_zero, mem_singleton]
  constructor
  · exact fun h => h.1.2
  · rintro rfl
    refine ⟨⟨Finset.empty_subset _, rfl⟩, fun m => by simp⟩

/-- Exact cardinality of `ballotSets N j` for `2 * j ≤ N`. -/
theorem card_ballotSets (N : ℕ) :
    ∀ j, 2 * j ≤ N →
      (ballotSets N j).card = if j = 0 then 1 else N.choose j - N.choose (j - 1) := by
  induction N with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [ballotSets_zero]
  | succ N ih =>
    intro j hj
    cases j with
    | zero => simp [ballotSets_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      let S_out := (ballotSets (N + 1) (j + 1)).filter (fun I => Fin.last N ∉ I)
      let S_in := (ballotSets (N + 1) (j + 1)).filter (fun I => Fin.last N ∈ I)
      have hsplit : (ballotSets (N + 1) (j + 1)).card = S_in.card + S_out.card :=
        (Finset.card_filter_add_card_filter_not (s := ballotSets (N + 1) (j + 1))
          (p := fun I => Fin.last N ∈ I)).symm
      have hfilter_lift : ∀ (I' : Finset (Fin N)) (m : ℕ), m ≤ N →
          ((I'.map Fin.castSuccEmb).filter (fun x : Fin (N + 1) => x.1 < m)).card =
          (I'.filter (fun x : Fin N => x.1 < m)).card := by
        intro I' m _
        refine Finset.card_bij (fun x hx => ⟨x.1, by
            obtain ⟨y, _, rfl⟩ := mem_map.mp (mem_filter.mp hx).1
            exact y.2⟩) ?_ ?_ ?_
        · intro x hx
          have hx1 := (mem_filter.mp hx).1
          have hx2 := (mem_filter.mp hx).2
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hx1
          exact mem_filter.mpr ⟨hy, hx2⟩
        · intro x₁ _ x₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro y hy
          refine ⟨Fin.castSuccEmb y, mem_filter.mpr ⟨mem_map.mpr ⟨y, (mem_filter.mp hy).1, rfl⟩,
            (mem_filter.mp hy).2⟩, Fin.ext rfl⟩
      have hcard_out : S_out.card = (ballotSets N (j + 1)).card := by
        symm
        refine Finset.card_bij (fun I' _ => I'.map Fin.castSuccEmb) ?_ ?_ ?_
        · intro I' hI'
          simp only [ballotSets, mem_filter, mem_powersetCard] at hI'
          simp only [S_out, ballotSets, mem_filter, mem_powersetCard]
          refine ⟨⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hI'.1.2]⟩, fun m => ?_⟩, ?_⟩
          · by_cases hm : m ≤ N
            · rw [hfilter_lift I' m hm]; exact hI'.2 m
            · calc 2 * ((I'.map Fin.castSuccEmb).filter (fun x : Fin (N + 1) => x.1 < m)).card
                  ≤ 2 * (I'.map Fin.castSuccEmb).card :=
                    Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
                _ = 2 * (j + 1) := by rw [Finset.card_map, hI'.1.2]
                _ ≤ m := by omega
          · intro hmem
            obtain ⟨y, _, hy⟩ := mem_map.mp hmem
            have := congrArg Fin.val hy
            simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
            omega
        · intro I₁ _ I₂ _ h
          exact Finset.map_injective Fin.castSuccEmb h
        · intro I hI
          simp only [S_out, ballotSets, mem_filter, mem_powersetCard] at hI
          let I' : Finset (Fin N) := Finset.univ.filter (fun y : Fin N => Fin.castSuccEmb y ∈ I)
          have hI_eq : I'.map Fin.castSuccEmb = I := by
            ext x
            simp only [I', mem_map, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              have hne : x ≠ Fin.last N := fun heq => hI.2 (heq ▸ hx)
              have hlt : x.1 < N := by
                have := x.2
                have : x.1 ≠ N := fun h => hne (Fin.ext h)
                omega
              have hcast : Fin.castSuccEmb ⟨x.1, hlt⟩ = x := Fin.ext rfl
              exact ⟨⟨x.1, hlt⟩, by rwa [hcast], hcast⟩
          refine ⟨I', ?_, hI_eq⟩
          simp only [ballotSets, mem_filter, mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, by rw [← Finset.card_map Fin.castSuccEmb, hI_eq, hI.1.1.2]⟩,
            fun m => ?_⟩
          by_cases hm : m ≤ N
          · rw [← hfilter_lift I' m hm, hI_eq]; exact hI.1.2 m
          · calc 2 * (I'.filter (fun x : Fin N => x.1 < m)).card
                ≤ 2 * I'.card := Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
              _ = 2 * (j + 1) := by rw [← Finset.card_map Fin.castSuccEmb, hI_eq, hI.1.1.2]
              _ ≤ m := by omega
      have hcard_in : S_in.card = (ballotSets N j).card := by
        symm
        refine Finset.card_bij (fun I' _ => insert (Fin.last N) (I'.map Fin.castSuccEmb)) ?_ ?_ ?_
        · intro I' hI'
          simp only [ballotSets, mem_filter, mem_powersetCard] at hI'
          have hnotmem : Fin.last N ∉ I'.map Fin.castSuccEmb := by
            intro hm; obtain ⟨y, _, hy⟩ := mem_map.mp hm
            have := congrArg Fin.val hy; simp at this; omega
          simp only [S_in, ballotSets, mem_filter, mem_powersetCard]
          refine ⟨⟨⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, hI'.1.2]⟩,
            fun m => ?_⟩, mem_insert_self _ _⟩
          by_cases hm : m ≤ N
          · have hflt : (insert (Fin.last N) (I'.map Fin.castSuccEmb)).filter
                (fun x : Fin (N + 1) => x.1 < m) =
                (I'.map Fin.castSuccEmb).filter (fun x : Fin (N + 1) => x.1 < m) := by
              rw [Finset.filter_insert]
              simp [show ¬ N < m by omega]
            rw [hflt, hfilter_lift I' m hm]
            exact hI'.2 m
          · calc 2 * ((insert (Fin.last N) (I'.map Fin.castSuccEmb)).filter
                  (fun x : Fin (N + 1) => x.1 < m)).card
                ≤ 2 * (insert (Fin.last N) (I'.map Fin.castSuccEmb)).card :=
                  Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
              _ = 2 * (j + 1) := by
                  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, hI'.1.2]
              _ ≤ m := by omega
        · intro I₁ _ I₂ _ h
          have hnot1 : Fin.last N ∉ I₁.map Fin.castSuccEmb := by
            intro hm; obtain ⟨y, _, hy⟩ := mem_map.mp hm
            have := congrArg Fin.val hy; simp at this; omega
          have hnot2 : Fin.last N ∉ I₂.map Fin.castSuccEmb := by
            intro hm; obtain ⟨y, _, hy⟩ := mem_map.mp hm
            have := congrArg Fin.val hy; simp at this; omega
          have heq : I₁.map Fin.castSuccEmb = I₂.map Fin.castSuccEmb := by
            have := congrArg (fun S => S.erase (Fin.last N)) h
            simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
          exact Finset.map_injective Fin.castSuccEmb heq
        · intro I hI
          simp only [S_in, ballotSets, mem_filter, mem_powersetCard] at hI
          let I' : Finset (Fin N) := Finset.univ.filter (fun y : Fin N => Fin.castSuccEmb y ∈ I)
          have hnotmem : Fin.last N ∉ I'.map Fin.castSuccEmb := by
            intro hm; obtain ⟨y, _, hy⟩ := mem_map.mp hm
            have := congrArg Fin.val hy; simp at this; omega
          have hI_eq : insert (Fin.last N) (I'.map Fin.castSuccEmb) = I := by
            ext x
            simp only [I', mem_insert, mem_map, mem_filter, mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact hI.2
              · exact hy
            · intro hx
              by_cases hlast : x = Fin.last N
              · exact Or.inl hlast
              · right
                have hlt : x.1 < N := by
                  have := x.2
                  have : x.1 ≠ N := fun h => hlast (Fin.ext h)
                  omega
                have hcast : Fin.castSuccEmb ⟨x.1, hlt⟩ = x := Fin.ext rfl
                exact ⟨⟨x.1, hlt⟩, by rwa [hcast], hcast⟩
          have hI'_card : I'.card = j := by
            have h1 := hI.1.1.2
            rw [← hI_eq, Finset.card_insert_of_notMem hnotmem, Finset.card_map] at h1
            omega
          refine ⟨I', ?_, hI_eq⟩
          simp only [ballotSets, mem_filter, mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, hI'_card⟩, fun m => ?_⟩
          by_cases hm : m ≤ N
          · rw [← hfilter_lift I' m hm]
            have hflt : (insert (Fin.last N) (I'.map Fin.castSuccEmb)).filter
                (fun x : Fin (N + 1) => x.1 < m) =
                (I'.map Fin.castSuccEmb).filter (fun x : Fin (N + 1) => x.1 < m) := by
              rw [Finset.filter_insert]
              simp [show ¬ N < m by omega]
            rw [← hflt, hI_eq]
            exact hI.1.2 m
          · calc 2 * (I'.filter (fun x : Fin N => x.1 < m)).card
                ≤ 2 * I'.card := Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
              _ = 2 * j := by rw [hI'_card]
              _ ≤ m := by omega
      rw [hsplit, hcard_in, hcard_out]
      have hih_in := ih j (by omega)
      by_cases h2j : 2 * (j + 1) ≤ N
      · have hih_out := ih (j + 1) h2j
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hih_out
        rw [hih_in, hih_out]
        cases j with
        | zero =>
          have hc1 : (N + 1).choose 1 = N + 1 := Nat.choose_one_right (N + 1)
          have hc2 : N.choose 1 = N := Nat.choose_one_right N
          have hc3 : (N + 1).choose 0 = 1 := Nat.choose_zero_right (N + 1)
          have hc4 : N.choose 0 = 1 := Nat.choose_zero_right N
          simp only [↓reduceIte, zero_add]
          omega
        | succ j' =>
          have hne' : j' + 1 ≠ 0 := Nat.succ_ne_zero j'
          simp only [hne', ↓reduceIte, Nat.add_sub_cancel]
          have hle1 : N.choose j' ≤ N.choose (j' + 1) := choose_le_choose_succ (by omega)
          have hle2 : N.choose (j' + 1) ≤ N.choose (j' + 2) := choose_le_choose_succ (by omega)
          have hc1 : (N + 1).choose (j' + 2) = N.choose (j' + 1) + N.choose (j' + 2) :=
            Nat.choose_succ_succ N (j' + 1)
          have hc2 : (N + 1).choose (j' + 1) = N.choose j' + N.choose (j' + 1) :=
            Nat.choose_succ_succ N j'
          change (N.choose (j' + 1) - N.choose j') + (N.choose (j' + 2) - N.choose (j' + 1)) =
            (N + 1).choose (j' + 2) - (N + 1).choose (j' + 1)
          omega
      · rw [ballotSets_empty_of_gt (N := N) (j := j + 1) (by omega), Finset.card_empty, add_zero, hih_in]
        have hsymm : N.choose (j + 1) = N.choose j := by
          have := Nat.choose_symm (n := N) (k := j) (by omega)
          have hsub : N - j = j + 1 := by omega
          rw [hsub] at this
          exact this
        cases j with
        | zero =>
          have hN1 : N = 1 := by omega
          subst hN1; simp
        | succ j' =>
          have hne' : j' + 1 ≠ 0 := Nat.succ_ne_zero j'
          simp only [hne', ↓reduceIte, Nat.add_sub_cancel]
          have hle1 : N.choose j' ≤ N.choose (j' + 1) := choose_le_choose_succ (by omega)
          have hc1 : (N + 1).choose (j' + 2) = N.choose (j' + 1) + N.choose (j' + 2) :=
            Nat.choose_succ_succ N (j' + 1)
          have hc2 : (N + 1).choose (j' + 1) = N.choose j' + N.choose (j' + 1) :=
            Nat.choose_succ_succ N j'
          change N.choose (j' + 1) - N.choose j' =
            (N + 1).choose (j' + 2) - (N + 1).choose (j' + 1)
          have hsymm' : N.choose (j' + 2) = N.choose (j' + 1) := hsymm
          omega

/-- Helper: `∑_{j=0}^{m} |ballotSets N j| = C(N, m)` whenever `2 * m ≤ N`. -/
theorem sum_card_ballotSets (N m : ℕ) (hm : 2 * m ≤ N) :
    (∑ j ∈ Finset.range (m + 1), (ballotSets N j).card) = N.choose m := by
  induction m with
  | zero => simp [ballotSets_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega), card_ballotSets N (m + 1) hm]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hle : N.choose m ≤ N.choose (m + 1) := choose_le_choose_succ (by omega)
    omega

/-- Total number of ballot sets of size `≤ min(a, N - a)` equals `C(N, a)`. -/
theorem card_ballotSets_le_min (N a : ℕ) (ha : a ≤ N) :
    ((Finset.univ : Finset (Finset (Fin N))).filter
      (fun I => IsBallot I ∧ I.card ≤ min a (N - a))).card = N.choose a := by
  let m := min a (N - a)
  have hm : 2 * m ≤ N := by omega
  have hbi :
      ((Finset.univ : Finset (Finset (Fin N))).filter
        (fun I => IsBallot I ∧ I.card ≤ m)).card =
      ∑ j ∈ Finset.range (m + 1), (ballotSets N j).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext I
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, ballotSets,
        mem_powersetCard]
      constructor
      · intro ⟨hB, hle⟩
        exact ⟨I.card, by omega, ⟨Finset.subset_univ _, rfl⟩, hB⟩
      · rintro ⟨j, hj, ⟨_, hIc⟩, hB⟩
        exact ⟨hB, by omega⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro I hIi hIj
      simp only [ballotSets, mem_filter, mem_powersetCard] at hIi hIj
      exact hij (hIi.1.2.symm.trans hIj.1.2)
  rw [hbi, sum_card_ballotSets N m hm]
  by_cases hle : a ≤ N - a
  · have : m = a := min_eq_left hle
    rw [this]
  · have : m = N - a := min_eq_right (by omega)
    rw [this, Nat.choose_symm ha]

/-- Every ballot `j`-subset `I` of `Fin N` admits a presented `j`-matching `P` whose right
    endpoints are exactly `I` and whose left endpoints are strictly smaller than their partners. -/
lemma exists_ballot_matching {N j : ℕ} (I : Finset (Fin N)) (hI : IsBallot I) (hcard : I.card = j) :
    ∃ P : Fin j → Fin N × Fin N,
      IsPresentedMatching P ∧
      (Finset.univ.image (fun s : Fin j => (P s).2) = I) ∧
      (∀ s : Fin j, ((P s).1 : ℕ) < ((P s).2 : ℕ)) := by
  let emb : Fin j ↪o Fin N := I.orderEmbOfFin hcard
  have hemb_img : Finset.univ.image emb = I := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩; exact Finset.orderEmbOfFin_mem I hcard s
    · intro hx
      have : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
  have hbelow : ∀ s : Fin j,
      s.1 + 1 ≤ ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1 ∧ y ∉ I)).card := by
    intro s
    have hlt_eq : I.filter (fun x : Fin N => x.1 < (emb s).1) =
        (Finset.univ.filter (fun t : Fin j => t < s)).image emb := by
      ext x
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · intro ⟨hxI, hxlt⟩
        have hxrange : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxI
        obtain ⟨t, rfl⟩ := hxrange
        exact ⟨t, emb.lt_iff_lt.mp (show emb t < emb s from hxlt), rfl⟩
      · rintro ⟨t, hts, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem I hcard t, emb.lt_iff_lt.mpr hts⟩
    have hlt_card : (I.filter (fun x : Fin N => x.1 < (emb s).1)).card = s.1 := by
      rw [hlt_eq, Finset.card_image_of_injective _ emb.injective]
      have hIio : Finset.univ.filter (fun t : Fin j => t < s) = Finset.Iio s := by
        ext t; simp
      rw [hIio, Fin.card_Iio]
    have hle_eq : I.filter (fun x : Fin N => x.1 < (emb s).1 + 1) =
        insert (emb s) (I.filter (fun x : Fin N => x.1 < (emb s).1)) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · intro ⟨hxI, hxle⟩
        by_cases hEq : x = emb s
        · exact Or.inl hEq
        · right
          have hne : x.1 ≠ (emb s).1 := fun h => hEq (Fin.ext h)
          exact ⟨hxI, by omega⟩
      · rintro (rfl | ⟨hxI, hxlt⟩)
        · exact ⟨Finset.orderEmbOfFin_mem I hcard s, by omega⟩
        · exact ⟨hxI, by omega⟩
    have hnotmem : emb s ∉ I.filter (fun x : Fin N => x.1 < (emb s).1) := by
      simp
    have hbal := hI ((emb s).1 + 1)
    rw [hle_eq, Finset.card_insert_of_notMem hnotmem, hlt_card] at hbal
    have hall_below : ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1)).card = (emb s).1 := by
      have hIio : (Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1) = Finset.Iio (emb s) := by
        ext y; simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
      rw [hIio, Fin.card_Iio]
    have hsplit :
        ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1 ∧ y ∈ I)).card +
        ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1 ∧ y ∉ I)).card =
        ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1)).card := by
      have h1 : (Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1 ∧ y ∈ I) =
          ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1)).filter (fun y => y ∈ I) := by
        ext y; simp [and_comm]
      have h2 : (Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1 ∧ y ∉ I) =
          ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1)).filter (fun y => y ∉ I) := by
        ext y; simp [and_comm]
      rw [h1, h2]
      exact Finset.card_filter_add_card_filter_not _
    have hI_below : ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb s).1 ∧ y ∈ I)).card = s.1 := by
      rw [← hlt_card]
      congr 1; ext y; simp [and_comm]
    rw [hall_below, hI_below] at hsplit
    omega
  -- Greedy choice of `t` distinct left endpoints `left i < emb i` outside `I`
  have hgreedy : ∀ t ≤ j, ∃ f : Fin t → Fin N,
      Function.Injective f ∧
      ∀ (i : Fin t) (hi : i.1 < j), (f i).1 < (emb ⟨i.1, hi⟩).1 ∧ f i ∉ I := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ t ih =>
      intro ht
      obtain ⟨f, hfinj, hfprop⟩ := ih (by omega)
      let avail := ((Finset.univ : Finset (Fin N)).filter
        (fun y => y.1 < (emb ⟨t, ht⟩).1 ∧ y ∉ I)) \ (Finset.univ.image f)
      have havail_pos : 0 < avail.card := by
        have h1 : t + 1 ≤ ((Finset.univ : Finset (Fin N)).filter
            (fun y => y.1 < (emb ⟨t, ht⟩).1 ∧ y ∉ I)).card := hbelow ⟨t, ht⟩
        have h2 : (Finset.univ.image f).card ≤ t := by
          calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
            _ = t := by simp
        have h3 : ((Finset.univ : Finset (Fin N)).filter (fun y => y.1 < (emb ⟨t, ht⟩).1 ∧ y ∉ I)).card -
            (Finset.univ.image f).card ≤ avail.card :=
          Finset.le_card_sdiff (Finset.univ.image f) _
        omega
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp havail_pos
      have hy₀_flt := (mem_sdiff.mp hy₀).1
      have hy₀_notimg := (mem_sdiff.mp hy₀).2
      have hy₀_lt : y₀.1 < (emb ⟨t, ht⟩).1 := (mem_filter.mp hy₀_flt).2.1
      have hy₀_notI : y₀ ∉ I := (mem_filter.mp hy₀_flt).2.2
      let f' : Fin (t + 1) → Fin N := fun i => if h : i.1 < t then f ⟨i.1, h⟩ else y₀
      refine ⟨f', ?_, ?_⟩
      · intro a b hab
        dsimp only [f'] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (Fin.mk.inj (hfinj hab))
        · exact absurd (mem_image.mpr ⟨⟨a.1, ha⟩, mem_univ _, hab⟩) hy₀_notimg
        · exact absurd (mem_image.mpr ⟨⟨b.1, hb⟩, mem_univ _, hab.symm⟩) hy₀_notimg
        · exact Fin.ext (by omega)
      · intro i hi
        dsimp only [f']
        split_ifs with hlt
        · exact hfprop ⟨i.1, hlt⟩ hi
        · have hi_lt : i.1 < t + 1 := i.2
          have hit : i.1 = t := by omega
          have heq : (⟨i.1, hi⟩ : Fin j) = ⟨t, ht⟩ := Fin.ext hit
          rw [heq]
          exact ⟨hy₀_lt, hy₀_notI⟩
  obtain ⟨left, hleft_inj, hleft_prop⟩ := hgreedy j le_rfl
  refine ⟨fun s => (left s, emb s), ?_, hemb_img, fun s => (hleft_prop s s.2).1⟩
  intro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact Prod.ext (hleft_inj h) rfl
  · exact absurd (h ▸ Finset.orderEmbOfFin_mem I hcard s₂) (hleft_prop s₁ s₁.2).2
  · exact absurd (h.symm ▸ Finset.orderEmbOfFin_mem I hcard s₁) (hleft_prop s₂ s₂.2).2
  · exact Prod.ext (emb.injective h) rfl

/-- The vector space `F^{C([N], a)}` of functions on `a`-subsets of `Fin N`. -/
abbrev SubsetSpace (N a : ℕ) (F : Type*) := {A : Finset (Fin N) // A.card = a} → F

/-- Index set of Bier's ballot basis for `SubsetSpace N a F`. -/
abbrev BallotIdx (N a : ℕ) := {I : Finset (Fin N) // IsBallot I ∧ I.card ≤ min a (N - a)}

/-- The ballot basis vector `<I>_a`: indicator of `I ⊆ A`. -/
def ballotVec {N a : ℕ} {F : Type*} [CommRing F] (I : BallotIdx N a) : SubsetSpace N a F :=
  fun A => if I.1 ⊆ A.1 then 1 else 0

/-- **Bier's Theorem (Linear Independence)**:
    Over every field `F`, the ballot vectors `{<I>_a : I ballot, |I| ≤ min(a, N - a)}` are
    linearly independent in `SubsetSpace N a F` (for all `0 ≤ a ≤ N`). -/
theorem ballotVec_linearIndependent {N a : ℕ} (ha : a ≤ N) (F : Type*) [Field F] :
    LinearIndependent F (ballotVec (N := N) (a := a) (F := F)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  -- Let `S` be the nonempty set of ballot indices `I` with `c I ≠ 0`.
  let S : Finset (BallotIdx N a) := Finset.univ.filter (fun I => c I ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨I, hI⟩ := not_forall.mp hne
    exact ⟨I, mem_filter.mpr ⟨mem_univ _, hI⟩⟩
  -- Pick `I₀ ∈ S` maximizing `I.1.card`, and minimizing `∑ x ∈ I.1, x.1` among max-card sets!
  have hsum_bound : ∀ K : Finset (Fin N), (∑ x ∈ K, x.1) ≤ N * N := by
    intro K
    calc ∑ x ∈ K, x.1 ≤ ∑ _x ∈ K, N := Finset.sum_le_sum fun x _ => le_of_lt x.2
      _ = K.card * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right N (by
          calc K.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ K
            _ = N := Fintype.card_fin N)
  let score : BallotIdx N a → ℕ := fun I =>
    I.1.card * (N * N + 1) + (N * N - ∑ x ∈ I.1, x.1)
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image S score hS_ne
  have hcI₀ : c I₀ ≠ 0 := by dsimp only [S] at hI₀_mem; exact (mem_filter.mp hI₀_mem).2
  let j := I₀.1.card
  have hj_le : j ≤ min a (N - a) := I₀.2.2
  -- Build a ballot matching `P` for `I₀` and pick `a - j` elements `R` outside `matchingSupport P`.
  obtain ⟨P, hP, hP_right, hP_lt⟩ := exists_ballot_matching I₀.1 I₀.2.1 rfl
  have hrem_card : a - j ≤ ((Finset.univ : Finset (Fin N)) \ matchingSupport P).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, matchingSupport_card hP]
    omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem_card
  have hR_disj : Disjoint R (matchingSupport P) :=
    Finset.disjoint_of_subset_left hR_sub disjoint_sdiff_self_left
  -- Define the test functional `Φ(f) = ∑_ε (-1)^{|ε|} f(transversal P ε ∪ R)`
  have hTR_card : ∀ ε : Fin j → Bool, (transversal P ε ∪ R).card = a := by
    intro ε
    have hd : Disjoint (transversal P ε) R :=
      Finset.disjoint_of_subset_left (transversal_subset_support P ε) hR_disj.symm
    rw [Finset.card_union_of_disjoint hd, transversal_card hP ε, hR_card]
    omega
  have hΦ_zero :
      (∑ ε : Fin j → Bool, (matchingSign ε : F) *
        (∑ I : BallotIdx N a, c I • ballotVec I) ⟨transversal P ε ∪ R, hTR_card ε⟩) = 0 := by
    rw [hc]
    simp
  -- Swap sums: `∑ I, c I * (∑ ε, matchingSign ε * [I.1 ⊆ transversal P ε ∪ R]) = 0`
  have hswap :
      (∑ I : BallotIdx N a, c I *
        (∑ ε : Fin j → Bool, if I.1 ⊆ transversal P ε ∪ R then (matchingSign ε : F) else 0)) = 0 := by
    have h1 : ∀ ε : Fin j → Bool,
        (matchingSign ε : F) *
          (∑ I : BallotIdx N a, c I • ballotVec I) ⟨transversal P ε ∪ R, hTR_card ε⟩ =
        ∑ I : BallotIdx N a, c I *
          (if I.1 ⊆ transversal P ε ∪ R then (matchingSign ε : F) else 0) := by
      intro ε
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ballotVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs <;> ring
    have h2 :
        (∑ I : BallotIdx N a, c I *
          (∑ ε : Fin j → Bool, if I.1 ⊆ transversal P ε ∪ R then (matchingSign ε : F) else 0)) =
        ∑ ε : Fin j → Bool, (matchingSign ε : F) *
          (∑ I : BallotIdx N a, c I • ballotVec I) ⟨transversal P ε ∪ R, hTR_card ε⟩ := by
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
    exact h2.trans hΦ_zero
  -- Every `I ≠ I₀` contributes `0`!
  have hother_zero : ∀ I : BallotIdx N a, I ≠ I₀ →
      c I * (∑ ε : Fin j → Bool, if I.1 ⊆ transversal P ε ∪ R then (matchingSign ε : F) else 0) = 0 := by
    intro I hIne
    by_cases hcI : c I = 0
    · rw [hcI, zero_mul]
    · have hI_mem : I ∈ S := by simp [S, hcI]
      have hsc_le : score I ≤ score I₀ := hI₀_max I hI_mem
      have hI_card_le : I.1.card ≤ j := by
        by_contra hgt
        push Not at hgt
        have h1 := hsum_bound I.1
        have h2 := hsum_bound I₀.1
        dsimp only [score] at hsc_le
        have hj_def : I₀.1.card = j := rfl
        rw [hj_def] at hsc_le
        have h3 : (j + 1) * (N * N + 1) ≤ I.1.card * (N * N + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h3
        omega
      have hiff : ∀ ε : Fin j → Bool, (I.1 ⊆ transversal P ε ∪ R) ↔ (I.1 \ R ⊆ transversal P ε) := by
        intro ε
        constructor
        · intro h x hx
          rcases mem_union.mp (h (mem_sdiff.mp hx).1) with hT | hR
          · exact hT
          · exact absurd hR (mem_sdiff.mp hx).2
        · intro h x hx
          by_cases hxR : x ∈ R
          · exact mem_union_right _ hxR
          · exact mem_union_left _ (h (mem_sdiff.mpr ⟨hx, hxR⟩))
      simp_rw [hiff]
      by_cases hlt : (I.1 \ R).card < j
      · obtain ⟨i₀, hm1, hm2⟩ := exists_missed_pair hP (I.1 \ R) hlt
        have hz := sum_matchingSign_indicator_eq_zero_of_miss (I.1 \ R) i₀ hm1 hm2
        have hzF : (∑ ε : Fin j → Bool,
            if I.1 \ R ⊆ transversal P ε then (matchingSign ε : F) else 0) = 0 := by
          have := congrArg (Int.cast (R := F)) hz
          simpa [Int.cast_sum] using this
        rw [hzF, mul_zero]
      · -- `|I.1 \ R| = j = |I.1|`, so `I.1 \ R = I.1` and `I.1.card = j`.
        have hI_card_eq : I.1.card = j := by
          have := Finset.card_le_card (Finset.sdiff_subset (s := I.1) (t := R))
          omega
        have hsdiff_eq : I.1 \ R = I.1 := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
        -- Since `score I ≤ score I₀` and `I.1.card = j`, we have `∑ x ∈ I₀.1, x.1 ≤ ∑ x ∈ I.1, x.1`.
        have hsum_ge : (∑ x ∈ I₀.1, x.1) ≤ ∑ x ∈ I.1, x.1 := by
          have h1 := hsum_bound I.1
          have h2 := hsum_bound I₀.1
          dsimp only [score] at hsc_le
          have hj_def : I₀.1.card = j := rfl
          rw [hI_card_eq, hj_def] at hsc_le
          omega
        -- Show no `ε` can satisfy `I.1 ⊆ transversal P ε`.
        have hno_ε : ∀ ε : Fin j → Bool, ¬ (I.1 \ R ⊆ transversal P ε) := by
          intro ε hsub
          rw [hsdiff_eq] at hsub
          have heq : I.1 = transversal P ε :=
            Finset.eq_of_subset_of_card_le hsub (by rw [transversal_card hP ε, hI_card_eq])
          have hε_ne : ε ≠ fun _ => true := by
            intro htrue
            apply hIne
            apply Subtype.ext
            rw [heq, htrue]
            exact hP_right
          obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hε_ne
          have hs₀_false : ε s₀ = false := by cases h : ε s₀ <;> simp_all
          -- Compare `∑ x ∈ transversal P ε, x.1 < ∑ x ∈ I₀.1, x.1`
          have hsum_lt : (∑ x ∈ transversal P ε, x.1) < ∑ x ∈ I₀.1, x.1 := by
            have hinj1 : Function.Injective (fun s : Fin j => if ε s then (P s).2 else (P s).1) := by
              intro a b hab
              exact congrArg Prod.fst (hP (a₁ := (a, ε a)) (a₂ := (b, ε b)) hab)
            have hinj2 : Function.Injective (fun s : Fin j => (P s).2) := by
              intro a b hab
              exact congrArg Prod.fst (hP (a₁ := (a, true)) (a₂ := (b, true)) hab)
            rw [transversal, Finset.sum_image (fun a _ b _ h => hinj1 h)]
            conv_rhs => rw [← hP_right]
            rw [Finset.sum_image (fun a _ b _ h => hinj2 h)]
            refine Finset.sum_lt_sum ?_ ⟨s₀, mem_univ _, ?_⟩
            · intro s _
              cases ε s
              · exact le_of_lt (hP_lt s)
              · exact le_rfl
            · simp [hs₀_false, hP_lt s₀]
          rw [← heq] at hsum_lt
          omega
        have hsum0 : (∑ ε : Fin j → Bool,
            if I.1 \ R ⊆ transversal P ε then (matchingSign ε : F) else 0) = 0 :=
          Finset.sum_eq_zero fun ε _ => by simp [hno_ε ε]
        rw [hsum0, mul_zero]
  -- Evaluate `I = I₀`: only `ε = fun _ => true` survives!
  rw [Finset.sum_eq_single I₀ (fun I _ hIne => hother_zero I hIne)
    (fun h => absurd (mem_univ I₀) h)] at hswap
  have hI₀_iff : ∀ ε : Fin j → Bool, (I₀.1 ⊆ transversal P ε ∪ R) ↔ ε = fun _ => true := by
    intro ε
    have hI₀_disj_R : Disjoint I₀.1 R := by
      have hI₀_sub : I₀.1 ⊆ matchingSupport P := by
        intro x hx
        rw [← hP_right] at hx
        obtain ⟨s, _, rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨(s, true), mem_univ _, rfl⟩
      exact Finset.disjoint_of_subset_left hI₀_sub hR_disj.symm
    constructor
    · intro hsub
      have hsubT : I₀.1 ⊆ transversal P ε := by
        intro x hx
        rcases mem_union.mp (hsub hx) with hT | hR
        · exact hT
        · exact absurd hR (Finset.disjoint_left.mp hI₀_disj_R hx)
      have heq : I₀.1 = transversal P ε :=
        Finset.eq_of_subset_of_card_le hsubT (by rw [transversal_card hP ε])
      by_contra hne_true
      obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hne_true
      have hs₀_false : ε s₀ = false := by cases h : ε s₀ <;> simp_all
      have hinj1 : Function.Injective (fun s : Fin j => if ε s then (P s).2 else (P s).1) := by
        intro a b hab
        exact congrArg Prod.fst (hP (a₁ := (a, ε a)) (a₂ := (b, ε b)) hab)
      have hinj2 : Function.Injective (fun s : Fin j => (P s).2) := by
        intro a b hab
        exact congrArg Prod.fst (hP (a₁ := (a, true)) (a₂ := (b, true)) hab)
      have hsum_lt : (∑ x ∈ transversal P ε, x.1) < ∑ x ∈ I₀.1, x.1 := by
        rw [transversal, Finset.sum_image (fun a _ b _ h => hinj1 h)]
        conv_rhs => rw [← hP_right]
        rw [Finset.sum_image (fun a _ b _ h => hinj2 h)]
        refine Finset.sum_lt_sum ?_ ⟨s₀, mem_univ _, ?_⟩
        · intro s _; cases ε s
          · exact le_of_lt (hP_lt s)
          · exact le_rfl
        · simp [hs₀_false, hP_lt s₀]
      rw [← heq] at hsum_lt
      exact lt_irrefl _ hsum_lt
    · rintro rfl
      have htr : transversal P (fun _ => true) = I₀.1 := by simpa [transversal] using hP_right
      rw [htr]; exact subset_union_left
  simp_rw [hI₀_iff] at hswap
  rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin j => true)] at hswap
  simp only [mem_univ, ↓reduceIte] at hswap
  have hsign_ne : (matchingSign (fun _ : Fin j => true) : F) ≠ 0 := by
    unfold matchingSign
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_ne_zero hcI₀ hsign_ne hswap

/-- **Bier's Ballot Basis** of `SubsetSpace N a F` for all `0 ≤ a ≤ N` over any field `F`. -/
noncomputable def ballotBasis (N a : ℕ) (ha : a ≤ N) (F : Type*) [Field F] :
    Module.Basis (BallotIdx N a) F (SubsetSpace N a F) := by
  haveI : Nonempty (BallotIdx N a) := ⟨⟨∅, fun m => by simp, by simp⟩⟩
  refine basisOfLinearIndependentOfCardEqFinrank (ballotVec_linearIndependent ha F) ?_
  rw [Module.finrank_fintype_fun_eq_card]
  have hcard1 : Fintype.card (BallotIdx N a) = N.choose a := by
    rw [Fintype.card_subtype]
    exact card_ballotSets_le_min N a ha
  have hcard2 : Fintype.card {A : Finset (Fin N) // A.card = a} = N.choose a := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ : Finset (Finset (Fin N))).filter (fun A => A.card = a) =
        (Finset.univ : Finset (Fin N)).powersetCard a := by
      ext A; simp [mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard1, hcard2]

end BallotBasis

/-! ### Part 4: Diagonal Action, Proposition 2.2, Lemma 2.3, and Lemma 2.4 -/

section KernelIdentities

variable {F : Type*} [Field F]

/-- Linear inclusion operator `E_{b, a} : SubsetSpace N a F →ₗ[F] SubsetSpace N b F`. -/
def incLin (N b a : ℕ) (F : Type*) [Field F] :
    SubsetSpace N a F →ₗ[F] SubsetSpace N b F where
  toFun f B := ∑ A ∈ B.1.powersetCard a,
    if hA : A.card = a then f ⟨A, hA⟩ else 0
  map_add' f g := by
    ext B; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
  map_smul' r f := by
    ext B; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp

/-- One-step linear inclusion operator `U_a : SubsetSpace N (a - 1) F →ₗ[F] SubsetSpace N a F`. -/
def upLin (N a : ℕ) (F : Type*) [Field F] :
    SubsetSpace N (a - 1) F →ₗ[F] SubsetSpace N a F :=
  if a = 0 then 0 else incLin N a (a - 1) F

/-- **Diagonal action of `incLin N b a` on Bier's ballot basis (Eq. 2.2)**:
    For `a ≤ b` and `a + b ≤ N`, every `I : BallotIdx N a` satisfies `|I| ≤ min b (N - b)`,
    and `incLin N b a (ballotVec I) = C(b - |I|, a - |I|) • ballotVec I'`. -/
theorem incLin_ballotVec {N a b : ℕ} (hab : a ≤ b) (haN : a + b ≤ N)
    (I : BallotIdx N a) :
    incLin N b a F (ballotVec I) =
      ((b - I.1.card).choose (a - I.1.card) : F) •
        ballotVec (a := b) ⟨I.1, I.2.1, by have := I.2.2; omega⟩ := by
  ext B
  simp only [incLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ballotVec]
  have hclean :
      (∑ A ∈ B.1.powersetCard a, if hA : A.card = a then
        (if I.1 ⊆ A then (1 : F) else 0) else 0) =
      ((B.1.powersetCard a).filter (fun A => I.1 ⊆ A)).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAc : A.card = a := (mem_powersetCard.mp hA).2
    simp [hAc]
  rw [hclean]
  by_cases hIB : I.1 ⊆ B.1
  · simp only [hIB, ↓reduceIte, mul_one]
    congr 1
    have hcard :
        ((B.1.powersetCard a).filter (fun A => I.1 ⊆ A)).card =
        ((B.1 \ I.1).powersetCard (a - I.1.card)).card := by
      refine Finset.card_bij (fun A _ => A \ I.1) ?_ ?_ ?_
      · intro A hA
        simp only [mem_filter, mem_powersetCard] at hA ⊢
        refine ⟨Finset.sdiff_subset_sdiff hA.1.1 (Subset.refl _), ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.2, hA.1.2]
      · intro A₁ hA₁ A₂ hA₂ heq
        simp only [mem_filter] at hA₁ hA₂
        rw [← Finset.sdiff_union_of_subset hA₁.2, heq, Finset.sdiff_union_of_subset hA₂.2]
      · intro D hD
        simp only [mem_powersetCard] at hD
        have hdisj : Disjoint D I.1 := Finset.disjoint_of_subset_left hD.1 disjoint_sdiff_self_left
        refine ⟨D ∪ I.1, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        simp only [mem_filter, mem_powersetCard]
        refine ⟨⟨Finset.union_subset (hD.1.trans sdiff_subset) hIB, ?_⟩, subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hD.2]
        have := I.2.2; omega
    rw [hcard, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hIB, B.2]
  · simp only [hIB, ↓reduceIte, mul_zero]
    have hempty : (B.1.powersetCard a).filter (fun A => I.1 ⊆ A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA hIA
      exact hIB (hIA.trans (mem_powersetCard.mp hA).1)
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Extension of `f : SubsetSpace N a F` to `Finset (Fin N) → F` by zero outside card `a`. -/
def extendZero {N a : ℕ} (f : SubsetSpace N a F) (A : Finset (Fin N)) : F :=
  if hA : A.card = a then f ⟨A, hA⟩ else 0

lemma incLin_eq_incOp {N b a : ℕ} (f : SubsetSpace N a F) (B : {S : Finset (Fin N) // S.card = b}) :
    incLin N b a F f B = incOp a (extendZero f) B.1 := by
  rfl

/-- **Proposition 2.2 (Ballot coordinate characterization of `L_a`)**:
    For `2a ≤ N` and `f : SubsetSpace N a F`, `InMatchingKernel a (extendZero f)` holds iff
    every top-degree ballot coordinate (`|I| = a`) of `f` in `ballotBasis N a` vanishes. -/
theorem inMatchingKernel_iff_ballot_top_zero {N a : ℕ} (h2a : 2 * a ≤ N)
    (f : SubsetSpace N a F) :
    InMatchingKernel a (extendZero f) ↔
      ∀ I : BallotIdx N a, I.1.card = a → (ballotBasis N a (by omega) F).repr f I = 0 := by
  have haN : a ≤ N := by omega
  let B := ballotBasis N a haN F
  have hf_exp : f = ∑ I : BallotIdx N a, B.repr f I • ballotVec I := by
    have h := (B.sum_repr f).symm
    simpa [B, ballotBasis] using h
  constructor
  · intro hker
    classical
    by_contra hne
    push Not at hne
    let S : Finset (BallotIdx N a) := Finset.univ.filter (fun I => I.1.card = a ∧ B.repr f I ≠ 0)
    have hS_ne : S.Nonempty := by
      obtain ⟨I, hIc, hIr⟩ := hne
      exact ⟨I, mem_filter.mpr ⟨mem_univ _, hIc, hIr⟩⟩
    -- Pick `I₀ ∈ S` minimizing `∑ x ∈ I.1, x.1`
    obtain ⟨I₀, hI₀_mem, hI₀_min⟩ :=
      Finset.exists_min_image S (fun I => ∑ x ∈ I.1, x.1) hS_ne
    have hI₀_card : I₀.1.card = a := (mem_filter.mp hI₀_mem).2.1
    have hI₀_ne : B.repr f I₀ ≠ 0 := (mem_filter.mp hI₀_mem).2.2
    obtain ⟨P, hP, hP_right, hP_lt⟩ := exists_ballot_matching I₀.1 I₀.2.1 hI₀_card
    have hdiff0 : matchingDiff P (extendZero f) = 0 := hker P hP
    -- Expand `f` in the ballot basis inside `matchingDiff P (extendZero f)`
    have hswap :
        (∑ I : BallotIdx N a, B.repr f I *
          (∑ ε : Fin a → Bool, if I.1 ⊆ transversal P ε then (matchingSign ε : F) else 0)) = 0 := by
      have h1 : ∀ ε : Fin a → Bool,
          (matchingSign ε : F) * extendZero f (transversal P ε) =
          ∑ I : BallotIdx N a, B.repr f I *
            (if I.1 ⊆ transversal P ε then (matchingSign ε : F) else 0) := by
        intro ε
        have htr : (transversal P ε).card = a := transversal_card hP ε
        simp only [extendZero, htr, ↓reduceDIte]
        conv_lhs => rw [hf_exp]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ballotVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
      have h2 :
          (∑ I : BallotIdx N a, B.repr f I *
            (∑ ε : Fin a → Bool, if I.1 ⊆ transversal P ε then (matchingSign ε : F) else 0)) =
          matchingDiff P (extendZero f) := by
        unfold matchingDiff
        simp only [zsmul_eq_mul]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => by rw [Finset.mul_sum]
      exact h2.trans hdiff0
    -- Every `I ≠ I₀` contributes `0`
    have hother : ∀ I : BallotIdx N a, I ≠ I₀ →
        B.repr f I *
          (∑ ε : Fin a → Bool, if I.1 ⊆ transversal P ε then (matchingSign ε : F) else 0) = 0 := by
      intro I hIne
      by_cases hlt : I.1.card < a
      · obtain ⟨i₀, hm1, hm2⟩ := exists_missed_pair hP I.1 hlt
        have hz := congrArg (Int.cast (R := F))
          (sum_matchingSign_indicator_eq_zero_of_miss I.1 i₀ hm1 hm2)
        have hzF : (∑ ε : Fin a → Bool,
            if I.1 ⊆ transversal P ε then (matchingSign ε : F) else 0) = 0 := by
          simpa [Int.cast_sum] using hz
        rw [hzF, mul_zero]
      · have hIc : I.1.card = a := by have := I.2.2; omega
        by_cases hIr : B.repr f I = 0
        · rw [hIr, zero_mul]
        · have hI_mem : I ∈ S := mem_filter.mpr ⟨mem_univ _, hIc, hIr⟩
          have hmin : (∑ x ∈ I₀.1, x.1) ≤ ∑ x ∈ I.1, x.1 := hI₀_min I hI_mem
          have hno : ∀ ε : Fin a → Bool, ¬ (I.1 ⊆ transversal P ε) := by
            intro ε hsub
            have heq : I.1 = transversal P ε :=
              Finset.eq_of_subset_of_card_le hsub (by rw [transversal_card hP ε, hIc])
            have hε_ne : ε ≠ fun _ => true := by
              intro ht; apply hIne; apply Subtype.ext; rw [heq, ht]; exact hP_right
            obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hε_ne
            have hs₀_f : ε s₀ = false := Bool.eq_false_iff.mpr hs₀
            have hinj1 : Function.Injective (fun s : Fin a => if ε s then (P s).2 else (P s).1) :=
              fun x y h => congrArg Prod.fst (hP (a₁ := (x, ε x)) (a₂ := (y, ε y)) h)
            have hinj2 : Function.Injective (fun s : Fin a => (P s).2) :=
              fun x y h => congrArg Prod.fst (hP (a₁ := (x, true)) (a₂ := (y, true)) h)
            have hsum_lt : (∑ x ∈ transversal P ε, x.1) < ∑ x ∈ I₀.1, x.1 := by
              rw [transversal, Finset.sum_image (fun x _ y _ h => hinj1 h)]
              conv_rhs => rw [← hP_right]
              rw [Finset.sum_image (fun x _ y _ h => hinj2 h)]
              refine Finset.sum_lt_sum (fun s _ => by cases ε s; exact le_of_lt (hP_lt s); exact le_rfl)
                ⟨s₀, mem_univ _, by rw [hs₀_f]; exact hP_lt s₀⟩
            rw [← heq] at hsum_lt; omega
          have hzF : (∑ ε : Fin a → Bool,
              if I.1 ⊆ transversal P ε then (matchingSign ε : F) else 0) = 0 :=
            Finset.sum_eq_zero fun ε _ => by simp [hno ε]
          rw [hzF, mul_zero]
    rw [Finset.sum_eq_single I₀ (fun I _ hIne => hother I hIne) (fun h => absurd (mem_univ I₀) h)] at hswap
    have hI₀_iff : ∀ ε : Fin a → Bool, (I₀.1 ⊆ transversal P ε) ↔ ε = fun _ => true := by
      intro ε
      constructor
      · intro hsub
        have heq : I₀.1 = transversal P ε :=
          Finset.eq_of_subset_of_card_le hsub (by rw [transversal_card hP ε, hI₀_card])
        by_contra hne_t
        obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hne_t
        have hs₀_f : ε s₀ = false := Bool.eq_false_iff.mpr hs₀
        have hinj1 : Function.Injective (fun s : Fin a => if ε s then (P s).2 else (P s).1) :=
          fun x y h => congrArg Prod.fst (hP (a₁ := (x, ε x)) (a₂ := (y, ε y)) h)
        have hinj2 : Function.Injective (fun s : Fin a => (P s).2) :=
          fun x y h => congrArg Prod.fst (hP (a₁ := (x, true)) (a₂ := (y, true)) h)
        have hsum_lt : (∑ x ∈ transversal P ε, x.1) < ∑ x ∈ I₀.1, x.1 := by
          rw [transversal, Finset.sum_image (fun x _ y _ h => hinj1 h)]
          conv_rhs => rw [← hP_right]
          rw [Finset.sum_image (fun x _ y _ h => hinj2 h)]
          refine Finset.sum_lt_sum (fun s _ => by cases ε s; exact le_of_lt (hP_lt s); exact le_rfl)
            ⟨s₀, mem_univ _, by rw [hs₀_f]; exact hP_lt s₀⟩
        rw [← heq] at hsum_lt; exact lt_irrefl _ hsum_lt
      · rintro rfl; rw [show transversal P (fun _ => true) = I₀.1 by simpa [transversal] using hP_right]
    simp_rw [hI₀_iff] at hswap
    rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin a => true)] at hswap
    simp only [mem_univ, ↓reduceIte] at hswap
    have hsign_ne : (matchingSign (fun _ : Fin a => true) : F) ≠ 0 := by
      unfold matchingSign
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact mul_ne_zero hI₀_ne hsign_ne hswap
  · -- Reverse: every ballot vector `I` with `|I| < a` is in `im E_{a, |I|}`!
    intro htop P hP
    have hf_low : f = ∑ I ∈ Finset.univ.filter (fun I : BallotIdx N a => I.1.card < a),
        B.repr f I • ballotVec I := by
      conv_lhs => rw [hf_exp]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hnot => ?_
      simp only [mem_filter, mem_univ, true_and, not_lt] at hnot
      have hIc : I.1.card = a := by have := I.2.2; omega
      rw [htop I hIc, zero_smul]
    -- Each `ballotVec I` with `|I| < a` is `incOp |I| (indicator I)` on card-`a` sets
    have hterm : ∀ I : BallotIdx N a, I.1.card < a →
        matchingDiff P (extendZero (ballotVec I : SubsetSpace N a F)) = 0 := by
      intro I hIlt
      let indI : Finset (Fin N) → F := fun S => if S = I.1 then 1 else 0
      have heq_op : ∀ ε : Fin a → Bool,
          extendZero (ballotVec I : SubsetSpace N a F) (transversal P ε) =
          incOp I.1.card indI (transversal P ε) := by
        intro ε
        have htr : (transversal P ε).card = a := transversal_card hP ε
        simp only [extendZero, htr, ↓reduceDIte, ballotVec, incOp, indI]
        rw [Finset.sum_ite_eq']
        simp [mem_powersetCard]
      have hmd : matchingDiff P (extendZero (ballotVec I : SubsetSpace N a F)) =
          matchingDiff P (incOp I.1.card indI) := by
        unfold matchingDiff
        refine Finset.sum_congr rfl fun ε _ => by rw [heq_op ε]
      rw [hmd]
      exact matchingDiff_incOp_eq_zero hIlt P hP indI
    -- By linearity of `matchingDiff`
    have hlin : matchingDiff P (extendZero f) =
        ∑ I ∈ Finset.univ.filter (fun I : BallotIdx N a => I.1.card < a),
          B.repr f I * matchingDiff P (extendZero (ballotVec I : SubsetSpace N a F)) := by
      unfold matchingDiff
      simp only [zsmul_eq_mul]
      have h1 : ∀ ε : Fin a → Bool,
          (matchingSign ε : F) * extendZero f (transversal P ε) =
          ∑ I ∈ Finset.univ.filter (fun I : BallotIdx N a => I.1.card < a),
            B.repr f I * ((matchingSign ε : F) *
              extendZero (ballotVec I : SubsetSpace N a F) (transversal P ε)) := by
        intro ε
        have htr : (transversal P ε).card = a := transversal_card hP ε
        simp only [extendZero, htr, ↓reduceDIte]
        conv_lhs => rw [hf_low]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => by rw [Finset.mul_sum]
    rw [hlin]
    refine Finset.sum_eq_zero fun I hI => ?_
    rw [hterm I (mem_filter.mp hI).2, mul_zero]

/-- **Lucas helper 1**: For prime `p` and `m ≥ 1`, `C(m * p - 1, p - 1) ≡ 1 (mod p)`. -/
private lemma natCast_eq_of_modEq {F : Type*} [Field F] {p a b : ℕ} [CharP F p]
    (h : a ≡ b [MOD p]) : (a : F) = (b : F) := by
  rw [CharP.cast_eq_mod F p a, CharP.cast_eq_mod F p b]
  exact congrArg Nat.cast h

lemma choose_mul_prime_sub_one_modEq {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    (m * p - 1).choose (p - 1) ≡ 1 [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m * p - 1) (k := p - 1)
  have hmod1 : (m * p - 1) % p = p - 1 := by
    have hmp : m * p - 1 = (m - 1) * p + (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      cases m with
      | zero => omega
      | succ m' => simp [Nat.succ_mul]; omega
    rw [hmp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := hp.pos; omega)]
  have hmod2 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by have := hp.pos; omega)
  have hdiv2 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by have := hp.pos; omega)
  rw [hmod1, hmod2, hdiv2, Nat.choose_self, Nat.choose_zero_right, one_mul] at h1
  exact h1

/-- **Lucas helper 2**: For prime `p` and any `d : ℕ`,
    `C(d + p - 1, p - 1) ≡ (if p ∣ d then 1 else 0) (mod p)`. -/
lemma choose_add_prime_sub_one_modEq {p : ℕ} (hp : Nat.Prime p) (d : ℕ) :
    (d + p - 1).choose (p - 1) ≡ (if p ∣ d then 1 else 0) [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := d + p - 1) (k := p - 1)
  have hmod2 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have hdiv2 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  rw [hmod2, hdiv2, Nat.choose_zero_right, mul_one] at h1
  by_cases hd : p ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hd
    have hmod1 : (p * m + p - 1) % p = p - 1 := by
      have hrew : p * m + p - 1 = p * m + (p - 1) := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, Nat.choose_self] at h1
    exact h1
  · simp only [hd, ↓reduceIte]
    have hrem_pos : 0 < d % p := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : d % p < p := Nat.mod_lt d hp.pos
    have hmod1 : (d + p - 1) % p = d % p - 1 := by
      have hdiv := Nat.div_add_mod d p
      have hrew : d + p - 1 = p * (d / p + 1) + (d % p - 1) := by
        have hmul : p * (d / p + 1) = p * (d / p) + p := by rw [Nat.mul_add, mul_one]
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hcz : (d % p - 1).choose (p - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hmod1, hcz] at h1
    exact h1

/-- **Lemma 2.3 (Part 1)**: In characteristic `p > 0` (`CharP F p`, `p` prime),
    for `j ≥ 1` and `2j - 1 ≤ N`:
    - if `j < p`, then `upLin N j F` is injective (`ker U_j = 0`);
    - if `p ≤ j`, then `ker (upLin N j F) = range (incLin N (j - 1) (j - p) F)`. -/
theorem ker_upLin_eq_range_incLin {N j p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hj : 1 ≤ j) (hN : 2 * j - 1 ≤ N) :
    (∀ f : SubsetSpace N (j - 1) F, upLin N j F f = 0 →
      (j < p → f = 0) ∧
      (p ≤ j → ∃ g : SubsetSpace N (j - p) F, f = incLin N (j - 1) (j - p) F g)) := by
  intro f hf
  have hj1N : j - 1 ≤ N := by omega
  have hjN : j ≤ N := by omega
  have hsum_le : (j - 1) + j ≤ N := by omega
  let Bsrc := ballotBasis N (j - 1) hj1N F
  let Btgt := ballotBasis N j hjN F
  have hf_exp : f = ∑ I : BallotIdx N (j - 1), Bsrc.repr f I • ballotVec I := by
    simpa [Bsrc, ballotBasis] using (Bsrc.sum_repr f).symm
  -- Apply `upLin N j F` to `hf_exp` using diagonal action `incLin_ballotVec`
  have hU_exp : upLin N j F f =
      ∑ I : BallotIdx N (j - 1),
        (Bsrc.repr f I * ((j - I.1.card : ℕ) : F)) •
          ballotVec (a := j) ⟨I.1, I.2.1, by have := I.2.2; omega⟩ := by
    have hne0 : j ≠ 0 := by omega
    rw [upLin, if_neg hne0]
    conv_lhs => rw [hf_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [LinearMap.map_smul, incLin_ballotVec (by omega) hsum_le I]
    have hch : (j - I.1.card).choose ((j - 1) - I.1.card) = j - I.1.card := by
      have hIle : I.1.card ≤ j - 1 := by have := I.2.2; omega
      have h1 : (j - I.1.card) - ((j - 1) - I.1.card) = 1 := by omega
      rw [← Nat.choose_symm (by omega), h1, Nat.choose_one_right]
    rw [hch, smul_smul]
  rw [hf] at hU_exp
  -- By linear independence of `ballotVec` at degree `j`, every coefficient `c_I * (j - |I|) = 0`!
  have hcoord : ∀ I : BallotIdx N (j - 1),
      Bsrc.repr f I * ((j - I.1.card : ℕ) : F) = 0 := by
    intro I
    let embed : BallotIdx N (j - 1) → BallotIdx N j :=
      fun K => ⟨K.1, K.2.1, by have := K.2.2; omega⟩
    have hembed_inj : Function.Injective embed := fun K₁ K₂ h =>
      Subtype.ext (congrArg (fun x => x.1) h)
    have hli : LinearIndependent F (fun K : BallotIdx N (j - 1) => ballotVec (F := F) (embed K)) :=
      (ballotVec_linearIndependent hjN F).comp embed hembed_inj
    have h0 : (∑ K : BallotIdx N (j - 1), (Bsrc.repr f K * ((j - K.1.card : ℕ) : F)) • ballotVec (F := F) (embed K)) = 0 := hU_exp.symm
    exact (Fintype.linearIndependent_iff.mp hli _ h0) I
  constructor
  · -- Case `j < p`: `1 ≤ j - |I| < p`, so `((j - |I|) : F) ≠ 0`, hence every `Bsrc.repr f I = 0`
    intro hjp
    rw [hf_exp]
    refine Finset.sum_eq_zero fun I _ => ?_
    have hIle : I.1.card ≤ j - 1 := by have := I.2.2; omega
    have hnotdvd : ¬ p ∣ (j - I.1.card) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hne : ((j - I.1.card : ℕ) : F) ≠ 0 := by
      rwa [Ne, CharP.cast_eq_zero_iff F p]
    have hc0 : Bsrc.repr f I = 0 := (mul_eq_zero.mp (hcoord I)).resolve_right hne
    rw [hc0, zero_smul]
  · -- Case `p ≤ j`: every surviving `I` has `p ∣ (j - |I|)`, so `|I| ≤ j - p`!
    intro hpj
    classical
    let filt := Finset.univ.filter (fun K : BallotIdx N (j - 1) => p ∣ (j - K.1.card))
    let liftIdx : {K : BallotIdx N (j - 1) // K ∈ filt} → BallotIdx N (j - p) := fun K =>
      ⟨K.1.1, K.1.2.1, by
        have hdvd : p ∣ (j - K.1.1.card) := (mem_filter.mp K.2).2
        have hIle : K.1.1.card ≤ j - 1 := by have := K.1.2.2; omega
        have hge : p ≤ j - K.1.1.card := Nat.le_of_dvd (by omega) hdvd
        omega⟩
    let g : SubsetSpace N (j - p) F :=
      ∑ K ∈ filt.attach, Bsrc.repr f K.1 • ballotVec (a := j - p) (liftIdx K)
    refine ⟨g, ?_⟩
    have hE_g : incLin N (j - 1) (j - p) F g =
        ∑ K ∈ filt.attach, Bsrc.repr f K.1 • ballotVec (F := F) (a := j - 1) K.1 := by
      dsimp only [g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [LinearMap.map_smul, incLin_ballotVec (by have := hp.pos; omega) (by have := hp.pos; omega) (liftIdx K)]
      have hdvd : p ∣ (j - K.1.1.card) := (mem_filter.mp K.2).2
      have hIle : K.1.1.card ≤ j - 1 := by have := K.1.2.2; omega
      obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 1 ≤ m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm; omega
      have hm' : j - K.1.1.card = m * p := by rw [hm, mul_comm]
      have hmp_ge : p ≤ m * p := Nat.le_mul_of_pos_left p hm_pos
      have hsub1 : (j - 1) - K.1.1.card = m * p - 1 := by omega
      have hsub2 : (j - p) - K.1.1.card = (m * p - 1) - (p - 1) := by have := hp.pos; omega
      have hch_symm : ((j - 1) - (liftIdx K).1.card).choose ((j - p) - (liftIdx K).1.card) =
          (m * p - 1).choose (p - 1) := by
        change ((j - 1) - K.1.1.card).choose ((j - p) - K.1.1.card) = _
        rw [hsub1, hsub2, ← Nat.choose_symm (Nat.sub_le_sub_right hmp_ge 1)]
      have hmod1 : (((m * p - 1).choose (p - 1) : ℕ) : F) = 1 := by
        have hmod := choose_mul_prime_sub_one_modEq hp hm_pos
        simpa using natCast_eq_of_modEq (F := F) hmod
      rw [hch_symm, hmod1, one_smul]
    have hattach : (∑ K ∈ filt.attach, Bsrc.repr f K.1 • ballotVec (F := F) (a := j - 1) K.1) =
        ∑ K ∈ filt, Bsrc.repr f K • ballotVec (F := F) (a := j - 1) K :=
      Finset.sum_attach filt (fun K => Bsrc.repr f K • ballotVec (F := F) (a := j - 1) K)
    rw [hE_g, hattach]
    conv_lhs => rw [hf_exp]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hnot => ?_
    simp only [filt, mem_filter, mem_univ, true_and] at hnot
    have hne : ((j - I.1.card : ℕ) : F) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff F p]
    have hc0 : Bsrc.repr f I = 0 := (mul_eq_zero.mp (hcoord I)).resolve_right hne
    rw [hc0, zero_smul]

/-- **Lemma 2.3 (Part 2)**: In characteristic `p > 0` (`CharP F p`, `p` prime),
    for `a ≥ 0` and `2a + p - 1 ≤ N`, `ker (incLin N (a + p - 1) a F) = range (upLin N a F)`. -/
theorem ker_incLin_char_eq_range_upLin {N a p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hN : 2 * a + p - 1 ≤ N) (f : SubsetSpace N a F)
    (hf : incLin N (a + p - 1) a F f = 0) :
    ∃ g : SubsetSpace N (a - 1) F, f = upLin N a F g := by
  have hp1 : 1 ≤ p := hp.one_le
  have haN : a ≤ N := by omega
  have hapN : a + p - 1 ≤ N := by omega
  have hsum_le : a + (a + p - 1) ≤ N := by omega
  let Bsrc := ballotBasis N a haN F
  have hf_exp : f = ∑ I : BallotIdx N a, Bsrc.repr f I • ballotVec I := by
    simpa [Bsrc, ballotBasis] using (Bsrc.sum_repr f).symm
  -- Apply `incLin N (a + p - 1) a F` to `hf_exp`
  have hE_exp : incLin N (a + p - 1) a F f =
      ∑ I : BallotIdx N a,
        (Bsrc.repr f I * (((a - I.1.card + p - 1).choose (p - 1) : ℕ) : F)) •
          ballotVec (a := a + p - 1) ⟨I.1, I.2.1, by have := I.2.2; omega⟩ := by
    conv_lhs => rw [hf_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [LinearMap.map_smul, incLin_ballotVec (by omega) hsum_le I]
    have hIle : I.1.card ≤ a := by have := I.2.2; omega
    have hch : ((a + p - 1) - I.1.card).choose (a - I.1.card) =
        (a - I.1.card + p - 1).choose (p - 1) := by
      have h1 : (a + p - 1) - I.1.card = a - I.1.card + p - 1 := by omega
      have h2 : (a - I.1.card + p - 1) - (p - 1) = a - I.1.card := by omega
      have h3 : (a - I.1.card + p - 1).choose (p - 1) = (a - I.1.card + p - 1).choose (a - I.1.card) := by
        rw [← Nat.choose_symm (by omega), h2]
      rw [h1, h3]
    rw [hch, smul_smul]
  rw [hf] at hE_exp
  -- By linear independence at degree `a + p - 1`, every coordinate with `p ∣ (a - |I|)` vanishes!
  have hcoord : ∀ I : BallotIdx N a, p ∣ (a - I.1.card) → Bsrc.repr f I = 0 := by
    intro I hdvd
    let embed : BallotIdx N a → BallotIdx N (a + p - 1) :=
      fun K => ⟨K.1, K.2.1, by have := K.2.2; omega⟩
    have hembed_inj : Function.Injective embed := fun K₁ K₂ h =>
      Subtype.ext (congrArg (fun x => x.1) h)
    have hli : LinearIndependent F (fun K : BallotIdx N a => ballotVec (F := F) (embed K)) :=
      (ballotVec_linearIndependent hapN F).comp embed hembed_inj
    have h0 : (∑ K : BallotIdx N a, (Bsrc.repr f K * (((a - K.1.card + p - 1).choose (p - 1) : ℕ) : F)) • ballotVec (F := F) (embed K)) = 0 := hE_exp.symm
    have hz := (Fintype.linearIndependent_iff.mp hli _ h0) I
    have hmod := choose_add_prime_sub_one_modEq hp (a - I.1.card)
    simp only [hdvd, ↓reduceIte] at hmod
    have hcast1 : (((a - I.1.card + p - 1).choose (p - 1) : ℕ) : F) = 1 := by
      simpa using natCast_eq_of_modEq (F := F) hmod
    rw [hcast1, mul_one] at hz
    exact hz
  -- Case `a = 0`: `p ∣ 0` forces `f = 0 = upLin N 0 F 0`
  cases a with
  | zero =>
    refine ⟨0, ?_⟩
    rw [upLin, if_pos rfl, LinearMap.zero_apply, hf_exp]
    refine Finset.sum_eq_zero fun I _ => ?_
    have hIc0 : I.1.card = 0 := by have := I.2.2; omega
    rw [hcoord I (by rw [hIc0]; exact dvd_zero p), zero_smul]
  | succ a' =>
    classical
    -- Every surviving `I` has `¬ p ∣ (a' + 1 - |I|)`, so `|I| ≤ a'` and `((a' + 1 - |I|) : F) ≠ 0`!
    let filt := Finset.univ.filter (fun K : BallotIdx N (a' + 1) => ¬ p ∣ (a' + 1 - K.1.card))
    let liftIdx : {K : BallotIdx N (a' + 1) // K ∈ filt} → BallotIdx N a' := fun K =>
      ⟨K.1.1, K.1.2.1, by
        have hndvd : ¬ p ∣ (a' + 1 - K.1.1.card) := (mem_filter.mp K.2).2
        have hIle : K.1.1.card ≤ a' + 1 := by have := K.1.2.2; omega
        have hne : K.1.1.card ≠ a' + 1 := fun h => hndvd (by rw [h, Nat.sub_self]; exact dvd_zero p)
        omega⟩
    let g : SubsetSpace N a' F :=
      ∑ K ∈ filt.attach,
        (Bsrc.repr f K.1 * ((a' + 1 - K.1.1.card : ℕ) : F)⁻¹) •
          ballotVec (a := a') (liftIdx K)
    refine ⟨g, ?_⟩
    have hU_g : upLin N (a' + 1) F g =
        ∑ K ∈ filt.attach, Bsrc.repr f K.1 • ballotVec (F := F) (a := a' + 1) K.1 := by
      rw [upLin, if_neg (Nat.succ_ne_zero a')]
      change incLin N (a' + 1) a' F g = _
      dsimp only [g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [LinearMap.map_smul, incLin_ballotVec (by omega) (by omega) (liftIdx K)]
      have hndvd : ¬ p ∣ (a' + 1 - K.1.1.card) := (mem_filter.mp K.2).2
      have hIle : K.1.1.card ≤ a' := by
        have h1 : K.1.1.card ≤ a' + 1 := by have := K.1.2.2; omega
        have h2 : K.1.1.card ≠ a' + 1 := fun h => hndvd (by rw [h, Nat.sub_self]; exact dvd_zero p)
        omega
      have hch : ((a' + 1) - (liftIdx K).1.card).choose (a' - (liftIdx K).1.card) =
          a' + 1 - K.1.1.card := by
        change (a' + 1 - K.1.1.card).choose (a' - K.1.1.card) = a' + 1 - K.1.1.card
        have h1 : (a' + 1 - K.1.1.card) - (a' - K.1.1.card) = 1 := by omega
        rw [← Nat.choose_symm (by omega), h1, Nat.choose_one_right]
      have hne0 : ((a' + 1 - K.1.1.card : ℕ) : F) ≠ 0 := by
        rwa [Ne, CharP.cast_eq_zero_iff F p]
      rw [hch, smul_smul, mul_assoc, inv_mul_cancel₀ hne0, mul_one]
    have hattach : (∑ K ∈ filt.attach, Bsrc.repr f K.1 • ballotVec (F := F) (a := a' + 1) K.1) =
        ∑ K ∈ filt, Bsrc.repr f K • ballotVec (F := F) (a := a' + 1) K :=
      Finset.sum_attach filt (fun K => Bsrc.repr f K • ballotVec (F := F) (a := a' + 1) K)
    rw [hU_g, hattach]
    conv_lhs => rw [hf_exp]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hnot => ?_
    simp only [filt, mem_filter, mem_univ, true_and, not_not] at hnot
    rw [hcoord I hnot, zero_smul]

end KernelIdentities

end FiniteFieldFermat.InclusionBallot
