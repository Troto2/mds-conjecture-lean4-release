import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import FiniteFieldFermat.BallMDSConjecture
import FiniteFieldFermat.MDSDualAndBallLemma

/-!
# `FiniteFieldFermat.BallDeBeuleMDS`: Ball–De Beule (2012) Extension-Field `k ≤ 2p - 2` MDS Conjecture Theorem

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Formalizes the extension-field MDS conjecture theorem of Simeon Ball and Jan De Beule
(*"On sets of vectors of a finite vector space in which every subset of basis size is a basis II"*,
Designs, Codes and Cryptography 65 (2012), 5–14) via a **sign-free, Segre-product-free** proof
built directly on our canonical weight `ballWeight` (`Φ_U`) and `ball_simplex_zero_sum` from
`FiniteFieldFermat.BallMDSConjecture`:

1. **Part 1 — Linear Column-Expansion for `detH`**:
   - `detH_eq_zero_of_mem`: `a ∈ H → detH G H hH a = 0` (repeated column).
   - `exists_col_expansion_on_basis`: for any `k`-subset `T ⊆ ι` of an MDS generator matrix `G`,
     every column `G · v` is a `K`-linear combination of `{G · a | a ∈ T}`.
   - `detH_eq_sum_of_col_expansion`: multilinearity of `detH` in its last column, yielding
     `detH G H hH v = ∑ u ∈ V, α u * detH G H hH u` whenever `L ⊆ H` and `L ∪ V` is a `k`-subset.

2. **Part 2 — Sign-Free Ball–De Beule Identities (Lemmas 3.1 & 4.1 Without Segre Products)**:
   - `ball_de_beule_base_sum`: for `A, L, Ω` pairwise disjoint with `|A| = k - p`, `|L| = k - 1`,
     `|Ω| = p - 2` and `U = A ∪ L ∪ Ω`, double-counting `ball_simplex_zero_sum` on `H ⊇ A` yields
       `∑ B ∈ L.powersetCard (k - p), ballWeight G U (A ∪ (L \ B)) = 0`.
   - `ball_de_beule_alternating_sum`: by a 5-line difference induction on `r ≤ k - p` (canceling
     terms containing both `x_r` and `y_r` on the identical ambient set `U`), proves
       `∑ B ∈ L.powersetCard (m - r), ∑ τ ∈ (range r).powerset, (-1)^|τ| * Φ_U(H(B, τ)) = 0`
     with **zero** Segre products and **zero** permutation signs.

3. **Part 3 — Basis-Expansion Elimination & Main Theorems**:
   - `ball_de_beule_elim`: for `r = m = k - p`, inducting on `s ≤ m` via `detH_eq_sum_of_col_expansion`
     multiplies the numerator by `∏_{i < s} detH(H_τ, y_i)`. At `s = m`, every `τ ≠ ∅` vanishes and
     the unique `τ = ∅` term is nonzero, yielding a contradiction whenever `k ≤ 2p - 2` and
     `3k - p - 3 ≤ q + 2`.
   - **Main Theorems**:
     - `ball_de_beule_mds_conjecture`: for **every non-prime finite field `𝔽_q`** (`q = p^h`, `h ≥ 2`)
       and **every `2 ≤ k ≤ 2p - 2`**, every `[n, k]_q` MDS code satisfies `n ≤ q + 1`!
     - `ball_de_beule_mds_conjecture_dual`: by MDS duality (`dualCode_isMDS`), for **every non-prime
       finite field `𝔽_q`** (`q = p^h`, `h ≥ 2`) and **every `q + 4 - 2p ≤ k ≤ q - 1`**, every
       `[n, k]_q` MDS code satisfies `n ≤ q + 1`!
     - `mds_conjecture_prime_square_complete_when_small` / `ball_de_beule_mds_conjecture_fq9`:
       as an immediate corollary over `𝔽_9` (`p = 3, q = 9`), settles `k ∈ {2, 3, 4, 7, 8}` directly!
-/

noncomputable section

namespace FiniteFieldFermat.BallDeBeuleMDS

open Matrix
open PermSlices.WeightedFermatBounds
open FiniteFieldFermat
open FiniteFieldFermat.MDSDualAndBallLemma
open FiniteFieldFermat.BallMDSConjecture

/-! ### Part 1: Multilinearity & Basis Expansion for `detH` -/

section DetHLinearAlgebra

variable {K ι : Type*} [Field K] [LinearOrder ι]

/-- If `a ∈ H`, then `detH G H hH a = 0` because column `a` appears twice. -/
lemma detH_eq_zero_of_mem {k : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) ι K)
    (H : Finset ι) (hH : H.card = k - 1) (a : ι) (ha : a ∈ H) :
    detH G H hH a = 0 := by
  have hmem : a ∈ Set.range (H.orderEmbOfFin hH) := by
    rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨j₀, hj₀⟩ := hmem
  let i₁ : Fin k := ⟨j₀.1, by omega⟩
  let i₂ : Fin k := ⟨k - 1, by omega⟩
  have hne : i₁ ≠ i₂ := fun h => by
    have := congr_arg Fin.val h; simp [i₁, i₂] at this; omega
  change (Matrix.of fun i j => G i (colsH H hH a j)).det = 0
  refine Matrix.det_zero_of_column_eq hne fun i => ?_
  simp only [Matrix.of_apply, colsH, i₁, i₂]
  have hlt1 : j₀.1 < k - 1 := j₀.2
  have hlt2 : ¬ k - 1 < k - 1 := Nat.lt_irrefl _
  simp only [hlt1, hlt2, ↓reduceDIte]
  rw [show (⟨j₀.1, hlt1⟩ : Fin (k - 1)) = j₀ from Fin.ext rfl, hj₀]

/-- `detH` is linear in the last column: if `G · v = ∑ a ∈ S, α a * G · a`, then
    `detH G H hH v = ∑ a ∈ S, α a * detH G H hH a`. -/
lemma detH_eq_sum_of_col_expansion {k : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) ι K)
    (H : Finset ι) (hH : H.card = k - 1) (v : ι) (S : Finset ι) (α : ι → K)
    (hexp : ∀ i : Fin k, G i v = ∑ a ∈ S, α a * G i a) :
    detH G H hH v = ∑ a ∈ S, α a * detH G H hH a := by
  let last : Fin k := ⟨k - 1, by omega⟩
  let M₀ : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => G i (colsH H hH v j)
  have hupdate : ∀ w : ι, (Matrix.of fun i j => G i (colsH H hH w j)) =
      M₀.updateCol last (fun i => G i w) := by
    intro w
    ext i j
    by_cases hj : j = last
    · subst hj
      simp [M₀, Matrix.updateCol_self, colsH, last]
    · have hlt : j.1 < k - 1 := by
        have := j.2
        have : j.1 ≠ k - 1 := fun h => hj (Fin.ext h)
        omega
      simp [M₀, Matrix.updateCol_ne hj, colsH, hlt]
  have hlin : ∀ (T : Finset ι) (u : Fin k → K),
      (∀ i, u i = ∑ a ∈ T, α a * G i a) →
      (M₀.updateCol last u).det = ∑ a ∈ T, α a * detH G H hH a := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro u hu
      have hu0 : u = 0 := funext fun i => by simpa using hu i
      rw [hu0, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_column_eq_zero last (fun i => by simp [Matrix.updateCol_self])
    | @insert a₀ T ha₀ ih =>
      intro u hu
      let u' : Fin k → K := fun i => ∑ a ∈ T, α a * G i a
      have hu_eq : u = (α a₀ • fun i => G i a₀) + u' := by
        ext i; simp [hu i, u', Finset.sum_insert ha₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hu_eq, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, ← hupdate a₀,
        ih u' (fun _ => rfl), Finset.sum_insert ha₀]
      rfl
  change (Matrix.of fun i j => G i (colsH H hH v j)).det = _
  rw [hupdate v]
  exact hlin S (fun i => G i v) hexp

/-- For an MDS generator matrix `G` and any `k`-subset `T ⊆ ι`, every column `G · v` is a
    `K`-linear combination of `{G · a | a ∈ T}`. -/
lemma exists_col_expansion_on_k_subset {k : ℕ} (G : Matrix (Fin k) ι K)
    (hG : ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0)
    (T : Finset ι) (hT : T.card = k) (v : ι) :
    ∃ α : ι → K, ∀ i : Fin k, G i v = ∑ a ∈ T, α a * G i a := by
  let f : Fin k → ι := fun j => (T.orderEmbOfFin hT) j
  let M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => G i (f j)
  have hd_ne : M.det ≠ 0 := hG f (T.orderEmbOfFin hT).injective
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hd_ne
  let c : Fin k → K := M⁻¹ *ᵥ (fun i => G i v)
  let α : ι → K := fun a =>
    if ha : a ∈ T then
      c ((T.orderIsoOfFin hT).symm ⟨a, ha⟩)
    else 0
  refine ⟨α, fun i => ?_⟩
  have hmul : (M *ᵥ c) i = G i v := by
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  rw [← hmul]
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, f]
  -- Biject `j : Fin k` with `a ∈ T` via `T.orderEmbOfFin hT`
  refine Finset.sum_bij (fun (j : Fin k) _ => (T.orderEmbOfFin hT) j)
    (fun j _ => Finset.orderEmbOfFin_mem T hT j)
    (fun j₁ _ j₂ _ h => (T.orderEmbOfFin hT).injective h)
    (fun a ha => by
      refine ⟨(T.orderIsoOfFin hT).symm ⟨a, ha⟩, Finset.mem_univ _, ?_⟩
      have := (T.orderIsoOfFin hT).apply_symm_apply ⟨a, ha⟩
      exact congr_arg Subtype.val this)
    (fun j _ => ?_)
  have hmem : (T.orderEmbOfFin hT) j ∈ T := Finset.orderEmbOfFin_mem T hT j
  have hsymm : (T.orderIsoOfFin hT).symm ⟨(T.orderEmbOfFin hT) j, hmem⟩ = j := by
    apply (T.orderIsoOfFin hT).injective
    simp only [OrderIso.apply_symm_apply]
    rfl
  simp only [α, hmem, ↓reduceDIte, hsymm, mul_comm]

end DetHLinearAlgebra

/-! ### Part 2: Sign-Free Ball–De Beule Identities (Lemmas 3.1 & 4.1 Without Segre Products) -/

section SignFreeIdentities

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [LinearOrder ι]

/-- **Sign-Free Ball–De Beule Lemma 3.1 (Base Case `r = 0`)**:
    For an MDS generator matrix `G` of a `[q + 2, k]_q` code (`p + 1 ≤ k ≤ q - 1`, `p = ringChar K`),
    and pairwise disjoint `A, L, Ω ⊆ ι` with `|A| = k - p`, `|L| = k - 1`, `|Ω| = p - 2`,
    letting `U = A ∪ L ∪ Ω` (size `2k - 3`):
      `∑ B ∈ L.powersetCard (k - p), ballWeight G U (A ∪ (L \ B)) = 0`. -/
lemma ball_de_beule_base_sum {k : ℕ} (G : Matrix (Fin k) ι K)
    (hG : ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (hkp : ringChar K + 1 ≤ k) (hkq : k ≤ Fintype.card K - 1)
    (A L Ω : Finset ι)
    (hAL : Disjoint A L) (hAΩ : Disjoint A Ω) (hLΩ : Disjoint L Ω)
    (hA : A.card = k - ringChar K) (hL : L.card = k - 1) (hΩ : Ω.card = ringChar K - 2) :
    (∑ B ∈ L.powersetCard (k - ringChar K), ballWeight G (A ∪ L ∪ Ω) (A ∪ (L \ B))) = 0 := by
  let p : ℕ := ringChar K
  have hp_prime : Nat.Prime p := (finite_field_char_prime_and_card K).1
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hk3 : 3 ≤ k := by omega
  let m : ℕ := k - p
  let U : Finset ι := A ∪ L ∪ Ω
  have hU_card : U.card = k + (k - 3) := by
    have h1 : Disjoint (A ∪ L) Ω := Finset.disjoint_union_left.mpr ⟨hAΩ, hLΩ⟩
    rw [show U = A ∪ L ∪ Ω from rfl, Finset.card_union_of_disjoint h1,
      Finset.card_union_of_disjoint hAL, hA, hL, hΩ]
    omega
  let Φ : Finset ι → K := ballWeight G U
  let Hset : ℕ → Finset (Finset ι) := fun j =>
    (U.powersetCard (k - 1)).filter (fun H => A ⊆ H ∧ (H ∩ L).card = j)
  let S : ℕ → K := fun j => ∑ H ∈ Hset j, Φ H
  -- Step 1: `S 0 = 0` because `|U \ (A ∪ L)| = |Ω| = p - 2 < p - 1 = |H \ A|`
  have hS0 : S 0 = 0 := by
    have hempty : Hset 0 = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro H hH ⟨hAH, hHL0⟩
      have hHU : H ⊆ U := (Finset.mem_powersetCard.mp hH).1
      have hHcard : H.card = k - 1 := (Finset.mem_powersetCard.mp hH).2
      have hsubΩ : H \ A ⊆ Ω := by
        intro a ha
        have haH : a ∈ H := (Finset.mem_sdiff.mp ha).1
        have haA : a ∉ A := (Finset.mem_sdiff.mp ha).2
        have haU : a ∈ A ∪ L ∪ Ω := hHU haH
        have haL : a ∉ L := fun hL_mem => by
          have hpos : 0 < (H ∩ L).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haH, hL_mem⟩⟩
          omega
        rcases Finset.mem_union.mp haU with haAL | haΩ
        · rcases Finset.mem_union.mp haAL with haA' | haL'
          · exact absurd haA' haA
          · exact absurd haL' haL
        · exact haΩ
      have hle := Finset.card_le_card hsubΩ
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAH, hHcard, hA, hΩ] at hle
      omega
    change ∑ H ∈ Hset 0, Φ H = 0
    rw [hempty, Finset.sum_empty]
  -- Step 2: Double-counting recurrence `(j + 1) * S (j + 1) + (p - 1 - j) * S j = 0` for `j ≤ p - 2`
  have hrec : ∀ j ≤ p - 2, ((j + 1 : ℕ) : K) * S (j + 1) + ((p - 1 - j : ℕ) : K) * S j = 0 := by
    intro j hj
    let Ej : Finset (Finset ι) := (U.powersetCard (k - 2)).filter (fun E => A ⊆ E ∧ (E ∩ L).card = j)
    have hsum0 : (∑ E ∈ Ej, ∑ z ∈ U \ E, Φ (insert z E)) = 0 := by
      refine Finset.sum_eq_zero fun E hE => ?_
      have hEpc := (Finset.mem_filter.mp hE).1
      exact ball_simplex_zero_sum G hk3 hG (by omega) (k - 3) (by omega) (by omega)
        U E hU_card (Finset.mem_powersetCard.mp hEpc).1 (Finset.mem_powersetCard.mp hEpc).2
    have hsplit : ∀ E ∈ Ej,
        (∑ z ∈ U \ E, Φ (insert z E)) =
        (∑ z ∈ (U \ E).filter (fun z => z ∈ L), Φ (insert z E)) +
        (∑ z ∈ (U \ E).filter (fun z => z ∉ L), Φ (insert z E)) := fun E _ =>
      (Finset.sum_filter_add_sum_filter_not (U \ E) (fun z => z ∈ L) _).symm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at hsum0
    -- Part 1: `z ∈ L` gives `(j + 1) * S (j + 1)`
    have hpart1 : (∑ E ∈ Ej, ∑ z ∈ (U \ E).filter (fun z => z ∈ L), Φ (insert z E)) =
        ((j + 1 : ℕ) : K) * S (j + 1) := by
      have hpair1 : (∑ E ∈ Ej, ∑ z ∈ (U \ E).filter (fun z => z ∈ L), Φ (insert z E)) =
          ∑ H ∈ Hset (j + 1), ∑ z ∈ H ∩ L, Φ H := by
        rw [Finset.sum_sigma' Ej (fun E => (U \ E).filter (fun z => z ∈ L)) (fun E z => Φ (insert z E)),
          Finset.sum_sigma' (Hset (j + 1)) (fun H => H ∩ L) (fun H _ => Φ H)]
        refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨E, z⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.mem_sdiff, Ej, Hset] at hp ⊢
          rcases hp with ⟨⟨⟨hEU, hEcard⟩, hAE, hEL⟩, ⟨⟨hzU, hzE⟩, hzL⟩⟩
          have hHU : insert z E ⊆ U := Finset.insert_subset_iff.mpr ⟨hzU, hEU⟩
          have hHcard : (insert z E).card = k - 1 := by
            rw [Finset.card_insert_of_notMem hzE, hEcard]; omega
          have hAH : A ⊆ insert z E := hAE.trans (Finset.subset_insert z E)
          have hHL : ((insert z E) ∩ L).card = j + 1 := by
            have : (insert z E) ∩ L = insert z (E ∩ L) := by
              ext a; by_cases ha : a = z <;> simp [ha, hzL]
            rw [this, Finset.card_insert_of_notMem (fun h => hzE (Finset.mem_inter.mp h).1), hEL]
          exact ⟨⟨⟨hHU, hHcard⟩, hAH, hHL⟩, Finset.mem_inter.mpr ⟨Finset.mem_insert_self z E, hzL⟩⟩
        · rintro ⟨E₁, z₁⟩ hp₁ ⟨E₂, z₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hins, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_sdiff, Ej] at hp₁ hp₂
          have hEeq : E₁ = E₂ := by
            rw [← Finset.erase_insert hp₁.2.1.2, hins, Finset.erase_insert hp₂.2.1.2]
          subst hEeq; rfl
        · rintro ⟨H, z⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.mem_inter, Hset] at hq
          rcases hq with ⟨⟨⟨hHU, hHcard⟩, hAH, hHL⟩, ⟨hzH, hzL⟩⟩
          refine ⟨⟨H.erase z, z⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.mem_sdiff, Ej]
            have hEU : H.erase z ⊆ U := (Finset.erase_subset z H).trans hHU
            have hEcard : (H.erase z).card = k - 2 := by
              rw [Finset.card_erase_of_mem hzH, hHcard]; omega
            have hAE : A ⊆ H.erase z := fun a ha =>
              Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hAL ha (h ▸ hzL), hAH ha⟩
            have hEL : ((H.erase z) ∩ L).card = j := by
              have : (H.erase z) ∩ L = (H ∩ L).erase z := by
                ext a; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
              rw [this, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hzH, hzL⟩), hHL]; omega
            exact ⟨⟨⟨hEU, hEcard⟩, hAE, hEL⟩, ⟨⟨hHU hzH, Finset.notMem_erase z H⟩, hzL⟩⟩
          · simp [Finset.insert_erase hzH]
      rw [hpair1]
      simp only [Finset.sum_const, nsmul_eq_mul, S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [(Finset.mem_filter.mp hH).2.2]
    -- Part 2: `z ∉ L` gives `(p - 1 - j) * S j`
    have hpart2 : (∑ E ∈ Ej, ∑ z ∈ (U \ E).filter (fun z => z ∉ L), Φ (insert z E)) =
        ((p - 1 - j : ℕ) : K) * S j := by
      have hpair2 : (∑ E ∈ Ej, ∑ z ∈ (U \ E).filter (fun z => z ∉ L), Φ (insert z E)) =
          ∑ H ∈ Hset j, ∑ z ∈ (H \ A) \ L, Φ H := by
        rw [Finset.sum_sigma' Ej (fun E => (U \ E).filter (fun z => z ∉ L)) (fun E z => Φ (insert z E)),
          Finset.sum_sigma' (Hset j) (fun H => (H \ A) \ L) (fun H _ => Φ H)]
        refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨E, z⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.mem_sdiff, Ej, Hset] at hp ⊢
          rcases hp with ⟨⟨⟨hEU, hEcard⟩, hAE, hEL⟩, ⟨⟨hzU, hzE⟩, hzL⟩⟩
          have hHU : insert z E ⊆ U := Finset.insert_subset_iff.mpr ⟨hzU, hEU⟩
          have hHcard : (insert z E).card = k - 1 := by
            rw [Finset.card_insert_of_notMem hzE, hEcard]; omega
          have hAH : A ⊆ insert z E := hAE.trans (Finset.subset_insert z E)
          have hHL : ((insert z E) ∩ L).card = j := by
            have : (insert z E) ∩ L = E ∩ L := by
              ext a; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | haE, haL⟩
                · exact absurd haL hzL
                · exact ⟨haE, haL⟩
              · rintro ⟨haE, haL⟩; exact ⟨Or.inr haE, haL⟩
            rw [this, hEL]
          exact ⟨⟨⟨hHU, hHcard⟩, hAH, hHL⟩, ⟨⟨Finset.mem_insert_self z E, fun hzA => hzE (hAE hzA)⟩, hzL⟩⟩
        · rintro ⟨E₁, z₁⟩ hp₁ ⟨E₂, z₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hins, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_sdiff, Ej] at hp₁ hp₂
          have hEeq : E₁ = E₂ := by
            rw [← Finset.erase_insert hp₁.2.1.2, hins, Finset.erase_insert hp₂.2.1.2]
          subst hEeq; rfl
        · rintro ⟨H, z⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.mem_sdiff, Hset] at hq
          rcases hq with ⟨⟨⟨hHU, hHcard⟩, hAH, hHL⟩, ⟨⟨hzH, hzA⟩, hzL⟩⟩
          refine ⟨⟨H.erase z, z⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.mem_sdiff, Ej]
            have hEU : H.erase z ⊆ U := (Finset.erase_subset z H).trans hHU
            have hEcard : (H.erase z).card = k - 2 := by
              rw [Finset.card_erase_of_mem hzH, hHcard]; omega
            have hAE : A ⊆ H.erase z := fun a ha =>
              Finset.mem_erase.mpr ⟨fun h => hzA (h ▸ ha), hAH ha⟩
            have hEL : ((H.erase z) ∩ L).card = j := by
              have : (H.erase z) ∩ L = H ∩ L := by
                ext a; simp only [Finset.mem_inter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, haH⟩, haL⟩; exact ⟨haH, haL⟩
                · rintro ⟨haH, haL⟩; exact ⟨⟨fun h => hzL (h ▸ haL), haH⟩, haL⟩
              rw [this, hHL]
            exact ⟨⟨⟨hEU, hEcard⟩, hAE, hEL⟩, ⟨⟨hHU hzH, Finset.notMem_erase z H⟩, hzL⟩⟩
          · simp [Finset.insert_erase hzH]
      rw [hpair2]
      simp only [Finset.sum_const, nsmul_eq_mul, S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H hH => ?_
      have hHcard : H.card = k - 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
      have hAH : A ⊆ H := (Finset.mem_filter.mp hH).2.1
      have hHL : (H ∩ L).card = j := (Finset.mem_filter.mp hH).2.2
      have hHAL_inter : (H \ A) ∩ L = H ∩ L := by
        ext a; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨haH, _⟩, haL⟩; exact ⟨haH, haL⟩
        · rintro ⟨haH, haL⟩; exact ⟨⟨haH, fun haA => Finset.disjoint_left.mp hAL haA haL⟩, haL⟩
      have hcard_diff : ((H \ A) \ L).card = p - 1 - j := by
        rw [Finset.card_sdiff, Finset.inter_comm, hHAL_inter, hHL,
          Finset.card_sdiff, Finset.inter_eq_left.mpr hAH, hHcard, hA]
        omega
      rw [hcard_diff]
    rw [hpart1, hpart2] at hsum0
    exact hsum0
  -- Step 3: Induction gives `S (p - 1) = 0`
  have hS_zero : ∀ j ≤ p - 1, S j = 0 := by
    intro j
    induction j with
    | zero => intro _; exact hS0
    | succ j ih =>
      intro hj
      have hr := hrec j (by omega)
      rw [ih (by omega), mul_zero, add_zero] at hr
      have hcoeff_ne : ((j + 1 : ℕ) : K) ≠ 0 := by
        intro h0
        have hdvd : p ∣ j + 1 := (ringChar.spec K (j + 1)).mp h0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (mul_eq_zero.mp hr).resolve_left hcoeff_ne
  -- Step 4: Biject `B ∈ L.powersetCard m` with `H ∈ Hset (p - 1)` via `B ↦ A ∪ (L \ B)`
  have hbij : (∑ B ∈ L.powersetCard m, Φ (A ∪ (L \ B))) = S (p - 1) := by
    refine Finset.sum_bij (fun B _ => A ∪ (L \ B)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro B hB
      have hBL : B ⊆ L := (Finset.mem_powersetCard.mp hB).1
      have hBcard : B.card = m := (Finset.mem_powersetCard.mp hB).2
      have hdisj : Disjoint A (L \ B) :=
        Finset.disjoint_of_subset_right Finset.sdiff_subset hAL
      simp only [Hset, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, Finset.subset_union_left, ?_⟩
      · intro a ha
        rcases Finset.mem_union.mp ha with haA | haLB
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ haA)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp haLB).1)
      · rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hBL,
          hA, hL, hBcard]
        omega
      · have hinter : (A ∪ (L \ B)) ∩ L = L \ B := by
          ext a; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨haA | ⟨haL, haB⟩, haL'⟩
            · exact absurd haL' (Finset.disjoint_left.mp hAL haA)
            · exact ⟨haL, haB⟩
          · rintro ⟨haL, haB⟩; exact ⟨Or.inr ⟨haL, haB⟩, haL⟩
        rw [hinter, Finset.card_sdiff, Finset.inter_eq_left.mpr hBL, hL, hBcard]; omega
    · intro B₁ hB₁ B₂ hB₂ heq
      have hB₁L : B₁ ⊆ L := (Finset.mem_powersetCard.mp hB₁).1
      have hB₂L : B₂ ⊆ L := (Finset.mem_powersetCard.mp hB₂).1
      have hLB : L \ B₁ = L \ B₂ := by
        ext a
        have ha_iff : a ∈ A ∪ (L \ B₁) ↔ a ∈ A ∪ (L \ B₂) := by rw [heq]
        simp only [Finset.mem_union, Finset.mem_sdiff] at ha_iff ⊢
        constructor
        · rintro ⟨haL, haB₁⟩
          rcases ha_iff.mp (Or.inr ⟨haL, haB₁⟩) with haA | h
          · exact absurd haL (Finset.disjoint_left.mp hAL haA)
          · exact h
        · rintro ⟨haL, haB₂⟩
          rcases ha_iff.mpr (Or.inr ⟨haL, haB₂⟩) with haA | h
          · exact absurd haL (Finset.disjoint_left.mp hAL haA)
          · exact h
      ext a
      constructor
      · intro ha; by_contra ha₂
        have : a ∈ L \ B₂ := Finset.mem_sdiff.mpr ⟨hB₁L ha, ha₂⟩
        rw [← hLB] at this; exact (Finset.mem_sdiff.mp this).2 ha
      · intro ha; by_contra ha₁
        have : a ∈ L \ B₁ := Finset.mem_sdiff.mpr ⟨hB₂L ha, ha₁⟩
        rw [hLB] at this; exact (Finset.mem_sdiff.mp this).2 ha
    · intro H hH
      simp only [Hset, Finset.mem_filter, Finset.mem_powersetCard] at hH
      rcases hH with ⟨⟨hHU, hHcard⟩, hAH, hHL⟩
      refine ⟨L \ H, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff, hHL, hL]; omega
      · have hsub : A ∪ (L \ (L \ H)) ⊆ H := by
          intro a ha
          rcases Finset.mem_union.mp ha with haA | haL
          · exact hAH haA
          · simp only [Finset.mem_sdiff] at haL; by_contra haH; exact haL.2 ⟨haL.1, haH⟩
        have hdisj : Disjoint A (L \ (L \ H)) :=
          Finset.disjoint_of_subset_right Finset.sdiff_subset hAL
        have hLLH : L \ (L \ H) = H ∩ L := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hcard_eq : (A ∪ (L \ (L \ H))).card = H.card := by
          rw [Finset.card_union_of_disjoint hdisj, hLLH, hA, hHL, hHcard]; omega
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [hbij]
  exact hS_zero (p - 1) le_rfl

/-- **Sign-Free Ball–De Beule Lemma 4.1 (Alternating `X / Y` Induction)**:
    For every `r ≤ k - p`, pairwise disjoint `A, L, Ω, X_r, Y_r ⊆ ι` where
    `X_r = (range r).image x`, `Y_r = (range r).image y` (`x, y` injective on `range r`),
    `|A| = (k - p) - r`, `|L| = (k - 1) - r`, `|Ω| = p - 2`, letting
    `U = A ∪ L ∪ Ω ∪ X_r ∪ Y_r`:
      `∑ B ∈ L.powersetCard ((k - p) - r), ∑ τ ∈ (range r).powerset,
          (-1)^|τ| * ballWeight G U (A ∪ (L \ B) ∪ ((range r \ τ).image x) ∪ (τ.image y)) = 0`. -/
lemma ball_de_beule_alternating_sum {k : ℕ} (G : Matrix (Fin k) ι K)
    (hG : ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (hkp : ringChar K + 1 ≤ k) (hkq : k ≤ Fintype.card K - 1)
    (x y : ℕ → ι) (r : ℕ) (hr : r ≤ k - ringChar K) :
    ∀ (A L Ω : Finset ι),
      let X := (Finset.range r).image x
      let Y := (Finset.range r).image y
      Set.InjOn x (Finset.range r : Set ℕ) →
      Set.InjOn y (Finset.range r : Set ℕ) →
      Disjoint A L → Disjoint A Ω → Disjoint A X → Disjoint A Y →
      Disjoint L Ω → Disjoint L X → Disjoint L Y →
      Disjoint Ω X → Disjoint Ω Y → Disjoint X Y →
      A.card = k - ringChar K - r → L.card = k - 1 - r → Ω.card = ringChar K - 2 →
      (∑ B ∈ L.powersetCard (k - ringChar K - r),
        ∑ τ ∈ (Finset.range r).powerset,
          (-1 : K) ^ τ.card *
            ballWeight G (A ∪ L ∪ Ω ∪ X ∪ Y)
              (A ∪ (L \ B) ∪ ((Finset.range r \ τ).image x) ∪ (τ.image y))) = 0 := by
  induction r with
  | zero =>
    intro A L Ω X₀ Y₀ _ _ hAL hAΩ _ _ hLΩ _ _ _ _ _ hA hL hΩ
    dsimp only [X₀, Y₀]
    simp only [Finset.range_zero, Finset.image_empty, Finset.union_empty, Finset.powerset_empty,
      Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.empty_sdiff, Nat.sub_zero]
    exact ball_de_beule_base_sum G hG hN hkp hkq A L Ω hAL hAΩ hLΩ hA hL hΩ
  | succ r ih =>
    intro A L Ω X_s Y_s hx_inj hy_inj hAL hAΩ hAXs hAYs hLΩ hLXs hLYs hΩXs hΩYs hXsYs
      hA hL hΩ
    let X : Finset ι := (Finset.range r).image x
    let Y : Finset ι := (Finset.range r).image y
    let xr : ι := x r
    let yr : ι := y r
    have hXs_eq : X_s = insert xr X := by
      simp only [X_s, X, xr, Finset.range_add_one, Finset.image_insert]
    have hYs_eq : Y_s = insert yr Y := by
      simp only [Y_s, Y, yr, Finset.range_add_one, Finset.image_insert]
    have hxr_mem : xr ∈ X_s := hXs_eq ▸ Finset.mem_insert_self _ _
    have hyr_mem : yr ∈ Y_s := hYs_eq ▸ Finset.mem_insert_self _ _
    have hX_sub : X ⊆ X_s := hXs_eq ▸ Finset.subset_insert _ _
    have hY_sub : Y ⊆ Y_s := hYs_eq ▸ Finset.subset_insert _ _
    have hxr_not_X : xr ∉ X := by
      intro h
      obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp h
      have hj_lt : j < r := Finset.mem_range.mp hj
      have := hx_inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hjx
      omega
    have hyr_not_Y : yr ∉ Y := by
      intro h
      obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp h
      have hj_lt : j < r := Finset.mem_range.mp hj
      have := hy_inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hjy
      omega
    have hxr_ne_yr : xr ≠ yr := fun h =>
      Finset.disjoint_left.mp hXsYs hxr_mem (h ▸ hyr_mem)
    have hxr_not_A : xr ∉ A := fun h => Finset.disjoint_left.mp hAXs h hxr_mem
    have hyr_not_A : yr ∉ A := fun h => Finset.disjoint_left.mp hAYs h hyr_mem
    have hxr_not_L : xr ∉ L := fun h => Finset.disjoint_left.mp hLXs h hxr_mem
    have hyr_not_L : yr ∉ L := fun h => Finset.disjoint_left.mp hLYs h hyr_mem
    have hxr_not_Ω : xr ∉ Ω := fun h => Finset.disjoint_left.mp hΩXs h hxr_mem
    have hyr_not_Ω : yr ∉ Ω := fun h => Finset.disjoint_left.mp hΩYs h hyr_mem
    have hxr_not_Y : xr ∉ Y := fun h => Finset.disjoint_left.mp hXsYs hxr_mem (hY_sub h)
    have hyr_not_X : yr ∉ X := fun h => Finset.disjoint_left.mp hXsYs (hX_sub h) hyr_mem
    have hx_inj' : Set.InjOn x (Finset.range r : Set ℕ) :=
      hx_inj.mono (Finset.range_mono (Nat.le_succ r))
    have hy_inj' : Set.InjOn y (Finset.range r : Set ℕ) :=
      hy_inj.mono (Finset.range_mono (Nat.le_succ r))
    -- Ambient set `U` is IDENTICAL for both applications of `ih`!
    let U : Finset ι := A ∪ L ∪ Ω ∪ X_s ∪ Y_s
    have hU1 : insert xr A ∪ insert yr L ∪ Ω ∪ X ∪ Y = U := by
      dsimp only [U]
      rw [hXs_eq, hYs_eq]
      ext a; simp only [Finset.mem_union, Finset.mem_insert, or_assoc, or_left_comm]
    have hU2 : insert yr A ∪ insert xr L ∪ Ω ∪ X ∪ Y = U := by
      dsimp only [U]
      rw [hXs_eq, hYs_eq]
      ext a; simp only [Finset.mem_union, Finset.mem_insert, or_assoc, or_left_comm]
    have hp2 : 2 ≤ ringChar K := (finite_field_char_prime_and_card K).1.two_le
    let m' : ℕ := k - ringChar K - r
    have hm'_pos : 1 ≤ m' := by omega
    have hm'_sub : m' - 1 = k - ringChar K - (r + 1) := by omega
    -- Application 1 of `ih` to `(insert xr A, insert yr L, Ω)`
    have h1 := ih (by omega) (insert xr A) (insert yr L) Ω hx_inj' hy_inj'
      (Finset.disjoint_insert_left.mpr ⟨by simp [hxr_ne_yr, hxr_not_L],
        Finset.disjoint_insert_right.mpr ⟨hyr_not_A, hAL⟩⟩)
      (Finset.disjoint_insert_left.mpr ⟨hxr_not_Ω, hAΩ⟩)
      (Finset.disjoint_insert_left.mpr ⟨hxr_not_X, Finset.disjoint_of_subset_right hX_sub hAXs⟩)
      (Finset.disjoint_insert_left.mpr ⟨hxr_not_Y, Finset.disjoint_of_subset_right hY_sub hAYs⟩)
      (Finset.disjoint_insert_left.mpr ⟨hyr_not_Ω, hLΩ⟩)
      (Finset.disjoint_insert_left.mpr ⟨hyr_not_X, Finset.disjoint_of_subset_right hX_sub hLXs⟩)
      (Finset.disjoint_insert_left.mpr ⟨hyr_not_Y, Finset.disjoint_of_subset_right hY_sub hLYs⟩)
      (Finset.disjoint_of_subset_right hX_sub hΩXs)
      (Finset.disjoint_of_subset_right hY_sub hΩYs)
      (Disjoint.mono hX_sub hY_sub hXsYs)
      (by rw [Finset.card_insert_of_notMem hxr_not_A, hA]; omega)
      (by rw [Finset.card_insert_of_notMem hyr_not_L, hL]; omega)
      hΩ
    -- Application 2 of `ih` to `(insert yr A, insert xr L, Ω)`
    have h2 := ih (by omega) (insert yr A) (insert xr L) Ω hx_inj' hy_inj'
      (Finset.disjoint_insert_left.mpr ⟨by simp [hxr_ne_yr.symm, hyr_not_L],
        Finset.disjoint_insert_right.mpr ⟨hxr_not_A, hAL⟩⟩)
      (Finset.disjoint_insert_left.mpr ⟨hyr_not_Ω, hAΩ⟩)
      (Finset.disjoint_insert_left.mpr ⟨hyr_not_X, Finset.disjoint_of_subset_right hX_sub hAXs⟩)
      (Finset.disjoint_insert_left.mpr ⟨hyr_not_Y, Finset.disjoint_of_subset_right hY_sub hAYs⟩)
      (Finset.disjoint_insert_left.mpr ⟨hxr_not_Ω, hLΩ⟩)
      (Finset.disjoint_insert_left.mpr ⟨hxr_not_X, Finset.disjoint_of_subset_right hX_sub hLXs⟩)
      (Finset.disjoint_insert_left.mpr ⟨hxr_not_Y, Finset.disjoint_of_subset_right hY_sub hLYs⟩)
      (Finset.disjoint_of_subset_right hX_sub hΩXs)
      (Finset.disjoint_of_subset_right hY_sub hΩYs)
      (Disjoint.mono hX_sub hY_sub hXsYs)
      (by rw [Finset.card_insert_of_notMem hyr_not_A, hA]; omega)
      (by rw [Finset.card_insert_of_notMem hxr_not_L, hL]; omega)
      hΩ
    rw [show A ∪ L ∪ Ω ∪ X_s ∪ Y_s = U from rfl]
    change _ = 0 at h1 h2
    rw [hU1] at h1
    rw [hU2] at h2
    -- Helper: split `(insert w L).powersetCard m'` into `B ⊆ L` (`|B| = m'`) and `insert w B'` (`|B'| = m' - 1`)
    have hsplit_pc : ∀ (w : ι) (hwL : w ∉ L) (f : Finset ι → K),
        (∑ B ∈ (insert w L).powersetCard m', f B) =
        (∑ B ∈ L.powersetCard m', f B) +
        (∑ B' ∈ L.powersetCard (m' - 1), f (insert w B')) := by
      intro w hwL f
      have hm'_eq : m' = (m' - 1) + 1 := by omega
      conv_lhs => rw [hm'_eq, Finset.powersetCard_succ_insert hwL]
      rw [Finset.sum_union, Finset.sum_image, add_comm]
      · rw [show (m' - 1).succ = m' from hm'_eq.symm, add_comm]
      · intro B₁ hB₁ B₂ hB₂ heq
        have hw1 : w ∉ B₁ := fun h => hwL ((Finset.mem_powersetCard.mp hB₁).1 h)
        have hw2 : w ∉ B₂ := fun h => hwL ((Finset.mem_powersetCard.mp hB₂).1 h)
        rw [← Finset.erase_insert hw1, heq, Finset.erase_insert hw2]
      · rw [Finset.disjoint_left]
        intro B hB hBimg
        obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hBimg
        exact hwL ((Finset.mem_powersetCard.mp hB).1 (Finset.mem_insert_self w B'))
    -- Split `h1` and `h2`
    rw [hsplit_pc yr hyr_not_L] at h1
    rw [hsplit_pc xr hxr_not_L] at h2
    -- The first sums in `h1` and `h2` are IDENTICAL!
    have hfirst_eq :
        (∑ B ∈ L.powersetCard m', ∑ τ ∈ (Finset.range r).powerset,
          (-1 : K) ^ τ.card * ballWeight G U
            (insert xr A ∪ (insert yr L \ B) ∪ (Finset.range r \ τ).image x ∪ τ.image y)) =
        (∑ B ∈ L.powersetCard m', ∑ τ ∈ (Finset.range r).powerset,
          (-1 : K) ^ τ.card * ballWeight G U
            (insert yr A ∪ (insert xr L \ B) ∪ (Finset.range r \ τ).image x ∪ τ.image y)) := by
      refine Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun τ _ => ?_
      have hBL : B ⊆ L := (Finset.mem_powersetCard.mp hB).1
      have hxrB : xr ∉ B := fun h => hxr_not_L (hBL h)
      have hyrB : yr ∉ B := fun h => hyr_not_L (hBL h)
      have hset : insert xr A ∪ (insert yr L \ B) = insert yr A ∪ (insert xr L \ B) := by
        ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro ((rfl | haA) | ⟨rfl | haL, haB⟩)
          · exact Or.inr ⟨Or.inl rfl, hxrB⟩
          · exact Or.inl (Or.inr haA)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨Or.inr haL, haB⟩
        · rintro ((rfl | haA) | ⟨rfl | haL, haB⟩)
          · exact Or.inr ⟨Or.inl rfl, hyrB⟩
          · exact Or.inl (Or.inr haA)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨Or.inr haL, haB⟩
      rw [hset]
    -- Subtract `h2` from `h1` to cancel the first sums!
    have hdiff :
        (∑ B' ∈ L.powersetCard (m' - 1), ∑ τ ∈ (Finset.range r).powerset,
          (-1 : K) ^ τ.card * ballWeight G U
            (insert xr A ∪ (insert yr L \ insert yr B') ∪ (Finset.range r \ τ).image x ∪ τ.image y)) -
        (∑ B' ∈ L.powersetCard (m' - 1), ∑ τ ∈ (Finset.range r).powerset,
          (-1 : K) ^ τ.card * ballWeight G U
            (insert yr A ∪ (insert xr L \ insert xr B') ∪ (Finset.range r \ τ).image x ∪ τ.image y)) = 0 := by
      linear_combination h1 - h2 - hfirst_eq
    -- Rewrite the target sum over `τ ∈ (range (r + 1)).powerset` as the exact same difference!
    rw [← hm'_sub, ← hdiff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B' hB' => ?_
    have hB'L : B' ⊆ L := (Finset.mem_powersetCard.mp hB').1
    have hxrB' : xr ∉ B' := fun h => hxr_not_L (hB'L h)
    have hyrB' : yr ∉ B' := fun h => hyr_not_L (hB'L h)
    have hsd1 : insert yr L \ insert yr B' = L \ B' := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | haL, h⟩
        · exact absurd (Or.inl rfl) h
        · exact ⟨haL, fun haB' => h (Or.inr haB')⟩
      · rintro ⟨haL, haB'⟩
        refine ⟨Or.inr haL, ?_⟩
        rintro (rfl | haB'')
        · exact hyr_not_L haL
        · exact haB' haB''
    have hsd2 : insert xr L \ insert xr B' = L \ B' := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | haL, h⟩
        · exact absurd (Or.inl rfl) h
        · exact ⟨haL, fun haB' => h (Or.inr haB')⟩
      · rintro ⟨haL, haB'⟩
        refine ⟨Or.inr haL, ?_⟩
        rintro (rfl | haB'')
        · exact hxr_not_L haL
        · exact haB' haB''
    rw [hsd1, hsd2]
    -- Split `(range (r + 1)).powerset` into `{τ ⊆ range r}` and `{insert r τ | τ ⊆ range r}`
    have hps : (Finset.range (r + 1)).powerset =
        (Finset.range r).powerset ∪ (Finset.range r).powerset.image (insert r) := by
      rw [Finset.range_add_one, Finset.powerset_insert]
    have hps_disj : Disjoint (Finset.range r).powerset ((Finset.range r).powerset.image (insert r)) := by
      rw [Finset.disjoint_left]
      intro τ hτ hτimg
      obtain ⟨τ', _, rfl⟩ := Finset.mem_image.mp hτimg
      have := (Finset.mem_powerset.mp hτ) (Finset.mem_insert_self r τ')
      exact (Finset.mem_range.mp this).ne rfl
    rw [hps, Finset.sum_union hps_disj, Finset.sum_image]
    · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun τ hτ => ?_
        have hr_not_τ : r ∉ τ := fun h => (Finset.mem_range.mp (Finset.mem_powerset.mp hτ h)).ne rfl
        have hdiff_r : Finset.range (r + 1) \ τ = insert r (Finset.range r \ τ) := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hi, hiτ⟩
            by_cases hir : i = r
            · exact Or.inl hir
            · exact Or.inr ⟨by omega, hiτ⟩
          · rintro (rfl | ⟨hi, hiτ⟩)
            · exact ⟨by omega, hr_not_τ⟩
            · exact ⟨by omega, hiτ⟩
        rw [hdiff_r, Finset.image_insert]
        congr 2
        ext a; simp only [xr, Finset.mem_union, Finset.mem_insert, or_assoc, or_left_comm]
      · refine Finset.sum_congr rfl fun τ hτ => ?_
        have hr_not_τ : r ∉ τ := fun h => (Finset.mem_range.mp (Finset.mem_powerset.mp hτ h)).ne rfl
        have hdiff_r : Finset.range (r + 1) \ insert r τ = Finset.range r \ τ := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hi, h⟩
            have hir : i ≠ r := fun heq => h (Or.inl heq)
            exact ⟨by omega, fun hiτ => h (Or.inr hiτ)⟩
          · rintro ⟨hi, hiτ⟩
            refine ⟨by omega, ?_⟩
            rintro (rfl | hiτ')
            · omega
            · exact hiτ hiτ'
        rw [hdiff_r, Finset.image_insert, Finset.card_insert_of_notMem hr_not_τ, pow_succ]
        have hset_eq : A ∪ (L \ B') ∪ (Finset.range r \ τ).image x ∪ insert yr (τ.image y) =
            insert yr A ∪ (L \ B') ∪ (Finset.range r \ τ).image x ∪ τ.image y := by
          ext a; simp only [yr, Finset.mem_union, Finset.mem_insert, or_assoc, or_left_comm]
        change _ = -_
        rw [show y r = yr from rfl, hset_eq]
        ring
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      have h1' : r ∉ τ₁ := fun h => (Finset.mem_range.mp (Finset.mem_powerset.mp hτ₁ h)).ne rfl
      have h2' : r ∉ τ₂ := fun h => (Finset.mem_range.mp (Finset.mem_powerset.mp hτ₂ h)).ne rfl
      rw [← Finset.erase_insert h1', heq, Finset.erase_insert h2']

/-- Internal linear-order version of `no_mds_q_plus_2_of_k_le_two_char_sub_two` (avoids duplicate `DecidableEq ι`). -/
private theorem no_mds_q_plus_2_of_k_le_two_char_sub_two_ord
    (C : Submodule K (ι → K)) (k : ℕ)
    (hkp_lo : ringChar K + 1 ≤ k) (hkp_hi : k ≤ 2 * ringChar K - 2)
    (hkq : k ≤ Fintype.card K - 1)
    (h3k : 3 * k - ringChar K - 3 ≤ Fintype.card K + 2)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False := by
  let p : ℕ := ringChar K
  have hp_prime : Nat.Prime p := (finite_field_char_prime_and_card K).1
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hk2 : 2 ≤ k := by omega
  let m : ℕ := k - p
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ p - 2 := by omega
  obtain ⟨G, hG⟩ := exists_mds_generator_matrix C k hC_dim hmds
  -- Partition `3k - p - 3 = (p - 1) + m + m + (p - 2 - m) + 2m` distinct elements of `ι`:
  -- `L` (size `p - 1`), `X` (size `m`), `Y` (size `m`), `E` (size `p - 2 - m`), `W_all` (size `2m`)
  obtain ⟨L, _, hL_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (show p - 1 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ, hN]; omega)
  obtain ⟨X, hX_sub, hX_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ L)
    (show m ≤ (Finset.univ \ L).card by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hN, hL_card]; omega)
  obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ \ L) \ X)
    (show m ≤ ((Finset.univ \ L) \ X).card by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hX_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hN, hL_card, hX_card]; omega)
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := ((Finset.univ \ L) \ X) \ Y)
    (show p - 2 - m ≤ (((Finset.univ \ L) \ X) \ Y).card by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hY_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hX_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hN, hL_card, hX_card, hY_card]; omega)
  obtain ⟨W_all, hWall_sub, hWall_card⟩ := Finset.exists_subset_card_eq
    (s := (((Finset.univ \ L) \ X) \ Y) \ E)
    (show 2 * m ≤ ((((Finset.univ \ L) \ X) \ Y) \ E).card by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hY_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hX_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, hN, hL_card, hX_card, hY_card, hE_card]; omega)
  -- Pairwise disjointness among `L, X, Y, E, W_all`
  have hLX : Disjoint L X := Finset.disjoint_left.mpr fun a haL haX => (Finset.mem_sdiff.mp (hX_sub haX)).2 haL
  have hLY : Disjoint L Y := Finset.disjoint_left.mpr fun a haL haY =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hY_sub haY)).1).2 haL
  have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun a haX haY => (Finset.mem_sdiff.mp (hY_sub haY)).2 haX
  have hLE : Disjoint L E := Finset.disjoint_left.mpr fun a haL haE =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hE_sub haE)).1).1).2 haL
  have hXE : Disjoint X E := Finset.disjoint_left.mpr fun a haX haE =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hE_sub haE)).1).2 haX
  have hYE : Disjoint Y E := Finset.disjoint_left.mpr fun a haY haE => (Finset.mem_sdiff.mp (hE_sub haE)).2 haY
  have hLW : Disjoint L W_all := Finset.disjoint_left.mpr fun a haL haW =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hWall_sub haW)).1).1).1).2 haL
  have hXW : Disjoint X W_all := Finset.disjoint_left.mpr fun a haX haW =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hWall_sub haW)).1).1).2 haX
  have hYW : Disjoint Y W_all := Finset.disjoint_left.mpr fun a haY haW =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hWall_sub haW)).1).2 haY
  have hEW : Disjoint E W_all := Finset.disjoint_left.mpr fun a haE haW =>
    (Finset.mem_sdiff.mp (hWall_sub haW)).2 haE
  -- Index `X` and `Y` by `x, y : ℕ → ι` via `orderEmbOfFin`
  obtain ⟨d₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let x : ℕ → ι := fun i => if hi : i < m then (X.orderEmbOfFin hX_card) ⟨i, hi⟩ else d₀
  let y : ℕ → ι := fun i => if hi : i < m then (Y.orderEmbOfFin hY_card) ⟨i, hi⟩ else d₀
  have hx_inj : Set.InjOn x (Finset.range m : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < m := Finset.mem_range.mp hi
    have hj' : j < m := Finset.mem_range.mp hj
    simp only [x, hi', hj', ↓reduceDIte] at heq
    exact Fin.mk.inj ((X.orderEmbOfFin hX_card).injective heq)
  have hy_inj : Set.InjOn y (Finset.range m : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < m := Finset.mem_range.mp hi
    have hj' : j < m := Finset.mem_range.mp hj
    simp only [y, hi', hj', ↓reduceDIte] at heq
    exact Fin.mk.inj ((Y.orderEmbOfFin hY_card).injective heq)
  have hX_img : (Finset.range m).image x = X := by
    ext a
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [x, hi, ↓reduceDIte]
      exact Finset.orderEmbOfFin_mem X hX_card ⟨i, hi⟩
    · intro ha
      have : a ∈ Set.range (X.orderEmbOfFin hX_card) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨j, rfl⟩ := this
      exact ⟨j.1, j.2, by simp [x, j.2]⟩
  have hY_img : (Finset.range m).image y = Y := by
    ext a
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [y, hi, ↓reduceDIte]
      exact Finset.orderEmbOfFin_mem Y hY_card ⟨i, hi⟩
    · intro ha
      have : a ∈ Set.range (Y.orderEmbOfFin hY_card) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨j, rfl⟩ := this
      exact ⟨j.1, j.2, by simp [y, j.2]⟩
  -- For each `τ ⊆ range m`, define `H τ` (size `k - 1`) and `C_wt τ ≠ 0` (independent of `Ω`!)
  let H : Finset ℕ → Finset ι := fun τ =>
    L ∪ ((Finset.range m \ τ).image x) ∪ (τ.image y)
  have hH_card : ∀ τ ∈ (Finset.range m).powerset, (H τ).card = k - 1 := by
    intro τ hτ
    have hτ_sub : τ ⊆ Finset.range m := Finset.mem_powerset.mp hτ
    have h1 : (Finset.range m \ τ).image x ⊆ X := by
      rw [← hX_img]; exact Finset.image_subset_image Finset.sdiff_subset
    have h2 : τ.image y ⊆ Y := by
      rw [← hY_img]; exact Finset.image_subset_image hτ_sub
    have hd1 : Disjoint L ((Finset.range m \ τ).image x) := Finset.disjoint_of_subset_right h1 hLX
    have hd2 : Disjoint (L ∪ (Finset.range m \ τ).image x) (τ.image y) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right h2 hLY,
        Disjoint.mono h1 h2 hXY⟩
    rw [show H τ = L ∪ (Finset.range m \ τ).image x ∪ τ.image y from rfl,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hL_card,
      Finset.card_image_of_injOn (hx_inj.mono Finset.sdiff_subset),
      Finset.card_image_of_injOn (hy_inj.mono hτ_sub),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hτ_sub, Finset.card_range]
    have hle : τ.card ≤ m := by
      calc τ.card ≤ (Finset.range m).card := Finset.card_le_card hτ_sub
        _ = m := Finset.card_range m
    omega
  let R_xy : Finset ℕ → Finset ι := fun τ => (τ.image x) ∪ ((Finset.range m \ τ).image y)
  let C_wt : Finset ℕ → K := fun τ =>
    if hHτ : (H τ).card = k - 1 then
      (-1 : K) ^ τ.card *
        ((∏ w ∈ Finset.univ \ H τ, detH G (H τ) hHτ w) *
          (∏ w ∈ R_xy τ, detH G (H τ) hHτ w))⁻¹
    else 0
  have hC_wt_ne : ∀ τ ∈ (Finset.range m).powerset, C_wt τ ≠ 0 := by
    intro τ hτ
    have hτ_sub : τ ⊆ Finset.range m := Finset.mem_powerset.mp hτ
    have hHc : (H τ).card = k - 1 := hH_card τ hτ
    simp only [C_wt, hHc, ↓reduceDIte]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (inv_ne_zero (mul_ne_zero ?_ ?_))
    · exact Finset.prod_ne_zero_iff.mpr fun w hw =>
        hG _ (colsH_injective (H τ) hHc w (Finset.mem_sdiff.mp hw).2)
    · refine Finset.prod_ne_zero_iff.mpr fun w hw =>
        hG _ (colsH_injective (H τ) hHc w ?_)
      intro hwH
      -- `w ∈ R_xy τ` cannot be in `H τ`!
      have h1 : (Finset.range m \ τ).image x ⊆ X := by
        rw [← hX_img]; exact Finset.image_subset_image Finset.sdiff_subset
      have h2 : τ.image y ⊆ Y := by
        rw [← hY_img]; exact Finset.image_subset_image hτ_sub
      rcases Finset.mem_union.mp hw with hwX | hwY
      · obtain ⟨i, hiτ, rfl⟩ := Finset.mem_image.mp hwX
        have hxiX : x i ∈ X := hX_img ▸ Finset.mem_image_of_mem x (hτ_sub hiτ)
        rcases Finset.mem_union.mp hwH with hLX' | hY'
        · rcases Finset.mem_union.mp hLX' with hL' | hX'
          · exact Finset.disjoint_left.mp hLX hL' hxiX
          · obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hX'
            have heq := hx_inj (Finset.mem_sdiff.mp hj).1 (hτ_sub hiτ) hjx
            exact (Finset.mem_sdiff.mp hj).2 (heq ▸ hiτ)
        · exact Finset.disjoint_left.mp hXY hxiX (h2 hY')
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hwY
        have hyiY : y i ∈ Y := hY_img ▸ Finset.mem_image_of_mem y (Finset.mem_sdiff.mp hi).1
        rcases Finset.mem_union.mp hwH with hLX' | hY'
        · rcases Finset.mem_union.mp hLX' with hL' | hX'
          · exact Finset.disjoint_left.mp hLY hL' hyiY
          · exact Finset.disjoint_left.mp hXY (h1 hX') hyiY
        · obtain ⟨j, hjτ, hjy⟩ := Finset.mem_image.mp hY'
          have heq := hy_inj (hτ_sub hjτ) (Finset.mem_sdiff.mp hi).1 hjy
          exact (Finset.mem_sdiff.mp hi).2 (heq ▸ hjτ)
  let detHτ : Finset ℕ → ι → K := fun τ w =>
    if hHτ : (H τ).card = k - 1 then detH G (H τ) hHτ w else 0
  have hdetHτ_eq : ∀ (τ : Finset ℕ) (hτ : τ ∈ (Finset.range m).powerset) (w : ι),
      detHτ τ w = detH G (H τ) (hH_card τ hτ) w := fun τ hτ w => by
    simp only [detHτ, hH_card τ hτ, ↓reduceDIte]
  -- Base equation for ANY `(p - 2)`-subset `Ω` disjoint from `L ∪ X ∪ Y`:
  have hbase_Ω : ∀ Ω : Finset ι,
      Disjoint L Ω → Disjoint X Ω → Disjoint Y Ω → Ω.card = p - 2 →
      (∑ τ ∈ (Finset.range m).powerset,
        C_wt τ * (∏ w ∈ Ω, detHτ τ w)⁻¹) = 0 := by
    intro Ω hLΩ hXΩ hYΩ hΩ_card
    have h41 := ball_de_beule_alternating_sum G hG hN hkp_lo hkq x y m le_rfl
      ∅ L Ω hx_inj hy_inj
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      hLΩ (by rw [hX_img]; exact hLX) (by rw [hY_img]; exact hLY)
      (by rw [hX_img]; exact hXΩ.symm) (by rw [hY_img]; exact hYΩ.symm)
      (by rw [hX_img, hY_img]; exact hXY)
      (by simp [m, p]) (by rw [hL_card]; omega) hΩ_card
    rw [show k - ringChar K - m = 0 from by omega, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.sdiff_empty, Finset.empty_union, hX_img, hY_img] at h41
    rw [← h41]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτ_sub : τ ⊆ Finset.range m := Finset.mem_powerset.mp hτ
    have hHc : (H τ).card = k - 1 := hH_card τ hτ
    change C_wt τ * (∏ w ∈ Ω, detHτ τ w)⁻¹ = (-1 : K) ^ τ.card * ballWeight G (L ∪ Ω ∪ X ∪ Y) (H τ)
    simp only [C_wt, ballWeight, detHτ, hHc, ↓reduceDIte]
    -- Show `(L ∪ Ω ∪ X ∪ Y) \ H τ = Ω ∪ R_xy τ` (disjoint union!)
    have hsdiff_eq : (L ∪ Ω ∪ X ∪ Y) \ H τ = Ω ∪ R_xy τ := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union, H, R_xy]
      have h1 : (Finset.range m \ τ).image x ⊆ X := by
        rw [← hX_img]; exact Finset.image_subset_image Finset.sdiff_subset
      have h2 : τ.image y ⊆ Y := by
        rw [← hY_img]; exact Finset.image_subset_image hτ_sub
      constructor
      · rintro ⟨((haL | haΩ) | haX) | haY, haNot⟩
        · exact absurd (Or.inl (Or.inl haL)) haNot
        · exact Or.inl haΩ
        · right; left
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hX_img.symm ▸ haX)
          by_cases hiτ : i ∈ τ
          · exact Finset.mem_image_of_mem x hiτ
          · exact absurd (Or.inl (Or.inr (Finset.mem_image_of_mem x (Finset.mem_sdiff.mpr ⟨hi, hiτ⟩)))) haNot
        · right; right
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hY_img.symm ▸ haY)
          by_cases hiτ : i ∈ τ
          · exact absurd (Or.inr (Finset.mem_image_of_mem y hiτ)) haNot
          · exact Finset.mem_image_of_mem y (Finset.mem_sdiff.mpr ⟨hi, hiτ⟩)
      · rintro (haΩ | (haXτ | haYτ))
        · refine ⟨Or.inl (Or.inl (Or.inr haΩ)), ?_⟩
          rintro ((haL | haX') | haY')
          · exact Finset.disjoint_left.mp hLΩ haL haΩ
          · exact Finset.disjoint_left.mp hXΩ (h1 haX') haΩ
          · exact Finset.disjoint_left.mp hYΩ (h2 haY') haΩ
        · obtain ⟨i, hiτ, rfl⟩ := Finset.mem_image.mp haXτ
          have hxiX : x i ∈ X := hX_img ▸ Finset.mem_image_of_mem x (hτ_sub hiτ)
          refine ⟨Or.inl (Or.inr hxiX), ?_⟩
          rintro ((haL | haX') | haY')
          · exact Finset.disjoint_left.mp hLX haL hxiX
          · obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp haX'
            exact (Finset.mem_sdiff.mp hj).2 ((hx_inj (Finset.mem_sdiff.mp hj).1 (hτ_sub hiτ) hjx) ▸ hiτ)
          · exact Finset.disjoint_left.mp hXY hxiX (h2 haY')
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haYτ
          have hyiY : y i ∈ Y := hY_img ▸ Finset.mem_image_of_mem y (Finset.mem_sdiff.mp hi).1
          refine ⟨Or.inr hyiY, ?_⟩
          rintro ((haL | haX') | haY')
          · exact Finset.disjoint_left.mp hLY haL hyiY
          · exact Finset.disjoint_left.mp hXY (h1 haX') hyiY
          · obtain ⟨j, hjτ, hjy⟩ := Finset.mem_image.mp haY'
            exact (Finset.mem_sdiff.mp hi).2 ((hy_inj (hτ_sub hjτ) (Finset.mem_sdiff.mp hi).1 hjy) ▸ hjτ)
    have hΩR_disj : Disjoint Ω (R_xy τ) := by
      refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact Finset.disjoint_of_subset_right
          (by rw [← hX_img]; exact Finset.image_subset_image hτ_sub) hXΩ.symm
      · exact Finset.disjoint_of_subset_right
          (by rw [← hY_img]; exact Finset.image_subset_image Finset.sdiff_subset) hYΩ.symm
    rw [hsdiff_eq, Finset.prod_union hΩR_disj]
    rw [mul_inv, mul_inv, mul_inv]
    ring
  -- Step 3: Basis-expansion elimination induction on `s ≤ m`!
  have helim : ∀ s ≤ m, ∀ W ⊆ W_all, W.card = m + s →
      (∑ τ ∈ (Finset.range m).powerset,
        C_wt τ *
          ((∏ i ∈ Finset.range s, detHτ τ (y i)) *
            (∏ u ∈ E ∪ W, detHτ τ u)⁻¹)) = 0 := by
    intro s
    induction s with
    | zero =>
      intro _ W hW_sub hW_card
      have hEW_disj : Disjoint E W := Finset.disjoint_of_subset_right hW_sub hEW
      have h := hbase_Ω (E ∪ W)
        (Finset.disjoint_union_right.mpr ⟨hLE, Finset.disjoint_of_subset_right hW_sub hLW⟩)
        (Finset.disjoint_union_right.mpr ⟨hXE, Finset.disjoint_of_subset_right hW_sub hXW⟩)
        (Finset.disjoint_union_right.mpr ⟨hYE, Finset.disjoint_of_subset_right hW_sub hYW⟩)
        (by rw [Finset.card_union_of_disjoint hEW_disj, hE_card, hW_card]; omega)
      simpa using h
    | succ s ih =>
      intro hs W hW_sub hW_card
      -- Pick an `(m + 1)`-subset `V ⊆ W`, so `L ∪ V` is a `k`-subset (basis of `K^k`)!
      obtain ⟨V, hVW, hV_card⟩ := Finset.exists_subset_card_eq (s := W)
        (show m + 1 ≤ W.card by omega)
      have hLV_disj : Disjoint L V := Finset.disjoint_of_subset_right (hVW.trans hW_sub) hLW
      have hLV_card : (L ∪ V).card = k := by
        rw [Finset.card_union_of_disjoint hLV_disj, hL_card, hV_card]; omega
      obtain ⟨α, hα⟩ := exists_col_expansion_on_k_subset G hG (L ∪ V) hLV_card (y s)
      -- For every `τ ⊆ range m`, `detH(H τ, y s) = ∑ u ∈ V, α u * detH(H τ, u)` (since `L ⊆ H τ`)!
      have hdet_exp : ∀ (τ : Finset ℕ) (hτ : τ ∈ (Finset.range m).powerset),
          detHτ τ (y s) = ∑ u ∈ V, α u * detHτ τ u := by
        intro τ hτ
        simp_rw [hdetHτ_eq τ hτ]
        rw [detH_eq_sum_of_col_expansion hk2 G (H τ) (hH_card τ hτ) (y s) (L ∪ V) α hα,
          Finset.sum_union hLV_disj]
        have hL0 : (∑ a ∈ L, α a * detH G (H τ) (hH_card τ hτ) a) = 0 := by
          refine Finset.sum_eq_zero fun a haL => ?_
          have haH : a ∈ H τ := Finset.mem_union_left _ (Finset.mem_union_left _ haL)
          rw [detH_eq_zero_of_mem hk2 G (H τ) (hH_card τ hτ) a haH, mul_zero]
        rw [hL0, zero_add]
      -- For each `u ∈ V`, apply `ih` to `W.erase u` (size `m + s`), multiply by `α u`, and sum!
      have hsum_V : (∑ u ∈ V, α u *
          (∑ τ ∈ (Finset.range m).powerset,
            C_wt τ *
              ((∏ i ∈ Finset.range s, detHτ τ (y i)) *
                (∏ z ∈ E ∪ W.erase u, detHτ τ z)⁻¹))) = 0 := by
        refine Finset.sum_eq_zero fun u huV => ?_
        have huW : u ∈ W := hVW huV
        have hih := ih (by omega) (W.erase u) ((Finset.erase_subset u W).trans hW_sub)
          (by rw [Finset.card_erase_of_mem huW, hW_card]; omega)
        rw [hih, mul_zero]
      -- Rewrite each `(∏_{z ∈ E ∪ W.erase u} detH)⁻¹` as `detH(H τ, u) * (∏_{z ∈ E ∪ W} detH)⁻¹`!
      rw [← hsum_V]
      have hswap : (∑ u ∈ V, α u *
          (∑ τ ∈ (Finset.range m).powerset,
            C_wt τ *
              ((∏ i ∈ Finset.range s, detHτ τ (y i)) *
                (∏ z ∈ E ∪ W.erase u, detHτ τ z)⁻¹))) =
          ∑ τ ∈ (Finset.range m).powerset, ∑ u ∈ V,
            α u * (C_wt τ *
              ((∏ i ∈ Finset.range s, detHτ τ (y i)) *
                (∏ z ∈ E ∪ W.erase u, detHτ τ z)⁻¹)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hτ_sub : τ ⊆ Finset.range m := Finset.mem_powerset.mp hτ
      rw [Finset.prod_range_succ, hdet_exp τ hτ, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u huV => ?_
      have huW : u ∈ W := hVW huV
      have huWall : u ∈ W_all := hW_sub huW
      have huE : u ∉ E := Finset.disjoint_right.mp hEW huWall
      have hu_not_H : u ∉ H τ := by
        simp only [H, Finset.mem_union]
        rintro ((huL | huX) | huY)
        · exact Finset.disjoint_right.mp hLW huWall huL
        · have : u ∈ X := by
            rw [← hX_img]; exact Finset.image_subset_image Finset.sdiff_subset huX
          exact Finset.disjoint_right.mp hXW huWall this
        · have : u ∈ Y := by
            rw [← hY_img]; exact Finset.image_subset_image hτ_sub huY
          exact Finset.disjoint_right.mp hYW huWall this
      have hdet_u_ne : detHτ τ u ≠ 0 := by
        rw [hdetHτ_eq τ hτ]
        exact hG _ (colsH_injective (H τ) (hH_card τ hτ) u hu_not_H)
      have hEW_erase : (E ∪ W).erase u = E ∪ W.erase u := by
        ext z; simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hzu, hzE | hzW⟩
          · exact Or.inl hzE
          · exact Or.inr ⟨hzu, hzW⟩
        · rintro (hzE | ⟨hzu, hzW⟩)
          · exact ⟨fun h => huE (h ▸ hzE), Or.inl hzE⟩
          · exact ⟨hzu, Or.inr hzW⟩
      have hprod_split : (∏ z ∈ E ∪ W, detHτ τ z) =
          detHτ τ u * (∏ z ∈ E ∪ W.erase u, detHτ τ z) := by
        rw [← hEW_erase]
        exact (Finset.mul_prod_erase (E ∪ W) _ (Finset.mem_union_right E huW)).symm
      rw [hprod_split, mul_inv]
      field_simp [hdet_u_ne]
  -- Step 4: Instantiate at `s = m` and `W = W_all`; only `τ = ∅` survives!
  have hfinal := helim m le_rfl W_all (Finset.Subset.refl _) (by rw [hWall_card]; omega)
  rw [Finset.sum_eq_single (∅ : Finset ℕ)] at hfinal
  · -- Contradiction: the `τ = ∅` term is nonzero!
    have h0_mem : (∅ : Finset ℕ) ∈ (Finset.range m).powerset := Finset.empty_mem_powerset _
    have hC0 : C_wt ∅ ≠ 0 := hC_wt_ne ∅ h0_mem
    have hnum0 : (∏ i ∈ Finset.range m, detHτ ∅ (y i)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [hdetHτ_eq ∅ h0_mem]
      have hyiY : y i ∈ Y := hY_img ▸ Finset.mem_image_of_mem y hi
      have hyi_not_H : y i ∉ H ∅ := by
        simp only [H, Finset.sdiff_empty, hX_img, Finset.image_empty, Finset.union_empty, Finset.mem_union]
        rintro (hL' | hX')
        · exact Finset.disjoint_right.mp hLY hyiY hL'
        · exact Finset.disjoint_right.mp hXY hyiY hX'
      exact hG _ (colsH_injective (H ∅) (hH_card ∅ h0_mem) (y i) hyi_not_H)
    have hden0 : (∏ u ∈ E ∪ W_all, detHτ ∅ u) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
      rw [hdetHτ_eq ∅ h0_mem]
      have hu_not_H : u ∉ H ∅ := by
        simp only [H, Finset.sdiff_empty, hX_img, Finset.image_empty, Finset.union_empty, Finset.mem_union]
        rcases Finset.mem_union.mp hu with huE | huW
        · rintro (hL' | hX')
          · exact Finset.disjoint_right.mp hLE huE hL'
          · exact Finset.disjoint_right.mp hXE huE hX'
        · rintro (hL' | hX')
          · exact Finset.disjoint_right.mp hLW huW hL'
          · exact Finset.disjoint_right.mp hXW huW hX'
      exact hG _ (colsH_injective (H ∅) (hH_card ∅ h0_mem) u hu_not_H)
    exact mul_ne_zero hC0 (mul_ne_zero hnum0 (inv_ne_zero hden0)) hfinal
  · -- Every `τ ≠ ∅` has some `i ∈ τ`, so `y i ∈ H τ` and `detH(H τ, y i) = 0`!
    intro τ hτ hτne
    obtain ⟨i, hiτ⟩ := Finset.nonempty_iff_ne_empty.mpr hτne
    have hi_range : i ∈ Finset.range m := (Finset.mem_powerset.mp hτ) hiτ
    have hyiH : y i ∈ H τ := Finset.mem_union_right _ (Finset.mem_image_of_mem y hiτ)
    have hdet0 : detHτ τ (y i) = 0 := by
      rw [hdetHτ_eq τ hτ]
      exact detH_eq_zero_of_mem hk2 G (H τ) (hH_card τ hτ) (y i) hyiH
    rw [Finset.prod_eq_zero hi_range hdet0, zero_mul, mul_zero]
  · intro hnot; exact absurd (Finset.empty_mem_powerset _) hnot

end SignFreeIdentities

/-! ### Part 3: Main Theorems — Ball–De Beule (2012) `k ≤ 2p - 2` Extension-Field MDS Conjecture -/

/-- **Core Non-Existence of `[q + 2, k]_q` MDS Codes for `p + 1 ≤ k ≤ 2p - 2` (Ball–De Beule 2012, Theorem 5.2)**:
    Over any finite field `K` of characteristic `p = ringChar K` and order `q = |K|`,
    if `p + 1 ≤ k ≤ 2p - 2`, `k ≤ q - 1`, and `3k - p - 3 ≤ q + 2`, then NO `[q + 2, k]_q`
    MDS code exists! -/
theorem no_mds_q_plus_2_of_k_le_two_char_sub_two {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ)
    (hkp_lo : ringChar K + 1 ≤ k) (hkp_hi : k ≤ 2 * ringChar K - 2)
    (hkq : k ≤ Fintype.card K - 1)
    (h3k : 3 * k - ringChar K - 3 ≤ Fintype.card K + 2)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  exact no_mds_q_plus_2_of_k_le_two_char_sub_two_ord C k hkp_lo hkp_hi hkq h3k hC_dim
    (by convert hmds) hN

/-- Helper: for any non-prime finite field `K` (`|K| = p^h`, `h ≥ 2`), `p ^ 2 ≤ |K|`. -/
lemma sq_char_le_card_of_nonprime (K : Type*) [Field K] [Fintype K]
    (hnonprime : Fintype.card K ≠ ringChar K) :
    (ringChar K) ^ 2 ≤ Fintype.card K := by
  obtain ⟨hp, n, hcard⟩ := finite_field_char_prime_and_card K
  have hn2 : 2 ≤ (n : ℕ) := by
    by_contra hlt
    have hn1 : (n : ℕ) = 1 := by have := n.pos; omega
    rw [hn1, pow_one] at hcard
    exact hnonprime hcard
  rw [hcard]
  exact Nat.pow_le_pow_right hp.pos hn2

/-- **Ball–De Beule (2012) Main Theorem (Theorem 5.2)**:
    For **every non-prime finite field `𝔽_q`** (`q = p^h`, `h ≥ 2`, i.e., `|K| ≠ ringChar K`)
    and **every dimension `2 ≤ k ≤ 2p - 2`**, every `[n, k]_q` MDS code satisfies `n ≤ q + 1`! -/
theorem ball_de_beule_mds_conjecture {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (hnonprime : Fintype.card K ≠ ringChar K)
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ 2 * ringChar K - 2)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  have hp2_le_q : (ringChar K) ^ 2 ≤ Fintype.card K := sq_char_le_card_of_nonprime K hnonprime
  have hp_prime : Nat.Prime (ringChar K) := (finite_field_char_prime_and_card K).1
  have hp2 : 2 ≤ ringChar K := hp_prime.two_le
  by_cases hk2 : k = 2
  · exact no_mds_gt_q_plus_1_dim_2 C (by rw [hC_dim, hk2]) hmds
  · have h2p_le_q : 2 * ringChar K ≤ Fintype.card K := by nlinarith
    have h5p_le : 5 * ringChar K ≤ Fintype.card K + 6 := by
      rcases (show ringChar K = 2 ∨ ringChar K = 3 ∨ 4 ≤ ringChar K by omega) with h | h | h <;> nlinarith
    have hkq : k ≤ Fintype.card K - 1 := by omega
    by_cases hkp : k ≤ ringChar K
    · exact ball_mds_conjecture_k_le_char C k (by omega) hkp hkq (by omega) hC_dim hmds
    · by_contra hgt
      push Not at hgt
      obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
        (show Fintype.card K + 2 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
      have ⟨hdim_S, hmds_S⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hS_card]; omega)
      rw [hC_dim] at hdim_S
      have h3k : 3 * k - ringChar K - 3 ≤ Fintype.card K + 2 := by omega
      exact no_mds_q_plus_2_of_k_le_two_char_sub_two
        (C.map (restrictLM (Subtype.val : S → ι))) k (by omega) hk_hi hkq h3k
        hdim_S hmds_S (by simp [hS_card])

/-- **Ball–De Beule (2012) Dual Corollary (Corollary 5.3)**:
    For **every non-prime finite field `𝔽_q`** (`q = p^h`, `h ≥ 2`) and **every high dimension**
    `q + 4 - 2p ≤ k ≤ q - 1`, every `[n, k]_q` MDS code satisfies `n ≤ q + 1`! -/
theorem ball_de_beule_mds_conjecture_dual {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (hnonprime : Fintype.card K ≠ ringChar K)
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : Fintype.card K + 4 - 2 * ringChar K ≤ k) (hk_hi : k ≤ Fintype.card K - 1)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_contra hgt
  push Not at hgt
  have hp2_le_q : (ringChar K) ^ 2 ≤ Fintype.card K := sq_char_le_card_of_nonprime K hnonprime
  have hp2 : 2 ≤ ringChar K := (finite_field_char_prime_and_card K).1.two_le
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (show Fintype.card K + 2 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  have ⟨hdim_S, hmds_S⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hS_card]; omega)
  rw [hC_dim] at hdim_S
  let CS := C.map (restrictLM (Subtype.val : S → ι))
  let k' : ℕ := Fintype.card K + 2 - k
  have hdual_dim : Module.finrank K (dualCode CS) = k' := by
    rw [dualCode_finrank_of_isMDS CS hmds_S, hdim_S]; simp [hS_card, k']
  have hle := ball_de_beule_mds_conjecture hnonprime (dualCode CS) k'
    (by omega) (by omega) hdual_dim (dualCode_isMDS CS hmds_S)
  simp [hS_card] at hle

end FiniteFieldFermat.BallDeBeuleMDS
