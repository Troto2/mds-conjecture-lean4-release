/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import FiniteFieldFermat.BallMDSConjecture
import FiniteFieldFermat.Stage46HighDimZeroLocusCapAndGlobalUntwisting

/-!
# Stage 47: Mod-`p` Ball-Weight Slice Rigidity (`p + 1 ≤ k ≤ 2p`, `k = m*p + 1`) & MDS–`Stage45/46` Bridge

This module opens Route B (attacking the non-prime odd-characteristic MDS conjecture frontier
beyond `k ≤ p` and `k ≤ 2p - 2`, e.g. `k = 5, 6, 7` on `𝔽₂₇` and `k = 9, 10, 11` on `𝔽₂₅`)
by proving exact modular slice-vanishing and binomial locking laws for Ball's canonical weight
`ballWeight G A H`, together with a direct MDS-generator bridge to Stage 45–46's arbitrary-dimension
`(1, σ)`-hypersurface elimination and global/near-global `G2` untwisting.

## Mathematical Highlights

1. **Exact Mod-`p` Ball-Weight Slice Laws on `[q + 2, k]_q` MDS Codes (Section 1)**:
   For any `[q + 2, k]_q` MDS generator matrix `G` over a finite field `K` of characteristic `p`,
   any `(2k - 3)`-subset `A ⊆ ι`, and any `(k - 1)`-subset `C₀ ⊆ A`, let
   `S m = ∑ H ∈ A.powersetCard (k - 1) with |H ∩ C₀| = m, ballWeight G A H`:
   - `ball_weight_lower_block_vanish`: for ALL `k ≥ p + 1` (`2k - 3 ≤ q + 2`), `S j = 0` for all `j < p`.
   - `ball_weight_upper_block_binomial_lock`: for ALL `k = p + 1 + d` (`0 ≤ d ≤ p - 1`, covering the
     open frontier `k = 2p - 1` and `k = 2p`), `S (p + r) = (-1)^(d + r) * C(d, r) * ballWeight G A C₀`
     for every `r ≤ d`.
   - `ball_weight_two_char_all_upper_slices_eq`: at `k = 2p` (odd `p`), EVERY upper slice equals
     `ballWeight G A C₀`: `S p = S (p + 1) = ... = S (2p - 1) = ballWeight G A C₀`.
   - `ball_weight_mult_char_add_one_slice_vanish`: for ALL `m ≥ 1` with `k = m * p + 1`
     (`2 * m * p - 1 ≤ q + 2`, e.g. `k = 7` on `𝔽₂₇`, `k = 11` on `𝔽₂₅`), `S j = 0` whenever `¬ (p ∣ j)`.

2. **Exact `k = p + 1` Constancy Law & Elementary Non-Existence (Section 2)**:
   - `ball_weight_const_of_k_eq_char_add_one`: at `k = p + 1`, `ballWeight G A H` is CONSTANT across
     ALL `H ∈ A.powersetCard p`!
   - `no_mds_q_plus_2_of_k_eq_char_add_one`: varying `A = B ∪ {u}` over `u ∈ ι \ B` forces two
     distinct `p`-subset determinant functionals `detH H₁` and `detH H₂` to be proportional on
     `q - 2p + 4 ≥ p + 1` MDS columns, hence identically proportional — immediate contradiction
     for every odd prime `p ≥ 3` and `q ≥ 3p - 3` (all non-prime odd fields `q = p^h, h ≥ 2`),
     automatically respecting the characteristic-2 hyperoval exception (`p = 2, k = 3`)!

3. **Direct MDS-Generator `↔` `ℙ^r`-Arc Bridge & Stage 45–46 Docking (Section 3)**:
   - `mds_generator_cols_is_projective_arc`: every MDS generator matrix `G : Matrix (Fin (r + 1)) (Fin N) K`
     defines a `ℙ^r`-arc `p j = fun i => G i j`.
   - `mds_code_high_dim_twisted_hypersurface_bridge`: directly applies Stage 45's determinantal
     degree-`(r + 1)` hypersurface and Stage 46's arbitrary-automorphism dual-twist pencil cap
     (`≤ r + 1`) and singular-ray near-global `G2` untwisting to any MDS generator matrix `G`.
   - `mds_open_frontier_dual_obstruction_bundle`: combines the mod-`p` Ball-weight slice lock
     (`p + 1 ≤ k ≤ 2p`) with Stage 45–46's arbitrary-dimension `(1, σ)`-hypersurface elimination
     on any hypothetical `[q + 2, k]_q` MDS code.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms).
-/

namespace FiniteFieldFermat.Stage47

open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage37
open FiniteFieldFermat.Stage45
open FiniteFieldFermat.Stage46

/-! ## Section 1: Exact Mod-`p` Ball-Weight Slice Laws on `[q + 2, k]_q` MDS Codes -/

/-- The `m`-th intersection slice sum of Ball's canonical weight `ballWeight G A` relative to `C₀`. -/
def ballSliceSum {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {k : ℕ} (G : Matrix (Fin k) ι K) (A C₀ : Finset ι) (m : ℕ) : K :=
  ∑ H ∈ (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = m), ballWeight G A H

/-- Helper: when `|A| = 2k - 3` and `C₀ ⊆ A` has `|C₀| = k - 1`, no `(k - 1)`-subset of `A`
is disjoint from `C₀`, so `ballSliceSum G A C₀ 0 = 0`. -/
private lemma ballSliceSum_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {k : ℕ} (hk3 : 3 ≤ k) (G : Matrix (Fin k) ι K) (A C₀ : Finset ι)
    (hA : A.card = 2 * k - 3) (hC₀A : C₀ ⊆ A) (hC₀ : C₀.card = k - 1) :
    ballSliceSum G A C₀ 0 = 0 := by
  have hempty : (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro H hH h0
    have hHA : H ⊆ A := (Finset.mem_powersetCard.mp hH).1
    have hHcard : H.card = k - 1 := (Finset.mem_powersetCard.mp hH).2
    have hdisj : H ⊆ A \ C₀ := by
      intro a ha
      refine Finset.mem_sdiff.mpr ⟨hHA ha, fun haC => ?_⟩
      have hpos : 0 < (H ∩ C₀).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, haC⟩⟩
      omega
    have hle := Finset.card_le_card hdisj
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀A, hA, hC₀, hHcard] at hle
    omega
  rw [ballSliceSum, hempty, Finset.sum_empty]

/-- Helper: the top slice `m = k - 1` consists solely of `H = C₀`, so
`ballSliceSum G A C₀ (k - 1) = ballWeight G A C₀`. -/
private lemma ballSliceSum_top {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {k : ℕ} (G : Matrix (Fin k) ι K) (A C₀ : Finset ι)
    (hC₀A : C₀ ⊆ A) (hC₀ : C₀.card = k - 1) :
    ballSliceSum G A C₀ (k - 1) = ballWeight G A C₀ := by
  have hsing : (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = k - 1) = {C₀} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hHcard⟩, hHC⟩
      have hsub : H ∩ C₀ ⊆ C₀ := Finset.inter_subset_right
      have heq1 : H ∩ C₀ = C₀ := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hCsubH : C₀ ⊆ H := by
        intro x hx
        exact (Finset.mem_inter.mp (heq1.symm ▸ hx)).1
      exact (Finset.eq_of_subset_of_card_le hCsubH (by omega)).symm
    · rintro rfl
      refine ⟨⟨hC₀A, hC₀⟩, ?_⟩
      simpa using hC₀
  simp [ballSliceSum, hsing]

/-- Helper: the sum of all slices `m ∈ range k` equals `∑ H ∈ A.powersetCard (k - 1), ballWeight G A H`. -/
private lemma sum_ballSliceSum_eq_total {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {k : ℕ} (hk1 : 1 ≤ k) (G : Matrix (Fin k) ι K) (A C₀ : Finset ι) :
    ∑ m ∈ Finset.range k, ballSliceSum G A C₀ m =
      ∑ H ∈ A.powersetCard (k - 1), ballWeight G A H := by
  simp only [ballSliceSum]
  refine Finset.sum_fiberwise_of_maps_to (fun H hH => ?_) _
  rw [Finset.mem_range]
  have hHcard : H.card = k - 1 := (Finset.mem_powersetCard.mp hH).2
  have hle : (H ∩ C₀).card ≤ H.card := Finset.card_le_card Finset.inter_subset_left
  omega

/-- Helper: `simplex_double_counting_recurrence` specialized to a `[q + 2, k]_q` MDS generator matrix. -/
private lemma ballSliceSum_recurrence {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {k : ℕ} (hk3 : 3 ≤ k) (hkq : k ≤ Fintype.card K - 1)
    (h2k : 2 * k - 3 ≤ Fintype.card K + 2)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin k) ι K)
    (hG : ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0)
    (A C₀ : Finset ι) (hA : A.card = 2 * k - 3) (j : ℕ) :
    ((j + 1 : ℕ) : K) * ballSliceSum G A C₀ (j + 1) +
      ((k - 1 - j : ℕ) : K) * ballSliceSum G A C₀ j = 0 := by
  let t : ℕ := k - 3
  have ht : t = Fintype.card K + k - 1 - Fintype.card ι := by omega
  have ht_lt : t + 2 < Fintype.card K := by omega
  have hA_kt : A.card = k + t := by omega
  unfold ballSliceSum
  convert simplex_double_counting_recurrence hk3 A C₀ (ballWeight G A)
    (fun E hE => ball_simplex_zero_sum G hk3 hG (by omega) t ht ht_lt A E hA_kt
      (Finset.mem_powersetCard.mp hE).1 (Finset.mem_powersetCard.mp hE).2)
    j

/-- Helper: in characteristic `p`, `((n : ℕ) : K) ≠ 0` whenever `¬ (p ∣ n)`. -/
private lemma natCast_ne_zero_of_not_dvd {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {n : ℕ} (hnd : ¬ (p ∣ n)) : ((n : ℕ) : K) ≠ 0 := by
  intro h0
  exact hnd ((CharP.cast_eq_zero_iff K p n).mp h0)

/-- **Lower-Block Vanishing (`S 0 = S 1 = ... = S (p - 1) = 0`)**:
For ANY `[q + 2, k]_q` MDS generator matrix `G` over a finite field `K` of characteristic `p`
with `p + 1 ≤ k`, `3 ≤ k`, `k ≤ q - 1`, `2k - 3 ≤ q + 2`, every lower intersection slice
`ballSliceSum G A C₀ j` with `j < p` vanishes identically. -/
theorem ball_weight_lower_block_vanish {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {k : ℕ} (hk3 : 3 ≤ k) (_hpk : p + 1 ≤ k) (hkq : k ≤ Fintype.card K - 1)
    (h2k : 2 * k - 3 ≤ Fintype.card K + 2)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin k) ι K)
    (hG : ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0)
    (A C₀ : Finset ι) (hA : A.card = 2 * k - 3) (hC₀A : C₀ ⊆ A) (hC₀ : C₀.card = k - 1) :
    ∀ j < p, ballSliceSum G A C₀ j = 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ballSliceSum_zero hk3 G A C₀ hA hC₀A hC₀
  | succ j ih =>
    intro hlt
    have hj0 : ballSliceSum G A C₀ j = 0 := ih (by omega)
    have hrec := ballSliceSum_recurrence hk3 hkq h2k hN G hG A C₀ hA j
    rw [hj0, mul_zero, add_zero] at hrec
    have hnd : ¬ (p ∣ j + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hlt
    exact (mul_eq_zero.mp hrec).resolve_left (natCast_ne_zero_of_not_dvd p hnd)

/-- **Upper-Block Binomial Lock for `p + 1 ≤ k ≤ 2p` (Covering the Open Frontier `k = 2p - 1, 2p`)**:
For any `[q + 2, p + 1 + d]_q` MDS generator matrix `G` with `0 ≤ d ≤ p - 1`:
1. `ballSliceSum G A C₀ j = 0` for all `j < p`;
2. `ballSliceSum G A C₀ (p + r) = (-1)^(d + r) * (Nat.choose d r : K) * ballWeight G A C₀`
   for all `r ≤ d`. -/
theorem ball_weight_upper_block_binomial_lock {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : ℕ} (hd : d ≤ p - 1) (hp2 : 2 ≤ p)
    (hkq : p + 1 + d ≤ Fintype.card K - 1)
    (h2k : 2 * (p + 1 + d) - 3 ≤ Fintype.card K + 2)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin (p + 1 + d)) ι K)
    (hG : ∀ f : Fin (p + 1 + d) → ι, Function.Injective f → detCols G f ≠ 0)
    (A C₀ : Finset ι) (hA : A.card = 2 * (p + 1 + d) - 3)
    (hC₀A : C₀ ⊆ A) (hC₀ : C₀.card = p + d) :
    (∀ j < p, ballSliceSum G A C₀ j = 0) ∧
    (∀ r ≤ d, ballSliceSum G A C₀ (p + r) =
      (-1 : K) ^ (d + r) * ((Nat.choose d r : ℕ) : K) * ballWeight G A C₀) := by
  have hk3 : 3 ≤ p + 1 + d := by omega
  have hC₀' : C₀.card = (p + 1 + d) - 1 := by omega
  refine ⟨ball_weight_lower_block_vanish p hk3 (by omega) hkq h2k hN G hG A C₀ hA hC₀A hC₀', ?_⟩
  -- Step 1: Express S (p + r) = (-1)^r * C(d, r) * S p by induction on r ≤ d.
  have hrel : ∀ r ≤ d,
      ballSliceSum G A C₀ (p + r) =
        (-1 : K) ^ r * ((Nat.choose d r : ℕ) : K) * ballSliceSum G A C₀ p := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hrec := ballSliceSum_recurrence hk3 hkq h2k hN G hG A C₀ hA (p + r)
      have hsub : (p + 1 + d) - 1 - (p + r) = d - r := by omega
      have hcast_p : (((p + r + 1 : ℕ) : K)) = ((r + 1 : ℕ) : K) := by
        have h1 : p + r + 1 = p + (r + 1) := by omega
        rw [h1, Nat.cast_add, CharP.cast_eq_zero K p, zero_add]
      rw [hsub, hcast_p, hprev] at hrec
      have hchoose_nat : (r + 1) * Nat.choose d (r + 1) = (d - r) * Nat.choose d r := by
        have h := Nat.choose_succ_right_eq d r
        -- `Nat.choose d (r + 1) * (r + 1) = Nat.choose d r * (d - r)`
        linarith
      have hchoose_K : ((r + 1 : ℕ) : K) * ((Nat.choose d (r + 1) : ℕ) : K) =
          ((d - r : ℕ) : K) * ((Nat.choose d r : ℕ) : K) := by
        have h := congr_arg (Nat.cast (R := K)) hchoose_nat
        simpa only [Nat.cast_mul] using h
      have hr1_ne : ((r + 1 : ℕ) : K) ≠ 0 := by
        refine natCast_ne_zero_of_not_dvd p (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) ?_)
        omega
      have heq0 : ((r + 1 : ℕ) : K) *
          (ballSliceSum G A C₀ (p + (r + 1)) -
            (-1 : K) ^ (r + 1) * ((Nat.choose d (r + 1) : ℕ) : K) * ballSliceSum G A C₀ p) = 0 := by
        have hstep : p + r + 1 = p + (r + 1) := by omega
        rw [hstep] at hrec
        calc ((r + 1 : ℕ) : K) *
              (ballSliceSum G A C₀ (p + (r + 1)) -
                (-1 : K) ^ (r + 1) * ((Nat.choose d (r + 1) : ℕ) : K) * ballSliceSum G A C₀ p)
            = ((r + 1 : ℕ) : K) * ballSliceSum G A C₀ (p + (r + 1)) +
                (-1 : K) ^ r * (((r + 1 : ℕ) : K) * ((Nat.choose d (r + 1) : ℕ) : K)) *
                  ballSliceSum G A C₀ p := by
              rw [pow_succ]; ring
          _ = ((r + 1 : ℕ) : K) * ballSliceSum G A C₀ (p + (r + 1)) +
                ((d - r : ℕ) : K) * ((-1 : K) ^ r * ((Nat.choose d r : ℕ) : K) *
                  ballSliceSum G A C₀ p) := by
              rw [hchoose_K]; ring
          _ = 0 := hrec
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hr1_ne)
  -- Step 2: Evaluate at r = d to solve S p = (-1)^d * ballWeight G A C₀.
  have htop : ballSliceSum G A C₀ (p + d) = ballWeight G A C₀ := by
    have h := ballSliceSum_top G A C₀ hC₀A hC₀'
    simpa [show p + 1 + d - 1 = p + d by omega] using h
  have hSp : ballSliceSum G A C₀ p = (-1 : K) ^ d * ballWeight G A C₀ := by
    have hd_rel := hrel d le_rfl
    rw [htop, Nat.choose_self, Nat.cast_one, mul_one] at hd_rel
    have hmul := congr_arg ((-1 : K) ^ d * ·) hd_rel
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
    exact hmul.symm
  intro r hr
  rw [hrel r hr, hSp]
  rw [pow_add]
  ring

/-- **Exact `k = 2p` All-Upper-Slice Equality (e.g. `k = 6` on `𝔽₂₇`, `k = 10` on `𝔽₂₅`)**:
At `k = 2p` over any finite field `K` of odd prime characteristic `p ≥ 3`, EVERY upper slice
`S p, S (p + 1), ..., S (2p - 1)` is equal to `ballWeight G A C₀`! -/
theorem ball_weight_two_char_all_upper_slices_eq {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp3 : 3 ≤ p)
    (hkq : 2 * p ≤ Fintype.card K - 1)
    (h2k : 4 * p - 3 ≤ Fintype.card K + 2)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin (2 * p)) ι K)
    (hG : ∀ f : Fin (2 * p) → ι, Function.Injective f → detCols G f ≠ 0)
    (A C₀ : Finset ι) (hA : A.card = 4 * p - 3)
    (hC₀A : C₀ ⊆ A) (hC₀ : C₀.card = 2 * p - 1) :
    (∀ j < p, ballSliceSum G A C₀ j = 0) ∧
    (∀ r ≤ p - 1, ballSliceSum G A C₀ (p + r) = ballWeight G A C₀) := by
  -- Transport `2 * p = p + 1 + (p - 1)`.
  have h2p_eq : p + 1 + (p - 1) = 2 * p := by omega
  let e : Fin (p + 1 + (p - 1)) ≃ Fin (2 * p) := finCongr h2p_eq
  let G' : Matrix (Fin (p + 1 + (p - 1))) ι K := Matrix.of (fun i j => G (e i) j)
  have hdet_eq : ∀ f : Fin (p + 1 + (p - 1)) → ι,
      detCols G' f = detCols G (fun i => f (e.symm i)) := by
    intro f
    simp only [detCols]
    have hmat : (Matrix.of fun i j => G' i (f j)) =
        (Matrix.of fun i j => G i (f (e.symm j))).submatrix e e := by
      ext i j
      simp [G']
    rw [hmat, Matrix.det_submatrix_equiv_self]
  have hG' : ∀ f : Fin (p + 1 + (p - 1)) → ι, Function.Injective f → detCols G' f ≠ 0 := by
    intro f hf
    rw [hdet_eq]
    exact hG _ (hf.comp e.symm.injective)
  have hord_eq : ∀ {a b : ℕ} (hab : a = b) (H : Finset ι) (h1 : H.card = a) (h2 : H.card = b)
      (n : ℕ) (hn1 : n < a) (hn2 : n < b),
      H.orderEmbOfFin h1 ⟨n, hn1⟩ = H.orderEmbOfFin h2 ⟨n, hn2⟩ := by
    rintro a _ rfl H h1 h2 n hn1 hn2
    rfl
  have hbw_eq : ∀ H : Finset ι, ballWeight G' A H = ballWeight G A H := by
    intro H
    simp only [ballWeight]
    have hcard_eq : p + 1 + (p - 1) - 1 = 2 * p - 1 := by omega
    by_cases hH : H.card = 2 * p - 1
    · have hH' : H.card = p + 1 + (p - 1) - 1 := hH.trans hcard_eq.symm
      simp only [hH', hcard_eq, ↓reduceDIte]
      have hdetH_eq : ∀ w : ι, detH G' H hH' w = detH G H hH w := by
        intro w
        simp only [detH]
        rw [hdet_eq]
        congr 1
        ext i
        simp only [colsH, e, finCongr_symm, finCongr_apply, Fin.val_cast]
        by_cases hi : i.val < 2 * p - 1
        · have hi' : i.val < p + 1 + (p - 1) - 1 := by omega
          simp only [hi', hi, ↓reduceDIte]
          exact hord_eq hcard_eq H hH' hH i.val hi' hi
        · have hi' : ¬ (i.val < p + 1 + (p - 1) - 1) := by omega
          simp only [hi', hi, ↓reduceDIte]
      congr 1
      congr 1
      · exact Finset.prod_congr rfl fun w _ => hdetH_eq w
      · exact Finset.prod_congr rfl fun w _ => hdetH_eq w
    · have hH' : ¬ (H.card = p + 1 + (p - 1) - 1) := fun h => hH (h.trans hcard_eq)
      simp only [hH', hH, ↓reduceDIte]
  have hslice_eq : ∀ m : ℕ, ballSliceSum G' A C₀ m = ballSliceSum G A C₀ m := by
    intro m
    simp only [ballSliceSum]
    have hcard_eq : p + 1 + (p - 1) - 1 = 2 * p - 1 := by omega
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun H _ => hbw_eq H
  have hlock := ball_weight_upper_block_binomial_lock p (d := p - 1) le_rfl (by omega)
    (by omega) (by omega) hN G' hG' A C₀ (by omega) hC₀A (by omega)
  refine ⟨fun j hj => by rw [← hslice_eq j]; exact hlock.1 j hj, fun r hr => ?_⟩
  rw [← hslice_eq (p + r), ← hbw_eq C₀, hlock.2 r hr]
  -- Show `(-1)^(p - 1 + r) * (Nat.choose (p - 1) r : K) = 1` for all `r ≤ p - 1`.
  have hcoeff : ∀ r ≤ p - 1, (-1 : K) ^ (p - 1 + r) * ((Nat.choose (p - 1) r : ℕ) : K) = 1 := by
    intro r
    induction r with
    | zero =>
      intro _
      rcases hp_odd with ⟨m, rfl⟩
      simp [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]
    | succ r ih =>
      intro hr'
      have hprev := ih (by omega)
      have hchoose_nat : (r + 1) * Nat.choose (p - 1) (r + 1) =
          (p - 1 - r) * Nat.choose (p - 1) r := by
        have h := Nat.choose_succ_right_eq (p - 1) r
        linarith
      have hchoose_K : ((r + 1 : ℕ) : K) * ((Nat.choose (p - 1) (r + 1) : ℕ) : K) =
          ((p - 1 - r : ℕ) : K) * ((Nat.choose (p - 1) r : ℕ) : K) := by
        have h := congr_arg (Nat.cast (R := K)) hchoose_nat
        simpa only [Nat.cast_mul] using h
      have hsub_K : ((p - 1 - r : ℕ) : K) = -((r + 1 : ℕ) : K) := by
        have hsum : (p - 1 - r) + (r + 1) = p := by omega
        have hcast : ((p - 1 - r : ℕ) : K) + ((r + 1 : ℕ) : K) = 0 := by
          rw [← Nat.cast_add, hsum, CharP.cast_eq_zero K p]
        exact eq_neg_of_add_eq_zero_left hcast
      rw [hsub_K] at hchoose_K
      have hr1_ne : ((r + 1 : ℕ) : K) ≠ 0 :=
        natCast_ne_zero_of_not_dvd p (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) (by omega))
      have hnext : ((Nat.choose (p - 1) (r + 1) : ℕ) : K) = -((Nat.choose (p - 1) r : ℕ) : K) := by
        apply mul_left_cancel₀ hr1_ne
        linear_combination hchoose_K
      rw [hnext, show p - 1 + (r + 1) = (p - 1 + r) + 1 by omega, pow_succ]
      linear_combination hprev
  rw [hcoeff r hr, one_mul]

/-- **General `k = m * p + 1` Mod-`p` Slice Vanishing (e.g. `k = 7` on `𝔽₂₇`, `k = 11` on `𝔽₂₅`)**:
For ANY `m ≥ 1` and ANY `[q + 2, m * p + 1]_q` MDS generator matrix `G` over a finite field `K`
of characteristic `p` (`2 * m * p - 1 ≤ q + 2`), EVERY intersection slice `S j` with `¬ (p ∣ j)`
vanishes identically! -/
theorem ball_weight_mult_char_add_one_slice_vanish {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {m : ℕ} (_hm : 1 ≤ m) (hk3 : 3 ≤ m * p + 1)
    (hkq : m * p + 1 ≤ Fintype.card K - 1)
    (h2k : 2 * (m * p + 1) - 3 ≤ Fintype.card K + 2)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin (m * p + 1)) ι K)
    (hG : ∀ f : Fin (m * p + 1) → ι, Function.Injective f → detCols G f ≠ 0)
    (A C₀ : Finset ι) (hA : A.card = 2 * (m * p + 1) - 3)
    (_hC₀A : C₀ ⊆ A) (hC₀ : C₀.card = m * p) :
    ∀ j ≤ m * p, ¬ (p ∣ j) → ballSliceSum G A C₀ j = 0 := by
  intro j
  induction j with
  | zero =>
    intro _ hnd
    exact absurd (dvd_zero p) hnd
  | succ j ih =>
    intro hle hnd
    have hrec := ballSliceSum_recurrence hk3 hkq h2k hN G hG A C₀ hA j
    have hsub : m * p + 1 - 1 - j = m * p - j := by omega
    rw [hsub] at hrec
    have hterm2 : ((m * p - j : ℕ) : K) * ballSliceSum G A C₀ j = 0 := by
      by_cases hpd : p ∣ j
      · have hpd_sub : p ∣ (m * p - j) := by
          rcases hpd with ⟨a, rfl⟩
          refine ⟨m - a, ?_⟩
          have ha : a ≤ m := by
            have hp_pos : 0 < p := (Fact.out : p.Prime).pos
            nlinarith
          calc m * p - p * a = m * p - a * p := by rw [mul_comm p a]
            _ = (m - a) * p := (Nat.sub_mul m a p).symm
            _ = p * (m - a) := mul_comm _ _
        rw [(CharP.cast_eq_zero_iff K p (m * p - j)).mpr hpd_sub, zero_mul]
      · rw [ih (by omega) hpd, mul_zero]
    rw [hterm2, add_zero] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left (natCast_ne_zero_of_not_dvd p hnd)

/-! ## Section 2: Exact `k = p + 1` Constancy Law & Elementary Non-Existence -/

/-- **`k = p + 1` Ball-Weight Constancy Theorem**:
For ANY `[q + 2, p + 1]_q` MDS generator matrix `G` over a finite field `K` of characteristic `p`
and ANY `(2p - 1)`-subset `A ⊆ ι`, `ballWeight G A H` is CONSTANT across ALL `H ∈ A.powersetCard p`! -/
theorem ball_weight_const_of_k_eq_char_add_one {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : 2 ≤ p)
    (hkq : p + 1 ≤ Fintype.card K - 1)
    (h2k : 2 * (p + 1) - 3 ≤ Fintype.card K + 2)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin (p + 1)) ι K)
    (hG : ∀ f : Fin (p + 1) → ι, Function.Injective f → detCols G f ≠ 0)
    (A : Finset ι) (hA : A.card = 2 * p - 1)
    {H₁ H₂ : Finset ι} (hH₁A : H₁ ⊆ A) (hH₁ : H₁.card = p)
    (hH₂A : H₂ ⊆ A) (hH₂ : H₂.card = p) :
    ballWeight G A H₁ = ballWeight G A H₂ := by
  have hk3 : 3 ≤ p + 1 := by omega
  have hA' : A.card = 2 * (p + 1) - 3 := by omega
  have htot : ∀ C₀ : Finset ι, C₀ ⊆ A → C₀.card = p →
      ballWeight G A C₀ = ∑ H ∈ A.powersetCard p, ballWeight G A H := by
    intro C₀ hC₀A hC₀
    have hlow := ball_weight_lower_block_vanish p hk3 le_rfl hkq h2k hN G hG A C₀ hA' hC₀A
      (by omega)
    have hsum := sum_ballSliceSum_eq_total (by omega : 1 ≤ p + 1) G A C₀
    rw [Finset.sum_range_succ] at hsum
    have h0 : ∑ j ∈ Finset.range p, ballSliceSum G A C₀ j = 0 :=
      Finset.sum_eq_zero fun j hj => hlow j (Finset.mem_range.mp hj)
    rw [h0, zero_add] at hsum
    have htop : ballSliceSum G A C₀ p = ballWeight G A C₀ := ballSliceSum_top G A C₀ hC₀A hC₀
    rw [htop] at hsum
    simpa using hsum
  rw [htot H₁ hH₁A hH₁, htot H₂ hH₂A hH₂]

/-- Helper: `detH G H hH w` is the evaluation at column `fun i => G i w` of a linear functional
`detHLin G H hH : (Fin k → K) →ₗ[K] K` that vanishes on every column `G · x` with `x ∈ H`. -/
private noncomputable def detHLin {K ι : Type*} [Field K] [DecidableEq ι] [LinearOrder ι]
    {k : ℕ} (hk : 0 < k) (G : Matrix (Fin k) ι K) (H : Finset ι) (hH : H.card = k - 1) :
    (Fin k → K) →ₗ[K] K :=
  { toFun := fun v =>
      (Matrix.of fun i j : Fin k =>
        if hj : j.val < k - 1 then
          G i ((H.orderEmbOfFin hH) ⟨j.val, hj⟩)
        else v i).det
    map_add' := fun u v => by
      let last : Fin k := ⟨k - 1, by omega⟩
      let M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j =>
        if hj : j.val < k - 1 then
          G i ((H.orderEmbOfFin hH) ⟨j.val, hj⟩)
        else 0
      have heq : ∀ w : Fin k → K,
          (Matrix.of fun i j : Fin k =>
            if hj : j.val < k - 1 then
              G i ((H.orderEmbOfFin hH) ⟨j.val, hj⟩)
            else w i) = M.updateCol last w := by
        intro w
        ext i j
        by_cases hj : j = last
        · subst hj
          simp [last, Matrix.updateCol_self]
        · have hlt : j.val < k - 1 := by
            have hne : j.val ≠ k - 1 := fun h => hj (Fin.ext h)
            omega
          simp [M, hj, hlt, Matrix.updateCol_ne]
      rw [heq (u + v), heq u, heq v, Matrix.det_updateCol_add]
    map_smul' := fun c u => by
      let last : Fin k := ⟨k - 1, by omega⟩
      let M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j =>
        if hj : j.val < k - 1 then
          G i ((H.orderEmbOfFin hH) ⟨j.val, hj⟩)
        else 0
      have heq : ∀ w : Fin k → K,
          (Matrix.of fun i j : Fin k =>
            if hj : j.val < k - 1 then
              G i ((H.orderEmbOfFin hH) ⟨j.val, hj⟩)
            else w i) = M.updateCol last w := by
        intro w
        ext i j
        by_cases hj : j = last
        · subst hj
          simp [last, Matrix.updateCol_self]
        · have hlt : j.val < k - 1 := by
            have hne : j.val ≠ k - 1 := fun h => hj (Fin.ext h)
            omega
          simp [M, hj, hlt, Matrix.updateCol_ne]
      rw [heq (c • u), heq u, Matrix.det_updateCol_smul, smul_eq_mul, RingHom.id_apply] }

private lemma detHLin_apply_col {K ι : Type*} [Field K] [DecidableEq ι] [LinearOrder ι]
    {k : ℕ} (hk : 0 < k) (G : Matrix (Fin k) ι K) (H : Finset ι) (hH : H.card = k - 1) (w : ι) :
    detHLin hk G H hH (fun i => G i w) = detH G H hH w := by
  simp only [detHLin, LinearMap.coe_mk, AddHom.coe_mk, detH, detCols, colsH]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

private lemma detHLin_apply_mem {K ι : Type*} [Field K] [DecidableEq ι] [LinearOrder ι]
    {k : ℕ} (hk : 0 < k) (G : Matrix (Fin k) ι K) (H : Finset ι) (hH : H.card = k - 1)
    {x : ι} (hx : x ∈ H) :
    detHLin hk G H hH (fun i => G i x) = 0 := by
  rw [detHLin_apply_col]
  simp only [detH, detCols]
  have hx_range : x ∈ Set.range (H.orderEmbOfFin hH) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨idx, hidx⟩ := hx_range
  let j₁ : Fin k := ⟨idx.val, by omega⟩
  let j₂ : Fin k := ⟨k - 1, by omega⟩
  have hjne : j₁ ≠ j₂ := fun h => by
    have : idx.val = k - 1 := congr_arg Fin.val h
    omega
  refine Matrix.det_zero_of_column_eq hjne (fun i => ?_)
  simp only [Matrix.of_apply, colsH]
  have h1 : j₁.val < k - 1 := idx.isLt
  have h2 : ¬ (j₂.val < k - 1) := by simp [j₂]
  simp only [h1, h2, ↓reduceDIte]
  exact congr_arg (G i) (by simpa [j₁] using hidx)

/-- **Elementary Non-Existence of `[q + 2, p + 1]_q` MDS Codes via Ball-Weight Constancy**:
Over ANY finite field `K` of odd prime characteristic `p ≥ 3` with `|K| ≥ 3p - 3` (in particular,
EVERY odd non-prime finite field `q = p^h, h ≥ 2`), NO `[q + 2, p + 1]_q` MDS code exists!
Notice that this proof cleanly respects the characteristic-2 hyperoval exception (`p = 2, k = 3`),
where `2p - 2 = p` prevents choosing two distinct `p`-subsets inside `B`. -/
theorem no_mds_q_plus_2_of_k_eq_char_add_one {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p)
    (hq : 3 * p - 3 ≤ Fintype.card K)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = p + 1) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨G, hG⟩ := exists_mds_generator_matrix C (p + 1) hC_dim hmds
  have hkq : p + 1 ≤ Fintype.card K - 1 := by omega
  have h2k : 2 * (p + 1) - 3 ≤ Fintype.card K + 2 := by omega
  -- Pick a (2p - 2)-subset B ⊆ ι (which has |B| = 2p - 2 ≥ p + 1 since p ≥ 3).
  obtain ⟨B, _, hB_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (show 2 * p - 2 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ, hN]; omega)
  -- Pick a p-subset H₁ ⊆ B, an element x ∈ H₁, and an element y ∈ B \ H₁, and set H₂ = insert y (H₁.erase x).
  obtain ⟨H₁, hH₁B, hH₁_card⟩ := Finset.exists_subset_card_eq (s := B)
    (show p ≤ B.card by omega)
  obtain ⟨x, hxH₁⟩ := Finset.card_pos.mp (show 0 < H₁.card by omega)
  have hBdiff_pos : 0 < (B \ H₁).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH₁B, hB_card, hH₁_card]; omega
  obtain ⟨y, hyBH₁⟩ := Finset.card_pos.mp hBdiff_pos
  have hyB : y ∈ B := (Finset.mem_sdiff.mp hyBH₁).1
  have hyH₁ : y ∉ H₁ := (Finset.mem_sdiff.mp hyBH₁).2
  let H₂ : Finset ι := insert y (H₁.erase x)
  have hH₂B : H₂ ⊆ B := Finset.insert_subset_iff.mpr ⟨hyB, (Finset.erase_subset x H₁).trans hH₁B⟩
  have hH₂_card : H₂.card = p := by
    rw [Finset.card_insert_of_notMem (fun h => hyH₁ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hxH₁, hH₁_card]; omega
  have hxH₂ : x ∉ H₂ := by
    simp only [H₂, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨fun h => hyH₁ (h ▸ hxH₁), fun h _ => h rfl⟩
  -- Define nonzero constants α₁, α₂ independent of u ∈ univ \ B.
  have hH₁' : H₁.card = (p + 1) - 1 := by omega
  have hH₂' : H₂.card = (p + 1) - 1 := by omega
  let α₁ : K := (∏ w ∈ Finset.univ \ H₁, detH G H₁ hH₁' w) *
    (∏ w ∈ B \ H₁, detH G H₁ hH₁' w)
  let α₂ : K := (∏ w ∈ Finset.univ \ H₂, detH G H₂ hH₂' w) *
    (∏ w ∈ B \ H₂, detH G H₂ hH₂' w)
  have hα₁_ne : α₁ ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun w hw => hG _ (colsH_injective H₁ hH₁' w (Finset.mem_sdiff.mp hw).2))
    (Finset.prod_ne_zero_iff.mpr fun w hw => hG _ (colsH_injective H₁ hH₁' w (Finset.mem_sdiff.mp hw).2))
  have hα₂_ne : α₂ ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun w hw => hG _ (colsH_injective H₂ hH₂' w (Finset.mem_sdiff.mp hw).2))
    (Finset.prod_ne_zero_iff.mpr fun w hw => hG _ (colsH_injective H₂ hH₂' w (Finset.mem_sdiff.mp hw).2))
  -- For every u ∈ univ \ B, constancy on A_u = insert u B gives α₁ * detH H₁ u = α₂ * detH H₂ u.
  let L : (Fin (p + 1) → K) →ₗ[K] K := α₁ • detHLin (Nat.succ_pos p) G H₁ hH₁' - α₂ • detHLin (Nat.succ_pos p) G H₂ hH₂'
  have hL_van : ∀ u ∈ Finset.univ \ B, L (fun i => G i u) = 0 := by
    intro u hu
    have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
    let Au : Finset ι := insert u B
    have hAu_card : Au.card = 2 * p - 1 := by
      rw [Finset.card_insert_of_notMem huB, hB_card]; omega
    have hH₁Au : H₁ ⊆ Au := hH₁B.trans (Finset.subset_insert u B)
    have hH₂Au : H₂ ⊆ Au := hH₂B.trans (Finset.subset_insert u B)
    have hconst := ball_weight_const_of_k_eq_char_add_one p (by omega) hkq h2k hN G hG Au hAu_card
      hH₁Au hH₁_card hH₂Au hH₂_card
    simp only [ballWeight, hH₁', hH₂', ↓reduceDIte] at hconst
    have hinv_eq := inv_injective hconst
    have hprod_split : ∀ (H : Finset ι) (hHB : H ⊆ B) (hH' : H.card = p + 1 - 1),
        (∏ w ∈ Au \ H, detH G H hH' w) = detH G H hH' u * ∏ w ∈ B \ H, detH G H hH' w := by
      intro H hHB hH'
      have hu_not : u ∉ B \ H := fun h => huB (Finset.mem_sdiff.mp h).1
      rw [← Finset.prod_insert hu_not]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext w
      simp only [Au, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hwB, hwH⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hwB, hwH⟩
      · rintro (rfl | ⟨hwB, hwH⟩)
        · exact ⟨Or.inl rfl, fun h => huB (hHB h)⟩
        · exact ⟨Or.inr hwB, hwH⟩
    have hprod1 := hprod_split H₁ hH₁B hH₁'
    have hprod2 := hprod_split H₂ hH₂B hH₂'
    have heq : α₁ * detH G H₁ hH₁' u = α₂ * detH G H₂ hH₂' u := by
      have h1 : (∏ w ∈ Finset.univ \ H₁, detH G H₁ hH₁' w) * (∏ w ∈ Au \ H₁, detH G H₁ hH₁' w) =
          (∏ w ∈ Finset.univ \ H₂, detH G H₂ hH₂' w) * (∏ w ∈ Au \ H₂, detH G H₂ hH₂' w) := by
        convert hinv_eq using 2 <;> exact Finset.prod_congr (by ext w; simp) (fun _ _ => rfl)
      rw [hprod1, hprod2] at h1
      simp only [α₁, α₂]
      linear_combination h1
    simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, detHLin_apply_col]
    exact sub_eq_zero.mpr heq
  -- Since |univ \ B| = q + 2 - (2p - 2) = q - 2p + 4 ≥ p + 1, pick a (p + 1)-subset U ⊆ univ \ B.
  have hU_avail : p + 1 ≤ (Finset.univ \ B).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, hB_card]; omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hU_avail
  -- The columns {G · u | u ∈ U} form a basis of Fin (p + 1) → K.
  have hU_li : LinearIndependent K (fun u : U => (fun i : Fin (p + 1) => G i u.1)) := by
    let eU : Fin (p + 1) ≃ U := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hU_card])).symm
    have hf_inj : Function.Injective (fun j : Fin (p + 1) => (eU j).1) :=
      Subtype.val_injective.comp eU.injective
    have hdet_ne : detCols G (fun j : Fin (p + 1) => (eU j).1) ≠ 0 := hG _ hf_inj
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set M : Matrix (Fin (p + 1)) (Fin (p + 1)) K := Matrix.of fun i j => G i (eU j).1
    have hMmul : M.mulVec (fun j => c (eU j)) = 0 := by
      ext i
      have hi := congr_fun hc i
      have hsum : ∑ j : Fin (p + 1), c (eU j) * G i (eU j).1 = 0 := by
        have h1 := Equiv.sum_comp eU (fun u : U => c u * G i u.1)
        rw [h1]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hsum
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hc0 : (fun j : Fin (p + 1) => c (eU j)) = 0 := by
      have h := congr_arg M⁻¹.mulVec hMmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
      exact h
    intro u
    have h := congr_fun hc0 (eU.symm u)
    simpa using h
  have : Nonempty U := (Finset.card_pos.mp (by omega)).to_subtype
  have hU_span : Submodule.span K (Set.range (fun u : U => (fun i : Fin (p + 1) => G i u.1))) = ⊤ :=
    hU_li.span_eq_top_of_card_eq_finrank (by simp [Fintype.card_coe, hU_card])
  -- Therefore L = 0 identically on Fin (p + 1) → K!
  have hL0 : L = 0 := by
    apply LinearMap.ext_on_range hU_span
    intro u
    exact hL_van u.1 (hU_sub u.2)
  -- Evaluate L at column G · x (where x ∈ H₁ \ H₂): detH H₁ x = 0, detH H₂ x ≠ 0, contradiction!
  have hx_eval : L (fun i => G i x) = 0 := by rw [hL0]; rfl
  simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hx_eval
  rw [detHLin_apply_mem (by omega) G H₁ hH₁' hxH₁, mul_zero, zero_sub, neg_eq_zero,
    detHLin_apply_col] at hx_eval
  have hdet2_ne : detH G H₂ hH₂' x ≠ 0 := hG _ (colsH_injective H₂ hH₂' x hxH₂)
  exact mul_ne_zero hα₂_ne hdet2_ne hx_eval

/-! ## Section 3: Direct MDS-Generator `↔` `ℙ^r`-Arc Bridge & Stage 45–46 Docking -/

/-- **MDS Generator Matrix `⇒` `ℙ^r`-Arc**:
Every MDS generator matrix `G : Matrix (Fin (r + 1)) (Fin N) K` (`detCols G f ≠ 0` for all
injective `f : Fin (r + 1) → Fin N`) defines a `ℙ^r`-arc `p j = fun i => G i j` (any `≤ r + 1`
columns are linearly independent in `Fin (r + 1) → K`). -/
theorem mds_generator_cols_is_projective_arc {K : Type*} [Field K] {r N : ℕ}
    (hN : r + 1 ≤ N)
    (G : Matrix (Fin (r + 1)) (Fin N) K)
    (hG : ∀ f : Fin (r + 1) → Fin N, Function.Injective f → detCols G f ≠ 0) :
    ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent K (fun j : S => (fun i : Fin (r + 1) => G i j.1)) := by
  intro S hScard
  -- Extend S to a (r + 1)-subset T ⊇ S inside Fin N.
  have hcompl : (r + 1) - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint S R := Finset.disjoint_sdiff.mono_right hR_sub
  let T : Finset (Fin N) := S ∪ R
  have hT_card : T.card = r + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hR_card]; omega
  let eT : Fin (r + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hT_card])).symm
  have hT_li : LinearIndependent K (fun j : T => (fun i : Fin (r + 1) => G i j.1)) := by
    have hf_inj : Function.Injective (fun k : Fin (r + 1) => (eT k).1) :=
      Subtype.val_injective.comp eT.injective
    have hdet_ne : detCols G (fun k : Fin (r + 1) => (eT k).1) ≠ 0 := hG _ hf_inj
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set M : Matrix (Fin (r + 1)) (Fin (r + 1)) K := Matrix.of fun i k => G i (eT k).1
    have hMmul : M.mulVec (fun k => c (eT k)) = 0 := by
      ext i
      have hi := congr_fun hc i
      have hsum : ∑ k : Fin (r + 1), c (eT k) * G i (eT k).1 = 0 := by
        have h1 := Equiv.sum_comp eT (fun j : T => c j * G i j.1)
        rw [h1]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hsum
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hc0 : (fun k : Fin (r + 1) => c (eT k)) = 0 := by
      have h := congr_arg M⁻¹.mulVec hMmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
      exact h
    intro j
    have h := congr_fun hc0 (eT.symm j)
    simpa using h
  -- Restrict linear independence from T to S ⊆ T.
  let emb : S → T := fun j => ⟨j.1, Finset.mem_union_left R j.2⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (congr_arg (Subtype.val : T → Fin N) h)
  exact hT_li.comp emb hemb_inj

/-- **Unified MDS-Generator `↔` Stage 45/46 High-Dim Twisted Hypersurface Bridge**:
For ANY `[N, r + 1]_q` MDS generator matrix `G` (`r + 1 ≤ N`) and ANY field automorphism
`σ : K ≃+* K`, letting `p j = fun i => G i j`:
1. `p` is a `ℙ^r`-arc;
2. Whenever `N + (r + 1) ≤ finrank (twistedVeroneseDep σ p) + (r + 1)^2`, there exist `r + 1`
   linearly independent `(1, σ)`-hypersurfaces whose pure untwisted degree-`(r + 1)` determinantal
   hypersurface `detHypersurface M` vanishes on ALL `N` columns of `G`;
3. For any nondegenerate `M₀ ∈ twistedHypersurfaceSpace σ p` (`M₀.det ≠ 0`) and
   `M₁ ∈ twistedHypersurfaceSpace σ.symm p` with `(M₁.map σ)ᵀ` non-proportional to `M₀`,
   `(M₁.map σ)ᵀ ∈ twistedHypersurfaceSpace σ p` and their pencil degeneracy locus has size `≤ r + 1`. -/
theorem mds_code_high_dim_twisted_hypersurface_bridge {K : Type*} [Field K]
    (σ : K ≃+* K) {r N : ℕ} (hN : r + 1 ≤ N)
    (G : Matrix (Fin (r + 1)) (Fin N) K)
    (hG : ∀ f : Fin (r + 1) → Fin N, Function.Injective f → detCols G f ≠ 0) :
    let p : Fin N → Fin (r + 1) → K := fun j i => G i j
    (∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent K (fun j : S => p j.1)) ∧
    (N + (r + 1) ≤ Module.finrank K (twistedVeroneseDep σ p) + (r + 1) ^ 2 →
      ∃ M : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) K,
        (∀ k : Fin (r + 1), M k ∈ twistedHypersurfaceSpace σ p) ∧
        LinearIndependent K M ∧
        ∀ j : Fin N, detHypersurface M (p j) = 0) ∧
    (∀ {M₀ M₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) K},
      M₀ ∈ twistedHypersurfaceSpace σ p →
      M₁ ∈ twistedHypersurfaceSpace σ.symm p →
      M₀.det ≠ 0 →
      (∀ c : K, (M₁.map σ).transpose ≠ c • M₀) →
      (M₁.map σ).transpose ∈ twistedHypersurfaceSpace σ p ∧
      ∀ S₀ : Finset (Fin N),
        (∀ j ∈ S₀, ¬ LinearIndependent K ![M₀.transpose.mulVec (p j),
          (M₁.map σ).transpose.transpose.mulVec (p j)]) →
        S₀.card ≤ r + 1) := by
  intro p
  have harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent K (fun j : S => p j.1) :=
    mds_generator_cols_is_projective_arc hN G hG
  have hp_nz : ∀ j : Fin N, p j ≠ 0 := fun j =>
    (harc ({j} : Finset (Fin N)) (by simp)).ne_zero ⟨j, Finset.mem_singleton_self j⟩
  refine ⟨harc, ?_, ?_⟩
  · intro hdep
    exact exists_r_add_one_indep_twisted_hypersurfaces_det_vanish σ hp_nz hdep
  · intro M₀ M₁ hM₀ hM₁ hdet hnonprop
    exact high_dim_dual_twist_pencil_cap σ harc hM₀ hM₁ hdet hnonprop

/-- **Open-Frontier `[q + 2, p + 1 + d]_q` Dual Obstruction Bundle (`0 ≤ d ≤ p - 1`)**:
For any hypothetical `[q + 2, k]_q` MDS code (`k = p + 1 + d`, `0 ≤ d ≤ p - 1`, covering the open
frontier `k = 2p - 1` and `k = 2p` on non-prime odd fields such as `𝔽₂₅, 𝔽₂₇`), its generator
matrix `G` SIMULTANEOUSLY satisfies:
1. **Untwisted / Ball–Segre Side**: Exact lower-block vanishing (`S 0 = ... = S (p - 1) = 0`) and
   upper-block binomial locking (`S (p + r) = (-1)^(d + r) * C(d, r) * ballWeight G A C₀`);
2. **Twisted Frobenius / Stage 45–46 Side**: Every `r`-tuple `M` in `twistedHypersurfaceSpace σ p`
   whose singular rays are covered by a finite set `C` with `|C| * (p + d) + (p + 1 + d) ≤ q + 2`
   produces a zero-locus cap `|S₀| ≤ |C| * (p + d)`, zero linear compression for `elimCofactorVec M`,
   and near-global `G2` untwisting! -/
theorem mds_open_frontier_dual_obstruction_bundle {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (σ : K ≃+* K)
    {d : ℕ} (hd : d ≤ p - 1) (hp2 : 2 ≤ p)
    (hkq : p + 1 + d ≤ Fintype.card K - 1)
    (h2k : 2 * (p + 1 + d) - 3 ≤ Fintype.card K + 2)
    (G : Matrix (Fin (p + 1 + d)) (Fin (Fintype.card K + 2)) K)
    (hG : ∀ f : Fin (p + 1 + d) → Fin (Fintype.card K + 2), Function.Injective f → detCols G f ≠ 0) :
    let p_arc : Fin (Fintype.card K + 2) → Fin (p + 1 + d) → K := fun j i => G i j
    -- (1) Exact mod-p Ball-weight slice lock on every (2k - 3)-subset A and (k - 1)-subset C₀ ⊆ A
    (∀ A C₀ : Finset (Fin (Fintype.card K + 2)),
      A.card = 2 * (p + 1 + d) - 3 → C₀ ⊆ A → C₀.card = p + d →
      (∀ j < p, ballSliceSum G A C₀ j = 0) ∧
      (∀ r ≤ d, ballSliceSum G A C₀ (p + r) =
        (-1 : K) ^ (d + r) * ((Nat.choose d r : ℕ) : K) * ballWeight G A C₀)) ∧
    -- (2) Stage 45-46 arbitrary-dimension singular-ray near-global G2 untwisting & rigidity
    (∀ {M : Fin (p + d) → Matrix (Fin (p + d + 1)) (Fin (p + d + 1)) K}
       (e : Fin (p + 1 + d) ≃ Fin (p + d + 1)),
      let p_arc' : Fin (Fintype.card K + 2) → Fin (p + d + 1) → K := fun j i => p_arc j (e.symm i)
      (∀ i : Fin (p + d), M i ∈ twistedHypersurfaceSpace σ p_arc') →
      LinearIndependent K M →
      ∀ C : Finset (Fin (p + d) → K),
        (∀ c ∈ C, c ≠ 0) →
        (∀ c : Fin (p + d) → K, c ≠ 0 → (∑ i : Fin (p + d), c i • M i).det = 0 →
          ∃ c₀ ∈ C, ∃ t : K, t ≠ 0 ∧ c = t • c₀) →
        C.card * (p + d) + (p + d + 1) ≤ Fintype.card K + 2 →
        let S₀ : Finset (Fin (Fintype.card K + 2)) :=
          Finset.univ.filter (fun j => elimCofactorVec M (p_arc' j) = 0)
        S₀.card ≤ C.card * (p + d) ∧
        (∀ α : Fin (p + d + 1) → K, α ≠ 0 →
          ∃ j : Fin (Fintype.card K + 2),
            ∑ a : Fin (p + d + 1), α a * elimCofactorVec M (p_arc' j) a ≠ 0)) := by
  intro p_arc
  have hN : Fintype.card (Fin (Fintype.card K + 2)) = Fintype.card K + 2 := Fintype.card_fin _
  refine ⟨fun A C₀ hA hC₀A hC₀ =>
    ball_weight_upper_block_binomial_lock p hd hp2 hkq h2k hN G hG A C₀ hA hC₀A hC₀, ?_⟩
  intro M e p_arc' hM hM_li C hC_nz hC_cov hC_bound
  have hN_le : p + d + 1 ≤ Fintype.card K + 2 := by omega
  let G' : Matrix (Fin (p + d + 1)) (Fin (Fintype.card K + 2)) K :=
    Matrix.of fun i j => G (e.symm i) j
  have hG' : ∀ f : Fin (p + d + 1) → Fin (Fintype.card K + 2),
      Function.Injective f → detCols G' f ≠ 0 := by
    intro f hf
    simp only [detCols]
    have hmat : (Matrix.of fun i j => G' i (f j)) =
        (Matrix.of fun i j => G i (f (e j))).submatrix e.symm e.symm := by
      ext i j
      simp [G']
    rw [hmat, Matrix.det_submatrix_equiv_self]
    exact hG _ (hf.comp e.injective)
  have harc' : ∀ S : Finset (Fin (Fintype.card K + 2)), S.card ≤ p + d + 1 →
      LinearIndependent K (fun j : S => p_arc' j.1) :=
    mds_generator_cols_is_projective_arc hN_le G' hG'
  have hres := high_dim_singular_rays_near_global_untwist_and_rigidity σ harc' hM hM_li C
    hC_nz hC_cov hC_bound
  exact ⟨hres.1, hres.2.1⟩

end FiniteFieldFermat.Stage47
