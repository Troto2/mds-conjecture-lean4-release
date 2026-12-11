import FiniteFieldFermat.Stage10UnifiedC1C4

/-!
# Stage 11: Universal `p = 3` Sniper Family, Lucas Carry Boundary, and C6-A Veronese-2 Quadric Threshold

Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Section 1 — C4-C Universal `p = 3` Infinite-Family Sniper Identity (`P3SniperFamilyIdentity`)**:
   - `binomMod3 n c`: Sum of `C(n, k)` over `k ≤ n` with `k % 3 = c`, proved to satisfy the
     exact 6-periodic closed forms (`3 * B_0(6m+2) = 2^(6m+2) - 1`, `3 * B_2(6m+1) = 2^(6m+1) - 2`).
   - `p3_sniper_family_full`: For ALL `m ≥ 1` (arbitrary `r = 3m`, `N = 6m + 2`),
     `C(6m+2, 3m) - 2*C(6m+2, 3m-1) + ∑_{j=0}^{m-1} deltaZ(6m+2, 3m, 3j, 1) = 3m + 1`.
   - `p3_sniper_family_truncated`: For ALL `m ≥ 1`, omitting the bottom `k = 0` tier gives
     EXACTLY `0`, proving that for every `m ≥ 1` at `r = 3m, N = 6m + 2` all `m` tiers are
     strictly necessary to turn the Johnson–Schur lower bound positive (generalizing Stage 10's
     `m = 3, r = 9, N = 20` witness to an infinite family!).

2. **Section 2 — C4-A Universal Lucas Carry Boundary (`LucasCarryBoundary`)**:
   - `lucas_no_carry_below_p_sq`: For any prime `p`, `1 ≤ m ≤ p`, `r = m * p`, and
     `0 ≤ j₁ < j₂ < m`, `¬ (p ∣ C(r - 1 - j₁ * p, (j₂ - j₁) * p))` — proving zero Lucas carry
     for all pairwise `(r - 1)`-level Johnson composition coefficients whenever `r ≤ p^2`.
   - `lucas_first_carry_r12_p3`: Exact first carry boundary witness at `(p = 3, r = 12 > 3^2)`:
     `(3 ∣ C(11, 3)) ∧ (3 ∣ C(11, 6))`.

3. **Section 3 — C6-A Universal Veronese-2 Quadric Ideal Threshold (`Veronese2QuadricThreshold`)**:
   - `QuadIdx r`: Degree-2 monomial index type `{ q : Fin (r + 1) × Fin (r + 1) // q.1 ≤ q.2 }`
     with `card_quadIdx : Fintype.card (QuadIdx r) = Nat.choose (r + 2) 2`.
   - `veronese2Mat p`, `quadIdeal p`, `veronese2Dep p`: Degree-2 Veronese evaluation matrix,
     vanishing quadratic ideal, and Veronese-2 linear dependence space over ANY field `F`.
   - `veronese2_rank_nullity_duality`:
     `finrank (veronese2Dep p) + C(r + 2, 2) = N + finrank (quadIdeal p)`.
   - `exists_nonzero_veronese2Dep_of_quadIdeal`, `veronese2_dep_finrank_eq_one_at_threshold`,
     `exists_nonzero_veronese2Dep_on_variety`:
     Any `N`-point configuration on a variety `V ⊂ P^r(F)` with `h^0(I_V(2)) ≥ q` acquires a
     nonzero Veronese-2 linear dependence as soon as `N ≥ C(r + 2, 2) + 1 - q`, with exact
     dimension `1` at the threshold when `h^0(I_S(2)) = q`.
-/

namespace FiniteFieldFermat.Stage11

open Finset BigOperators
open scoped Matrix
open FiniteFieldFermat.Stage7

/-!
## Section 1: C4-C Universal `p = 3` Infinite-Family Sniper Identity
-/

section P3SniperFamilyIdentity

/-- Sum of binomial coefficients `C(n, k)` over `k ∈ range (n + 1)` with `k % 3 = c`. -/
def binomMod3 (n c : ℕ) : ℤ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 3 = c), (Nat.choose n k : ℤ)

private lemma binomMod3_eq_sum_ite (n c : ℕ) :
    binomMod3 n c = ∑ k ∈ Finset.range (n + 1), if k % 3 = c then (Nat.choose n k : ℤ) else 0 := by
  simp [binomMod3, Finset.sum_filter]

private lemma binomMod3_succ (n c : ℕ) (hc : c < 3) :
    binomMod3 (n + 1) c = binomMod3 n c + binomMod3 n ((c + 2) % 3) := by
  rw [binomMod3_eq_sum_ite, binomMod3_eq_sum_ite, binomMod3_eq_sum_ite]
  rw [Finset.sum_range_succ']
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          if (k + 1) % 3 = c then (Nat.choose (n + 1) (k + 1) : ℤ) else 0) =
        (∑ k ∈ Finset.range (n + 1),
          if (k + 1) % 3 = c then (Nat.choose n k : ℤ) else 0) +
        (∑ k ∈ Finset.range (n + 1),
          if (k + 1) % 3 = c then (Nat.choose n (k + 1) : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [Nat.choose_succ_succ]
  rw [hsplit]
  have hshift1 :
      (∑ k ∈ Finset.range (n + 1),
          if (k + 1) % 3 = c then (Nat.choose n k : ℤ) else 0) =
        ∑ k ∈ Finset.range (n + 1),
          if k % 3 = (c + 2) % 3 then (Nat.choose n k : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : (k + 1) % 3 = c ↔ k % 3 = (c + 2) % 3 := by omega
    simp [hiff]
  have hshift2 :
      (if 0 % 3 = c then (Nat.choose (n + 1) 0 : ℤ) else 0) +
        (∑ k ∈ Finset.range (n + 1),
          if (k + 1) % 3 = c then (Nat.choose n (k + 1) : ℤ) else 0) =
        ∑ k ∈ Finset.range (n + 1), if k % 3 = c then (Nat.choose n k : ℤ) else 0 := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp only [Nat.cast_zero, ite_self, add_zero]
    rw [Finset.sum_range_succ' (fun k => if k % 3 = c then (Nat.choose n k : ℤ) else 0) n]
    simp [Nat.choose_zero_right, add_comm]
  rw [hshift1]
  linarith

private lemma binomMod3_zero :
    binomMod3 0 0 = 1 ∧ binomMod3 0 1 = 0 ∧ binomMod3 0 2 = 0 := by
  decide

/-- Exact 6-periodic closed forms for `(3 * B_0(6m), 3 * B_1(6m), 3 * B_2(6m))`. -/
lemma three_mul_binomMod3_6m (m : ℕ) :
    3 * binomMod3 (6 * m) 0 = (2 : ℤ) ^ (6 * m) + 2 ∧
    3 * binomMod3 (6 * m) 1 = (2 : ℤ) ^ (6 * m) - 1 ∧
    3 * binomMod3 (6 * m) 2 = (2 : ℤ) ^ (6 * m) - 1 := by
  induction m with
  | zero =>
    obtain ⟨h0, h1, h2⟩ := binomMod3_zero
    simp [h0, h1, h2]
  | succ m ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    have hstep : 6 * (m + 1) = 6 * m + 6 := by ring
    rw [hstep]
    have r1_0 := binomMod3_succ (6 * m) 0 (by omega)
    have r1_1 := binomMod3_succ (6 * m) 1 (by omega)
    have r1_2 := binomMod3_succ (6 * m) 2 (by omega)
    have r2_0 := binomMod3_succ (6 * m + 1) 0 (by omega)
    have r2_1 := binomMod3_succ (6 * m + 1) 1 (by omega)
    have r2_2 := binomMod3_succ (6 * m + 1) 2 (by omega)
    have r3_0 := binomMod3_succ (6 * m + 2) 0 (by omega)
    have r3_1 := binomMod3_succ (6 * m + 2) 1 (by omega)
    have r3_2 := binomMod3_succ (6 * m + 2) 2 (by omega)
    have r4_0 := binomMod3_succ (6 * m + 3) 0 (by omega)
    have r4_1 := binomMod3_succ (6 * m + 3) 1 (by omega)
    have r4_2 := binomMod3_succ (6 * m + 3) 2 (by omega)
    have r5_0 := binomMod3_succ (6 * m + 4) 0 (by omega)
    have r5_1 := binomMod3_succ (6 * m + 4) 1 (by omega)
    have r5_2 := binomMod3_succ (6 * m + 4) 2 (by omega)
    have r6_0 := binomMod3_succ (6 * m + 5) 0 (by omega)
    have r6_1 := binomMod3_succ (6 * m + 5) 1 (by omega)
    have r6_2 := binomMod3_succ (6 * m + 5) 2 (by omega)
    norm_num at r1_0 r1_1 r1_2 r2_0 r2_1 r2_2 r3_0 r3_1 r3_2 r4_0 r4_1 r4_2 r5_0 r5_1 r5_2 r6_0 r6_1 r6_2
    have hpow : (2 : ℤ) ^ (6 * m + 6) = 64 * (2 : ℤ) ^ (6 * m) := by ring
    rw [hpow]
    constructor <;> [linarith; constructor <;> linarith]

/-- Exact closed forms at `n = 6m + 1` and `n = 6m + 2`. -/
lemma three_mul_binomMod3_6m_add_1_and_2 (m : ℕ) :
    3 * binomMod3 (6 * m + 1) 2 = (2 : ℤ) ^ (6 * m + 1) - 2 ∧
    3 * binomMod3 (6 * m + 2) 0 = (2 : ℤ) ^ (6 * m + 2) - 1 := by
  obtain ⟨h0, h1, h2⟩ := three_mul_binomMod3_6m m
  have r1_0 := binomMod3_succ (6 * m) 0 (by omega)
  have r1_2 := binomMod3_succ (6 * m) 2 (by omega)
  have r2_0 := binomMod3_succ (6 * m + 1) 0 (by omega)
  norm_num at r1_0 r1_2 r2_0
  have hp1 : (2 : ℤ) ^ (6 * m + 1) = 2 * (2 : ℤ) ^ (6 * m) := by ring
  have hp2 : (2 : ℤ) ^ (6 * m + 2) = 4 * (2 : ℤ) ^ (6 * m) := by ring
  rw [hp1, hp2]
  constructor <;> linarith

/-- Absorption identity for weighted mod-3 binomial sum:
    `∑_{k ≤ n+1, 3 ∣ k} k * C(n+1, k) = (n + 1) * B_2(n)`. -/
private lemma sum_weighted_binomMod3_zero (n : ℕ) :
    (∑ k ∈ (Finset.range (n + 2)).filter (fun k => k % 3 = 0),
        (k : ℤ) * (Nat.choose (n + 1) k : ℤ)) =
      ((n + 1 : ℕ) : ℤ) * binomMod3 n 2 := by
  rw [binomMod3_eq_sum_ite, Finset.mul_sum]
  rw [Finset.sum_filter, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, ite_self, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hiff : (k + 1) % 3 = 0 ↔ k % 3 = 2 := by omega
  by_cases hk : k % 3 = 2
  · have hk' : (k + 1) % 3 = 0 := hiff.mpr hk
    simp only [hk, hk', ↓reduceIte]
    have habs : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
      have h := Nat.add_one_mul_choose_eq n k
      linarith
    exact_mod_cast habs
  · have hk' : ¬ ((k + 1) % 3 = 0) := fun h => hk (hiff.mp h)
    simp [hk, hk']

/-- Exact linear-weighted mod-3 sum at `N = 6m + 2`:
    `∑_{k ≤ 6m+2, 3 ∣ k} (3m + 1 - k) * C(6m + 2, k) = 3m + 1`. -/
theorem sum_linear_binomMod3_6m_add_2 (m : ℕ) :
    (∑ k ∈ (Finset.range (6 * m + 3)).filter (fun k => k % 3 = 0),
        ((3 * m + 1 : ℤ) - (k : ℤ)) * (Nat.choose (6 * m + 2) k : ℤ)) =
      (3 * m + 1 : ℤ) := by
  have hsplit :
      (∑ k ∈ (Finset.range (6 * m + 3)).filter (fun k => k % 3 = 0),
          ((3 * m + 1 : ℤ) - (k : ℤ)) * (Nat.choose (6 * m + 2) k : ℤ)) =
        (3 * m + 1 : ℤ) * binomMod3 (6 * m + 2) 0 -
        (∑ k ∈ (Finset.range (6 * m + 3)).filter (fun k => k % 3 = 0),
          (k : ℤ) * (Nat.choose (6 * m + 2) k : ℤ)) := by
    rw [binomMod3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have hw := sum_weighted_binomMod3_zero (6 * m + 1)
  have h62 : 6 * m + 1 + 1 = 6 * m + 2 := by omega
  have h63 : 6 * m + 1 + 2 = 6 * m + 3 := by omega
  rw [h62, h63] at hw
  rw [hw]
  obtain ⟨hb1, hb2⟩ := three_mul_binomMod3_6m_add_1_and_2 m
  have hp : (2 : ℤ) ^ (6 * m + 2) = 2 * (2 : ℤ) ^ (6 * m + 1) := by ring
  have hcast : ((6 * m + 2 : ℕ) : ℤ) = 2 * (3 * m + 1 : ℤ) := by push_cast; ring
  rw [hcast]
  nlinarith

/-- Reindexing the mod-3 filter on `range (6m + 3)` as `j ∈ range (2m + 1) ↦ 3 * j`. -/
private lemma sum_filter_mod3_eq_sum_range (m : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ (Finset.range (6 * m + 3)).filter (fun k => k % 3 = 0), f k) =
      ∑ j ∈ Finset.range (2 * m + 1), f (3 * j) := by
  symm
  refine Finset.sum_nbij (fun j => 3 * j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    dsimp only at h
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k / 3, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  · intro j _; rfl

/-- **Universal `p = 3` Full-Tier Sniper Family Identity (All `m ≥ 1`, `r = 3m`, `N = 6m + 2`, `d = 1`)**:
    The full `m`-tier Johnson–Schur lower bound at `(p = 3, r = 3m, d = 1, N = 6m + 2)` equals
    EXACTLY `3m + 1` for EVERY `m ≥ 1`! -/
theorem p3_sniper_family_full (m : ℕ) (hm : 1 ≤ m) :
    (Nat.choose (6 * m + 2) (3 * m) : ℤ) - 2 * (Nat.choose (6 * m + 2) (3 * m - 1) : ℤ) +
      ∑ j ∈ Finset.range m, deltaZ (6 * m + 2) (3 * m) (3 * j) 1 =
      (3 * m + 1 : ℤ) := by
  let A : ℕ → ℤ := fun k => ((3 * m + 1 : ℤ) - (k : ℤ)) * (Nat.choose (6 * m + 2) k : ℤ)
  have hdelta : ∀ j ∈ Finset.range m,
      deltaZ (6 * m + 2) (3 * m) (3 * j) 1 =
        A (3 * j) - (if j = 0 then 0 else A (3 * j - 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold deltaZ
    simp only [Nat.choose_one_right]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [mul_zero, ↓reduceIte, sub_zero, Nat.sub_zero, A]
      push_cast; ring
    · have h3j0 : ¬ (3 * j = 0) := by omega
      simp only [hj0, h3j0, ↓reduceIte, A]
      have hc1 : ((3 * m + 1 - 3 * j : ℕ) : ℤ) = (3 * m + 1 : ℤ) - ((3 * j : ℕ) : ℤ) := by
        omega
      have hc2 : ((3 * m + 1 + 1 - 3 * j : ℕ) : ℤ) = (3 * m + 1 : ℤ) - ((3 * j - 1 : ℕ) : ℤ) := by
        omega
      rw [hc1, hc2]
  have hnaive :
      (Nat.choose (6 * m + 2) (3 * m) : ℤ) - 2 * (Nat.choose (6 * m + 2) (3 * m - 1) : ℤ) =
        A (3 * m) - A (3 * m - 1) := by
    simp only [A]
    have h3m1 : ((3 * m - 1 : ℕ) : ℤ) = (3 * m : ℤ) - 1 := by omega
    rw [h3m1]
    push_cast; ring
  rw [Finset.sum_congr rfl hdelta, hnaive, Finset.sum_sub_distrib]
  have hsumA1 :
      A (3 * m) + ∑ j ∈ Finset.range m, A (3 * j) =
        ∑ j ∈ Finset.range (m + 1), A (3 * j) := by
    rw [Finset.sum_range_succ, add_comm]
  have hsumA2 :
      A (3 * m - 1) + ∑ j ∈ Finset.range m, (if j = 0 then 0 else A (3 * j - 1)) =
        ∑ j ∈ Finset.Ico 1 (m + 1), A (3 * j - 1) := by
    have h1 : (∑ j ∈ Finset.range m, if j = 0 then 0 else A (3 * j - 1)) =
        ∑ j ∈ Finset.Ico 1 m, A (3 * j - 1) := by
      have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hj0 : j ≠ 0 := by omega
      simp [hj0]
    rw [h1, Finset.sum_Ico_succ_top hm, add_comm]
  have hsym :
      -(∑ j ∈ Finset.Ico 1 (m + 1), A (3 * j - 1)) =
        ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1), A (3 * j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun j => 2 * m + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨2 * m + 1 - j, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Ico]
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      simp only [A]
      have hidx : 6 * m + 2 - (3 * j - 1) = 3 * (2 * m + 1 - j) := by omega
      have hle : 3 * j - 1 ≤ 6 * m + 2 := by omega
      have hch : Nat.choose (6 * m + 2) (3 * j - 1) = Nat.choose (6 * m + 2) (3 * (2 * m + 1 - j)) := by
        rw [← hidx, Nat.choose_symm hle]
      rw [hch, ← neg_mul]
      have hcoef : -((3 * m + 1 : ℤ) - ((3 * j - 1 : ℕ) : ℤ)) =
          (3 * m + 1 : ℤ) - ((3 * (2 * m + 1 - j) : ℕ) : ℤ) := by omega
      rw [hcoef]
  have hglue :
      (∑ j ∈ Finset.range (m + 1), A (3 * j)) +
        ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1), A (3 * j) =
        ∑ j ∈ Finset.range (2 * m + 1), A (3 * j) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_Ico_consecutive (fun j => A (3 * j)) (Nat.zero_le (m + 1)) (by omega)
  have hfinal : (∑ j ∈ Finset.range (2 * m + 1), A (3 * j)) = (3 * m + 1 : ℤ) := by
    rw [← sum_filter_mod3_eq_sum_range m A]
    exact sum_linear_binomMod3_6m_add_2 m
  linarith

/-- **Universal `p = 3` Truncated-Tier Vanishing Theorem (All `m ≥ 1`, `r = 3m`, `N = 6m + 2`, `d = 1`)**:
    Omitting the bottom `k = 0` tier makes the `(m - 1)`-tier Johnson–Schur lower bound
    EXACTLY `0` for EVERY `m ≥ 1`, proving that all `m` tiers are strictly required to cross
    into positivity (`3m + 1`) at `N = 6m + 2`. -/
theorem p3_sniper_family_truncated (m : ℕ) (hm : 1 ≤ m) :
    (Nat.choose (6 * m + 2) (3 * m) : ℤ) - 2 * (Nat.choose (6 * m + 2) (3 * m - 1) : ℤ) +
      ∑ j ∈ Finset.Ico 1 m, deltaZ (6 * m + 2) (3 * m) (3 * j) 1 = 0 := by
  have hfull := p3_sniper_family_full m hm
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hfull
  have hdz0 : deltaZ (6 * m + 2) (3 * m) (3 * 0) 1 = (3 * m + 1 : ℤ) := by
    unfold deltaZ
    simp only [mul_zero, ↓reduceIte, sub_zero, Nat.sub_zero, Nat.choose_one_right,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    push_cast; ring
  rw [hdz0] at hfull
  linarith

end P3SniperFamilyIdentity

/-!
## Section 2: C4-A Universal Lucas Carry Boundary (`r ≤ p^2` Zero-Carry vs `r = 12, p = 3` First Carry)
-/

section LucasCarryBoundary

/-- **Universal Zero-Carry Theorem (`r ≤ p^2`)**:
    For any prime `p`, `1 ≤ m ≤ p`, `r = m * p`, and any pair of distinct Johnson tiers
    `k₁ = j₁ * p < k₂ = j₂ * p` (`0 ≤ j₁ < j₂ < m`), the `(r - 1)`-level pairwise composition
    coefficient `C(r - 1 - k₁, k₂ - k₁)` is ALWAYS nonzero modulo `p` (zero Lucas carry!). -/
theorem lucas_no_carry_below_p_sq (p m j₁ j₂ : ℕ) (hp : p.Prime)
    (hm : m ≤ p) (h12 : j₁ < j₂) (h2m : j₂ < m) :
    ¬ (p ∣ Nat.choose (m * p - 1 - j₁ * p) ((j₂ - j₁) * p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hj1m : j₁ + 1 ≤ m := by omega
  have hsub : m * p - 1 - j₁ * p = (m - 1 - j₁) * p + (p - 1) := by
    have hmul : (m - 1 - j₁) * p + p + j₁ * p = m * p := by
      have h1 : (m - 1 - j₁) + 1 + j₁ = m := by omega
      calc (m - 1 - j₁) * p + p + j₁ * p
          = ((m - 1 - j₁) + 1 + j₁) * p := by ring
        _ = m * p := by rw [h1]
    omega
  rw [hsub]
  have hmod :
      Nat.choose ((m - 1 - j₁) * p + (p - 1)) ((j₂ - j₁) * p) ≡
        Nat.choose (m - 1 - j₁) (j₂ - j₁) [MOD p] := by
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := (m - 1 - j₁) * p + (p - 1)) (k := (j₂ - j₁) * p) (p := p)
    have hdiv1 : ((m - 1 - j₁) * p + (p - 1)) / p = m - 1 - j₁ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod1 : ((m - 1 - j₁) * p + (p - 1)) % p = p - 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv2 : ((j₂ - j₁) * p) / p = j₂ - j₁ := Nat.mul_div_cancel _ hp_pos
    have hmod2 : ((j₂ - j₁) * p) % p = 0 := Nat.mul_mod_left _ _
    rw [hdiv1, hmod1, hdiv2, hmod2, Nat.choose_zero_right, one_mul] at hluc
    exact hluc
  intro hdvd
  have h0 : Nat.choose (m - 1 - j₁) (j₂ - j₁) % p = 0 := by
    rw [← hmod]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hpdvd : p ∣ Nat.choose (m - 1 - j₁) (j₂ - j₁) := Nat.dvd_of_mod_eq_zero h0
  have hle : j₂ - j₁ ≤ m - 1 - j₁ := by omega
  have hlt : m - 1 - j₁ < p := by omega
  have hfac : (m - 1 - j₁).factorial =
      Nat.choose (m - 1 - j₁) (j₂ - j₁) * (j₂ - j₁).factorial * (m - 1 - j₁ - (j₂ - j₁)).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial hle
    linarith
  have hpfac : p ∣ (m - 1 - j₁).factorial := by
    rw [hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpdvd _) _
  have hle_p : p ≤ m - 1 - j₁ := (hp.dvd_factorial).mp hpfac
  omega

/-- Exact first Lucas carry witness above `p^2`: at `(p = 3, r = 12 > 3^2)`,
    `(0, 3)` and `(0, 6)` both vanish modulo `3` (`C(11, 3) = 165`, `C(11, 6) = 462`). -/
theorem lucas_first_carry_r12_p3 :
    (3 ∣ Nat.choose 11 3) ∧ (3 ∣ Nat.choose 11 6) := by
  decide

end LucasCarryBoundary

/-!
## Section 3: C6-A Universal Veronese-2 Linear Dependence & Quadric Ideal Threshold (`P^r(F)`)
-/

section Veronese2QuadricThreshold

variable {F : Type*} [Field F]

/-- Index type for homogeneous degree-2 monomials `X_a X_b` (`0 ≤ a ≤ b ≤ r`) in `P^r`. -/
abbrev QuadIdx (r : ℕ) := { q : Fin (r + 1) × Fin (r + 1) // q.1 ≤ q.2 }

/-- Exact count of homogeneous degree-2 monomials in `r + 1` variables: `C(r + 2, 2)`. -/
theorem card_quadIdx (r : ℕ) : Fintype.card (QuadIdx r) = Nat.choose (r + 2) 2 := by
  have hcard :
      Fintype.card (QuadIdx r) =
        ∑ a : Fin (r + 1), (r + 1 - a.val) := by
    rw [Fintype.card_subtype]
    have hfilt :
        (Finset.univ.filter (fun q : Fin (r + 1) × Fin (r + 1) => q.1 ≤ q.2)) =
          (Finset.univ.sigma (fun a : Fin (r + 1) =>
            Finset.univ.filter (fun b : Fin (r + 1) => a ≤ b))).map
            ⟨fun x => (x.1, x.2), fun x y h => by
              cases x; cases y; simp only [Prod.mk.injEq] at h; simp [h.1, h.2]⟩ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, Sigma.exists]
      constructor
      · intro h; exact ⟨a, b, h, rfl⟩
      · rintro ⟨a', b', h, hEq⟩; cases hEq; exact h
    rw [hfilt, Finset.card_map, Finset.card_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : (Finset.univ.filter (fun b : Fin (r + 1) => a ≤ b)).card =
        (Finset.Ico a.val (r + 1)).card := by
      refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_filter] at hb
        rw [Finset.mem_Ico]
        exact ⟨hb.2, b.isLt⟩
      · intro b₁ _ b₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
    rw [heq, Nat.card_Ico]
  rw [hcard]
  clear hcard
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    have h : Nat.choose (r + 2 + 1) 2 = Nat.choose (r + 2) 1 + Nat.choose (r + 2) 2 :=
      Nat.choose_succ_succ (r + 2) 1
    simp only [Nat.choose_one_right] at h
    have hr3 : r + 1 + 2 = r + 2 + 1 := by omega
    rw [hr3, h]

/-- The `C(r + 2, 2) × N` Veronese-2 evaluation matrix of `N` points `p : Fin N → (Fin (r + 1) → F)`:
    column `j` is the degree-2 Veronese image `ν₂(p_j)`. -/
def veronese2Mat {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    Matrix (QuadIdx r) (Fin N) F :=
  Matrix.of fun q j => p j q.1.1 * p j q.1.2

/-- The vanishing quadratic ideal `H^0(I_S(2))` of the point set `S = {p_j}`:
    all homogeneous degree-2 forms `∑_{a ≤ b} c_{ab} X_a X_b` vanishing at every `p_j`. -/
noncomputable def quadIdeal {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    Submodule F (QuadIdx r → F) :=
  LinearMap.ker (veronese2Mat p).transpose.mulVecLin

/-- The Veronese-2 linear dependence space on `S = {p_j}`:
    all weight vectors `λ : Fin N → F` with `∑_j λ_j ν₂(p_j) = 0`. -/
noncomputable def veronese2Dep {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    Submodule F (Fin N → F) :=
  LinearMap.ker (veronese2Mat p).mulVecLin

/-- **Exact Veronese-2 Rank-Nullity Duality (All `r, N`, All Fields `F`)**:
    `dim(veronese2Dep p) + C(r + 2, 2) = N + dim(quadIdeal p)`. -/
theorem veronese2_rank_nullity_duality {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    Module.finrank F (veronese2Dep p) + Nat.choose (r + 2) 2 =
      N + Module.finrank F (quadIdeal p) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (veronese2Mat p).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (veronese2Mat p).transpose.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  rw [Module.finrank_pi, Fintype.card_eq_sum_ones] at h2
  have hcard : (∑ _ : QuadIdx r, (1 : ℕ)) = Nat.choose (r + 2) 2 := by
    rw [← Fintype.card_eq_sum_ones, card_quadIdx]
  rw [hcard] at h2
  have hrk :
      Module.finrank F (LinearMap.range (veronese2Mat p).mulVecLin) =
        Module.finrank F (LinearMap.range (veronese2Mat p).transpose.mulVecLin) := by
    change (veronese2Mat p).rank = (veronese2Mat p).transpose.rank
    exact (Matrix.rank_transpose (veronese2Mat p)).symm
  change Module.finrank F (LinearMap.ker (veronese2Mat p).mulVecLin) + Nat.choose (r + 2) 2 =
    N + Module.finrank F (LinearMap.ker (veronese2Mat p).transpose.mulVecLin)
  omega

/-- **Universal Quadric-Ideal Lower Bound on Veronese-2 Syzygies**:
    If `q ≤ h^0(I_S(2))` and `N ≥ C(r + 2, 2) + 1 - q`, then `S` admits a nonzero
    Veronese-2 linear dependence `λ ≠ 0` (`∑_j λ_j ν₂(p_j) = 0`). -/
theorem exists_nonzero_veronese2Dep_of_quadIdeal {r N q : ℕ}
    (p : Fin N → Fin (r + 1) → F)
    (hq : q ≤ Module.finrank F (quadIdeal p))
    (hN : Nat.choose (r + 2) 2 + 1 ≤ N + q) :
    ∃ lam ∈ veronese2Dep p, lam ≠ 0 := by
  have hdu := veronese2_rank_nullity_duality p
  have hpos : 0 < Module.finrank F (veronese2Dep p) := by omega
  have hnt : Nontrivial (veronese2Dep p) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨lam, hlam⟩, hne⟩ := exists_ne (0 : veronese2Dep p)
  refine ⟨lam, hlam, ?_⟩
  intro h0
  apply hne
  ext i
  simp [h0]

/-- **Exact Dimension-1 Theorem at the Quadric Threshold**:
    When `h^0(I_S(2)) = q` and `N + q = C(r + 2, 2) + 1` (i.e., `N = C(r + 2, 2) + 1 - q`),
    the Veronese-2 linear dependence space has EXACT dimension `1`. -/
theorem veronese2_dep_finrank_eq_one_at_threshold {r N q : ℕ}
    (p : Fin N → Fin (r + 1) → F)
    (hq : Module.finrank F (quadIdeal p) = q)
    (hN : N + q = Nat.choose (r + 2) 2 + 1) :
    Module.finrank F (veronese2Dep p) = 1 := by
  have hdu := veronese2_rank_nullity_duality p
  omega

/-- **Variety Containment Monotonicity (`I_V(2) ≤ I_S(2)`)**:
    If every quadric `Q ∈ I_V` vanishes on all `N` points `p_j`, then `I_V ≤ quadIdeal p`. -/
theorem variety_quadIdeal_le_point_quadIdeal {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F)
    (I_V : Submodule F (QuadIdx r → F))
    (hvanish : ∀ Q ∈ I_V, ∀ j : Fin N, ∑ q : QuadIdx r, Q q * (p j q.1.1 * p j q.1.2) = 0) :
    I_V ≤ quadIdeal p := by
  intro Q hQ
  change (veronese2Mat p).transpose.mulVecLin Q = 0
  ext j
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    veronese2Mat, Matrix.of_apply, Pi.zero_apply]
  have hv := hvanish Q hQ j
  convert hv using 1
  refine Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- **End-to-End C6-A Algebraic Core (Any Variety `V ⊂ P^r(F)`, Any Field `F`)**:
    If `N` points `p_1, …, p_N` lie on a variety `V ⊂ P^r(F)` whose vanishing quadratic ideal
    `I_V(2)` has dimension `q`, then as soon as `N ≥ C(r + 2, 2) + 1 - q`, the Veronese-2
    images `ν₂(p_1), …, ν₂(p_N)` are linearly dependent (`∃ λ ≠ 0, ∑ λ_j ν₂(p_j) = 0`). -/
theorem exists_nonzero_veronese2Dep_on_variety {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F)
    (I_V : Submodule F (QuadIdx r → F))
    (hvanish : ∀ Q ∈ I_V, ∀ j : Fin N, ∑ q : QuadIdx r, Q q * (p j q.1.1 * p j q.1.2) = 0)
    (hN : Nat.choose (r + 2) 2 + 1 ≤ N + Module.finrank F I_V) :
    ∃ lam ∈ veronese2Dep p, lam ≠ 0 := by
  have hle := variety_quadIdeal_le_point_quadIdeal p I_V hvanish
  have hq : Module.finrank F I_V ≤ Module.finrank F (quadIdeal p) :=
    Submodule.finrank_mono hle
  exact exists_nonzero_veronese2Dep_of_quadIdeal p hq hN

end Veronese2QuadricThreshold

end FiniteFieldFermat.Stage11
