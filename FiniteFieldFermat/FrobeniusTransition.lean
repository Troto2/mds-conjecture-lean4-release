/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds
import FiniteFieldFermat.WeightedOrthogonalBound
import FiniteFieldFermat.MinZeroSumBound

/-!
# Frobenius Phase Transition (`p ≤ k`) and Characteristic-2 / `𝔽_{p^m}` Orthogonal Codes

This module completes the theoretical picture of Conjecture 1 in the regime `p ≤ k`:

1. `k_orthogonal_binary_code_bound`: over any field of characteristic `2` (in particular
   `𝔽_2` and `𝔽_{2^m}`), multilinear `k`-orthogonal (e.g. triorthogonal) binary codes with
   `w = 1` obey `k * dim U ≤ |ι| + (k - 2) * (|ι| / 2) + (k - 2)`.
2. `power_sum_truncated_bound_of_char_le`: for any field of characteristic `p ≥ 3` and
   any `k ≥ 2`, truncating to `k' := min k (p - 1)` unconditionally yields
   `k' * dim U ≤ |ι| + (k' - 2) * (|ι| / s₀) + (k' - 2)` even over the prime field `𝔽_p`.
3. `frobenius_twist_orth_of_pow_succ`: over any non-prime extension `K ≠ 𝔽_p` (i.e. `∃ α : K, α^p ≠ α`),
   vanishing of the `(p + 1)`-th power sum `∑ a, w a * (x a)^(p + 1) = 0` polarizes cleanly
   to the Frobenius-twist orthogonality `∑ a, w a * (x a)^p * (y a) = 0` (for `p = 2` over `𝔽_4`,
   this is precisely Hermitian self-orthogonality!).
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

section BinaryAndTruncated

/-- **Theorem 3A (Characteristic-2 Multilinear `k`-Orthogonal / Triorthogonal Code Bound)**:
    Over any field `K` of characteristic `2` (e.g. `𝔽_2`), an unweighted multilinear
    `k`-orthogonal code (`⟨U^i, U^j⟩_1 = 0` for `1 ≤ i, j`, `i + j ≤ k`) satisfies
    `k * finrank K U ≤ |ι| + (k - 2) * (|ι| / 2) + (k - 2)`. -/
theorem k_orthogonal_binary_code_bound [Field K] [Fintype ι] [DecidableEq ι]
    (hchar : ringChar K = 2) (U : Submodule K (ι → K)) {k : ℕ} (hk : 2 ≤ k)
    (horth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair (fun _ => (1 : K)) x y = 0) :
    k * Module.finrank K U ≤
      Fintype.card ι + (k - 2) * (Fintype.card ι / 2) + (k - 2) := by
  have hw : MinZeroSumSize (fun _ : ι => (1 : K)) 2 := by
    have h := minZeroSumSize_unweighted (K := K) (ι := ι) (by omega)
    rwa [hchar] at h
  exact weighted_fermat_N_div_k_minZeroSum_general (by omega) hw U hk horth

/-- **Theorem 3B (Truncated Polarization Bound for `3 ≤ char K ≤ k`)**:
    Over any field `K` of prime characteristic `p ≥ 3` and any `w` with `MinZeroSumSize w s₀`,
    vanishing of power sums `∑ a, w a * (x a)^j = 0` for `2 ≤ j ≤ k` yields the bound
    at truncated degree `k' := min k (p - 1)`. -/
theorem power_sum_truncated_bound_of_char_le [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → K} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hw : MinZeroSumSize w s₀)
    (U : Submodule K (ι → K)) {k : ℕ} (hk : 2 ≤ k) (hp : 3 ≤ ringChar K)
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ j = 0) :
    let k' := min k (ringChar K - 1)
    k' * Module.finrank K U ≤
      Fintype.card ι + (k' - 2) * (Fintype.card ι / s₀) + (k' - 2) := by
  intro k'
  have hk' : 2 ≤ k' := le_min hk (by omega)
  have hfact : (Nat.factorial k' : K) ≠ 0 := by
    intro hzero
    rw [ringChar.spec] at hzero
    have : NeZero (ringChar K) := ⟨by omega⟩
    have hprime : Nat.Prime (ringChar K) := (CharP.char_is_prime_of_pos K (ringChar K)).out
    have hdvd := (Nat.Prime.dvd_factorial hprime).mp hzero
    have hle : k' ≤ ringChar K - 1 := min_le_right _ _
    omega
  have hpow' : ∀ j : ℕ, 2 ≤ j → j ≤ k' → ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ j = 0 :=
    fun j hj hjk x hx => hpow j hj (le_trans hjk (min_le_left _ _)) x hx
  exact weighted_fermat_N_div_k_minZeroSum_general hs₀ hw U hk'
    (polarize_fermat_k_of_factorial_ne_zero w U k' hfact hpow')

end BinaryAndTruncated

section FrobeniusTwist

/-- **Theorem 3C (Frobenius-Twist Polarization at Degree `p + 1` over Non-Prime Fields `K ≠ 𝔽_p`)**:
    Suppose `K` has prime characteristic `p` (`CharP K p`) and is a proper extension of `𝔽_p`,
    witnessed by `∃ α : K, α ^ p ≠ α` (for instance `K = 𝔽_{p^m}` with `m ≥ 2`).
    If `U ≤ (ι → K)` satisfies `∑ a, w a * (x a) ^ (p + 1) = 0` for all `x ∈ U`, then
    for all `x, y ∈ U`,
      `∑ a, w a * (x a) ^ p * (y a) = 0`  and  `∑ a, w a * (x a) * (y a) ^ p = 0`.
    (In particular, for `p = 2` over `𝔽_4`, this recovers Hermitian orthogonality.) -/
theorem frobenius_twist_orth_of_pow_succ [Field K] [Fintype ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (hnonprime : ∃ α : K, α ^ p ≠ α)
    (w : ι → K) (U : Submodule K (ι → K))
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ (p + 1) = 0) :
    ∀ x ∈ U, ∀ y ∈ U,
      (∑ a : ι, w a * (x a) ^ p * (y a) = 0) ∧
      (∑ a : ι, w a * (x a) * (y a) ^ p = 0) := by
  have expand_add : ∀ (t : K) (x y : ι → K),
      ∑ a : ι, w a * (x a + t * y a) ^ (p + 1) =
        (∑ a : ι, w a * (x a) ^ (p + 1)) +
        t * (∑ a : ι, w a * (x a) ^ p * (y a)) +
        t ^ p * (∑ a : ι, w a * (x a) * (y a) ^ p) +
        t ^ (p + 1) * (∑ a : ι, w a * (y a) ^ (p + 1)) := by
    intro t x y
    have hpt : ∀ a : ι, w a * (x a + t * y a) ^ (p + 1) =
        w a * (x a) ^ (p + 1) +
        t * (w a * (x a) ^ p * (y a)) +
        t ^ p * (w a * (x a) * (y a) ^ p) +
        t ^ (p + 1) * (w a * (y a) ^ (p + 1)) := by
      intro a
      rw [pow_succ, add_pow_char, pow_succ, mul_pow]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  intro x hx y hy
  let A : K := ∑ a : ι, w a * (x a) ^ p * (y a)
  let B : K := ∑ a : ι, w a * (x a) * (y a) ^ p
  have h1 : A + B = 0 := by
    have hsum := hpow (x + (1 : K) • y) (U.add_mem hx (U.smul_mem 1 hy))
    have hexp := expand_add 1 x y
    have hx0 := hpow x hx
    have hy0 := hpow y hy
    have hEq : ∑ a : ι, w a * ((x + (1 : K) • y) a) ^ (p + 1) =
        ∑ a : ι, w a * (x a + (1 : K) * y a) ^ (p + 1) := by
      refine Finset.sum_congr rfl fun a _ => by simp
    rw [hEq, hexp, hx0, hy0] at hsum
    simpa [A, B] using hsum
  rcases hnonprime with ⟨α, hα⟩
  have hαeq : α * A + α ^ p * B = 0 := by
    have hsum := hpow (x + α • y) (U.add_mem hx (U.smul_mem α hy))
    have hexp := expand_add α x y
    have hx0 := hpow x hx
    have hy0 := hpow y hy
    have hEq : ∑ a : ι, w a * ((x + α • y) a) ^ (p + 1) =
        ∑ a : ι, w a * (x a + α * y a) ^ (p + 1) := by
      refine Finset.sum_congr rfl fun a _ => by simp
    rw [hEq, hexp, hx0, hy0] at hsum
    simpa [A, B] using hsum
  have hB0 : B = 0 := by
    have hcomb : (α ^ p - α) * B = 0 := by
      calc (α ^ p - α) * B = (α * A + α ^ p * B) - α * (A + B) := by ring
        _ = 0 := by rw [hαeq, h1, mul_zero, sub_zero]
    exact (mul_eq_zero.mp hcomb).resolve_left (sub_ne_zero.mpr hα)
  have hA0 : A = 0 := by
    rw [hB0, add_zero] at h1
    exact h1
  exact ⟨hA0, hB0⟩

/-- **Corollary 3D (Dimension Bound from Frobenius-Twist Orthogonality)**:
    Under `w a ≠ 0` for all `a`, if `U` and its Frobenius twist `U^[p] := span {fun a => (x a)^p | x ∈ U}`
    are `wPair`-orthogonal, then `finrank K U + finrank K (U^[p]) ≤ |ι|`.
    (When `U` also satisfies `U ⊥_w U`, `finrank K U + finrank K (U ⊔ U^[p]) ≤ |ι|`.) -/
theorem frobenius_twist_codim_bound [Field K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (hnonprime : ∃ α : K, α ^ p ≠ α)
    {w : ι → K} (hw : ∀ a : ι, w a ≠ 0) (U : Submodule K (ι → K))
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ (p + 1) = 0) :
    let Up : Submodule K (ι → K) := Submodule.span K {z : ι → K | ∃ x ∈ U, z = fun a => (x a) ^ p}
    Module.finrank K U + Module.finrank K Up ≤ Fintype.card ι := by
  intro Up
  have horth_twist := frobenius_twist_orth_of_pow_succ p hnonprime w U hpow
  have hpair : ∀ z ∈ Up, ∀ y ∈ U, wPair w z y = 0 := by
    intro z hz y hy
    refine Submodule.span_induction (p := fun v _ => wPair w v y = 0)
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact (horth_twist x hx y hy).1)
      (by unfold wPair; simp)
      (fun v₁ v₂ _ _ ha hb => by
        unfold wPair at ha hb ⊢
        calc ∑ a, w a * (v₁ + v₂) a * y a
            = ∑ a, (w a * v₁ a * y a + w a * v₂ a * y a) :=
              Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring
          _ = 0 := by rw [Finset.sum_add_distrib, ha, hb, add_zero])
      (fun c v _ ha => by
        unfold wPair at ha ⊢
        calc ∑ a, w a * (c • v) a * y a
            = c * ∑ a, w a * v a * y a := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
          _ = 0 := by rw [ha, mul_zero])
      hz
  have hpair' : ∀ y ∈ U, ∀ z ∈ Up, wPair w y z = 0 := fun y hy z hz => by
    rw [show wPair w y z = wPair w z y by unfold wPair; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact hpair z hz y hy
  exact finrank_add_le_of_wPair_eq_zero hw hpair'

end FrobeniusTwist

end FiniteFieldFermat
