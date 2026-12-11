import FiniteFieldFermat.Stage37GaloisDualG2AndSegreHasseClosureG4
import FiniteFieldFermat.ConicDefectCore
import FiniteFieldFermat.Stage40FullLucasHasseDualityTower

/-!
# Stage 41: All-Order Pascal Seminvariant Tower & Galois–Segre–Hasse Bridge (G2 + G4)

This module extends Stage 40's prime-power Lucas–Hasse duality tower (`m ↔ p^s - m` at `t = p^s`)
in two directions simultaneously:

1. **All-Order Parameter-Free Polynomial Invariant Tower (`4 ≤ m < p^s`)**:
   For any sequence `a : ℕ → K` and `k ≥ 2`, define the translation-invariant `k`-th Pascal
   seminvariant
   `S_k(a) = (-1)^(k-1) * (k - 1) * a(1)^k + ∑_{j=2}^{k} (-1)^(k-j) * C(k, j) * a(0)^(j-1) * a(1)^(k-j) * a(j)`.
   - `pascalSeminvariant_two`: `S₂(a) = a(0) a(2) - a(1)^2` (Newton/Hankel discriminant, order `4`).
   - `pascalSeminvariant_three`: `S₃(a) = a(0)^2 a(3) - 3 a(0) a(1) a(2) + 2 a(1)^3` (order `5`).
   - `pascalSeminvariant_pascal_transform`: Under the signed Pascal transform
     `a(j) = (-1)^j ∑_{i=0}^j C(j, i) b(i)`, we have `S_k(a) = (-1)^k S_k(b)` for **every** `k ≥ 2`
     with **zero nonzero hypotheses** on `a(0)`.
   - `conicDefect_primePow_allOrder_triple_product`: Eliminating `(λ₀, μ₀, ν₀)` via
     `λ₀ μ₀ ν₀ = -1` and `e_{p^s}(T_x) e_{p^s}(T_y) e_{p^s}(T_z) = -1` yields the completely
     parameter-free, denominator-free polynomial triple-product identity
     `∏_{v ∈ {x,y,z}} S_k(j ↦ e_{j+2}(T_v)) = ∏_{v ∈ {x,y,z}} S_k(j ↦ e_{p^s - (j+2)}(T_v))`
     for **every** `k ≥ 2` with `k + 2 < p^s` (explicitly specialized to `m = 4 ↔ p^s - 4` and
     `m = 5 ↔ p^s - 5`).

2. **Docking with Stage 37 G4 (`pencilHasseDeriv` & Segre–Hasse Closure) and G2 (Galois
   Automorphism Equivariance, Fixed-Subfield Norm Invariants & Galois-Aggregated Dual)**:
   - `conicDefect_primePow_allOrder_pencilHasseDeriv_triple_product`: All-order seminvariant
     triple product directly in Stage 37's `pencilHasseDeriv` operator.
   - `isConicDefectTriple_map_ringEquiv`: Any ring automorphism `σ : K ≃+* K` (in particular
     Frobenius on `𝔽_{p^h}`) transports `IsConicDefectTriple`, `elemSymm`, and `pascalSeminvariant`
     equivariantly.
   - `conicDefect_primePow_galois_orbit_norm_invariant`: Taking the cyclic Galois orbit norm
     `∏_{i=0}^{d-1} σ^i(·)` yields a `σ`-fixed (hence prime-field `𝔽_p`-valued for Frobenius)
     all-order invariant.
   - `mds_primePow_conicDefect_G2_G4_allOrder_bridge`: Unified theorem connecting Stage 37 G2
     (`galoisAggregatedDualSubspace`), Stage 37 G4 (`segre_hasse_top_triple_product_closure`),
     and the Stage 40/41 all-order `pencilHasseDeriv` seminvariant tower on any MDS code with
     prime-power conic defect `t = p^s`.
-/

namespace FiniteFieldFermat.Stage41

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17
open FiniteFieldFermat.Stage35
open FiniteFieldFermat.Stage37
open FiniteFieldFermat.Stage38
open FiniteFieldFermat.Stage40
open scoped BigOperators

section PascalSeminvariant

variable {K : Type*} [Field K]

/-- The `k`-th translation-invariant Pascal seminvariant of a sequence `a : ℕ → K` (`k ≥ 2`):
`S_k(a) = (-1)^(k-1) * (k - 1) * a(1)^k + ∑_{j=2}^k (-1)^(k-j) * C(k, j) * a(0)^(j-1) * a(1)^(k-j) * a(j)`.
It is homogeneous of degree `k` in `a` and of constant weight `3k` when `a(j)` has weight `j + 2`. -/
def pascalSeminvariant (k : ℕ) (a : ℕ → K) : K :=
  (-1 : K) ^ (k - 1) * ((k - 1 : ℕ) : K) * a 1 ^ k +
    ∑ j ∈ Finset.Icc 2 k,
      (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * a 0 ^ (j - 1) * a 1 ^ (k - j) * a j

/-- Explicit `k = 2` (order `m = 4`) formula: `S₂(a) = a(0) a(2) - a(1)^2`. -/
theorem pascalSeminvariant_two (a : ℕ → K) :
    pascalSeminvariant 2 a = a 0 * a 2 - a 1 ^ 2 := by
  unfold pascalSeminvariant
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  rw [hIcc, Finset.sum_singleton]
  norm_num
  ring

/-- Explicit `k = 3` (order `m = 5`) formula:
`S₃(a) = a(0)^2 a(3) - 3 a(0) a(1) a(2) + 2 a(1)^3`. -/
theorem pascalSeminvariant_three (a : ℕ → K) :
    pascalSeminvariant 3 a = a 0 ^ 2 * a 3 - 3 * a 0 * a 1 * a 2 + 2 * a 1 ^ 3 := by
  unfold pascalSeminvariant
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num
  ring

/-- Helper: multiplying `pascalSeminvariant k a` by `a 0` recovers the full `0 ≤ j ≤ k`
binomial sum `∑_{j=0}^k (-1)^(k-j) C(k, j) a(0)^j a(1)^(k-j) a(j)`. -/
private lemma mul_pascalSeminvariant_eq_full_sum (k : ℕ) (hk : 2 ≤ k) (a : ℕ → K) :
    a 0 * pascalSeminvariant k a =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * a 0 ^ j * a 1 ^ (k - j) * a j := by
  have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  unfold pascalSeminvariant
  rw [mul_add, Finset.mul_sum]
  have h01 :
      (-1 : K) ^ (k - 0) * ((k.choose 0 : ℕ) : K) * a 0 ^ 0 * a 1 ^ (k - 0) * a 0 +
      (-1 : K) ^ (k - 1) * ((k.choose 1 : ℕ) : K) * a 0 ^ 1 * a 1 ^ (k - 1) * a 1 =
      a 0 * ((-1 : K) ^ (k - 1) * ((k - 1 : ℕ) : K) * a 1 ^ k) := by
    have hk1 : k - 1 + 1 = k := by omega
    have hk_cast : ((k - 1 : ℕ) : K) = (k : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hpow1 : a 1 ^ (k - 1) * a 1 = a 1 ^ k := by
      rw [← pow_succ, hk1]
    have hneg : (-1 : K) ^ k = -((-1 : K) ^ (k - 1)) := by
      conv_lhs => rw [← hk1, pow_succ]
      ring
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.choose_one_right, pow_one]
    rw [hneg, hk_cast]
    calc
      -(-1 : K) ^ (k - 1) * a 1 ^ k * a 0 + (-1 : K) ^ (k - 1) * (k : K) * a 0 * a 1 ^ (k - 1) * a 1
          = -(-1 : K) ^ (k - 1) * a 1 ^ k * a 0 +
              (-1 : K) ^ (k - 1) * (k : K) * a 0 * (a 1 ^ (k - 1) * a 1) := by ring
      _ = -(-1 : K) ^ (k - 1) * a 1 ^ k * a 0 +
            (-1 : K) ^ (k - 1) * (k : K) * a 0 * a 1 ^ k := by rw [hpow1]
      _ = a 0 * ((-1 : K) ^ (k - 1) * ((k : K) - 1) * a 1 ^ k) := by ring
  rw [← add_assoc, h01]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hj1 : j - 1 + 1 = j := by omega
  have hpow0 : a 0 * a 0 ^ (j - 1) = a 0 ^ j := by
    rw [mul_comm, ← pow_succ, hj1]
  calc
    a 0 * ((-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * a 0 ^ (j - 1) * a 1 ^ (k - j) * a j)
        = (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * (a 0 * a 0 ^ (j - 1)) * a 1 ^ (k - j) * a j := by
          ring
    _ = (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * a 0 ^ j * a 1 ^ (k - j) * a j := by
          rw [hpow0]

/-- **Weighted Scaling Law for `pascalSeminvariant`**:
If `a'(j) = c * w^(j + 2) * a(j)`, then `S_k(a') = c^k * w^(3k) * S_k(a)`. -/
theorem pascalSeminvariant_weighted_scale (k : ℕ) (_hk : 2 ≤ k) (c w : K) (a : ℕ → K) :
    pascalSeminvariant k (fun j => c * w ^ (j + 2) * a j) =
      c ^ k * w ^ (3 * k) * pascalSeminvariant k a := by
  unfold pascalSeminvariant
  rw [mul_add, Finset.mul_sum]
  congr 1
  · have h3 : (w ^ (1 + 2)) ^ k = w ^ (3 * k) := by rw [← pow_mul]
    rw [mul_pow, mul_pow, h3]
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hexp : 2 * (j - 1) + 3 * (k - j) + (j + 2) = 3 * k := by omega
    have hcexp : (j - 1) + (k - j) + 1 = k := by omega
    have hw : (w ^ 2) ^ (j - 1) * (w ^ 3) ^ (k - j) * w ^ (j + 2) = w ^ (3 * k) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, hexp]
    have hc : c ^ (j - 1) * c ^ (k - j) * c = c ^ k := by
      rw [← pow_add, ← pow_succ, hcexp]
    simp only [zero_add, Nat.reduceAdd, mul_pow]
    calc
      (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) *
          (c ^ (j - 1) * (w ^ 2) ^ (j - 1) * a 0 ^ (j - 1)) *
          (c ^ (k - j) * (w ^ 3) ^ (k - j) * a 1 ^ (k - j)) *
          (c * w ^ (j + 2) * a j)
          = (c ^ (j - 1) * c ^ (k - j) * c) *
              ((w ^ 2) ^ (j - 1) * (w ^ 3) ^ (k - j) * w ^ (j + 2)) *
              ((-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) *
                a 0 ^ (j - 1) * a 1 ^ (k - j) * a j) := by ring
      _ = c ^ k * w ^ (3 * k) *
            ((-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) *
              a 0 ^ (j - 1) * a 1 ^ (k - j) * a j) := by rw [hc, hw]

/-- **Universal Signed-Pascal Invariance of `pascalSeminvariant`**:
For any field `K`, any `k ≥ 2`, and any two sequences `a, b : ℕ → K` linked by the signed Pascal
transform `a(j) = (-1)^j * ∑_{i=0}^j C(j, i) * b(i)` (`∀ j ≤ k`), we have
`S_k(a) = (-1)^k * S_k(b)` with **no nonzero assumption on `a(0)`**. -/
theorem pascalSeminvariant_pascal_transform (k : ℕ) (hk : 2 ≤ k) (a b : ℕ → K)
    (h : ∀ j ≤ k, a j = (-1 : K) ^ j * ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℕ) : K) * b i) :
    pascalSeminvariant k a = (-1 : K) ^ k * pascalSeminvariant k b := by
  have ha0 : a 0 = b 0 := by
    have h0 := h 0 (by omega)
    simpa using h0
  have ha1 : a 1 = -(b 0 + b 1) := by
    have h1 := h 1 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul] at h1
    linear_combination h1
  by_cases hb0 : b 0 = 0
  · -- Degenerate case a 0 = b 0 = 0: every j ≥ 2 term vanishes, leaving only the a 1^k term.
    have ha0_zero : a 0 = 0 := ha0.trans hb0
    have ha1_neg : a 1 = -b 1 := by rw [ha1, hb0, zero_add]
    unfold pascalSeminvariant
    have hsum_a : ∑ j ∈ Finset.Icc 2 k,
        (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * a 0 ^ (j - 1) * a 1 ^ (k - j) * a j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [ha0_zero, zero_pow (by omega : j - 1 ≠ 0)]
      ring
    have hsum_b : ∑ j ∈ Finset.Icc 2 k,
        (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * b 0 ^ (j - 1) * b 1 ^ (k - j) * b j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hb0, zero_pow (by omega : j - 1 ≠ 0)]
      ring
    rw [hsum_a, hsum_b, add_zero, add_zero, ha1_neg, neg_eq_neg_one_mul, mul_pow]
    ring
  · -- Nonzero case a 0 = b 0 ≠ 0: multiply by b 0, expand via the full binomial sum, swap sums.
    apply mul_left_cancel₀ hb0
    have hL := mul_pascalSeminvariant_eq_full_sum k hk a
    have hR := mul_pascalSeminvariant_eq_full_sum k hk b
    rw [ha0] at hL
    rw [hL, show b 0 * ((-1 : K) ^ k * pascalSeminvariant k b) =
        (-1 : K) ^ k * (b 0 * pascalSeminvariant k b) by ring, hR]
    -- Substitute a j and simplify signs: (-1)^(k-j) * (-(b0+b1))^(k-j) * (-1)^j = (-1)^j * (b0+b1)^(k-j)
    have hstep1 :
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * b 0 ^ j * a 1 ^ (k - j) * a j =
        ∑ j ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.range (j + 1),
            ((k.choose j : ℕ) : K) * ((j.choose i : ℕ) : K) *
              (-b 0) ^ j * (b 0 + b 1) ^ (k - j) * b i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [h j (by omega), ha1]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsign : (-1 : K) ^ (k - j) * (-(b 0 + b 1)) ^ (k - j) = (b 0 + b 1) ^ (k - j) := by
        rw [← mul_pow]
        simp
      have hnegb0 : (-b 0) ^ j = (-1 : K) ^ j * b 0 ^ j := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hnegb0]
      calc
        (-1 : K) ^ (k - j) * ((k.choose j : ℕ) : K) * b 0 ^ j * (-(b 0 + b 1)) ^ (k - j) *
            ((-1 : K) ^ j * (((j.choose i : ℕ) : K) * b i))
            = ((k.choose j : ℕ) : K) * ((j.choose i : ℕ) : K) *
                ((-1 : K) ^ j * b 0 ^ j) *
                ((-1 : K) ^ (k - j) * (-(b 0 + b 1)) ^ (k - j)) * b i := by ring
        _ = ((k.choose j : ℕ) : K) * ((j.choose i : ℕ) : K) *
              ((-1 : K) ^ j * b 0 ^ j) * (b 0 + b 1) ^ (k - j) * b i := by rw [hsign]
    rw [hstep1]
    -- Swap sums over 0 ≤ i ≤ j ≤ k using Finset.sum_sigma' / indicator over range (k + 1)
    have hpad :
        ∑ j ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.range (j + 1),
            ((k.choose j : ℕ) : K) * ((j.choose i : ℕ) : K) *
              (-b 0) ^ j * (b 0 + b 1) ^ (k - j) * b i =
        ∑ j ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.range (k + 1),
            if i ≤ j then
              ((k.choose j : ℕ) : K) * ((j.choose i : ℕ) : K) *
                (-b 0) ^ j * (b 0 + b 1) ^ (k - j) * b i
            else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hpad, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    -- Collapse the inner j-sum over i ≤ j ≤ k via the Binomial Theorem: (-b0 + (b0 + b1))^(k-i) = b1^(k-i)
    have hinner :
        ∑ j ∈ Finset.range (k + 1),
          (if i ≤ j then
            ((k.choose j : ℕ) : K) * ((j.choose i : ℕ) : K) *
              (-b 0) ^ j * (b 0 + b 1) ^ (k - j) * b i
          else 0) =
        ((k.choose i : ℕ) : K) * (-b 0) ^ i * b i *
          ∑ u ∈ Finset.range (k - i + 1),
            (-b 0) ^ u * (b 0 + b 1) ^ (k - i - u) * (((k - i).choose u : ℕ) : K) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        omega
      · intro u hu
        rw [Finset.mem_range] at hu
        refine ⟨u + i, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have hchoose : k.choose j * j.choose i = k.choose i * (k - i).choose (j - i) :=
          Nat.choose_mul (n := k) (k := j) (s := i) (by omega)
        have hchooseK : ((k.choose j : ℕ) : K) * ((j.choose i : ℕ) : K) =
            ((k.choose i : ℕ) : K) * (((k - i).choose (j - i) : ℕ) : K) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose]
        have hpowj : (-b 0) ^ j = (-b 0) ^ i * (-b 0) ^ (j - i) := by
          rw [← pow_add, show i + (j - i) = j by omega]
        have hsub : k - i - (j - i) = k - j := by omega
        rw [hsub, hchooseK, hpowj]
        ring
    rw [hinner, ← add_pow, show -b 0 + (b 0 + b 1) = b 1 by ring]
    have hsign_final : (-1 : K) ^ k * (-1 : K) ^ (k - i) = (-1 : K) ^ i := by
      rw [← pow_add]
      have hpar : k + (k - i) = 2 * (k - i) + i := by omega
      rw [hpar, pow_add, pow_mul]
      norm_num
    have hnegb0i : (-b 0) ^ i = (-1 : K) ^ i * b 0 ^ i := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hnegb0i, ← hsign_final]
    ring

end PascalSeminvariant

section AllOrderTowerInvariants

variable {K : Type*} [Field K]

/-- **Vertex-to-Vertex All-Order Seminvariant Duality (`4 ≤ k + 2 < p^s`)**:
In characteristic `p` (`[Fact p.Prime]`, `[CharP K p]`), for any prime-power conic-defect triple
at `t = p^s` and any `k ≥ 2` with `k + 2 < p^s`,
`S_k(j ↦ e_{j+2}(T_y)) / μ₀^(3k) = (-1)^k * (ν₀^(3k) / e_{p^s}(T_z)^k) * S_k(j ↦ e_{p^s-(j+2)}(T_z))`. -/
theorem conicDefect_primePow_allOrder_seminvariant_duality [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (k : ℕ) (hk2 : 2 ≤ k) (hk_lt : k + 2 < p ^ s) :
    pascalSeminvariant k (fun j => elemSymm (j + 2) Ty) / mu0 ^ (3 * k) =
      (-1 : K) ^ k * (nu0 ^ (3 * k) / elemSymm (p ^ s) Tz ^ k) *
        pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tz) := by
  let a : ℕ → K := fun j => elemSymm (j + 2) Ty / mu0 ^ (j + 2)
  let b : ℕ → K := fun j => nu0 ^ (j + 2) * (elemSymm (p ^ s - (j + 2)) Tz / elemSymm (p ^ s) Tz)
  have hab : ∀ j ≤ k, a j = (-1 : K) ^ j * ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℕ) : K) * b i := by
    intro j hj
    have hlt : j + 2 < p ^ s := by omega
    have htower := conicDefect_lucas_hasse_tower p s h (j + 2) (by omega) hlt
    have hsign : (-1 : K) ^ (j + 2) = (-1 : K) ^ j := by
      rw [pow_add]; norm_num
    rw [hsign] at htower
    dsimp only [a]
    rw [htower]
    congr 1
    refine Finset.sum_bij (fun r _ => r - 2) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨i + 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hr2 : r - 2 + 2 = r := by omega
      simp only [Nat.add_sub_cancel, b, hr2]
  have hS := pascalSeminvariant_pascal_transform k hk2 a b hab
  have hSa : pascalSeminvariant k a =
      pascalSeminvariant k (fun j => elemSymm (j + 2) Ty) / mu0 ^ (3 * k) := by
    have ha_eq : a = fun j => (1 : K) * (mu0⁻¹) ^ (j + 2) * elemSymm (j + 2) Ty := by
      funext j
      dsimp only [a]
      rw [one_mul, inv_pow, div_eq_inv_mul]
    rw [ha_eq, pascalSeminvariant_weighted_scale k hk2 1 mu0⁻¹ (fun j => elemSymm (j + 2) Ty),
      one_pow, one_mul, inv_pow, div_eq_inv_mul]
  have hSb : pascalSeminvariant k b =
      (nu0 ^ (3 * k) / elemSymm (p ^ s) Tz ^ k) *
        pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tz) := by
    have hb_eq : b = fun j => (elemSymm (p ^ s) Tz)⁻¹ * nu0 ^ (j + 2) *
        elemSymm (p ^ s - (j + 2)) Tz := by
      funext j
      dsimp only [b]
      rw [div_eq_mul_inv]
      ring
    rw [hb_eq, pascalSeminvariant_weighted_scale k hk2 (elemSymm (p ^ s) Tz)⁻¹ nu0
        (fun j => elemSymm (p ^ s - (j + 2)) Tz), inv_pow, div_eq_mul_inv]
    ring
  rw [hSa, hSb, ← mul_assoc] at hS
  exact hS

/-- Helper: cyclic rotation `(Tx, Ty, Tz) ↦ (Ty, Tz, Tx)` of `IsConicDefectTriple`. -/
private lemma conicDefect_rotate [DecidableEq K] {t : ℕ} {Tx Ty Tz : Finset K}
    {lam0 mu0 nu0 : K} (h : IsConicDefectTriple t Tx Ty Tz lam0 mu0 nu0) :
    IsConicDefectTriple t Ty Tz Tx mu0 nu0 lam0 := by
  rcases h.exists_param with ⟨S, hScard, hSprop, hTx, hTy, hTz⟩
  refine ⟨h.ht_pos, h.hmu0, h.hnu0, h.hlam0, by linear_combination h.hsegre0, ?_⟩
  let S' : Finset K := S.image (fun u => (1 - u)⁻¹)
  have hfx_inj : Set.InjOn (fun u : K => (1 - u)⁻¹) S := by
    intro a _ b _ hab; have h1 : 1 - a = 1 - b := inv_injective hab; linear_combination -h1
  refine ⟨S', ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [S']
    rw [Finset.card_image_of_injOn hfx_inj, hScard]
  · intro v hv
    rcases Finset.mem_image.1 hv with ⟨u, hu, rfl⟩
    have hu0 := (hSprop u hu).1
    have hu1 := (hSprop u hu).2
    have h1u : 1 - u ≠ 0 := sub_ne_zero.2 hu1.symm
    refine ⟨inv_ne_zero h1u, fun heq => ?_⟩
    have : 1 - u = 1 := by simpa using congr_arg Inv.inv heq
    exact hu0 (by linear_combination -this)
  · rw [hTy]
    congr 1; dsimp only [S']; rw [Finset.image_image]
    refine Finset.image_congr fun u hu => ?_
    have hu0 := (hSprop u hu).1
    have h1u : 1 - u ≠ 0 := sub_ne_zero.2 (hSprop u hu).2.symm
    have h1ui : 1 - (1 - u)⁻¹ ≠ 0 := fun hz => by
      have : (1 - u)⁻¹ = 1 := by linear_combination -hz
      have : 1 - u = 1 := by simpa using congr_arg Inv.inv this
      exact hu0 (by linear_combination -this)
    dsimp only [Function.comp_apply]
    field_simp [hu0, h1u, h1ui]
    ring
  · rw [hTz]
    congr 1; dsimp only [S']; rw [Finset.image_image]
    refine Finset.image_congr fun u _ => ?_
    dsimp only [Function.comp_apply]; simp
  · rw [hTx]
    congr 1; dsimp only [S']; rw [Finset.image_image]
    refine Finset.image_congr fun u _ => ?_
    dsimp only [Function.comp_apply]; rw [div_eq_mul_inv]

/-- **All-Order Parameter-Free Polynomial Triple-Product Invariant (`4 ≤ k + 2 < p^s`)**:
Eliminating all three frame parameters `(λ₀, μ₀, ν₀)` via `λ₀ μ₀ ν₀ = -1` and Stage 38/37's
Segre–Hasse top triple product `e_{p^s}(T_x) e_{p^s}(T_y) e_{p^s}(T_z) = -1` yields the
completely parameter-free, denominator-free polynomial identity
`∏_{v ∈ {x,y,z}} S_k(j ↦ e_{j+2}(T_v)) = ∏_{v ∈ {x,y,z}} S_k(j ↦ e_{p^s - (j+2)}(T_v))`
for **every** `k ≥ 2` with `k + 2 < p^s` (valid for every prime `p` and every `s ≥ 1`). -/
theorem conicDefect_primePow_allOrder_triple_product [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (k : ℕ) (hk2 : 2 ≤ k) (hk_lt : k + 2 < p ^ s) :
    pascalSeminvariant k (fun j => elemSymm (j + 2) Tx) *
      pascalSeminvariant k (fun j => elemSymm (j + 2) Ty) *
      pascalSeminvariant k (fun j => elemSymm (j + 2) Tz) =
    pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tx) *
      pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Ty) *
      pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tz) := by
  have h1 := conicDefect_primePow_allOrder_seminvariant_duality p s h k hk2 hk_lt
  have h2 := conicDefect_primePow_allOrder_seminvariant_duality p s (conicDefect_rotate h) k hk2 hk_lt
  have h3 := conicDefect_primePow_allOrder_seminvariant_duality p s (conicDefect_rotate (conicDefect_rotate h)) k hk2 hk_lt
  -- Nonzero top elementary symmetric polynomials e_{p^s}(T_v) ≠ 0 from conicDefect_top_triple_product
  have htop := conicDefect_top_triple_product h
  have htop_nz : elemSymm (p ^ s) Tx * elemSymm (p ^ s) Ty * elemSymm (p ^ s) Tz ≠ 0 := by
    rw [htop]; exact neg_ne_zero.2 one_ne_zero
  have hEx_nz : elemSymm (p ^ s) Tx ≠ 0 := fun hx => htop_nz (by rw [hx]; ring)
  have hEy_nz : elemSymm (p ^ s) Ty ≠ 0 := fun hy => htop_nz (by rw [hy]; ring)
  have hEz_nz : elemSymm (p ^ s) Tz ≠ 0 := fun hz => htop_nz (by rw [hz]; ring)
  -- Multiply the three cyclic vertex equations
  have hprod := congr_arg₂ (· * ·) (congr_arg₂ (· * ·) h1 h2) h3
  have hL :
      (pascalSeminvariant k (fun j => elemSymm (j + 2) Ty) / mu0 ^ (3 * k)) *
      (pascalSeminvariant k (fun j => elemSymm (j + 2) Tz) / nu0 ^ (3 * k)) *
      (pascalSeminvariant k (fun j => elemSymm (j + 2) Tx) / lam0 ^ (3 * k)) =
      (pascalSeminvariant k (fun j => elemSymm (j + 2) Tx) *
        pascalSeminvariant k (fun j => elemSymm (j + 2) Ty) *
        pascalSeminvariant k (fun j => elemSymm (j + 2) Tz)) /
        (lam0 * mu0 * nu0) ^ (3 * k) := by
    rw [mul_pow, mul_pow]
    field_simp [h.hlam0, h.hmu0, h.hnu0]
  have hR :
      ((-1 : K) ^ k * (nu0 ^ (3 * k) / elemSymm (p ^ s) Tz ^ k) *
        pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tz)) *
      ((-1 : K) ^ k * (lam0 ^ (3 * k) / elemSymm (p ^ s) Tx ^ k) *
        pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tx)) *
      ((-1 : K) ^ k * (mu0 ^ (3 * k) / elemSymm (p ^ s) Ty ^ k) *
        pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Ty)) =
      (-1 : K) ^ (3 * k) *
        ((lam0 * mu0 * nu0) ^ (3 * k) /
          (elemSymm (p ^ s) Tx * elemSymm (p ^ s) Ty * elemSymm (p ^ s) Tz) ^ k) *
        (pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tx) *
          pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Ty) *
          pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tz)) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    have hneg3 : (-1 : K) ^ k * (-1 : K) ^ k * (-1 : K) ^ k = (-1 : K) ^ (3 * k) := by
      rw [← pow_add, ← pow_add, show k + k + k = 3 * k by omega]
    field_simp [hEx_nz, hEy_nz, hEz_nz]
    rw [← hneg3]
    ring
  rw [hL, hR, h.hsegre0, htop] at hprod
  -- Simplify signs: (-1)^(3k) * (-1)^(3k) = 1, and (-1)^(3k) = (-1)^k
  have h3k_eq : (-1 : K) ^ (3 * k) = (-1 : K) ^ k := by
    rw [show 3 * k = 2 * k + k by omega, pow_add, pow_mul]
    norm_num
  rw [h3k_eq] at hprod
  have hne : (-1 : K) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.2 one_ne_zero)
  have hsq2 : ((-1 : K) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hmul := congr_arg (· * (-1 : K) ^ k) hprod
  field_simp [hne] at hmul
  rw [hsq2] at hmul
  simpa using hmul

/-- **Order `4 ↔ p^s - 4` Parameter-Free Newton/Hankel Discriminant Triple Product**:
For any prime-power defect `t = p^s ≥ 5` in characteristic `p`,
`∏_{v ∈ {x,y,z}} (e₂(T_v) e₄(T_v) - e₃(T_v)^2) = ∏_{v ∈ {x,y,z}} (e_{p^s-2}(T_v) e_{p^s-4}(T_v) - e_{p^s-3}(T_v)^2)`. -/
theorem conicDefect_primePow_order4_discriminant_triple_product [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ) (hps : 5 ≤ p ^ s)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0) :
    (elemSymm 2 Tx * elemSymm 4 Tx - elemSymm 3 Tx ^ 2) *
      (elemSymm 2 Ty * elemSymm 4 Ty - elemSymm 3 Ty ^ 2) *
      (elemSymm 2 Tz * elemSymm 4 Tz - elemSymm 3 Tz ^ 2) =
    (elemSymm (p ^ s - 2) Tx * elemSymm (p ^ s - 4) Tx - elemSymm (p ^ s - 3) Tx ^ 2) *
      (elemSymm (p ^ s - 2) Ty * elemSymm (p ^ s - 4) Ty - elemSymm (p ^ s - 3) Ty ^ 2) *
      (elemSymm (p ^ s - 2) Tz * elemSymm (p ^ s - 4) Tz - elemSymm (p ^ s - 3) Tz ^ 2) := by
  have h4 := conicDefect_primePow_allOrder_triple_product p s h 2 (by omega) (by omega)
  simpa only [pascalSeminvariant_two, Nat.reduceAdd] using h4

/-- **Order `5 ↔ p^s - 5` Parameter-Free Cubic Seminvariant Triple Product**:
For any prime-power defect `t = p^s ≥ 6` in characteristic `p`,
`∏_{v ∈ {x,y,z}} (e₂^2 e₅ - 3 e₂ e₃ e₄ + 2 e₃^3)(T_v) = ∏_{v ∈ {x,y,z}} (e_{p^s-2}^2 e_{p^s-5} - 3 e_{p^s-2} e_{p^s-3} e_{p^s-4} + 2 e_{p^s-3}^3)(T_v)`. -/
theorem conicDefect_primePow_order5_cubic_seminvariant_triple_product [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ) (hps : 6 ≤ p ^ s)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0) :
    (elemSymm 2 Tx ^ 2 * elemSymm 5 Tx - 3 * elemSymm 2 Tx * elemSymm 3 Tx * elemSymm 4 Tx +
        2 * elemSymm 3 Tx ^ 3) *
      (elemSymm 2 Ty ^ 2 * elemSymm 5 Ty - 3 * elemSymm 2 Ty * elemSymm 3 Ty * elemSymm 4 Ty +
        2 * elemSymm 3 Ty ^ 3) *
      (elemSymm 2 Tz ^ 2 * elemSymm 5 Tz - 3 * elemSymm 2 Tz * elemSymm 3 Tz * elemSymm 4 Tz +
        2 * elemSymm 3 Tz ^ 3) =
    (elemSymm (p ^ s - 2) Tx ^ 2 * elemSymm (p ^ s - 5) Tx -
        3 * elemSymm (p ^ s - 2) Tx * elemSymm (p ^ s - 3) Tx * elemSymm (p ^ s - 4) Tx +
        2 * elemSymm (p ^ s - 3) Tx ^ 3) *
      (elemSymm (p ^ s - 2) Ty ^ 2 * elemSymm (p ^ s - 5) Ty -
        3 * elemSymm (p ^ s - 2) Ty * elemSymm (p ^ s - 3) Ty * elemSymm (p ^ s - 4) Ty +
        2 * elemSymm (p ^ s - 3) Ty ^ 3) *
      (elemSymm (p ^ s - 2) Tz ^ 2 * elemSymm (p ^ s - 5) Tz -
        3 * elemSymm (p ^ s - 2) Tz * elemSymm (p ^ s - 3) Tz * elemSymm (p ^ s - 4) Tz +
        2 * elemSymm (p ^ s - 3) Tz ^ 3) := by
  have h5 := conicDefect_primePow_allOrder_triple_product p s h 3 (by omega) (by omega)
  simpa only [pascalSeminvariant_three, Nat.reduceAdd] using h5

end AllOrderTowerInvariants

section SegreHasseAndGaloisBridge

variable {K : Type*} [Field K]

/-- **Stage 37 G4 Bridge — All-Order `pencilHasseDeriv` Seminvariant Triple Product**:
Expresses the all-order seminvariant triple product directly in Stage 37's `pencilHasseDeriv`
operator on any dual basis `(αx, αy, αz)` of a 3-space `V`.
The sign factor `(-1)^(k * p^s)` equals `(-1)^k` for every odd prime `p` and `+1` for `p = 2`. -/
theorem conicDefect_primePow_allOrder_pencilHasseDeriv_triple_product
    {V : Type*} [AddCommGroup V] [Module K V] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (αx αy αz : V →ₗ[K] K) (vx vy vz : V)
    (hx_x : αx vx = 1) (hx_y : αx vy = 0) (hx_z : αx vz = 0)
    (hy_x : αy vx = 0) (hy_y : αy vy = 1) (hy_z : αy vz = 0)
    (hz_x : αz vx = 0) (hz_y : αz vy = 0) (hz_z : αz vz = 1)
    (k : ℕ) (hk2 : 2 ≤ k) (hk_lt : k + 2 < p ^ s) :
    pascalSeminvariant k (fun j => pencilHasseDeriv (j + 2) αz αy Tx vz vy) *
      pascalSeminvariant k (fun j => pencilHasseDeriv (j + 2) αx αz Ty vx vz) *
      pascalSeminvariant k (fun j => pencilHasseDeriv (j + 2) αy αx Tz vy vx) =
    (-1 : K) ^ (k * p ^ s) *
      (pascalSeminvariant k (fun j => pencilHasseDeriv (p ^ s - (j + 2)) αz αy Tx vz vy) *
        pascalSeminvariant k (fun j => pencilHasseDeriv (p ^ s - (j + 2)) αx αz Ty vx vz) *
        pascalSeminvariant k (fun j => pencilHasseDeriv (p ^ s - (j + 2)) αy αx Tz vy vx)) := by
  have hlo : ∀ (L1 L2 : V →ₗ[K] K) (T : Finset K) (u v : V),
      L1 u = 1 → L2 u = 0 → L1 v = 0 → L2 v = 1 →
      pascalSeminvariant k (fun j => pencilHasseDeriv (j + 2) L1 L2 T u v) =
        (-1 : K) ^ (3 * k) * pascalSeminvariant k (fun j => elemSymm (j + 2) T) := by
    intro L1 L2 T u v h1u h2u h1v h2v
    have hfun : (fun j => pencilHasseDeriv (j + 2) L1 L2 T u v) =
        (fun j => (1 : K) * (-1 : K) ^ (j + 2) * elemSymm (j + 2) T) := by
      funext j
      rw [pencilHasseDeriv_dual_vertices_eq_elemSymm (j + 2) L1 L2 T h1u h2u h1v h2v, one_mul]
      rfl
    rw [hfun, pascalSeminvariant_weighted_scale k hk2 1 (-1 : K), one_pow, one_mul]
  have hhi : ∀ (L1 L2 : V →ₗ[K] K) (T : Finset K) (u v : V),
      L1 u = 1 → L2 u = 0 → L1 v = 0 → L2 v = 1 →
      pascalSeminvariant k (fun j => pencilHasseDeriv (p ^ s - (j + 2)) L1 L2 T u v) =
        (-1 : K) ^ (k * p ^ s) * (-1 : K) ^ (3 * k) *
          pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) T) := by
    intro L1 L2 T u v h1u h2u h1v h2v
    have hfun : ∀ j ≤ k, pencilHasseDeriv (p ^ s - (j + 2)) L1 L2 T u v =
        (-1 : K) ^ (p ^ s) * (-1 : K) ^ (j + 2) * elemSymm (p ^ s - (j + 2)) T := by
      intro j hj
      rw [pencilHasseDeriv_dual_vertices_eq_elemSymm (p ^ s - (j + 2)) L1 L2 T h1u h2u h1v h2v]
      have hsign : (-1 : K) ^ (p ^ s - (j + 2)) = (-1 : K) ^ (p ^ s) * (-1 : K) ^ (j + 2) := by
        have hadd : p ^ s - (j + 2) + (j + 2) = p ^ s := by omega
        have hsq : (-1 : K) ^ (j + 2) * (-1 : K) ^ (j + 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : K) ^ (p ^ s - (j + 2))
              = (-1 : K) ^ (p ^ s - (j + 2)) * ((-1 : K) ^ (j + 2) * (-1 : K) ^ (j + 2)) := by
                rw [hsq, mul_one]
          _ = ((-1 : K) ^ (p ^ s - (j + 2)) * (-1 : K) ^ (j + 2)) * (-1 : K) ^ (j + 2) := by ring
          _ = (-1 : K) ^ (p ^ s) * (-1 : K) ^ (j + 2) := by rw [← pow_add, hadd]
      rw [hsign]; rfl
    have hcongr :
        pascalSeminvariant k (fun j => pencilHasseDeriv (p ^ s - (j + 2)) L1 L2 T u v) =
        pascalSeminvariant k (fun j => (-1 : K) ^ (p ^ s) * (-1 : K) ^ (j + 2) *
          elemSymm (p ^ s - (j + 2)) T) := by
      unfold pascalSeminvariant
      dsimp only
      rw [hfun 0 (by omega), hfun 1 (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hfun j hj.2]
    rw [hcongr, pascalSeminvariant_weighted_scale k hk2 ((-1 : K) ^ (p ^ s)) (-1 : K), ← pow_mul,
      mul_comm (p ^ s) k]
  rw [hlo αz αy Tx vz vy hz_z hy_z hz_y hy_y,
      hlo αx αz Ty vx vz hx_x hz_x hx_z hz_z,
      hlo αy αx Tz vy vx hy_y hx_y hy_x hx_x,
      hhi αz αy Tx vz vy hz_z hy_z hz_y hy_y,
      hhi αx αz Ty vx vz hx_x hz_x hx_z hz_z,
      hhi αy αx Tz vy vx hy_y hx_y hy_x hx_x]
  have htp := conicDefect_primePow_allOrder_triple_product p s h k hk2 hk_lt
  have hsq : (-1 : K) ^ (k * p ^ s) * (-1 : K) ^ (k * p ^ s) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    ((-1 : K) ^ (3 * k) * pascalSeminvariant k (fun j => elemSymm (j + 2) Tx)) *
      ((-1 : K) ^ (3 * k) * pascalSeminvariant k (fun j => elemSymm (j + 2) Ty)) *
      ((-1 : K) ^ (3 * k) * pascalSeminvariant k (fun j => elemSymm (j + 2) Tz))
        = ((-1 : K) ^ (3 * k)) ^ 3 *
            (pascalSeminvariant k (fun j => elemSymm (j + 2) Tx) *
              pascalSeminvariant k (fun j => elemSymm (j + 2) Ty) *
              pascalSeminvariant k (fun j => elemSymm (j + 2) Tz)) := by ring
    _ = ((-1 : K) ^ (3 * k)) ^ 3 *
          (pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tx) *
            pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Ty) *
            pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tz)) := by rw [htp]
    _ = ((-1 : K) ^ (k * p ^ s) * (-1 : K) ^ (k * p ^ s)) *
          ((-1 : K) ^ (k * p ^ s) * (-1 : K) ^ (k * p ^ s)) *
          ((-1 : K) ^ (3 * k)) ^ 3 *
          (pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tx) *
            pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Ty) *
            pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tz)) := by
          rw [hsq, one_mul, one_mul]
    _ = (-1 : K) ^ (k * p ^ s) *
          (((-1 : K) ^ (k * p ^ s) * (-1 : K) ^ (3 * k) *
              pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tx)) *
            ((-1 : K) ^ (k * p ^ s) * (-1 : K) ^ (3 * k) *
              pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Ty)) *
            ((-1 : K) ^ (k * p ^ s) * (-1 : K) ^ (3 * k) *
              pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) Tz))) := by ring

/-- **Galois Equivariance of `elemSymm`**:
Any ring automorphism `σ : K ≃+* K` commutes with `elemSymm m`. -/
private lemma elemSymm_image_ringEquiv [DecidableEq K] (σ : K ≃+* K) (m : ℕ) (T : Finset K) :
    elemSymm m (T.image σ) = σ (elemSymm m T) := by
  unfold elemSymm
  rw [map_sum]
  refine Finset.sum_bij (fun S _ => S.image σ.symm) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.1 (hS.1 hy) with ⟨z, hz, rfl⟩
      simpa using hz
    · rw [Finset.card_image_of_injective S σ.symm.injective, hS.2]
  · intro S₁ _ S₂ _ heq
    ext y
    constructor
    · intro hy
      have hmem : σ.symm y ∈ S₂.image σ.symm := by
        rw [← heq]; exact Finset.mem_image_of_mem _ hy
      rcases Finset.mem_image.1 hmem with ⟨z, hz, hzy⟩
      exact σ.symm.injective hzy ▸ hz
    · intro hy
      have hmem : σ.symm y ∈ S₁.image σ.symm := by
        rw [heq]; exact Finset.mem_image_of_mem _ hy
      rcases Finset.mem_image.1 hmem with ⟨z, hz, hzy⟩
      exact σ.symm.injective hzy ▸ hz
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    refine ⟨U.image σ, Finset.mem_powersetCard.2 ⟨Finset.image_subset_image hU.1, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective U σ.injective, hU.2]
    · ext x; simp [Finset.mem_image]
  · intro S _
    rw [map_prod, Finset.prod_image (fun a _ b _ hab => σ.symm.injective hab)]
    refine Finset.prod_congr rfl fun y _ => ?_
    simp

/-- **Galois Equivariance of `pascalSeminvariant`**:
Any ring automorphism `σ : K ≃+* K` commutes with `pascalSeminvariant k`. -/
private lemma pascalSeminvariant_ringEquiv (σ : K ≃+* K) (k : ℕ) (a : ℕ → K) :
    pascalSeminvariant k (fun j => σ (a j)) = σ (pascalSeminvariant k a) := by
  unfold pascalSeminvariant
  rw [map_add, map_sum]
  congr 1
  · simp [map_mul, map_pow, map_neg, map_one, map_natCast]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_mul, map_pow, map_neg, map_one, map_natCast]

/-- **Galois Automorphism Transport of Conic-Defect Configurations**:
Any ring automorphism `σ : K ≃+* K` (e.g. Frobenius on `𝔽_{p^h}`) maps a conic-defect triple
`(Tx, Ty, Tz; lam0, mu0, nu0)` to a conic-defect triple `(σ(Tx), σ(Ty), σ(Tz); σ(lam0), σ(mu0), σ(nu0))`,
and transports every order-`k` Pascal seminvariant equivariantly. -/
theorem isConicDefectTriple_map_ringEquiv [DecidableEq K] (σ : K ≃+* K) {t : ℕ}
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple t Tx Ty Tz lam0 mu0 nu0) :
    IsConicDefectTriple t (Tx.image σ) (Ty.image σ) (Tz.image σ) (σ lam0) (σ mu0) (σ nu0) ∧
      (∀ k, pascalSeminvariant k (fun j => elemSymm (j + 2) (Tx.image σ)) =
        σ (pascalSeminvariant k (fun j => elemSymm (j + 2) Tx))) := by
  rcases h.exists_param with ⟨S, hScard, hSprop, hTx, hTy, hTz⟩
  refine ⟨⟨h.ht_pos,
    fun h0 => h.hlam0 (σ.injective (by simpa using h0)),
    fun h0 => h.hmu0 (σ.injective (by simpa using h0)),
    fun h0 => h.hnu0 (σ.injective (by simpa using h0)),
    by rw [← map_mul, ← map_mul, h.hsegre0, map_neg, map_one],
    ⟨S.image σ, ?_, ?_, ?_, ?_, ?_⟩⟩, fun k => ?_⟩
  · rw [Finset.card_image_of_injective S σ.injective, hScard]
  · intro v hv
    rcases Finset.mem_image.1 hv with ⟨u, hu, rfl⟩
    refine ⟨fun h0 => (hSprop u hu).1 (σ.injective (by simpa using h0)),
      fun h1 => (hSprop u hu).2 (σ.injective (by simpa using h1))⟩
  · rw [hTx, Finset.image_insert, Finset.image_image, Finset.image_image]
    congr 1
    refine Finset.image_congr fun u _ => ?_
    simp [map_div₀, map_sub, map_one]
  · rw [hTy, Finset.image_insert, Finset.image_image, Finset.image_image]
    congr 1
    refine Finset.image_congr fun u _ => ?_
    simp [map_mul, map_sub, map_one, map_inv₀]
  · rw [hTz, Finset.image_insert, Finset.image_image, Finset.image_image]
    congr 1
    refine Finset.image_congr fun u _ => ?_
    simp [map_mul]
  · have hfun : (fun j => elemSymm (j + 2) (Tx.image σ)) =
        (fun j => σ (elemSymm (j + 2) Tx)) := by
      funext j; exact elemSymm_image_ringEquiv σ (j + 2) Tx
    rw [hfun, pascalSeminvariant_ringEquiv]

/-- **Galois Orbit Norm All-Order Invariant (Fixed-Subfield / Prime-Field Descent)**:
For any prime-power conic-defect triple at `t = p^s`, any `k ≥ 2` with `k + 2 < p^s`, and any
automorphism `σ : K ≃+* K` of finite order `d` (`σ^d = 1`, e.g., Frobenius of order `h` on
`𝔽_{p^h}`), the Galois-aggregated norm `∏_{i=0}^{d-1} σ^i(·)` of the all-order seminvariant
triple product satisfies:
1. **Exact Galois-norm duality**:
   `∏_{i=0}^{d-1} ∏_{v ∈ {x,y,z}} S_k(e_{•+2}(σ^i(T_v))) = ∏_{i=0}^{d-1} ∏_{v ∈ {x,y,z}} S_k(e_{p^s-(•+2)}(σ^i(T_v)))`.
2. **Fixed-subfield descent (`σ`-invariance)**:
   When `σ^d = 1`, the Galois-aggregated norm is strictly `σ`-fixed (`σ(N) = N`), hence descends
   to the prime subfield `𝔽_p` when `σ` is the Frobenius automorphism on `𝔽_{p^h}`! -/
theorem conicDefect_primePow_galois_orbit_norm_invariant [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (k : ℕ) (hk2 : 2 ≤ k) (hk_lt : k + 2 < p ^ s)
    (σ : K ≃+* K) (d : ℕ) (hd : 1 ≤ d) (hord : ∀ x : K, (σ ^ d) x = x) :
    let N_lo : K := ∏ i ∈ Finset.range d,
      (pascalSeminvariant k (fun j => elemSymm (j + 2) (Tx.image (σ ^ i))) *
        pascalSeminvariant k (fun j => elemSymm (j + 2) (Ty.image (σ ^ i))) *
        pascalSeminvariant k (fun j => elemSymm (j + 2) (Tz.image (σ ^ i))))
    let N_hi : K := ∏ i ∈ Finset.range d,
      (pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) (Tx.image (σ ^ i))) *
        pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) (Ty.image (σ ^ i))) *
        pascalSeminvariant k (fun j => elemSymm (p ^ s - (j + 2)) (Tz.image (σ ^ i))))
    N_lo = N_hi ∧ σ N_lo = N_lo := by
  intro N_lo N_hi
  have heq : N_lo = N_hi := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := (isConicDefectTriple_map_ringEquiv (σ ^ i) h).1
    exact conicDefect_primePow_allOrder_triple_product p s hi k hk2 hk_lt
  refine ⟨heq, ?_⟩
  -- Rewrite N_lo as ∏_{i < d} (σ^i)(L) where L is the un-twisted triple product
  let L : K := pascalSeminvariant k (fun j => elemSymm (j + 2) Tx) *
    pascalSeminvariant k (fun j => elemSymm (j + 2) Ty) *
    pascalSeminvariant k (fun j => elemSymm (j + 2) Tz)
  have hNlo_eq : N_lo = ∏ i ∈ Finset.range d, (σ ^ i) L := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hx := (isConicDefectTriple_map_ringEquiv (σ ^ i) h).2 k
    have hy := (isConicDefectTriple_map_ringEquiv (σ ^ i) (conicDefect_rotate h)).2 k
    have hz := (isConicDefectTriple_map_ringEquiv (σ ^ i) (conicDefect_rotate (conicDefect_rotate h))).2 k
    rw [hx, hy, hz, ← map_mul, ← map_mul]
  rw [hNlo_eq, map_prod]
  have hshift : ∏ i ∈ Finset.range d, σ ((σ ^ i) L) =
      ∏ i ∈ Finset.range d, (σ ^ (i + 1)) L := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ']
    rfl
  rw [hshift]
  have hd1 : d = (d - 1) + 1 := by omega
  conv_lhs => rw [hd1, Finset.prod_range_succ]
  conv_rhs => rw [hd1, Finset.prod_range_succ']
  rw [← hd1, hord L, pow_zero]
  change (∏ x ∈ Finset.range (d - 1), (σ ^ (x + 1)) L) * L =
    (∏ k ∈ Finset.range (d - 1), (σ ^ (k + 1)) L) * L
  rfl

/-- **Unified G2 + G4 + All-Order Lucas–Hasse Bridge on MDS Codes**:
Combines all three pillars on an MDS code `C ⊆ K^ι` of dimension `k ≥ 3` over a finite field `K`
of characteristic `p` whose tangent sets `(T_x, T_y, T_z)` at a frame `(F; x, y, z)` have
prime-power defect `t = |K| + k - 1 - |ι| = p^s` and satisfy `IsConicDefectTriple`:
1. **Stage 37 G4 (`segre_hasse_top_triple_product_closure`)**:
   Top-order (`p^s`-th) Hasse–Schmidt triple product equals `(-1)^(p^s + 1)`.
2. **Stage 40/41 All-Order `pencilHasseDeriv` Seminvariant Tower**:
   For every `m ≥ 2` with `m + 2 < p^s`, the `m`-th Pascal seminvariant triple product of
   `pencilHasseDeriv (j + 2)` equals `(-1)^(m * p^s)` times the dual `p^s - (j + 2)` triple product.
3. **Stage 37 G2 (`galoisAggregatedDualSubspace`)**:
   For any `N`-arc `p_arc : Fin N → Fin (r + 1) → K` (`r + 1 ≤ N`) admitting a nowhere-zero
   `σ`-twisted Veronese dependency `lam`, the Galois-aggregated dual subspace stays inside
   `ker(colSumMap p_arc)` with `r + 1 ≤ finrank(galoisAggregatedDualSubspace p_arc) ≤ N - (r + 1)`,
   while the Galois orbit norm of the all-order seminvariant triple product descends to `Fix(σ)`. -/
theorem mds_primePow_conicDefect_G2_G4_allOrder_bridge
    {ι : Type*} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k) (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C) (F : Finset ι) (hF : F.card = k - 3)
    (x y z : ι) (hxF : x ∉ F) (hyF : y ∉ F) (hzF : z ∉ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e_x e_y e_z : ι → K)
    (hexC : e_x ∈ C) (heyC : e_y ∈ C) (hezC : e_z ∈ C)
    (hF0 : ∀ a ∈ F, e_x a = 0 ∧ e_y a = 0 ∧ e_z a = 0)
    (hexx : e_x x = 1) (hexy : e_x y = 0) (hexz : e_x z = 0)
    (heyx : e_y x = 0) (heyy : e_y y = 1) (heyz : e_y z = 0)
    (hezx : e_z x = 0) (hezy : e_z y = 0) (hezz : e_z z = 1)
    (hRnz : ∀ r, r ∉ F → r ≠ x → r ≠ y → r ≠ z → e_x r ≠ 0 ∧ e_y r ≠ 0 ∧ e_z r ≠ 0)
    (ht_eq : Fintype.card K + k - 1 - Fintype.card ι = p ^ s)
    {lam0 mu0 nu0 : K}
    (hconic : IsConicDefectTriple (p ^ s)
      ((Finset.univ.erase 0) \
        (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_z r / e_y r))
      ((Finset.univ.erase 0) \
        (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_x r / e_z r))
      ((Finset.univ.erase 0) \
        (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_y r / e_x r))
      lam0 mu0 nu0)
    (σ : K ≃+* K) (d : ℕ) (hd : 1 ≤ d) (hord : ∀ a : K, (σ ^ d) a = a)
    {r N : ℕ} {p_arc : Fin N → Fin (r + 1) → K}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent K (fun j : S => p_arc j.1))
    (hN : r + 1 ≤ N)
    {lam : Fin N → K} (hlam : lam ∈ twistedVeroneseDep σ p_arc)
    (hlam_nz : ∀ j : Fin N, lam j ≠ 0) :
    let R : Finset ι := Finset.univ \ insert x (insert y (insert z F))
    let T_x : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_z r / e_y r)
    let T_y : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_x r / e_z r)
    let T_z : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_y r / e_x r)
    let Lx : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_x i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    let Ly : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_y i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    let Lz : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_z i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    -- (1) Stage 37 G4 top Hasse–Schmidt triple product closure
    (pencilHasseDeriv (p ^ s) Lz Ly T_x (Pi.single z 1) (Pi.single y 1) *
      pencilHasseDeriv (p ^ s) Lx Lz T_y (Pi.single x 1) (Pi.single z 1) *
      pencilHasseDeriv (p ^ s) Ly Lx T_z (Pi.single y 1) (Pi.single x 1) = (-1 : K) ^ (p ^ s + 1)) ∧
    -- (2) All-order pencilHasseDeriv seminvariant triple-product tower + σ-fixed Galois norm
    (∀ m, 2 ≤ m → m + 2 < p ^ s →
      (pascalSeminvariant m (fun j => pencilHasseDeriv (j + 2) Lz Ly T_x (Pi.single z 1) (Pi.single y 1)) *
        pascalSeminvariant m (fun j => pencilHasseDeriv (j + 2) Lx Lz T_y (Pi.single x 1) (Pi.single z 1)) *
        pascalSeminvariant m (fun j => pencilHasseDeriv (j + 2) Ly Lx T_z (Pi.single y 1) (Pi.single x 1)) =
        (-1 : K) ^ (m * p ^ s) *
          (pascalSeminvariant m (fun j => pencilHasseDeriv (p ^ s - (j + 2)) Lz Ly T_x (Pi.single z 1) (Pi.single y 1)) *
            pascalSeminvariant m (fun j => pencilHasseDeriv (p ^ s - (j + 2)) Lx Lz T_y (Pi.single x 1) (Pi.single z 1)) *
            pascalSeminvariant m (fun j => pencilHasseDeriv (p ^ s - (j + 2)) Ly Lx T_z (Pi.single y 1) (Pi.single x 1)))) ∧
      σ (∏ i ∈ Finset.range d,
        (pascalSeminvariant m (fun j => elemSymm (j + 2) (T_x.image (σ ^ i))) *
          pascalSeminvariant m (fun j => elemSymm (j + 2) (T_y.image (σ ^ i))) *
          pascalSeminvariant m (fun j => elemSymm (j + 2) (T_z.image (σ ^ i))))) =
        ∏ i ∈ Finset.range d,
          (pascalSeminvariant m (fun j => elemSymm (j + 2) (T_x.image (σ ^ i))) *
            pascalSeminvariant m (fun j => elemSymm (j + 2) (T_y.image (σ ^ i))) *
            pascalSeminvariant m (fun j => elemSymm (j + 2) (T_z.image (σ ^ i))))) ∧
    -- (3) Stage 37 G2 Galois-aggregated dual subspace containment and finrank bounds
    (galoisAggregatedDualSubspace p_arc ≤ LinearMap.ker (colSumMap p_arc) ∧
      r + 1 ≤ Module.finrank K (galoisAggregatedDualSubspace p_arc) ∧
      Module.finrank K (galoisAggregatedDualSubspace p_arc) ≤ N - (r + 1)) := by
  intro R T_x T_y T_z Lx Ly Lz
  have hLx : ∀ i : ι, Lx (Pi.single i 1) = e_x i := fun i => by simp [Lx, Pi.single_apply]
  have hLy : ∀ i : ι, Ly (Pi.single i 1) = e_y i := fun i => by simp [Ly, Pi.single_apply]
  have hLz : ∀ i : ι, Lz (Pi.single i 1) = e_z i := fun i => by simp [Lz, Pi.single_apply]
  refine ⟨?_, fun m hm2 hm_lt => ⟨?_, ?_⟩, ?_⟩
  · have hG4 := segre_hasse_top_triple_product_closure C k hk hC_dim hmds F hF x y z hxF hyF hzF
      hxy hxz hyz e_x e_y e_z hexC heyC hezC hF0 hexx hexy hexz heyx heyy heyz hezx hezy hezz hRnz
    dsimp only at hG4
    rw [ht_eq] at hG4
    exact hG4
  · exact conicDefect_primePow_allOrder_pencilHasseDeriv_triple_product p s hconic
      Lx Ly Lz (Pi.single x 1) (Pi.single y 1) (Pi.single z 1)
      (by rw [hLx, hexx]) (by rw [hLx, hexy]) (by rw [hLx, hexz])
      (by rw [hLy, heyx]) (by rw [hLy, heyy]) (by rw [hLy, heyz])
      (by rw [hLz, hezx]) (by rw [hLz, hezy]) (by rw [hLz, hezz])
      m hm2 hm_lt
  · exact (conicDefect_primePow_galois_orbit_norm_invariant p s hconic m hm2 hm_lt σ d hd hord).2
  · exact ⟨galoisAggregatedDualSubspace_le_ker_colSumMap p_arc,
      finrank_galoisAggregatedDualSubspace_bounds σ harc hN hlam hlam_nz⟩

end SegreHasseAndGaloisBridge

end FiniteFieldFermat.Stage41
