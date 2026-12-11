import FiniteFieldFermat.Stage37GaloisDualG2AndSegreHasseClosureG4
import FiniteFieldFermat.ConicDefectCore
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Finset.Interval

/-!
# Stage 40: Full All-Order Conic-Defect Shift Law & Prime-Power Lucas–Hasse Duality Tower

This module generalizes Stage 38's order-`1` and order-`2` cross-pencil shift laws to
**every order `0 ≤ m ≤ t`**, and promotes the characteristic-`p` critical duality from
`m = 2 ↔ p - 2` at `t = p` to the **complete prime-power Lucas–Hasse duality tower**
for all `2 ≤ m < p^s` at any prime-power defect `t = p^s`:

1. **Master All-`m`, All-`t` Conic-Defect Shift Law** (`conicDefect_master_shift_law`):
   Over any field `K` of any characteristic, for any `IsConicDefectTriple t Tx Ty Tz lam0 mu0 nu0`
   and every `0 ≤ m ≤ t`,
   `e_m(T_y) / μ₀^m = ∑_{r=0}^{m} (-1)^r * C(t + 1 - r, m - r) * ν₀^r * e_{t-r}(T_z) / e_t(T_z)`.
   Proved directly from the 1-line polynomial identity
   `X * P_{T_y/μ₀}(X) = (-1)^t * (X - 1) * P_{T_z⁻¹ * ν₀}(1 - X)`.

2. **Full Prime-Power Lucas–Hasse Duality Tower** (`conicDefect_lucas_hasse_tower`):
   In characteristic `p` (`[Fact p.Prime]`, `[CharP K p]`), when `t = p^s` and `2 ≤ m < p^s`,
   the `r = 0, 1` terms vanish identically (`charP_choose_prime_pow_vanish`) and the remaining
   binomial coefficients collapse to `(-1)^(m-r) * C(m - 2, r - 2)` (`charP_choose_prime_pow_sub`),
   yielding
   `e_m(T_y) / μ₀^m = (-1)^m * ∑_{r=2}^{m} C(m - 2, r - 2) * ν₀^r * e_{p^s - r}(T_z) / e_{p^s}(T_z)`.

3. **Exact Pascal Involution** (`conicDefect_lucas_hasse_pascal_involution`):
   By binomial inversion, the Lucas–Hasse tower is self-inverse:
   `∑_{k=2}^{m} C(m - 2, k - 2) * (e_k(T_y) / μ₀^k) = (-1)^m * ν₀^m * e_{p^s - m}(T_z) / e_{p^s}(T_z)`.

4. **Parameter-Free Higher-Order Prime-Power Invariants**:
   - `conicDefect_primePow_order2_triple_product`: `e₂(T_x)e₂(T_y)e₂(T_z) + e_{p^s-2}(T_x)e_{p^s-2}(T_y)e_{p^s-2}(T_z) = 0`
     for every prime power `t = p^s ≥ 3`.
   - `conicDefect_primePow_order3_cyclic_ratio` and `conicDefect_primePow_order3_cubic_invariant`:
     For every prime power `t = p^s ≥ 4`, setting `α_x = e₃(T_x) / e₂(T_x)` and
     `β_x = e_{p^s - 3}(T_x) / e_{p^s - 2}(T_x)`, eliminating `(λ₀, μ₀, ν₀)` yields the
     **parameter-free order-`3 ↔ (p^s - 3)` cubic invariant**
     `α_x α_y α_z + β_x β_y β_z + (α_x β_x + α_y β_y + α_z β_z) - 1 = 0`.

5. **Hasse-Derivative Bridge** (`conicDefect_lucas_hasse_tower_pencilHasseDeriv`):
   Expresses the entire Lucas–Hasse tower directly in terms of Stage 37's `pencilHasseDeriv`.
-/

namespace FiniteFieldFermat.Stage40

open FiniteFieldFermat.Stage37
open FiniteFieldFermat.Stage38
open scoped BigOperators
open Polynomial

section PolynomialVieta

variable {K : Type*} [Field K]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih => rw [Finset.sum_insert hat, coeff_add, ih, Finset.sum_insert hat]

/-- **Vieta Coefficient Formula for `elemSymm`**:
For any finite set `A ⊂ K` and any `m ≤ A.card`, the `(A.card - m)`-th coefficient of
`∏ a ∈ A, (X - C a)` equals `(-1)^m * elemSymm m A`. -/
theorem coeff_prod_X_sub_C_eq_elemSymm [DecidableEq K] (A : Finset K) :
    ∀ m ≤ A.card,
      (∏ a ∈ A, (X - C a)).coeff (A.card - m) = (-1 : K) ^ m * elemSymm m A := by
  induction A using Finset.induction_on with
  | empty =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp [elemSymm]
  | @insert x s hxs ih =>
    intro m hm
    rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs]
    have hmul : ((X - C x) * ∏ a ∈ s, (X - C a)).coeff (s.card + 1 - m) =
        (X * ∏ a ∈ s, (X - C a)).coeff (s.card + 1 - m) -
          x * (∏ a ∈ s, (X - C a)).coeff (s.card + 1 - m) := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
    rw [hmul]
    cases m with
    | zero =>
      have hdeg : (∏ a ∈ s, (X - C a)).natDegree ≤ s.card := by
        calc
          (∏ a ∈ s, (X - C a)).natDegree ≤ ∑ a ∈ s, (X - C a).natDegree := natDegree_prod_le _ _
          _ = ∑ _a ∈ s, 1 := Finset.sum_congr rfl fun a _ => natDegree_X_sub_C a
          _ = s.card := by simp
      have hhi : (∏ a ∈ s, (X - C a)).coeff (s.card + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [Nat.sub_zero, coeff_X_mul, hhi, mul_zero, sub_zero, pow_zero, one_mul]
      have h0 := ih 0 (Nat.zero_le _)
      simp only [Nat.sub_zero, pow_zero, one_mul] at h0
      rw [h0]
      simp [elemSymm]
    | succ k =>
      have hk_le : k ≤ s.card := by
        rw [Finset.card_insert_of_notMem hxs] at hm; omega
      have hsub_eq : s.card + 1 - (k + 1) = s.card - k := by omega
      rw [hsub_eq]
      -- Recurrence for elemSymm (k + 1) (insert x s)
      have he_ins : elemSymm (k + 1) (insert x s) = elemSymm (k + 1) s + x * elemSymm k s := by
        unfold elemSymm
        rw [Finset.powersetCard_succ_insert hxs, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B hB => ?_
            have hxB : x ∉ B := fun h => hxs ((Finset.mem_powersetCard.1 hB).1 h)
            rw [Finset.prod_insert hxB]
          · intro B hB C hC hbc
            have hxB : x ∉ B := fun h => hxs ((Finset.mem_powersetCard.1 hB).1 h)
            have hxC : x ∉ C := fun h => hxs ((Finset.mem_powersetCard.1 hC).1 h)
            have := congr_arg (fun X => X.erase x) hbc
            simpa [Finset.erase_insert hxB, Finset.erase_insert hxC] using this
        · rw [Finset.disjoint_left]
          intro B hB hB'
          rcases Finset.mem_image.1 hB' with ⟨C, _, rfl⟩
          exact hxs ((Finset.mem_powersetCard.1 hB).1 (Finset.mem_insert_self x C))
      rw [he_ins]
      by_cases hks : k = s.card
      · subst hks
        have he_gt : elemSymm (s.card + 1) s = 0 := by
          unfold elemSymm
          rw [Finset.powersetCard_eq_empty.2 (by omega), Finset.sum_empty]
        rw [Nat.sub_self, he_gt, zero_add]
        have hX0 : (X * ∏ a ∈ s, (X - C a)).coeff 0 = 0 := by simp
        rw [hX0, zero_sub]
        have ihk := ih s.card le_rfl
        rw [Nat.sub_self] at ihk
        rw [ihk]
        rw [pow_succ]
        ring
      · have hk1_le : k + 1 ≤ s.card := by omega
        have hpos : s.card - k = (s.card - (k + 1)) + 1 := by omega
        rw [hpos, coeff_X_mul, ← hpos]
        rw [ih (k + 1) hk1_le, ih k hk_le]
        rw [pow_succ]
        ring

/-- Helper: `∏ a ∈ A, (X - C a)` as an explicit sum over `0 ≤ m ≤ A.card`. -/
private lemma prod_X_sub_C_eq_sum [DecidableEq K] (A : Finset K) :
    ∏ a ∈ A, (X - C a) =
      ∑ m ∈ Finset.range (A.card + 1),
        C ((-1 : K) ^ m * elemSymm m A) * X ^ (A.card - m) := by
  ext n
  rw [coeff_finset_sum]
  have hdeg : (∏ a ∈ A, (X - C a)).natDegree ≤ A.card := by
    calc
      (∏ a ∈ A, (X - C a)).natDegree ≤ ∑ a ∈ A, (X - C a).natDegree := natDegree_prod_le _ _
      _ = ∑ _a ∈ A, 1 := Finset.sum_congr rfl fun a _ => natDegree_X_sub_C a
      _ = A.card := by simp
  by_cases hn : n ≤ A.card
  · rw [Finset.sum_eq_single (A.card - n)]
    · have hsub : A.card - (A.card - n) = n := by omega
      rw [hsub, coeff_C_mul, coeff_X_pow_self, mul_one]
      have h := coeff_prod_X_sub_C_eq_elemSymm A (A.card - n) (by omega)
      rwa [hsub] at h
    · intro m hm hne
      rw [Finset.mem_range] at hm
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.2 (fun h => by omega), mul_zero]
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_range]; omega
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.2 (fun h => by omega), mul_zero]

/-- Helper: coefficient of `X^k` in `(1 - X)^n` is `(-1)^k * C(n, k)` for `k ≤ n`. -/
private lemma coeff_one_sub_X_pow (n k : ℕ) :
    ((1 - X : K[X]) ^ n).coeff k = (-1 : K) ^ k * (n.choose k : K) := by
  have hnegX : ∀ j : ℕ, (-X : K[X]) ^ j = C ((-1 : K) ^ j) * X ^ j := fun j => by
    rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
  rw [sub_eq_add_neg, add_pow, coeff_finset_sum]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single (n - k)]
    · have hsub : n - (n - k) = k := by omega
      rw [one_pow, one_mul, hsub, hnegX, mul_comm (C ((-1 : K) ^ k) * X ^ k),
        coeff_natCast_mul, coeff_C_mul, coeff_X_pow_self, mul_one,
        Nat.choose_symm hk, mul_comm]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [one_pow, one_mul, hnegX, mul_comm (C ((-1 : K) ^ (n - i)) * X ^ (n - i)),
        coeff_natCast_mul, coeff_C_mul, coeff_X_pow,
        ite_eq_right_iff.2 (fun h => by omega), mul_zero, mul_zero]
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_range]; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [one_pow, one_mul, hnegX, mul_comm (C ((-1 : K) ^ (n - i)) * X ^ (n - i)),
      coeff_natCast_mul, coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.2 (fun h => by omega), mul_zero, mul_zero]

end PolynomialVieta

section MasterShiftLaw

variable {K : Type*} [Field K]

/-- Helper: scaling `elemSymm m (A.image (c * ·)) = c^m * elemSymm m A` for `c ≠ 0`. -/
private lemma elemSymm_scale' [DecidableEq K] (m : ℕ) (c : K) (hc : c ≠ 0) (A : Finset K) :
    elemSymm m (A.image (fun x => c * x)) = c ^ m * elemSymm m A := by
  unfold elemSymm
  have hinj : Function.Injective (fun x : K => c * x) := fun a b h => mul_left_cancel₀ hc h
  have himg : (A.image (fun x => c * x)).powersetCard m =
      (A.powersetCard m).image (fun S => S.image (fun x => c * x)) := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨hTsub, hTcard⟩
      let S := A.filter (fun x => c * x ∈ T)
      refine ⟨S, ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · have hST : S.image (fun x => c * x) = T := by
          ext y
          simp only [S, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hcx⟩, rfl⟩; exact hcx
          · intro hy
            rcases Finset.mem_image.1 (hTsub hy) with ⟨x, hxA, rfl⟩
            exact ⟨x, ⟨hxA, hy⟩, rfl⟩
        rw [← Finset.card_image_of_injective S hinj, hST, hTcard]
      · ext y
        simp only [S, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hcx⟩, rfl⟩; exact hcx
        · intro hy
          rcases Finset.mem_image.1 (hTsub hy) with ⟨x, hxA, rfl⟩
          exact ⟨x, ⟨hxA, hy⟩, rfl⟩
    · rintro ⟨S, ⟨hSsub, hScard⟩, rfl⟩
      exact ⟨Finset.image_subset_image hSsub, by rw [Finset.card_image_of_injective S hinj, hScard]⟩
  rw [himg, Finset.sum_image]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_image (fun a _ b _ h => hinj h), Finset.prod_mul_distrib,
      Finset.prod_const, (Finset.mem_powersetCard.1 hS).2]
  · intro S₁ _ S₂ _ heq
    dsimp only at heq
    ext x
    constructor <;> intro hx
    · have : c * x ∈ S₂.image (fun y => c * y) := by rw [← heq]; exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.1 this with ⟨y, hy, hxy⟩
      rwa [← hinj hxy]
    · have : c * x ∈ S₁.image (fun y => c * y) := by rw [heq]; exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.1 this with ⟨y, hy, hxy⟩
      rwa [← hinj hxy]

/-- Helper: `elemSymm (A.card - m) A / elemSymm A.card A = elemSymm m (A.image Inv.inv)`. -/
private lemma elemSymm_inv_duality' [DecidableEq K] (m : ℕ) (A : Finset K) (hm : m ≤ A.card)
    (hA : ∀ x ∈ A, x ≠ 0) :
    elemSymm (A.card - m) A / elemSymm A.card A = elemSymm m (A.image Inv.inv) := by
  have hprod_ne : (∏ x ∈ A, x) ≠ 0 := Finset.prod_ne_zero_iff.2 hA
  have hetop : elemSymm A.card A = ∏ x ∈ A, x := by
    unfold elemSymm
    rw [Finset.powersetCard_self, Finset.sum_singleton]
  rw [hetop, div_eq_iff hprod_ne]
  unfold elemSymm
  have hinj : Function.Injective (Inv.inv : K → K) := inv_injective
  have himg : (A.image Inv.inv).powersetCard m = (A.powersetCard m).image (fun S => S.image Inv.inv) := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨hTsub, hTcard⟩
      let S := A.filter (fun x => x⁻¹ ∈ T)
      refine ⟨S, ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · have hST : S.image Inv.inv = T := by
          ext y
          simp only [S, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hy
            rcases Finset.mem_image.1 (hTsub hy) with ⟨x, hxA, rfl⟩
            exact ⟨x, ⟨hxA, hy⟩, rfl⟩
        rw [← Finset.card_image_of_injective S hinj, hST, hTcard]
      · ext y
        simp only [S, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hy
          rcases Finset.mem_image.1 (hTsub hy) with ⟨x, hxA, rfl⟩
          exact ⟨x, ⟨hxA, hy⟩, rfl⟩
    · rintro ⟨S, ⟨hSsub, hScard⟩, rfl⟩
      exact ⟨Finset.image_subset_image hSsub, by rw [Finset.card_image_of_injective S hinj, hScard]⟩
  rw [himg, Finset.sum_image]
  · rw [Finset.sum_mul]
    refine Finset.sum_bij (fun S _ => A \ S) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_powersetCard.1 hS with ⟨hSA, hSc⟩
      exact Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hSA, hSc]; omega⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_powersetCard.1 hS₁).1
      have h2 := (Finset.mem_powersetCard.1 hS₂).1
      have := congr_arg (fun X => A \ X) heq
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
    · intro U hU
      rcases Finset.mem_powersetCard.1 hU with ⟨hUA, hUc⟩
      refine ⟨A \ U, Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, ?_⟩,
        Finset.sdiff_sdiff_eq_self hUA⟩
      rw [Finset.card_sdiff_of_subset hUA, hUc]
    · intro S hS
      have hSA := (Finset.mem_powersetCard.1 hS).1
      have hprodAS : (∏ x ∈ A \ S, x) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun x hx => hA x (Finset.sdiff_subset hx)
      rw [Finset.prod_image (fun a _ b _ h => hinj h), Finset.prod_inv_distrib,
        ← Finset.prod_sdiff hSA]
      field_simp [hprodAS]
  · intro S₁ _ S₂ _ heq
    dsimp only at heq
    ext x
    constructor <;> intro hx
    · have : x⁻¹ ∈ S₂.image Inv.inv := by rw [← heq]; exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.1 this with ⟨y, hy, hxy⟩
      rwa [← hinj hxy]
    · have : x⁻¹ ∈ S₁.image Inv.inv := by rw [heq]; exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.1 this with ⟨y, hy, hxy⟩
      rwa [← hinj hxy]

/-- **Master All-`m`, All-`t` Conic-Defect Shift Law (Any Characteristic)**:
For any `IsConicDefectTriple t Tx Ty Tz lam0 mu0 nu0` (`t ≥ 1`) and every `0 ≤ m ≤ t`,
`e_m(T_y) / μ₀^m = ∑_{r=0}^{m} (-1)^r * C(t + 1 - r, m - r) * ν₀^r * (e_{t - r}(T_z) / e_t(T_z))`. -/
theorem conicDefect_master_shift_law [DecidableEq K] {t : ℕ}
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple t Tx Ty Tz lam0 mu0 nu0)
    (m : ℕ) (hm : m ≤ t) :
    elemSymm m Ty / mu0 ^ m =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : K) ^ r * (((t + 1 - r).choose (m - r) : ℕ) : K) *
          (nu0 ^ r * (elemSymm (t - r) Tz / elemSymm t Tz)) := by
  rcases h.exists_param with ⟨S, hScard, hSprop, _, hTy, hTz⟩
  let W : Finset K := S.image Inv.inv
  have hWcard : W.card = t - 1 := by
    dsimp only [W]
    rw [Finset.card_image_of_injective S inv_injective, hScard]
  have h1W : (1 : K) ∉ W := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨u, hu, hu1⟩
    exact (hSprop u hu).2 (inv_injective (by simpa using hu1))
  have h1S : (1 : K) ∉ S := fun hmem => (hSprop 1 hmem).2 rfl
  let A : Finset K := insert (1 : K) (W.image (fun w => (1 : K) - w))
  let B : Finset K := insert (1 : K) W
  have h1A : (1 : K) ∉ W.image (fun w => (1 : K) - w) := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨w, hw, hw1⟩
    rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩
    exact inv_ne_zero (hSprop u hu).1 (by linear_combination -hw1)
  have hAcard : A.card = t := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem h1A,
      Finset.card_image_of_injective W (fun a b hab => by linear_combination -hab), hWcard]
    have := h.ht_pos; omega
  have hBcard : B.card = t := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem h1W, hWcard]
    have := h.ht_pos; omega
  -- Express Ty = A.image (mu0 * ·) and Tz.image Inv.inv = B.image (nu0⁻¹ * ·)
  have hTy_eq : Ty = A.image (fun x => mu0 * x) := by
    rw [hTy]
    dsimp only [A, W]
    rw [Finset.image_insert, Finset.image_image, Finset.image_image, mul_one]
    rfl
  have hTz_card : Tz.card = t := by
    rw [hTz, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective S (fun a b hab => mul_left_cancel₀ h.hnu0 hab), hScard]
    · have := h.ht_pos; omega
    · intro hmem
      rcases Finset.mem_image.1 hmem with ⟨u, hu, heq⟩
      exact (hSprop u hu).2 (mul_left_cancel₀ h.hnu0 (by simpa using heq))
  have hTz_nz : ∀ z ∈ Tz, z ≠ 0 := by
    intro z hz
    rw [hTz, Finset.mem_insert] at hz
    rcases hz with rfl | himg
    · exact h.hnu0
    · rcases Finset.mem_image.1 himg with ⟨u, hu, rfl⟩
      exact mul_ne_zero h.hnu0 (hSprop u hu).1
  have hTz_inv_im : Tz.image Inv.inv = B.image (fun x => nu0⁻¹ * x) := by
    rw [hTz]
    ext y
    simp only [B, W, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨z, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨1, Or.inl rfl, by simp⟩
      · exact ⟨u⁻¹, Or.inr ⟨u, hu, rfl⟩, by simp [mul_comm]⟩
    · rintro ⟨z, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨nu0, Or.inl rfl, by simp⟩
      · exact ⟨nu0 * u, Or.inr ⟨u, hu, rfl⟩, by simp [mul_comm]⟩
  -- Rewrite LHS = elemSymm m A and R_r = elemSymm r B
  have hL : elemSymm m Ty / mu0 ^ m = elemSymm m A := by
    rw [hTy_eq, elemSymm_scale' m mu0 h.hmu0 A, mul_div_cancel_left₀ _ (pow_ne_zero m h.hmu0)]
  have hR : ∀ r ≤ t, nu0 ^ r * (elemSymm (t - r) Tz / elemSymm t Tz) = elemSymm r B := by
    intro r hr
    rw [← hTz_card, elemSymm_inv_duality' r Tz (by rw [hTz_card]; exact hr) hTz_nz,
      hTz_inv_im, elemSymm_scale' r nu0⁻¹ (inv_ne_zero h.hnu0) B,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h.hnu0, one_pow, one_mul]
  rw [hL]
  have hsum_eq : ∑ r ∈ Finset.range (m + 1),
      (-1 : K) ^ r * (((t + 1 - r).choose (m - r) : ℕ) : K) *
        (nu0 ^ r * (elemSymm (t - r) Tz / elemSymm t Tz)) =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : K) ^ r * (((t + 1 - r).choose (m - r) : ℕ) : K) * elemSymm r B := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [hR r (by omega)]
  rw [hsum_eq]
  -- Core 1-line polynomial identity: X * P_A(X) = (-1)^t * (X - 1) * P_B(1 - X)
  let PA : K[X] := ∏ a ∈ A, (X - C a)
  let PB : K[X] := ∏ b ∈ B, (X - C b)
  have hpoly_id : X * PA = C ((-1 : K) ^ t) * (X - 1) * PB.comp (1 - X) := by
    dsimp only [PA, PB, A, B]
    rw [Finset.prod_insert h1A, Finset.prod_insert h1W,
      Finset.prod_image (fun a _ b _ hab => by linear_combination -hab)]
    rw [Polynomial.mul_comp, Polynomial.prod_comp]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp, map_one]
    have h1x : (1 : K[X]) - X - 1 = -X := by ring
    rw [h1x]
    have hprod_neg : ∏ w ∈ W, ((1 : K[X]) - X - C w) =
        C ((-1 : K) ^ (t - 1)) * ∏ w ∈ W, (X - C (1 - w)) := by
      have hfac : ∀ w ∈ W, (1 : K[X]) - X - C w = C (-1 : K) * (X - C (1 - w)) := fun w _ => by
        rw [map_neg, map_one, map_sub, map_one]; ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hWcard, map_pow]
    rw [hprod_neg]
    have hpow : ((-1 : K) ^ t) * ((-1 : K) ^ (t - 1)) = -1 := by
      rw [← pow_add]
      have ht2 : t + (t - 1) = 2 * (t - 1) + 1 := by have := h.ht_pos; omega
      rw [ht2, pow_succ, pow_mul]
      norm_num
    calc
      X * ((X - 1) * ∏ w ∈ W, (X - C (1 - w)))
          = (-C (-1 : K)) * (X * ((X - 1) * ∏ w ∈ W, (X - C (1 - w)))) := by
              rw [map_neg, map_one, neg_neg, one_mul]
      _ = C ((-1 : K) ^ t) * (X - 1) * (-X * (C ((-1 : K) ^ (t - 1)) * ∏ w ∈ W, (X - C (1 - w)))) := by
              have hC : C ((-1 : K) ^ t) * C ((-1 : K) ^ (t - 1)) = C (-1 : K) := by
                rw [← map_mul, hpow]
              calc
                (-C (-1 : K)) * (X * ((X - 1) * ∏ w ∈ W, (X - C (1 - w))))
                    = -(C ((-1 : K) ^ t) * C ((-1 : K) ^ (t - 1))) *
                        (X * ((X - 1) * ∏ w ∈ W, (X - C (1 - w)))) := by rw [hC]
                _ = C ((-1 : K) ^ t) * (X - 1) *
                        (-X * (C ((-1 : K) ^ (t - 1)) * ∏ w ∈ W, (X - C (1 - w)))) := by ring
  -- Expand PB.comp (1 - X) using prod_X_sub_C_eq_sum
  have hPB_comp : C ((-1 : K) ^ t) * (X - 1) * PB.comp (1 - X) =
      ∑ r ∈ Finset.range (t + 1),
        C ((-1 : K) ^ (t + 1 + r) * elemSymm r B) * (1 - X) ^ (t + 1 - r) := by
    dsimp only [PB]
    rw [prod_X_sub_C_eq_sum B, hBcard, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hpow_exp : (X - 1) * (1 - X) ^ (t - r) = C (-1 : K) * (1 - X) ^ (t + 1 - r) := by
      have hsub : t + 1 - r = (t - r) + 1 := by omega
      rw [hsub, pow_succ, map_neg, map_one]; ring
    calc
      C ((-1 : K) ^ t) * (X - 1) * (C ((-1 : K) ^ r * elemSymm r B) * (1 - X) ^ (t - r))
          = C ((-1 : K) ^ t) * C ((-1 : K) ^ r * elemSymm r B) * ((X - 1) * (1 - X) ^ (t - r)) := by ring
      _ = C ((-1 : K) ^ t) * C ((-1 : K) ^ r * elemSymm r B) * (C (-1 : K) * (1 - X) ^ (t + 1 - r)) := by
            rw [hpow_exp]
      _ = C ((-1 : K) ^ (t + 1 + r) * elemSymm r B) * (1 - X) ^ (t + 1 - r) := by
            rw [← mul_assoc, ← map_mul, ← map_mul]
            congr 2
            rw [pow_add, pow_add, pow_one]; ring
  -- Compare coeff (t + 1 - m) on both sides of hpoly_id
  have hcoeff := congr_arg (fun p : K[X] => p.coeff (t + 1 - m)) hpoly_id
  rw [hPB_comp] at hcoeff
  have hLHS : (X * PA).coeff (t + 1 - m) = (-1 : K) ^ m * elemSymm m A := by
    have hpos : t + 1 - m = (t - m) + 1 := by omega
    rw [hpos, coeff_X_mul]
    dsimp only [PA]
    have h := coeff_prod_X_sub_C_eq_elemSymm A m (by rw [hAcard]; exact hm)
    rwa [hAcard] at h
  rw [hLHS, coeff_finset_sum] at hcoeff
  have hRHS : (∑ r ∈ Finset.range (t + 1),
        (C ((-1 : K) ^ (t + 1 + r) * elemSymm r B) * (1 - X) ^ (t + 1 - r)).coeff (t + 1 - m)) =
      (-1 : K) ^ m * ∑ r ∈ Finset.range (m + 1),
        (-1 : K) ^ r * (((t + 1 - r).choose (m - r) : ℕ) : K) * elemSymm r B := by
    rw [Finset.mul_sum]
    have hsplit : Finset.range (m + 1) ⊆ Finset.range (t + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsplit]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [coeff_C_mul, coeff_one_sub_X_pow]
      have hch : (t + 1 - r).choose (t + 1 - m) = (t + 1 - r).choose (m - r) := by
        rw [← Nat.choose_symm (by omega : m - r ≤ t + 1 - r)]
        congr 1; omega
      rw [hch]
      have hsign : (-1 : K) ^ (t + 1 + r) * (-1 : K) ^ (t + 1 - m) = (-1 : K) ^ m * (-1 : K) ^ r := by
        rw [← pow_add, ← pow_add]
        have heven : (t + 1 + r) + (t + 1 - m) + (m + r) = 2 * (t + 1 + r) := by omega
        have h1 : (-1 : K) ^ ((t + 1 + r) + (t + 1 - m)) * (-1 : K) ^ (m + r) = 1 := by
          rw [← pow_add, heven, pow_mul]; norm_num
        have h2 : (-1 : K) ^ (m + r) * (-1 : K) ^ (m + r) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : K) ^ ((t + 1 + r) + (t + 1 - m))
              = (-1 : K) ^ ((t + 1 + r) + (t + 1 - m)) * ((-1 : K) ^ (m + r) * (-1 : K) ^ (m + r)) := by
                  rw [h2, mul_one]
          _ = ((-1 : K) ^ ((t + 1 + r) + (t + 1 - m)) * (-1 : K) ^ (m + r)) * (-1 : K) ^ (m + r) := by
                  ring
          _ = (-1 : K) ^ (m + r) := by rw [h1, one_mul]
      calc
        (-1 : K) ^ (t + 1 + r) * elemSymm r B *
            ((-1 : K) ^ (t + 1 - m) * (((t + 1 - r).choose (m - r) : ℕ) : K))
            = ((-1 : K) ^ (t + 1 + r) * (-1 : K) ^ (t + 1 - m)) *
                (((t + 1 - r).choose (m - r) : ℕ) : K) * elemSymm r B := by ring
        _ = (-1 : K) ^ m * ((-1 : K) ^ r * (((t + 1 - r).choose (m - r) : ℕ) : K) * elemSymm r B) := by
              rw [hsign]; ring
    · intro r hr hnot
      rw [Finset.mem_range] at hr hnot
      rw [coeff_C_mul, coeff_one_sub_X_pow, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, mul_zero, mul_zero]
  rw [hRHS] at hcoeff
  have hsign_ne : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  exact mul_left_cancel₀ hsign_ne hcoeff

end MasterShiftLaw

section PrimePowerLucasHasseTower

variable {K : Type*} [Field K]

/-- **Prime-Power Binomial Vanishing in Characteristic `p`**:
For a prime `p` with `CharP K p` and any `s : ℕ`:
1. For `1 ≤ k < p^s`, `((p^s).choose k : K) = 0`.
2. For `2 ≤ m < p^s`, `((p^s + 1).choose m : K) = 0`. -/
theorem charP_choose_prime_pow_vanish (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ) :
    (∀ k, 1 ≤ k → k < p ^ s → (((p ^ s).choose k : ℕ) : K) = 0) ∧
    (∀ m, 2 ≤ m → m < p ^ s → (((p ^ s + 1).choose m : ℕ) : K) = 0) := by
  have h1 : ∀ k, 1 ≤ k → k < p ^ s → (((p ^ s).choose k : ℕ) : K) = 0 := by
    intro k hk1 hk2
    have hpoly : (1 + X : K[X]) ^ (p ^ s) = 1 + X ^ (p ^ s) := by
      rw [add_pow_char_pow, one_pow]
    have hcoeff := congr_arg (fun q : K[X] => q.coeff k) hpoly
    rw [add_pow, coeff_finset_sum] at hcoeff
    have hLHS : (∑ i ∈ Finset.range (p ^ s + 1),
        (1 ^ i * X ^ (p ^ s - i) * ((p ^ s).choose i : K[X])).coeff k) =
        (((p ^ s).choose k : ℕ) : K) := by
      rw [Finset.sum_eq_single (p ^ s - k)]
      · simp only [one_pow, one_mul]
        have hsub : p ^ s - (p ^ s - k) = k := by omega
        rw [hsub, mul_comm, coeff_natCast_mul, coeff_X_pow_self, mul_one,
          Nat.choose_symm (by omega : k ≤ p ^ s)]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        simp only [one_pow, one_mul]
        rw [mul_comm, coeff_natCast_mul, coeff_X_pow,
          ite_eq_right_iff.2 (fun h => by omega), mul_zero]
      · intro hnot
        exfalso; apply hnot; rw [Finset.mem_range]; omega
    rw [hLHS, coeff_add, coeff_one, ite_eq_right_iff.2 (fun h => by omega),
      coeff_X_pow, ite_eq_right_iff.2 (fun h => by omega), add_zero] at hcoeff
    exact hcoeff
  refine ⟨h1, fun m hm2 hm_lt => ?_⟩
  have hpascal : (p ^ s + 1).choose m = (p ^ s).choose m + (p ^ s).choose (m - 1) := by
    cases m with
    | zero => omega
    | succ k => rw [Nat.choose_succ_succ, add_comm]; rfl
  rw [hpascal, Nat.cast_add, h1 m (by omega) hm_lt, h1 (m - 1) (by omega) (by omega), add_zero]

/-- **Prime-Power Negative-Binomial Collapse in Characteristic `p`**:
For a prime `p` with `CharP K p`, any `s : ℕ`, any `r ≥ 2`, and any `k` with `k + r ≤ p^s`,
`(((p^s + 1 - r).choose k : ℕ) : K) = (-1)^k * (((k + r - 2).choose (r - 2) : ℕ) : K)`. -/
theorem charP_choose_prime_pow_sub (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ) :
    ∀ r, 2 ≤ r → ∀ k, k + r ≤ p ^ s →
      (((p ^ s + 1 - r).choose k : ℕ) : K) =
        (-1 : K) ^ k * (((k + r - 2).choose (r - 2) : ℕ) : K) := by
  have hvan := (charP_choose_prime_pow_vanish (K := K) p s).1
  intro r hr
  -- Induct on d = r - 2
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 2 := ⟨r - 2, by omega⟩
  induction d with
  | zero =>
    intro k hk
    simp only [zero_add, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    induction k with
    | zero => simp
    | succ j ihj =>
      have hj : j + 2 ≤ p ^ s := by omega
      have hpas : (p ^ s).choose (j + 1) = (p ^ s - 1).choose j + (p ^ s - 1).choose (j + 1) := by
        have hp1 : p ^ s = (p ^ s - 1) + 1 := by omega
        conv_lhs => rw [hp1, Nat.choose_succ_succ]
      have h0 : (((p ^ s).choose (j + 1) : ℕ) : K) = 0 := hvan (j + 1) (by omega) (by omega)
      have hsub1 : p ^ s + 1 - 2 = p ^ s - 1 := by omega
      rw [hsub1]
      rw [hpas, Nat.cast_add] at h0
      have ih_val := ihj hj
      rw [hsub1] at ih_val
      rw [ih_val] at h0
      rw [pow_succ]
      linear_combination h0
  | succ d ihd =>
    intro k hk
    induction k with
    | zero =>
      simp only [zero_add, Nat.choose_zero_right, pow_zero, one_mul]
      have : (d + 1 + 2 - 2) = d + 1 := by omega
      rw [this, Nat.choose_self, Nat.cast_one]
    | succ j ihj =>
      have hpas : (p ^ s + 1 - (d + 2)).choose (j + 1) =
          (p ^ s + 1 - (d + 1 + 2)).choose j + (p ^ s + 1 - (d + 1 + 2)).choose (j + 1) := by
        have hstep : p ^ s + 1 - (d + 2) = (p ^ s + 1 - (d + 1 + 2)) + 1 := by omega
        conv_lhs => rw [hstep, Nat.choose_succ_succ]
      have hcast := congr_arg (fun n : ℕ => (n : K)) hpas
      rw [Nat.cast_add] at hcast
      have hprev := ihd (by omega) (j + 1) (by omega)
      have hcur := ihj (by omega)
      have hpas_rhs : (j + 1 + (d + 1 + 2) - 2).choose (d + 1 + 2 - 2) =
          (j + (d + 1 + 2) - 2).choose (d + 1 + 2 - 2) +
          (j + 1 + (d + 2) - 2).choose (d + 2 - 2) := by
        have h1 : j + 1 + (d + 1 + 2) - 2 = (j + d + 1) + 1 := by omega
        have h2 : d + 1 + 2 - 2 = d + 1 := by omega
        have h3 : j + (d + 1 + 2) - 2 = j + d + 1 := by omega
        have h4 : j + 1 + (d + 2) - 2 = j + d + 1 := by omega
        have h5 : d + 2 - 2 = d := by omega
        rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ, add_comm]
      rw [hpas_rhs, Nat.cast_add, pow_succ]
      linear_combination -hcast + hprev - hcur

/-- **Full Prime-Power Lucas–Hasse Duality Tower**:
For any prime `p` with `CharP K p`, any prime-power defect `t = p^s`, any
`IsConicDefectTriple (p^s) Tx Ty Tz lam0 mu0 nu0`, and every order `2 ≤ m < p^s`,
`e_m(T_y) / μ₀^m = (-1)^m * ∑_{r ∈ Icc 2 m} C(m - 2, r - 2) * ν₀^r * (e_{p^s - r}(T_z) / e_{p^s}(T_z))`. -/
theorem conicDefect_lucas_hasse_tower [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (m : ℕ) (hm2 : 2 ≤ m) (hm_lt : m < p ^ s) :
    elemSymm m Ty / mu0 ^ m =
      (-1 : K) ^ m * ∑ r ∈ Finset.Icc 2 m,
        (((m - 2).choose (r - 2) : ℕ) : K) *
          (nu0 ^ r * (elemSymm (p ^ s - r) Tz / elemSymm (p ^ s) Tz)) := by
  rw [conicDefect_master_shift_law h m (by omega)]
  have hvan := charP_choose_prime_pow_vanish (K := K) p s
  have hsub_set : Finset.Icc 2 m ⊆ Finset.range (m + 1) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]; omega
  rw [Finset.mul_sum, ← Finset.sum_subset hsub_set]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hch := charP_choose_prime_pow_sub (K := K) p s r hr.1 (m - r) (by omega)
    have hidx : m - r + r - 2 = m - 2 := by omega
    rw [hidx] at hch
    rw [hch]
    have hsign : (-1 : K) ^ r * (-1 : K) ^ (m - r) = (-1 : K) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hr.2]
    calc
      (-1 : K) ^ r * ((-1 : K) ^ (m - r) * (((m - 2).choose (r - 2) : ℕ) : K)) *
          (nu0 ^ r * (elemSymm (p ^ s - r) Tz / elemSymm (p ^ s) Tz))
          = ((-1 : K) ^ r * (-1 : K) ^ (m - r)) * (((m - 2).choose (r - 2) : ℕ) : K) *
              (nu0 ^ r * (elemSymm (p ^ s - r) Tz / elemSymm (p ^ s) Tz)) := by ring
      _ = (-1 : K) ^ m * ((((m - 2).choose (r - 2) : ℕ) : K) *
            (nu0 ^ r * (elemSymm (p ^ s - r) Tz / elemSymm (p ^ s) Tz))) := by rw [hsign]; ring
  · intro r hr hnot
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Icc] at hnot
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · simp only [Nat.sub_zero, hvan.2 m hm2 hm_lt, mul_zero, zero_mul]
    · simp only [Nat.add_sub_cancel, hvan.1 (m - 1) (by omega) (by omega), mul_zero, zero_mul]

/-- **Exact Pascal Involution (Inverse Lucas–Hasse Tower)**:
For any prime `p` with `CharP K p`, any prime-power defect `t = p^s`, and every `2 ≤ m < p^s`,
`∑_{k ∈ Icc 2 m} C(m - 2, k - 2) * (e_k(T_y) / μ₀^k) = (-1)^m * ν₀^m * (e_{p^s - m}(T_z) / e_{p^s}(T_z))`. -/
theorem conicDefect_lucas_hasse_pascal_involution [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (m : ℕ) (hm2 : 2 ≤ m) (hm_lt : m < p ^ s) :
    ∑ k ∈ Finset.Icc 2 m,
        (((m - 2).choose (k - 2) : ℕ) : K) * (elemSymm k Ty / mu0 ^ k) =
      (-1 : K) ^ m * (nu0 ^ m * (elemSymm (p ^ s - m) Tz / elemSymm (p ^ s) Tz)) := by
  let R : ℕ → K := fun r => nu0 ^ r * (elemSymm (p ^ s - r) Tz / elemSymm (p ^ s) Tz)
  have hsub : ∀ k ∈ Finset.Icc 2 m,
      (((m - 2).choose (k - 2) : ℕ) : K) * (elemSymm k Ty / mu0 ^ k) =
      ∑ r ∈ Finset.Icc 2 m,
        if r ≤ k then
          (-1 : K) ^ k * (((m - 2).choose (k - 2) : ℕ) : K) * (((k - 2).choose (r - 2) : ℕ) : K) * R r
        else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [conicDefect_lucas_hasse_tower p s h k hk.1 (by omega)]
    have hsub_kr : Finset.Icc 2 k ⊆ Finset.Icc 2 m := Finset.Icc_subset_Icc_right hk.2
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 2 m).filter (fun r => r ≤ k) = Finset.Icc 2 k := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [R]; ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single m]
    · simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]; rfl
    · intro k hk hne
      rw [Finset.mem_Icc] at hk
      simp [show ¬(m ≤ k) by omega]
    · intro hnot
      exfalso; exact hnot (Finset.mem_Icc.2 ⟨hm2, le_rfl⟩)
  · intro r hr hne
    rw [Finset.mem_Icc] at hr
    have hlt : r < m := by omega
    have hfilt : ∑ k ∈ Finset.Icc 2 m,
        (if r ≤ k then (-1 : K) ^ k * (((m - 2).choose (k - 2) : ℕ) : K) *
            (((k - 2).choose (r - 2) : ℕ) : K) * R r else 0) =
        (((m - 2).choose (r - 2) : ℕ) : K) * R r *
          ∑ j ∈ Finset.range (m - r + 1), (-1 : K) ^ (r + j) * (((m - r).choose j : ℕ) : K) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.Icc 2 m).filter (fun k => r ≤ k) = Finset.Icc r m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hf, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - r) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨r + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkr : r + (k - r) = k := by omega
        have hch : (m - 2).choose (k - 2) * (k - 2).choose (r - 2) =
            (m - 2).choose (r - 2) * (m - r).choose (k - r) := by
          have h1 := Nat.choose_mul (n := m - 2) (k := k - 2) (s := r - 2) (by omega)
          have h2 : m - 2 - (r - 2) = m - r := by omega
          have h3 : k - 2 - (r - 2) = k - r := by omega
          rw [h2, h3] at h1
          exact h1
        have hchK : (((m - 2).choose (k - 2) : ℕ) : K) * (((k - 2).choose (r - 2) : ℕ) : K) =
            (((m - 2).choose (r - 2) : ℕ) : K) * (((m - r).choose (k - r) : ℕ) : K) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hch]
        rw [hkr]
        calc
          (-1 : K) ^ k * (((m - 2).choose (k - 2) : ℕ) : K) * (((k - 2).choose (r - 2) : ℕ) : K) * R r
              = (-1 : K) ^ k * ((((m - 2).choose (k - 2) : ℕ) : K) * (((k - 2).choose (r - 2) : ℕ) : K)) * R r := by ring
          _ = (-1 : K) ^ k * ((((m - 2).choose (r - 2) : ℕ) : K) * (((m - r).choose (k - r) : ℕ) : K)) * R r := by rw [hchK]
          _ = (((m - 2).choose (r - 2) : ℕ) : K) * R r * ((-1 : K) ^ k * (((m - r).choose (k - r) : ℕ) : K)) := by ring
    rw [hfilt]
    have halt : ∑ j ∈ Finset.range (m - r + 1), (-1 : K) ^ (r + j) * (((m - r).choose j : ℕ) : K) = 0 := by
      have hfactor : ∀ j ∈ Finset.range (m - r + 1),
          (-1 : K) ^ (r + j) * (((m - r).choose j : ℕ) : K) =
          (-1 : K) ^ r * ((-1 : K) ^ j * (1 : K) ^ (m - r - j) * (((m - r).choose j : ℕ) : K)) := by
        intro j _
        rw [pow_add, one_pow, mul_one]; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ← add_pow]
      have hne0 : m - r ≠ 0 := by omega
      rw [neg_add_cancel, zero_pow hne0, mul_zero]
    rw [halt, mul_zero]
  · intro hnot
    exfalso; exact hnot (Finset.mem_Icc.2 ⟨hm2, le_rfl⟩)

/-- Helper: cyclic rotation `(Tx, Ty, Tz) ↦ (Ty, Tz, Tx)` of `IsConicDefectTriple`. -/
private lemma conicDefect_rotate' [DecidableEq K] {t : ℕ} {Tx Ty Tz : Finset K}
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

/-- **Prime-Power Order-`2 ↔ (p^s - 2)` Triple-Product Duality**:
Generalizing Stage 38 from `t = p` to **every prime power `t = p^s ≥ 3`**,
`e₂(T_x) * e₂(T_y) * e₂(T_z) + e_{p^s - 2}(T_x) * e_{p^s - 2}(T_y) * e_{p^s - 2}(T_z) = 0`. -/
theorem conicDefect_primePow_order2_triple_product [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (s : ℕ) (h3 : 3 ≤ p ^ s) {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0) :
    elemSymm 2 Tx * elemSymm 2 Ty * elemSymm 2 Tz +
      elemSymm (p ^ s - 2) Tx * elemSymm (p ^ s - 2) Ty * elemSymm (p ^ s - 2) Tz = 0 := by
  have hpair : ∀ {A B C : Finset K} {a b c : K},
      IsConicDefectTriple (p ^ s) A B C a b c →
      elemSymm 2 B / b ^ 2 = c ^ 2 * (elemSymm (p ^ s - 2) C / elemSymm (p ^ s) C) := by
    intro A B C a b c h'
    have htw := conicDefect_lucas_hasse_tower p s h' 2 le_rfl (by omega)
    simpa using htw
  have h1 := hpair h
  have h2 := hpair (conicDefect_rotate' h)
  have h3' := hpair (conicDefect_rotate' (conicDefect_rotate' h))
  have htop := conicDefect_top_triple_product h
  have htx : elemSymm (p ^ s) Tx ≠ 0 := fun hz => by
    rw [hz, zero_mul, zero_mul] at htop; exact zero_ne_one (by linear_combination -htop)
  have hty : elemSymm (p ^ s) Ty ≠ 0 := fun hz => by
    rw [hz, mul_zero, zero_mul] at htop; exact zero_ne_one (by linear_combination -htop)
  have htz : elemSymm (p ^ s) Tz ≠ 0 := fun hz => by
    rw [hz, mul_zero] at htop; exact zero_ne_one (by linear_combination -htop)
  have hmul : (elemSymm 2 Ty / mu0 ^ 2) * (elemSymm 2 Tz / nu0 ^ 2) * (elemSymm 2 Tx / lam0 ^ 2) =
      (nu0 ^ 2 * (elemSymm (p ^ s - 2) Tz / elemSymm (p ^ s) Tz)) *
      (lam0 ^ 2 * (elemSymm (p ^ s - 2) Tx / elemSymm (p ^ s) Tx)) *
      (mu0 ^ 2 * (elemSymm (p ^ s - 2) Ty / elemSymm (p ^ s) Ty)) := by
    rw [h1, h2, h3']
  have hseg2 : (lam0 * mu0 * nu0) ^ 2 = 1 := by rw [h.hsegre0]; ring
  have hL : (elemSymm 2 Ty / mu0 ^ 2) * (elemSymm 2 Tz / nu0 ^ 2) * (elemSymm 2 Tx / lam0 ^ 2) =
      (elemSymm 2 Tx * elemSymm 2 Ty * elemSymm 2 Tz) / (lam0 * mu0 * nu0) ^ 2 := by
    field_simp [h.hlam0, h.hmu0, h.hnu0]
  have hR : (nu0 ^ 2 * (elemSymm (p ^ s - 2) Tz / elemSymm (p ^ s) Tz)) *
      (lam0 ^ 2 * (elemSymm (p ^ s - 2) Tx / elemSymm (p ^ s) Tx)) *
      (mu0 ^ 2 * (elemSymm (p ^ s - 2) Ty / elemSymm (p ^ s) Ty)) =
      (lam0 * mu0 * nu0) ^ 2 *
        (elemSymm (p ^ s - 2) Tx * elemSymm (p ^ s - 2) Ty * elemSymm (p ^ s - 2) Tz) /
        (elemSymm (p ^ s) Tx * elemSymm (p ^ s) Ty * elemSymm (p ^ s) Tz) := by
    field_simp [htx, hty, htz]
  rw [hL, hR, hseg2, htop, div_one, one_mul, div_neg, div_one] at hmul
  linear_combination hmul

/-- **Prime-Power Order-`3 ↔ (p^s - 3)` Cyclic Ratio Law**:
For any prime `p` with `CharP K p`, any prime power `t = p^s ≥ 4`, and any
`IsConicDefectTriple (p^s) Tx Ty Tz lam0 mu0 nu0` with `e₂(T_y) ≠ 0` and `e_{p^s - 2}(T_z) ≠ 0`,
`e₃(T_y) / (μ₀ * e₂(T_y)) + ν₀ * e_{p^s - 3}(T_z) / e_{p^s - 2}(T_z) = -1`. -/
theorem conicDefect_primePow_order3_cyclic_ratio [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (s : ℕ) (h4 : 4 ≤ p ^ s) {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (he2y : elemSymm 2 Ty ≠ 0) (hem2z : elemSymm (p ^ s - 2) Tz ≠ 0) :
    (elemSymm 3 Ty / elemSymm 2 Ty) / mu0 +
      nu0 * (elemSymm (p ^ s - 3) Tz / elemSymm (p ^ s - 2) Tz) = -1 := by
  have h2 := conicDefect_lucas_hasse_tower p s h 2 le_rfl (by omega)
  have h3 := conicDefect_lucas_hasse_tower p s h 3 (by omega) (by omega)
  have hIcc2 : Finset.Icc 2 2 = {2} := by decide
  have hIcc3 : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc2, Finset.sum_singleton] at h2
  rw [hIcc3, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h3
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
    show (3 : ℕ) - 2 = 1 by decide, Nat.choose_self] at h2 h3
  have h2' : elemSymm 2 Ty / mu0 ^ 2 = nu0 ^ 2 * (elemSymm (p ^ s - 2) Tz / elemSymm (p ^ s) Tz) := by
    simpa using h2
  have h3' : elemSymm 3 Ty / mu0 ^ 3 =
      -(nu0 ^ 2 * (elemSymm (p ^ s - 2) Tz / elemSymm (p ^ s) Tz) +
        nu0 ^ 3 * (elemSymm (p ^ s - 3) Tz / elemSymm (p ^ s) Tz)) := by
    simpa [show (-1 : K) ^ 3 = -1 by norm_num] using h3
  have htop := conicDefect_top_triple_product h
  have htz : elemSymm (p ^ s) Tz ≠ 0 := fun hz => by
    rw [hz, mul_zero] at htop; exact zero_ne_one (by linear_combination -htop)
  have hL2_ne : elemSymm 2 Ty / mu0 ^ 2 ≠ 0 := div_ne_zero he2y (pow_ne_zero 2 h.hmu0)
  have hdiv : (elemSymm 3 Ty / mu0 ^ 3) / (elemSymm 2 Ty / mu0 ^ 2) =
      -((nu0 ^ 2 * (elemSymm (p ^ s - 2) Tz / elemSymm (p ^ s) Tz) +
         nu0 ^ 3 * (elemSymm (p ^ s - 3) Tz / elemSymm (p ^ s) Tz)) /
        (nu0 ^ 2 * (elemSymm (p ^ s - 2) Tz / elemSymm (p ^ s) Tz))) := by
    rw [h3', ← h2', neg_div]
  have hLHS : (elemSymm 3 Ty / mu0 ^ 3) / (elemSymm 2 Ty / mu0 ^ 2) =
      (elemSymm 3 Ty / elemSymm 2 Ty) / mu0 := by
    field_simp [h.hmu0, he2y]
  have hRHS : (nu0 ^ 2 * (elemSymm (p ^ s - 2) Tz / elemSymm (p ^ s) Tz) +
        nu0 ^ 3 * (elemSymm (p ^ s - 3) Tz / elemSymm (p ^ s) Tz)) /
      (nu0 ^ 2 * (elemSymm (p ^ s - 2) Tz / elemSymm (p ^ s) Tz)) =
      1 + nu0 * (elemSymm (p ^ s - 3) Tz / elemSymm (p ^ s - 2) Tz) := by
    field_simp [h.hnu0, hem2z, htz]
  rw [hLHS, hRHS] at hdiv
  linear_combination hdiv

/-- **Parameter-Free Prime-Power Order-`3 ↔ (p^s - 3)` Cubic Invariant**:
For any prime `p` with `CharP K p`, any prime power `t = p^s ≥ 4`, and any
`IsConicDefectTriple (p^s) Tx Ty Tz lam0 mu0 nu0` with `e₂ ≠ 0` and `e_{p^s - 2} ≠ 0` on
all three pencils, setting `α_x = e₃(T_x) / e₂(T_x)` and
`β_x = e_{p^s - 3}(T_x) / e_{p^s - 2}(T_x)` (and cyclically `y, z`), eliminating
`(λ₀, μ₀, ν₀)` yields the parameter-free cubic invariant:
`α_x * α_y * α_z + β_x * β_y * β_z + (α_x * β_x + α_y * β_y + α_z * β_z) - 1 = 0`. -/
theorem conicDefect_primePow_order3_cubic_invariant [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (s : ℕ) (h4 : 4 ≤ p ^ s) {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (he2x : elemSymm 2 Tx ≠ 0) (he2y : elemSymm 2 Ty ≠ 0) (he2z : elemSymm 2 Tz ≠ 0)
    (hem2x : elemSymm (p ^ s - 2) Tx ≠ 0)
    (hem2y : elemSymm (p ^ s - 2) Ty ≠ 0)
    (hem2z : elemSymm (p ^ s - 2) Tz ≠ 0) :
    let ax := elemSymm 3 Tx / elemSymm 2 Tx
    let ay := elemSymm 3 Ty / elemSymm 2 Ty
    let az := elemSymm 3 Tz / elemSymm 2 Tz
    let bx := elemSymm (p ^ s - 3) Tx / elemSymm (p ^ s - 2) Tx
    let by_ := elemSymm (p ^ s - 3) Ty / elemSymm (p ^ s - 2) Ty
    let bz := elemSymm (p ^ s - 3) Tz / elemSymm (p ^ s - 2) Tz
    ax * ay * az + bx * by_ * bz + (ax * bx + ay * by_ + az * bz) - 1 = 0 := by
  intro ax ay az bx by_ bz
  have h1 : ay / mu0 + nu0 * bz = -1 :=
    conicDefect_primePow_order3_cyclic_ratio p s h4 h he2y hem2z
  have h2 : az / nu0 + lam0 * bx = -1 :=
    conicDefect_primePow_order3_cyclic_ratio p s h4 (conicDefect_rotate' h) he2z hem2x
  have h3 : ax / lam0 + mu0 * by_ = -1 :=
    conicDefect_primePow_order3_cyclic_ratio p s h4 (conicDefect_rotate' (conicDefect_rotate' h)) he2x hem2y
  set u₁ : K := ax / lam0
  set u₂ : K := ay / mu0
  set u₃ : K := az / nu0
  set v₁ : K := mu0 * by_
  set v₂ : K := nu0 * bz
  set v₃ : K := lam0 * bx
  have hv1 : v₁ = -1 - u₁ := by linear_combination h3
  have hv2 : v₂ = -1 - u₂ := by linear_combination h1
  have hv3 : v₃ = -1 - u₃ := by linear_combination h2
  have hprod_v : v₁ * v₂ * v₃ = -(bx * by_ * bz) := by
    calc
      (mu0 * by_) * (nu0 * bz) * (lam0 * bx)
          = (lam0 * mu0 * nu0) * (bx * by_ * bz) := by ring
      _ = -(bx * by_ * bz) := by rw [h.hsegre0]; ring
  have hprod_u : u₁ * u₂ * u₃ = -(ax * ay * az) := by
    have : (ax / lam0) * (ay / mu0) * (az / nu0) = (ax * ay * az) / (lam0 * mu0 * nu0) := by
      field_simp [h.hlam0, h.hmu0, h.hnu0]
    rw [this, h.hsegre0, div_neg, div_one]
  have huv : u₁ * v₃ + u₂ * v₁ + u₃ * v₂ = ax * bx + ay * by_ + az * bz := by
    have hx : (ax / lam0) * (lam0 * bx) = ax * bx := by field_simp [h.hlam0]
    have hy : (ay / mu0) * (mu0 * by_) = ay * by_ := by field_simp [h.hmu0]
    have hz : (az / nu0) * (nu0 * bz) = az * bz := by field_simp [h.hnu0]
    dsimp only [u₁, u₂, u₃, v₁, v₂, v₃]
    rw [hx, hy, hz]
  -- Eliminate u₁, u₂, u₃: (-1 - u₁)(-1 - u₂)(-1 - u₃) = v₁ v₂ v₃
  -- Note u₁ v₃ + u₂ v₁ + u₃ v₂ = u₁(-1 - u₃) + u₂(-1 - u₁) + u₃(-1 - u₂) = -(u₁+u₂+u₃) - (u₁u₂+u₂u₃+u₃u₁)
  -- While (-1 - u₁)(-1 - u₂)(-1 - u₃) = -1 - (u₁+u₂+u₃) - (u₁u₂+u₂u₃+u₃u₁) - u₁u₂u₃
  -- So v₁ v₂ v₃ = -1 + (u₁ v₃ + u₂ v₁ + u₃ v₂) - u₁ u₂ u₃!
  have helim : v₁ * v₂ * v₃ = -1 + (u₁ * v₃ + u₂ * v₁ + u₃ * v₂) - u₁ * u₂ * u₃ := by
    rw [hv1, hv2, hv3]; ring
  rw [hprod_v, huv, hprod_u] at helim
  linear_combination -helim

/-- **Hasse-Derivative Bridge for the Full Prime-Power Lucas–Hasse Tower**:
Expresses `conicDefect_lucas_hasse_tower` directly in terms of Stage 37's
`pencilHasseDeriv` operator on any dual basis `(α_x, α_y, α_z)` of a 3-space `V`. -/
theorem conicDefect_lucas_hasse_tower_pencilHasseDeriv
    {V : Type*} [AddCommGroup V] [Module K V] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    {Tx Ty Tz : Finset K} {lam0 mu0 nu0 : K}
    (h : IsConicDefectTriple (p ^ s) Tx Ty Tz lam0 mu0 nu0)
    (αx αy αz : V →ₗ[K] K) (vx vy vz : V)
    (hx_x : αx vx = 1) (hx_y : αx vy = 0) (hx_z : αx vz = 0)
    (hy_x : αy vx = 0) (hy_y : αy vy = 1)
    (hz_x : αz vx = 0) (hz_z : αz vz = 1)
    (m : ℕ) (hm2 : 2 ≤ m) (hm_lt : m < p ^ s) :
    ((-1 : K) ^ m * pencilHasseDeriv m αz αx Ty vz vx) / mu0 ^ m =
      (-1 : K) ^ m * ∑ r ∈ Finset.Icc 2 m,
        (((m - 2).choose (r - 2) : ℕ) : K) *
          (nu0 ^ r *
            (((-1 : K) ^ (p ^ s - r) * pencilHasseDeriv (p ^ s - r) αx αy Tz vx vy) /
              ((-1 : K) ^ (p ^ s) * pencilHasseDeriv (p ^ s) αx αy Tz vx vy))) := by
  have hDy : (-1 : K) ^ m * pencilHasseDeriv m αz αx Ty vz vx = elemSymm m Ty := by
    rw [pencilHasseDeriv_dual_vertices_eq_elemSymm m αz αx Ty hz_z hx_z hz_x hx_x,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num; rfl
  have hDz0 : (-1 : K) ^ (p ^ s) * pencilHasseDeriv (p ^ s) αx αy Tz vx vy = elemSymm (p ^ s) Tz := by
    rw [pencilHasseDeriv_dual_vertices_eq_elemSymm (p ^ s) αx αy Tz hx_x hy_x hx_y hy_y,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num; rfl
  have hDzr : ∀ r ∈ Finset.Icc 2 m,
      (-1 : K) ^ (p ^ s - r) * pencilHasseDeriv (p ^ s - r) αx αy Tz vx vy = elemSymm (p ^ s - r) Tz := by
    intro r _
    rw [pencilHasseDeriv_dual_vertices_eq_elemSymm (p ^ s - r) αx αy Tz hx_x hy_x hx_y hy_y,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num; rfl
  rw [hDy, hDz0]
  have hsum : ∑ r ∈ Finset.Icc 2 m,
      (((m - 2).choose (r - 2) : ℕ) : K) *
        (nu0 ^ r *
          (((-1 : K) ^ (p ^ s - r) * pencilHasseDeriv (p ^ s - r) αx αy Tz vx vy) / elemSymm (p ^ s) Tz)) =
      ∑ r ∈ Finset.Icc 2 m,
        (((m - 2).choose (r - 2) : ℕ) : K) *
          (nu0 ^ r * (elemSymm (p ^ s - r) Tz / elemSymm (p ^ s) Tz)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hDzr r hr]
  rw [hsum]
  exact conicDefect_lucas_hasse_tower p s h m hm2 hm_lt

end PrimePowerLucasHasseTower

end FiniteFieldFermat.Stage40
