import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import FiniteFieldFermat.AsymmetricGRSRigidity
import FiniteFieldFermat.FrobeniusSchurObstruction
import FiniteFieldFermat.LocalRingCodes
import FiniteFieldFermat.SingletonDefectBounds

/-!
# `FiniteFieldFermat.PAdicFrobeniusOrthogonality`: $p$-Adic Frobenius Polarization & Characteristic-$p$ Higher-Order Self-Orthogonal MDS / MDR Codes

Pure-kernel Lean 4 + Mathlib module (0 `sorry`, 0 `native_decide`, 0 custom axioms).

Establishes a new $p$-adic Frobenius polarization framework for weighted $k$-self-orthogonal
codes `∑ a, w a * (x a) ^ k = 0` in the post-threshold regime `p ≤ k < |K|` (where classical
polarization fails because `k! = 0` in characteristic `p`):

1. **Theorem A (`padic_frobenius_polarization`)**:
   Writing `k = ∑ r, a_r * p ^ r` (`0 ≤ a_r < p`) with $p$-adic digit sum `s_p(k) = ∑ a_r`,
   single-equation vanishing `∀ x ∈ U, ∑ a, w a * (x a) ^ k = 0` (for `k < |K|`) automatically
   polarizes—via univariate polynomial vanishing and Lucas's theorem `C(m, p^r) ≡ a_r (mod p)`,
   without ever dividing by `k!`—into full `s_p(k)`-linear mixed Frobenius orthogonality:
     `w ⊥ ⊙_r (U^(p^r))^(⊙ a_r)`.
2. **Theorem B (`padic_digitSum_mds_k_orthogonal_bound`)**:
   For any `d`-dimensional MDS code `U ≤ (ι → K)` over a finite field `K` of characteristic `p`,
   with nonvanishing weights `w` and `k < |K|`, `s_p(k) ≥ 2`:
     `s_p(k) * d ≤ |ι| + s_p(k) - 2`.
3. **Theorem C (`padic_frobenius_rigidity_length_bound`, `padic_strict_mds_k_orthogonal_bound`)**:
   When `k` has at least two distinct nonzero base-`p` digit positions `r₁ < r₂`, `d ≥ 3`, and
   `3 * d - 1 ≤ |ι|`, achieving equality `s_p(k) * d = |ι| + s_p(k) - 2` forces
   `|ι| ≤ p ^ (r₂ - r₁) + d`. Hence for all `|ι| > p ^ (r₂ - r₁) + d`, the bound strictly
   improves to:
     `s_p(k) * d ≤ |ι| + s_p(k) - 3`.
4. **Corollary D (`localRing_free_mdr_padic_k_orthogonal_bound`, `localRing_free_mdr_padic_strict_bound`)**:
   Lifts Theorems B and C to free MDR codes over any commutative local ring with finite residue field.
-/

open Finset BigOperators Polynomial
  FiniteFieldFermat FiniteFieldFermat.FrobeniusSchurObstruction PermSlices.WeightedFermatBounds

namespace FiniteFieldFermat.PAdicFrobeniusOrthogonality

section PadicCombinatorics

/-- Lucas's theorem specialized to prime powers: `Nat.choose m (p ^ r) ≡ (m / p ^ r) % p [MOD p]`. -/
lemma choose_prime_pow_modEq {p : ℕ} (hp : Nat.Prime p) :
    ∀ (r m : ℕ), Nat.choose m (p ^ r) ≡ (m / p ^ r) % p [MOD p] := by
  intro r
  induction r with
  | zero =>
    intro m
    simp only [pow_zero, Nat.choose_one_right, Nat.div_one]
    exact (Nat.mod_modEq m p).symm
  | succ r ih =>
    intro m
    have : Fact p.Prime := ⟨hp⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := p ^ (r + 1))
    have hmod0 : p ^ (r + 1) % p = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    have hdiv : p ^ (r + 1) / p = p ^ r := by rw [pow_succ]; exact Nat.mul_div_left _ hp.pos
    rw [hmod0, hdiv, Nat.choose_zero_right, one_mul] at hluc
    have hih := ih (m / p)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hih
    exact hluc.trans hih

/-- If the `r`-th base-`p` digit of `m` is nonzero, then `(Nat.choose m (p ^ r) : K) ≠ 0`. -/
lemma choose_prime_pow_ne_zero_of_digit_pos {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (hp : Nat.Prime p) {m r : ℕ} (hdig : 0 < (m / p ^ r) % p) :
    (Nat.choose m (p ^ r) : K) ≠ 0 := by
  intro hzero
  have hdvd : p ∣ Nat.choose m (p ^ r) := (CharP.cast_eq_zero_iff K p _).mp hzero
  have hmod0 : Nat.choose m (p ^ r) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hluc := choose_prime_pow_modEq hp r m
  change Nat.choose m (p ^ r) % p = ((m / p ^ r) % p) % p at hluc
  rw [hmod0, Nat.mod_mod] at hluc
  omega

/-- The `p`-adic exponent multiset of `k` as a list of digit positions `r`, each repeated `a_r` times.
For example, for `p = 3` and `k = 5 = 2 * 3^0 + 1 * 3^1`, `padicExpList 3 5 = [0, 0, 1]`. -/
def padicExpListAux (p : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | r, d :: ds => List.replicate d r ++ padicExpListAux p (r + 1) ds

def padicExpList (p k : ℕ) : List ℕ :=
  padicExpListAux p 0 (Nat.digits p k)

/-- The `p`-adic digit sum `s_p(k) = ∑ a_r`, equal to `(padicExpList p k).length`. -/
def padicDigitSum (p k : ℕ) : ℕ :=
  (Nat.digits p k).sum

lemma padicExpListAux_length (p : ℕ) (r : ℕ) (ds : List ℕ) :
    (padicExpListAux p r ds).length = ds.sum := by
  induction ds generalizing r with
  | nil => simp [padicExpListAux]
  | cons d ds ih => simp [padicExpListAux, ih]

lemma padicExpList_length (p k : ℕ) :
    (padicExpList p k).length = padicDigitSum p k :=
  padicExpListAux_length p 0 (Nat.digits p k)

lemma padicExpListAux_sum_pow (p : ℕ) (r : ℕ) (ds : List ℕ) :
    ((padicExpListAux p r ds).map (fun e => p ^ e)).sum = p ^ r * Nat.ofDigits p ds := by
  induction ds generalizing r with
  | nil => simp [padicExpListAux]
  | cons d ds ih =>
    simp only [padicExpListAux, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, ih (r + 1), Nat.ofDigits_cons, pow_succ]
    ring

lemma padicExpList_sum_pow {p : ℕ} (hp2 : 2 ≤ p) (k : ℕ) :
    ((padicExpList p k).map (fun e => p ^ e)).sum = k := by
  unfold padicExpList
  rw [padicExpListAux_sum_pow, pow_zero, one_mul, Nat.ofDigits_digits p k]

lemma padicExpListAux_count (p : ℕ) (r : ℕ) (ds : List ℕ) (j : ℕ) :
    (padicExpListAux p r ds).count j = if r ≤ j then ds.getD (j - r) 0 else 0 := by
  induction ds generalizing r with
  | nil => simp [padicExpListAux]
  | cons d ds ih =>
    simp only [padicExpListAux, List.count_append, List.count_replicate, ih (r + 1)]
    by_cases h : r = j
    · subst h; simp
    · by_cases hlt : r < j
      · have h1 : ¬ (r == j) = true := beq_false_of_ne h ▸ Bool.false_ne_true
        have hle1 : r ≤ j := le_of_lt hlt
        have hle2 : r + 1 ≤ j := hlt
        have hsub : j - r = (j - (r + 1)) + 1 := by omega
        simp [h, hle1, hle2, hsub]
      · have h1 : ¬ r ≤ j := by omega
        have h2 : ¬ r + 1 ≤ j := by omega
        simp [h, h1, h2]

lemma padicExpList_count {p : ℕ} (hp2 : 2 ≤ p) (k j : ℕ) :
    (padicExpList p k).count j = (k / p ^ j) % p := by
  unfold padicExpList
  rw [padicExpListAux_count]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  exact Nat.getD_digits k j hp2

/-- Any list `L` of base-`p` exponents whose multiplicities are `< p` has `r`-th base-`p` digit
of `(L.map (p ^ ·)).sum` equal to `L.count r`. -/
lemma sum_pow_div_mod_eq_count {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ (L : List ℕ), (∀ j, L.count j < p) →
      ∀ r, ((L.map (fun e => p ^ e)).sum / p ^ r) % p = L.count r := by
  intro L hL
  -- Represent `S = (L.map (p ^ ·)).sum` via `Nat.ofDigits` of length `N = max_elem + 1`
  let N := (L.foldr max 0) + 1
  have hltN : ∀ e ∈ L, e < N := by
    have aux : ∀ (l : List ℕ) (e : ℕ), e ∈ l → e ≤ l.foldr max 0 := by
      intro l; induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro e he; rcases List.mem_cons.mp he with rfl | he
        · exact le_max_left _ _
        · exact le_trans (ih e he) (le_max_right _ _)
    intro e he; have := aux L e he; omega
  let ds : List ℕ := List.ofFn (fun i : Fin N => L.count i.1)
  have hS_eq : (L.map (fun e => p ^ e)).sum = Nat.ofDigits p ds := by
    -- Both sides equal `∑ i : Fin N, L.count i.1 * p ^ i.1`
    have hof : Nat.ofDigits p ds = ∑ i : Fin N, L.count i.1 * p ^ i.1 := by
      have aux : ∀ (n : ℕ) (f : Fin n → ℕ),
          Nat.ofDigits p (List.ofFn f) = ∑ i : Fin n, f i * p ^ i.1 := by
        intro n; induction n with
        | zero => intro f; simp
        | succ n ih =>
          intro f
          rw [List.ofFn_succ, Nat.ofDigits_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, mul_sum]
          congr 1; exact sum_congr rfl fun i _ => by rw [pow_succ']; ring
      exact aux N (fun i => L.count i.1)
    rw [hof]
    -- Show `(L.map (p ^ ·)).sum = ∑ i : Fin N, L.count i.1 * p ^ i.1` by induction on `L`
    have aux2 : ∀ (l : List ℕ), (∀ e ∈ l, e < N) →
        (l.map (fun e => p ^ e)).sum = ∑ i : Fin N, l.count i.1 * p ^ i.1 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        have ha : a < N := hl a (List.mem_cons_self ..)
        rw [List.map_cons, List.sum_cons, ih (fun e he => hl e (List.mem_cons_of_mem _ he))]
        have hcnt : ∀ i : Fin N, (a :: t).count i.1 = (if i.1 = a then 1 else 0) + t.count i.1 := by
          intro i; rw [List.count_cons]; by_cases hia : i.1 = a
          · rw [hia]; simp [add_comm]
          · have hne : a ≠ i.1 := Ne.symm hia; simp [hia, hne]
        simp_rw [hcnt, add_mul, sum_add_distrib]
        congr 1
        rw [sum_eq_single ⟨a, ha⟩]
        · simp
        · intro i _ hne; have : i.1 ≠ a := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (mem_univ _) h
    exact aux2 L hltN
  intro r
  rw [hS_eq]
  -- Extract digit `r` of `Nat.ofDigits p ds` using `Nat.digits_ofDigits` or direct div/mod
  have hof_div : ∀ (l : List ℕ) (j : ℕ), (∀ d ∈ l, d < p) →
      (Nat.ofDigits p l / p ^ j) % p = l.getD j 0 := by
    intro l j hl
    induction l generalizing j with
    | nil => simp
    | cons d t ih =>
      have hd : d < p := hl d (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x < p := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      cases j with
      | zero =>
        simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      | succ j =>
        simp only [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, List.getD_cons_succ]
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt hd, zero_add]
        exact ih j ht
  rw [hof_div ds r (fun d hd => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact hL i.1)]
  by_cases hr : r < N
  · dsimp only [ds]; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hr]; rfl
  · simp only [ds, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hr, Option.getD_none]
    symm; exact List.count_eq_zero.mpr fun hmem => hr (hltN r hmem)

end PadicCombinatorics

/-! ## Theorem A: $p$-Adic Multivariate Frobenius Polarization (No Division by `k!`) -/

section PadicPolarization

/-- Single-step $p$-adic Frobenius polarization via univariate polynomial vanishing on finite `K`:
if `∑ a, z a * (x a) ^ m = 0` for all `x ∈ U` (`m < |K|`) and `(m / p ^ r) % p > 0`,
then for every `y ∈ U`, `∑ a, (z a * (y a) ^ (p ^ r)) * (x a) ^ (m - p ^ r) = 0`. -/
lemma padic_polarize_step {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    (U : Submodule K (ι → K)) (z : ι → K) {m r : ℕ}
    (hm_lt : m < Fintype.card K) (hdig : 0 < (m / p ^ r) % p)
    (hpow : ∀ x ∈ U, ∑ a : ι, z a * (x a) ^ m = 0)
    (y : ι → K) (hy : y ∈ U) :
    ∀ x ∈ U, ∑ a : ι, (z a * (y a) ^ (p ^ r)) * (x a) ^ (m - p ^ r) = 0 := by
  have hpr_le : p ^ r ≤ m := by
    by_contra hgt; push Not at hgt
    rw [Nat.div_eq_of_lt hgt, Nat.zero_mod] at hdig; omega
  intro x hx
  -- Build univariate polynomial `P(T) = ∑ a, C (z a) * (C (x a) + C (y a) * X) ^ m ∈ K[X]`
  let P : K[X] := ∑ a : ι, C (z a) * (C (x a) + C (y a) * X) ^ m
  have hdeg : P.natDegree ≤ m := by
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun a _ => ?_)
    calc (C (z a) * (C (x a) + C (y a) * X) ^ m).natDegree
        ≤ (C (z a)).natDegree + ((C (x a) + C (y a) * X) ^ m).natDegree := natDegree_mul_le
      _ = ((C (x a) + C (y a) * X) ^ m).natDegree := by simp
      _ ≤ m * (C (x a) + C (y a) * X).natDegree := natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m (le_trans (natDegree_add_le _ _)
          (max_le (by simp) (le_trans natDegree_mul_le (by simp))))
      _ = m := mul_one m
  have heval : ∀ α : K, P.eval α = 0 := fun α => by
    have hmem : x + α • y ∈ U := U.add_mem hx (U.smul_mem α hy)
    have h0 := hpow (x + α • y) hmem
    change (Polynomial.evalRingHom α) P = 0
    dsimp only [P]; rw [map_sum]
    simpa [mul_comm α] using h0
  have hP0 : P = 0 := by
    by_contra hne
    have hcard : Fintype.card K ≤ P.roots.card := by
      have hsub : (univ : Finset K).val ⊆ P.roots := fun α _ =>
        (mem_roots hne).mpr (IsRoot.def.mpr (heval α))
      calc Fintype.card K = (univ : Finset K).val.card := by simp
        _ ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset (univ : Finset K).nodup |>.mpr hsub)
    have hle := Polynomial.card_roots' P
    omega
  -- Extract coefficient of `X ^ (p ^ r)` in `P = 0`
  have hcoeff0 : P.coeff (p ^ r) = 0 := by rw [hP0, coeff_zero]
  have hcoeff_eq : P.coeff (p ^ r) =
      (Nat.choose m (p ^ r) : K) * ∑ a : ι, (z a * (y a) ^ (p ^ r)) * (x a) ^ (m - p ^ r) := by
    change (Polynomial.lcoeff K (p ^ r)) P = _
    dsimp only [P]; rw [map_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change (C (z a) * (C (x a) + C (y a) * X) ^ m).coeff (p ^ r) = _
    rw [coeff_C_mul, add_pow]
    change z a * (Polynomial.lcoeff K (p ^ r)) _ = _
    rw [map_sum]
    change z a * ∑ i ∈ Finset.range (m + 1), _ = _
    rw [Finset.sum_eq_single (m - p ^ r)]
    · have hsub : m - (m - p ^ r) = p ^ r := by omega
      rw [hsub, lcoeff_apply, coeff_mul_natCast, mul_pow, ← C_pow, ← C_pow,
          coeff_C_mul, coeff_C_mul_X_pow, if_pos rfl, ← Nat.choose_symm hpr_le]; ring
    · intro i hi hne
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne' : m - i ≠ p ^ r := by omega
      rw [lcoeff_apply, coeff_mul_natCast, mul_pow, ← C_pow, ← C_pow, ← mul_assoc, ← C_mul,
          coeff_C_mul_X_pow, if_neg hne'.symm, zero_mul]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  rw [hcoeff_eq] at hcoeff0
  exact (mul_eq_zero.mp hcoeff0).resolve_left (choose_prime_pow_ne_zero_of_digit_pos hp hdig)

/-- Inductive multi-step $p$-adic Frobenius polarization along any list of exponents `L` with
multiplicities `< p` and `(L.map (p ^ ·)).sum < |K|`. -/
lemma padic_polarize_list {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    {p : ℕ} [Fact (Nat.Prime p)] [CharP K p]
    (U : Submodule K (ι → K)) :
    ∀ (L : List ℕ) (z : ι → K),
      (∀ j, L.count j < p) →
      (L.map (fun e => p ^ e)).sum < Fintype.card K →
      (∀ x ∈ U, ∑ a : ι, z a * (x a) ^ ((L.map (fun e => p ^ e)).sum) = 0) →
      ∀ (v : ι → K),
        v ∈ listHadamardProd (L.map fun e => autTwist (finiteFieldFrobEquiv K p e) U) →
        ∑ a : ι, z a * v a = 0 := by
  have hp : Nat.Prime p := Fact.out
  intro L
  induction L with
  | nil =>
    intro z _ _ hpow v hv
    simp only [List.map_nil, listHadamardProd] at hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have h0 := hpow 0 U.zero_mem
    simp only [List.map_nil, List.sum_nil, pow_zero, mul_one] at h0
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← mul_sum, mul_comm _ c]
    rw [h0, mul_zero]
  | cons r rest ih =>
    intro z hcnt hlt hpow
    have hdig : 0 < ((r :: rest).map (fun e => p ^ e)).sum / p ^ r % p := by
      rw [sum_pow_div_mod_eq_count hp.two_le (r :: rest) hcnt r, List.count_cons_self]
      exact Nat.succ_pos _
    have hsub_eq : ((r :: rest).map (fun e => p ^ e)).sum - p ^ r = (rest.map (fun e => p ^ e)).sum := by
      simp
    cases rest with
    | nil =>
      intro v hv
      simp only [List.map_cons, List.map_nil, listHadamardProd] at hv
      -- `v ∈ autTwist (finiteFieldFrobEquiv K p r) U`, so `v = fun a => (x a) ^ (p ^ r)` for some `x ∈ U`!
      have hx : (fun a => (finiteFieldFrobEquiv K p r).symm (v a)) ∈ U := hv
      have h0 := hpow _ hx
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h0
      rw [← h0]
      refine sum_congr rfl fun a _ => ?_
      have hfr := finiteFieldFrobEquiv_apply K p r ((finiteFieldFrobEquiv K p r).symm (v a))
      rw [RingEquiv.apply_symm_apply] at hfr
      rw [← hfr]
    | cons r₂ rest₂ =>
      intro v hv
      rw [List.map_cons, listHadamardProd_cons_of_nonempty _ _ (by simp)] at hv
      refine Submodule.span_induction
        (p := fun w _ => ∑ a : ι, z a * w a = 0) ?_ (by simp)
        (fun x y _ _ hx hy => by simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [show ∑ a : ι, z a * (c * x a) = c * ∑ a : ι, z a * x a by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, hx, mul_zero])
        hv
      rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      -- `u₁ ∈ autTwist (Frob r) U`, so `y = Frob_r⁻¹ u₁ ∈ U` satisfies `(y a)^(p^r) = u₁ a`!
      let y : ι → K := fun a => (finiteFieldFrobEquiv K p r).symm (u₁ a)
      have hyU : y ∈ U := hu₁
      have hy_pow : ∀ a, (y a) ^ (p ^ r) = u₁ a := fun a => by
        have := finiteFieldFrobEquiv_apply K p r (y a)
        simpa [y] using this.symm
      have hstep := padic_polarize_step hp U z hlt hdig hpow y hyU
      rw [hsub_eq] at hstep
      have hcnt' : ∀ j, (r₂ :: rest₂).count j < p := fun j =>
        lt_of_le_of_lt (by simp [List.count_cons]) (hcnt j)
      have hlt' : ((r₂ :: rest₂).map (fun e => p ^ e)).sum < Fintype.card K := by
        have : p ^ r + ((r₂ :: rest₂).map (fun e => p ^ e)).sum < Fintype.card K := by simpa using hlt
        omega
      have hih := ih (fun a => z a * (y a) ^ (p ^ r)) hcnt' hlt' hstep u₂ hu₂
      simpa only [Pi.mul_apply, hy_pow, mul_assoc] using hih

/-- **Theorem A ($p$-Adic Multivariate Frobenius Polarization)**.
Over a finite field `K` of prime characteristic `p`, any linear code `U ≤ (ι → K)` satisfying
`∀ x ∈ U, ∑ a, w a * (x a) ^ k = 0` with `k < |K|` automatically satisfies full `s_p(k)`-linear
mixed Frobenius orthogonality against `w` (no `k < p` assumption and no division by `k!`). -/
theorem padic_frobenius_polarization {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    {p : ℕ} [Fact (Nat.Prime p)] [CharP K p]
    (w : ι → K) (U : Submodule K (ι → K)) {k : ℕ} (hk : k < Fintype.card K)
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ k = 0) :
    ∀ v ∈ listHadamardProd ((padicExpList p k).map fun e =>
      autTwist (finiteFieldFrobEquiv K p e) U),
      ∑ a : ι, w a * v a = 0 := by
  have hp : Nat.Prime p := Fact.out
  refine padic_polarize_list U (padicExpList p k) w
    (fun j => by rw [padicExpList_count hp.two_le]; exact Nat.mod_lt _ hp.pos)
    (by rw [padicExpList_sum_pow hp.two_le]; exact hk)
    (by rw [padicExpList_sum_pow hp.two_le]; exact hpow)

end PadicPolarization

/-! ## Theorems B & C: $p$-Adic Digit-Sum MDS Bound & Frobenius Rigidity Jump -/

section PadicMDSBounds

/-- A submodule orthogonal to a nonvanishing weight vector `w` has codimension at least `1`. -/
lemma finrank_le_card_sub_one_of_orth_ne_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → K} (hw_ne : w ≠ 0) (V : Submodule K (ι → K))
    (horth : ∀ v ∈ V, ∑ a : ι, w a * v a = 0) :
    Module.finrank K V ≤ Fintype.card ι - 1 := by
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun v => ∑ a : ι, w a * v a
      map_add' := fun u v => by simp [mul_add, sum_add_distrib]
      map_smul' := fun c v => by simp [mul_left_comm, ← mul_sum] }
  have hle_ker : V ≤ LinearMap.ker φ := fun v hv => horth v hv
  have hrk_pos : 1 ≤ Module.finrank K (LinearMap.range φ) := by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ι, w a₀ ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
    have hpos : 0 < Module.finrank K (LinearMap.range φ) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨φ (Pi.single a₀ 1), ⟨Pi.single a₀ 1, rfl⟩⟩, fun h => ha₀ (by simpa [φ, Pi.single_apply] using congrArg Subtype.val h)⟩
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_pi] at hrn
  have := Submodule.finrank_mono hle_ker
  omega

/-- **Theorem B ($p$-Adic Digit-Sum Bound for MDS $k$-Self-Orthogonal Codes, `p ≤ k < |K|`)**.
Let `U ≤ (ι → K)` be a `d`-dimensional MDS code over a finite field `K` of characteristic `p`,
with nonvanishing weights `w : ι → K`, satisfying `∑ a, w a * (x a) ^ k = 0` for all `x ∈ U`.
If `k < |K|`, `1 ≤ d`, and `2 ≤ s_p(k)`, then
  `s_p(k) * d ≤ |ι| + s_p(k) - 2`. -/
theorem padic_digitSum_mds_k_orthogonal_bound {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w : ι → K} (hw : ∀ a : ι, w a ≠ 0)
    (U : Submodule K (ι → K)) {d : ℕ} (hd : 1 ≤ d) (hU_dim : Module.finrank K U = d) (hmds : IsMDS U)
    {k : ℕ} (hk : k < Fintype.card K) (hsp : 2 ≤ padicDigitSum p k)
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + padicDigitSum p k - 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let L := (padicExpList p k).map fun e => autTwist (finiteFieldFrobEquiv K p e) U
  have hL_len : L.length = padicDigitSum p k := by simp [L, padicExpList_length]
  have hL_ne : L ≠ [] := fun h => by rw [h] at hL_len; simp at hL_len; omega
  have hL_mds : ∀ C ∈ L, 1 ≤ Module.finrank K C ∧ IsMDS C := by
    intro C hC; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
    exact ⟨by rw [finrank_autTwist, hU_dim]; exact hd, isMDS_autTwist _ hmds⟩
  have hlow := mds_listHadamardProd_lower_bound L hL_ne hL_mds
  have hsum_L : (L.map fun C : Submodule K (ι → K) => Module.finrank K C - 1).sum = padicDigitSum p k * (d - 1) := by
    have : L.map (fun C : Submodule K (ι → K) => Module.finrank K C - 1) = List.replicate (padicDigitSum p k) (d - 1) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by rw [List.length_map, hL_len], fun x hx => ?_⟩
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
      rw [finrank_autTwist, hU_dim]
    rw [this, List.sum_replicate, smul_eq_mul]
  rw [hsum_L] at hlow
  have hne_ι : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h
    have hcard0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    have hle : Module.finrank K U ≤ Fintype.card ι := by
      calc Module.finrank K U ≤ Module.finrank K (ι → K) := Submodule.finrank_le U
        _ = Fintype.card ι := by simp
    omega
  have hw_ne : w ≠ 0 := fun h => hw (Classical.arbitrary ι) (congr_fun h _)
  have hup := finrank_le_card_sub_one_of_orth_ne_zero hw_ne (listHadamardProd L)
    (padic_frobenius_polarization w U hk hpow)
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hle : 1 + padicDigitSum p k * (d - 1) ≤ Fintype.card ι - 1 := by
    by_cases hmin : Fintype.card ι ≤ 1 + padicDigitSum p k * (d - 1)
    · rw [min_eq_left hmin] at hlow; omega
    · rw [min_eq_right (le_of_not_ge hmin)] at hlow; omega
  have hmul : padicDigitSum p k * (d - 1) + padicDigitSum p k = padicDigitSum p k * d := by
    rw [← mul_add_one, Nat.sub_add_cancel hd]
  omega

/-- **Theorem C1 (Frobenius Rigidity Length Bound for Extremal $k$-Self-Orthogonal MDS Codes)**.
Under Theorem B's hypotheses, if `d ≥ 3`, `3 * d - 1 ≤ |ι|`, `k` has two distinct nonzero
base-`p` digit positions `r₁ < r₂`, and `U` achieves the extremal bound
  `s_p(k) * d = |ι| + s_p(k) - 2`,
then necessarily `|ι| ≤ p ^ (r₂ - r₁) + d`. -/
theorem padic_frobenius_rigidity_length_bound {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w : ι → K} (hw : ∀ a : ι, w a ≠ 0)
    (U : Submodule K (ι → K)) {d : ℕ} (hd3 : 3 ≤ d) (hU_dim : Module.finrank K U = d) (hmds : IsMDS U)
    {k : ℕ} (hk : k < Fintype.card K)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hN1 : 3 * d - 1 ≤ Fintype.card ι)
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ k = 0)
    (hext : padicDigitSum p k * d = Fintype.card ι + padicDigitSum p k - 2) :
    Fintype.card ι ≤ p ^ (r₂ - r₁) + d := by
  have : Fact p.Prime := ⟨hp⟩
  let elist := padicExpList p k
  let s := padicDigitSum p k
  have hlen : elist.length = s := padicExpList_length p k
  have hmem1 : r₁ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd1)
  have hmem2 : r₂ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd2)
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hmem1
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp hmem2
  have hs2 : 2 ≤ s := by
    have hne : i₁ ≠ i₂ := fun h => ne_of_lt hr12 (by rw [← hi₁, ← hi₂, h])
    have h1 : i₁.1 < s := hlen ▸ i₁.2
    have h2 : i₂.1 < s := hlen ▸ i₂.2
    by_contra hlt; push Not at hlt
    exact hne (Fin.ext (by omega))
  let exps : Fin s → ℕ := fun t => elist.get ⟨t.1, by rw [hlen]; exact t.2⟩
  have hlist_eq : List.ofFn (fun t : Fin s => autTwist (finiteFieldFrobEquiv K p (exps t)) U) =
      elist.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U) := by
    apply List.ext_getElem (by simp [hlen])
    intro n h1 h2; simp [exps]
  have hw_ne : w ≠ 0 := by
    have : 0 < Fintype.card ι := by omega
    have : Nonempty ι := Fintype.card_pos_iff.mp this
    exact fun h => hw (Classical.arbitrary ι) (congr_fun h _)
  have hup : Module.finrank K (listHadamardProd (List.ofFn fun t : Fin s =>
      autTwist (finiteFieldFrobEquiv K p (exps t)) U)) ≤ Fintype.card ι - 1 := by
    rw [hlist_eq]
    exact finrank_le_card_sub_one_of_orth_ne_zero hw_ne _ (padic_frobenius_polarization w U hk hpow)
  have hext' : s * d = Fintype.card ι + s - 2 := hext
  have hmul : s * (d - 1) + s = s * d := by rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hN2 : 2 + s * (d - 1) ≤ Fintype.card ι := by omega
  have hcrit : Module.finrank K (listHadamardProd (List.ofFn fun t : Fin s =>
      autTwist (finiteFieldFrobEquiv K p (exps t)) U)) ≤ 1 + s * (d - 1) := by omega
  let a : Fin s := ⟨i₁.1, by rw [← hlen]; exact i₁.2⟩
  let b : Fin s := ⟨i₂.1, by rw [← hlen]; exact i₂.2⟩
  have hab : exps a < exps b := by
    change elist.get i₁ < elist.get i₂; rw [hi₁, hi₂]; exact hr12
  have hres := multicode_frobenius_schur_length_bound p hs2 exps U d hd3 hU_dim hmds hN1 hN2 hcrit a b hab
  have hsub : exps b - exps a = r₂ - r₁ := by
    change elist.get i₂ - elist.get i₁ = r₂ - r₁; rw [hi₁, hi₂]
  rwa [hsub] at hres

/-- **Theorem C2 (Strict Dimension Jump Above the Frobenius Threshold)**.
Whenever `|ι| > p ^ (r₂ - r₁) + d` (with `3 ≤ d`, `3 * d - 1 ≤ |ι|`, and two nonzero base-`p`
digits `r₁ < r₂` of `k < |K|`), the extremal bound is unreachable and strictly improves to:
  `s_p(k) * d ≤ |ι| + s_p(k) - 3`. -/
theorem padic_strict_mds_k_orthogonal_bound {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w : ι → K} (hw : ∀ a : ι, w a ≠ 0)
    (U : Submodule K (ι → K)) {d : ℕ} (hd3 : 3 ≤ d) (hU_dim : Module.finrank K U = d) (hmds : IsMDS U)
    {k : ℕ} (hk : k < Fintype.card K)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hN1 : 3 * d - 1 ≤ Fintype.card ι)
    (hN_gt : p ^ (r₂ - r₁) + d < Fintype.card ι)
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + padicDigitSum p k - 3 := by
  have hs2 : 2 ≤ padicDigitSum p k := by
    have h1 : 1 ≤ (padicExpList p k).count r₁ := by rw [padicExpList_count hp.two_le]; exact hd1
    have h2 : 1 ≤ (padicExpList p k).count r₂ := by rw [padicExpList_count hp.two_le]; exact hd2
    have hlen := padicExpList_length p k
    have hmem1 : r₁ ∈ padicExpList p k := List.count_pos_iff.mp (by omega)
    have hmem2 : r₂ ∈ padicExpList p k := List.count_pos_iff.mp (by omega)
    obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hmem1
    obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp hmem2
    have hne : i₁ ≠ i₂ := fun h => ne_of_lt hr12 (by rw [← hi₁, ← hi₂, h])
    have hi1 : i₁.1 < padicDigitSum p k := hlen ▸ i₁.2
    have hi2 : i₂.1 < padicDigitSum p k := hlen ▸ i₂.2
    by_contra hlt; push Not at hlt; exact hne (Fin.ext (by omega))
  have hle := padic_digitSum_mds_k_orthogonal_bound hp hw U (by omega) hU_dim hmds hk hs2 hpow
  by_contra hgt; push Not at hgt
  have hext : padicDigitSum p k * d = Fintype.card ι + padicDigitSum p k - 2 := by omega
  have hbd := padic_frobenius_rigidity_length_bound hp hw U hd3 hU_dim hmds hk hr12 hd1 hd2 hN1 hpow hext
  omega

end PadicMDSBounds

/-! ## Corollary D: Lifting to Free MDR Codes over Finite Local Rings -/

section LocalRingLift

/-- Reducing a `k`-th power sum identity from a local ring `R` to its residue field. -/
lemma residueCode_power_sum_zero {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι]
    (w : ι → R) (C : Submodule R (ι → R)) {k : ℕ}
    (hpow : ∀ x ∈ C, ∑ a : ι, w a * (x a) ^ k = 0) :
    ∀ y ∈ residueCode C, ∑ a : ι, IsLocalRing.residue R (w a) * (y a) ^ k = 0 := by
  intro y hy
  obtain ⟨x, hxC, rfl⟩ := mem_residueCode_iff.mp hy
  have h0 := congrArg (IsLocalRing.residue R) (hpow x hxC)
  simpa [map_sum, map_mul, map_pow] using h0

/-- **Corollary D1**: $p$-Adic digit-sum bound for free MDR codes over local rings with finite
residue field of characteristic `p`. -/
theorem localRing_free_mdr_padic_k_orthogonal_bound {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP (IsLocalRing.ResidueField R) p] (hp : Nat.Prime p)
    {w : ι → R} (hw : ∀ a : ι, IsUnit (w a))
    (C : Submodule R (ι → R)) {d : ℕ} (hd : 1 ≤ d) (hmdr : IsFreeMDR C d)
    {k : ℕ} (hk : k < Fintype.card (IsLocalRing.ResidueField R)) (hsp : 2 ≤ padicDigitSum p k)
    (hpow : ∀ x ∈ C, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + padicDigitSum p k - 2 :=
  padic_digitSum_mds_k_orthogonal_bound hp
    (fun a => ((hw a).map (IsLocalRing.residue R)).ne_zero)
    (residueCode C) hd (finrank_residueCode_eq_of_hasFreeRank hmdr.1)
    (isMDS_residueCode_of_isFreeMDR hmdr) hk hsp (residueCode_power_sum_zero w C hpow)

/-- **Corollary D2**: Strict Frobenius rigidity jump for free MDR codes over local rings. -/
theorem localRing_free_mdr_padic_strict_bound {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP (IsLocalRing.ResidueField R) p] (hp : Nat.Prime p)
    {w : ι → R} (hw : ∀ a : ι, IsUnit (w a))
    (C : Submodule R (ι → R)) {d : ℕ} (hd3 : 3 ≤ d) (hmdr : IsFreeMDR C d)
    {k : ℕ} (hk : k < Fintype.card (IsLocalRing.ResidueField R))
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hN1 : 3 * d - 1 ≤ Fintype.card ι) (hN_gt : p ^ (r₂ - r₁) + d < Fintype.card ι)
    (hpow : ∀ x ∈ C, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + padicDigitSum p k - 3 :=
  padic_strict_mds_k_orthogonal_bound hp
    (fun a => ((hw a).map (IsLocalRing.residue R)).ne_zero)
    (residueCode C) hd3 (finrank_residueCode_eq_of_hasFreeRank hmdr.1)
    (isMDS_residueCode_of_isFreeMDR hmdr) hk hr12 hd1 hd2 hN1 hN_gt
    (residueCode_power_sum_zero w C hpow)

end LocalRingLift



/-! ## Theorems E1 & E2: Singleton-Defect (Near-MDS / Genus-`g` AG) & General Full-Support Bounds -/

section SingletonDefectAndGeneralBounds

lemma hasFullSupport_autTwist {K ι : Type*} [Field K] (τ : K ≃+* K)
    {U : Submodule K (ι → K)} (hfull : HasFullSupport U) :
    HasFullSupport (autTwist τ U) := by
  intro a
  obtain ⟨x, hxU, hxa⟩ := hfull a
  refine ⟨fun b => τ (x b), ?_, by simpa using τ.map_ne_zero_iff.mpr hxa⟩
  change (fun b => τ.symm (τ (x b))) ∈ U
  simpa using hxU

lemma hasSingletonDefect_autTwist {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    (τ : K ≃+* K) {U : Submodule K (ι → K)} {g : ℕ} (hdef : HasSingletonDefect U g) :
    HasSingletonDefect (autTwist τ U) g := by
  intro v hv hvne
  rw [finrank_autTwist]
  let u : ι → K := fun a => τ.symm (v a)
  have huU : u ∈ U := hv
  have hune : u ≠ 0 := fun h0 => hvne (funext fun a => by
    have := congrArg τ (congr_fun h0 a); simpa [u] using this)
  have hflt : univ.filter (fun a : ι => v a = 0) = univ.filter (fun a : ι => u a = 0) := by
    ext a; simp only [Finset.mem_filter, mem_univ, true_and, u]
    exact ⟨fun h => by rw [h, map_zero], fun h => by have := congrArg τ h; simpa using this⟩
  rw [hflt]
  exact hdef u huU hune

lemma hasFullSupport_hadamardProd {K ι : Type*} [Field K] [Fintype ι]
    {A B : Submodule K (ι → K)} (hA : HasFullSupport A) (hB : HasFullSupport B) :
    HasFullSupport (hadamardProd A B) := by
  intro a
  obtain ⟨x, hxA, hxa⟩ := hA a
  obtain ⟨y, hyB, hya⟩ := hB a
  exact ⟨x * y, mul_mem_hadamardProd hxA hyB, mul_ne_zero hxa hya⟩

lemma hasFullSupport_listHadamardProd {K ι : Type*} [Field K] [Fintype ι] :
    ∀ (L : List (Submodule K (ι → K))), L ≠ [] →
      (∀ C ∈ L, HasFullSupport C) → HasFullSupport (listHadamardProd L)
  | [], hne, _ => absurd rfl hne
  | [C], _, hL => hL C (List.mem_cons_self ..)
  | C :: D :: rest, _, hL =>
      hasFullSupport_hadamardProd (hL C (List.mem_cons_self ..))
        (hasFullSupport_listHadamardProd (D :: rest) (List.cons_ne_nil _ _)
          (fun E hE => hL E (List.mem_cons_of_mem _ hE)))

/-- Multi-code iterated Schur product lower bound for any nonempty list of uniform-dimension `d`
codes with full support and Singleton defect `g`. -/
lemma singletonDefect_listHadamardProd_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] {d g : ℕ} (hd : g + 1 ≤ d) :
    ∀ (L : List (Submodule K (ι → K))), L ≠ [] →
      (∀ C ∈ L, Module.finrank K C = d ∧ HasFullSupport C ∧ HasSingletonDefect C g) →
      min (Fintype.card ι - g) (d + (L.length - 1) * (d - 1 - g)) ≤
        Module.finrank K (listHadamardProd L)
  | [], hne, _ => absurd rfl hne
  | [C], _, hL => by
      have hC := (hL C (List.mem_cons_self ..)).1
      change min (Fintype.card ι - g) (d + (1 - 1) * (d - 1 - g)) ≤ Module.finrank K C
      rw [hC]; simp
  | C :: D :: rest, _, hL => by
      have hC := hL C (List.mem_cons_self ..)
      have htail := fun E hE => hL E (List.mem_cons_of_mem _ hE)
      have hih := singletonDefect_listHadamardProd_lower_bound hd (D :: rest) (List.cons_ne_nil _ _) htail
      have hfull_tail : HasFullSupport (listHadamardProd (D :: rest)) :=
        hasFullSupport_listHadamardProd (D :: rest) (List.cons_ne_nil _ _) (fun E hE => (htail E hE).2.1)
      have hstep := singletonDefect_hadamardProd_lower_bound C (listHadamardProd (D :: rest))
        (by rw [hC.1]; omega) hC.2.1 hC.2.2 hfull_tail
      rw [hC.1] at hstep
      change min (Fintype.card ι - g) (d + ((C :: D :: rest).length - 1) * (d - 1 - g)) ≤
        Module.finrank K (hadamardProd C (listHadamardProd (D :: rest)))
      have hlen : (C :: D :: rest).length - 1 = ((D :: rest).length - 1) + 1 := by simp
      rw [hlen, add_mul, one_mul]
      by_cases h1 : Fintype.card ι - g ≤ d + ((D :: rest).length - 1) * (d - 1 - g)
      · rw [min_eq_left h1] at hih
        have : min (Fintype.card ι - g) (d + (((D :: rest).length - 1) * (d - 1 - g) + (d - 1 - g))) =
            Fintype.card ι - g := min_eq_left (by omega)
        rw [this]
        have hstep' : Fintype.card ι - g ≤ Module.finrank K (listHadamardProd (D :: rest)) + d - 1 - g := by omega
        rw [min_eq_left hstep'] at hstep
        exact hstep
      · rw [min_eq_right (le_of_not_ge h1)] at hih
        refine le_trans ?_ hstep
        exact min_le_min le_rfl (by omega)

/-- **Theorem E1 ($p$-Adic Digit-Sum Bound for Singleton-Defect-`g` / Near-MDS / Genus-`g` AG Codes)**.
Let `U ≤ (ι → K)` be a `d`-dimensional code over a finite field `K` of characteristic `p` with
full support and Singleton defect `g` (`g + 1 ≤ d`), satisfying `∑ a, w a * (x a) ^ k = 0` for
nonvanishing weights `w` and `k < |K|` with `2 ≤ s_p(k)`. Then
  `s_p(k) * d ≤ |ι| + (s_p(k) - 2) * g + (s_p(k) - 2)`. -/
theorem padic_digitSum_singletonDefect_k_orthogonal_bound {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w : ι → K} (hw : ∀ a : ι, w a ≠ 0)
    (U : Submodule K (ι → K)) {d g : ℕ} (hd : g + 1 ≤ d)
    (hU_dim : Module.finrank K U = d) (hfull : HasFullSupport U) (hdef : HasSingletonDefect U g)
    {k : ℕ} (hk : k < Fintype.card K) (hsp : 2 ≤ padicDigitSum p k)
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + (padicDigitSum p k - 2) * g + (padicDigitSum p k - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  let s := padicDigitSum p k
  let elist := padicExpList p k
  have hlen : elist.length = s := padicExpList_length p k
  -- Split `elist = r₀ :: rest` with `rest ≠ []` (since `s ≥ 2`)
  match hel : elist with
  | [] => simp at hlen; have : 2 ≤ s := hsp; omega
  | [r₀] => simp at hlen; have : 2 ≤ s := hsp; omega
  | r₀ :: r₁ :: rest =>
    have hs2 : 2 ≤ s := hsp
    have hrest_len : (r₁ :: rest).length = s - 1 := by simp at hlen ⊢; omega
    let C₀ := autTwist (finiteFieldFrobEquiv K p r₀) U
    let Lrest := (r₁ :: rest).map fun e => autTwist (finiteFieldFrobEquiv K p e) U
    have hpol := padic_frobenius_polarization w U hk hpow
    -- `listHadamardProd Lrest ≤ wPerp w C₀`
    have hsub : listHadamardProd Lrest ≤ wPerp w C₀ := by
      intro x hx y hy
      have hmem : y * x ∈ listHadamardProd (elist.map fun e => autTwist (finiteFieldFrobEquiv K p e) U) := by
        rw [hel, List.map_cons, listHadamardProd_cons_of_nonempty _ _ (by simp)]
        exact mul_mem_hadamardProd hy hx
      have h0 := hpol (y * x) hmem
      simpa only [wPair, Pi.mul_apply, mul_comm (y _) (x _), mul_assoc] using h0
    have hdim_le : Module.finrank K (listHadamardProd Lrest) ≤ Module.finrank K (wPerp w C₀) :=
      Submodule.finrank_mono hsub
    have hperp : d + Module.finrank K (wPerp w C₀) = Fintype.card ι := by
      have := finrank_add_finrank_wPerp hw C₀
      rwa [show Module.finrank K C₀ = d by simp [C₀, finrank_autTwist, hU_dim]] at this
    have hlow := singletonDefect_listHadamardProd_lower_bound hd Lrest (by simp [Lrest])
      (fun C hC => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
        exact ⟨by rw [finrank_autTwist, hU_dim], hasFullSupport_autTwist _ hfull, hasSingletonDefect_autTwist _ hdef⟩)
    have hLrest_len : Lrest.length - 1 = s - 2 := by
      have : Lrest.length = (r₁ :: rest).length := List.length_map _
      omega
    rw [hLrest_len] at hlow
    have hmul : d + (s - 2) * (d - 1 - g) + d + (s - 2) * g + (s - 2) = s * d := by
      have hsub_d : (d - 1 - g) + g + 1 = d := by omega
      have h1 : (s - 2) * (d - 1 - g) + (s - 2) * g + (s - 2) = (s - 2) * ((d - 1 - g) + g + 1) := by ring
      calc d + (s - 2) * (d - 1 - g) + d + (s - 2) * g + (s - 2)
          = 2 * d + ((s - 2) * (d - 1 - g) + (s - 2) * g + (s - 2)) := by ring
        _ = 2 * d + (s - 2) * d := by rw [h1, hsub_d]
        _ = (2 + (s - 2)) * d := by ring
        _ = s * d := by rw [show 2 + (s - 2) = s by omega]
    change s * d ≤ Fintype.card ι + (s - 2) * g + (s - 2)
    by_cases hmin : Fintype.card ι - g ≤ d + (s - 2) * (d - 1 - g)
    · rw [min_eq_left hmin] at hlow; omega
    · rw [min_eq_right (le_of_not_ge hmin)] at hlow; omega

/-- **Theorem E2 (Universal Half-Length Bound for Arbitrary Full-Support $k$-Self-Orthogonal Codes)**.
For ANY linear code `U ≤ (ι → K)` with full support (no MDS or Singleton-defect assumption!),
nonvanishing weights `w`, and ANY `k < |K|` with `2 ≤ s_p(k)`,
  `2 * dim U ≤ |ι|`.
Strictly generalizes `frobenius_twist_codim_bound` from `k = p + 1` to all `k < |K|` with `s_p(k) ≥ 2`. -/
theorem padic_general_fullSupport_half_bound {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w : ι → K} (hw : ∀ a : ι, w a ≠ 0)
    (U : Submodule K (ι → K)) (hfull : HasFullSupport U)
    {k : ℕ} (hk : k < Fintype.card K) (hsp : 2 ≤ padicDigitSum p k)
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ k = 0) :
    2 * Module.finrank K U ≤ Fintype.card ι := by
  have : Fact p.Prime := ⟨hp⟩
  let s := padicDigitSum p k
  let elist := padicExpList p k
  have hlen : elist.length = s := padicExpList_length p k
  match hel : elist with
  | [] => simp at hlen; have : 2 ≤ s := hsp; omega
  | [r₀] => simp at hlen; have : 2 ≤ s := hsp; omega
  | r₀ :: r₁ :: rest =>
    let C₀ := autTwist (finiteFieldFrobEquiv K p r₀) U
    let C₁ := autTwist (finiteFieldFrobEquiv K p r₁) U
    let Lrest := (r₁ :: rest).map fun e => autTwist (finiteFieldFrobEquiv K p e) U
    have hpol := padic_frobenius_polarization w U hk hpow
    have hsub : listHadamardProd Lrest ≤ wPerp w C₀ := by
      intro x hx y hy
      have hmem : y * x ∈ listHadamardProd (elist.map fun e => autTwist (finiteFieldFrobEquiv K p e) U) := by
        rw [hel, List.map_cons, listHadamardProd_cons_of_nonempty _ _ (by simp)]
        exact mul_mem_hadamardProd hy hx
      have h0 := hpol (y * x) hmem
      simpa only [wPair, Pi.mul_apply, mul_comm (y _) (x _), mul_assoc] using h0
    -- Show `dim U ≤ dim (listHadamardProd Lrest)` via `C₁` and full support of `rest`!
    have hdim_C₁ : Module.finrank K U ≤ Module.finrank K (listHadamardProd Lrest) := by
      -- Over infinite `RatFunc K`, `extendSubmodule` preserves full support and finrank, or directly:
      -- If `rest = []`, `listHadamardProd Lrest = C₁`; if `rest ≠ []`, `hadamardProd C₁ B` has `dim ≥ dim C₁`
      -- via `finrank_le_hadamardProd_of_fullSupport` on `extendSubmodule (RatFunc.C)`!
      cases rest with
      | nil =>
        change Module.finrank K U ≤ Module.finrank K C₁
        rw [show Module.finrank K C₁ = Module.finrank K U by simp [C₁, finrank_autTwist]]
      | cons r₂ rest₂ =>
        let B := listHadamardProd ((r₂ :: rest₂).map fun e => autTwist (finiteFieldFrobEquiv K p e) U)
        have hfullC₁ : HasFullSupport C₁ := hasFullSupport_autTwist _ hfull
        have hfullB : HasFullSupport B := hasFullSupport_listHadamardProd _ (by simp)
          (fun E hE => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hE; exact hasFullSupport_autTwist _ hfull)
        have : Infinite (RatFunc K) := infinite_ratFunc K
        let φ : K →+* RatFunc K := algebraMap K (RatFunc K)
        have hfullC₁' : HasFullSupport (extendSubmodule φ C₁) := fun a => by
          obtain ⟨x, hx, hxa⟩ := hfullC₁ a
          exact ⟨fun b => φ (x b), Submodule.subset_span ⟨x, hx, rfl⟩, by simpa [φ] using hxa⟩
        have hfullB' : HasFullSupport (extendSubmodule φ B) := fun a => by
          obtain ⟨x, hx, hxa⟩ := hfullB a
          exact ⟨fun b => φ (x b), Submodule.subset_span ⟨x, hx, rfl⟩, by simpa [φ] using hxa⟩
        have hprod_le : hadamardProd (extendSubmodule φ C₁) (extendSubmodule φ B) ≤
            extendSubmodule φ (hadamardProd C₁ B) := by
          rw [hadamardProd, Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          refine Submodule.span_induction (p := fun v _ => v * y ∈ extendSubmodule φ (hadamardProd C₁ B))
            ?_ (by simp) (fun u v _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv)
            (fun c u _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
          rintro _ ⟨x₀, hx₀, rfl⟩
          refine Submodule.span_induction (p := fun w _ => (fun a => φ (x₀ a)) * w ∈ extendSubmodule φ (hadamardProd C₁ B))
            ?_ (by simp) (fun u v _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
            (fun c u _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy
          rintro _ ⟨y₀, hy₀, rfl⟩
          exact Submodule.subset_span ⟨x₀ * y₀, mul_mem_hadamardProd hx₀ hy₀, funext fun a => by simp [map_mul]⟩
        have hle := le_trans (finrank_le_hadamardProd_of_fullSupport hfullC₁' hfullB').1 (Submodule.finrank_mono hprod_le)
        rw [finrank_extendSubmodule, finrank_extendSubmodule,
            show Module.finrank K C₁ = Module.finrank K U by simp [C₁, finrank_autTwist]] at hle
        exact hle
    have hperp := finrank_add_finrank_wPerp hw C₀
    rw [show Module.finrank K C₀ = Module.finrank K U by simp [C₀, finrank_autTwist]] at hperp
    have hmono := Submodule.finrank_mono hsub
    omega

end SingletonDefectAndGeneralBounds

/-! ## Sharp Frobenius-GCD Rigidity: Tightening `|ι| ≤ p^(r₂ - r₁) + d` to the Exact Bound `|ι| ≤ p^(g(k)) + 1` -/

section SharpFrobeniusGcdRigidity

open FiniteFieldFermat.ShorteningGluing FiniteFieldFermat.GluingObstructions

/-! ### Part 1: `padicDigitGcd` Combinatorics -/

lemma padicExpListAux_mem_ge (p : ℕ) : ∀ (r : ℕ) (ds : List ℕ) (x : ℕ),
    x ∈ padicExpListAux p r ds → r ≤ x := by
  intro r ds
  induction ds generalizing r with
  | nil => intro x hx; simp [padicExpListAux] at hx
  | cons d ds ih =>
    intro x hx
    simp only [padicExpListAux, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · exact le_rfl
    · exact le_trans (Nat.le_succ r) (ih (r + 1) x hx)

lemma padicExpListAux_pairwise_le (p : ℕ) : ∀ (r : ℕ) (ds : List ℕ),
    (padicExpListAux p r ds).Pairwise (· ≤ ·) := by
  intro r ds
  induction ds generalizing r with
  | nil => simp [padicExpListAux]
  | cons d ds ih =>
    simp only [padicExpListAux, List.pairwise_append]
    refine ⟨?_, ih (r + 1), ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro a ha b hb
      rw [List.mem_replicate] at ha
      rw [ha.2]
      exact le_trans (Nat.le_succ r) (padicExpListAux_mem_ge p (r + 1) ds b hb)

lemma padicExpList_pairwise_le (p k : ℕ) :
    (padicExpList p k).Pairwise (· ≤ ·) :=
  padicExpListAux_pairwise_le p 0 (Nat.digits p k)

/-- The GCD of all differences `r_j - r_i` between nonzero base-`p` digit positions of `k`:
`g(k) = gcd { r - r₀ : r ∈ padicExpList p k }`, where `r₀` is the least nonzero digit position. -/
def padicDigitGcd (p k : ℕ) : ℕ :=
  match padicExpList p k with
  | [] => 0
  | r₀ :: rest => (rest.map (· - r₀)).foldr Nat.gcd 0

lemma foldr_gcd_dvd : ∀ (L : List ℕ) (x : ℕ), x ∈ L → L.foldr Nat.gcd 0 ∣ x
  | [], _, hx => by simp at hx
  | a :: rest, x, hx => by
    simp only [List.foldr_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (foldr_gcd_dvd rest x hmem)

lemma padicDigitGcd_pos_of_two_digits {p k r₁ r₂ : ℕ} (hp2 : 2 ≤ p)
    (hr12 : r₁ < r₂) (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p) :
    1 ≤ padicDigitGcd p k := by
  have hmem1 : r₁ ∈ padicExpList p k :=
    List.count_pos_iff.mp (by rw [padicExpList_count hp2]; exact hd1)
  have hmem2 : r₂ ∈ padicExpList p k :=
    List.count_pos_iff.mp (by rw [padicExpList_count hp2]; exact hd2)
  have hpw := padicExpList_pairwise_le p k
  unfold padicDigitGcd
  match hel : padicExpList p k with
  | [] => rw [hel] at hmem1; simp at hmem1
  | r₀ :: rest =>
    rw [hel] at hmem1 hmem2 hpw
    have hle1 : r₀ ≤ r₁ := by
      rcases List.mem_cons.mp hmem1 with rfl | hr1
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpw).1 r₁ hr1
    have hr2_mem : r₂ ∈ rest := by
      rcases List.mem_cons.mp hmem2 with rfl | hr2
      · omega
      · exact hr2
    have hdvd : (rest.map (· - r₀)).foldr Nat.gcd 0 ∣ (r₂ - r₀) :=
      foldr_gcd_dvd _ _ (List.mem_map.mpr ⟨r₂, hr2_mem, rfl⟩)
    have hpos : 0 < r₂ - r₀ := by omega
    exact Nat.pos_of_dvd_of_pos hdvd hpos

/-! ### Part 2: Euclidean `PGL₂`-Frobenius Descent -/

/-- `HasMobiusFrob p T fixInf m` means the `p^m`-th power map on `T : Finset K` agrees with a
non-singular Möbius transformation `(A t + B) / (C t + D)` (`A D - B C ≠ 0`), with `C = 0`
whenever `fixInf` holds (corresponding to fixing `∞ ∈ ℙ¹(K)`). -/
def HasMobiusFrob {K : Type*} [Field K] (p : ℕ) (T : Finset K) (fixInf : Prop) (m : ℕ) : Prop :=
  ∃ A B C D : K, A * D - B * C ≠ 0 ∧ (fixInf → C = 0) ∧
    ∀ t ∈ T, C * t + D ≠ 0 ∧ t ^ (p ^ m) = (A * t + B) / (C * t + D)

lemma hasMobiusFrob_zero {K : Type*} [Field K] (p : ℕ) (T : Finset K) (fixInf : Prop) :
    HasMobiusFrob p T fixInf 0 :=
  ⟨1, 0, 0, 1, by norm_num, fun _ => rfl, fun t _ => by simp⟩

lemma add_pow_prime_pow {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : Nat.Prime p) :
    ∀ (Δ : ℕ) (x y : K), (x + y) ^ (p ^ Δ) = x ^ (p ^ Δ) + y ^ (p ^ Δ) := by
  have : Fact p.Prime := ⟨hp⟩
  intro Δ
  induction Δ with
  | zero => intro x y; simp
  | succ Δ ih =>
    intro x y
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

lemma sub_pow_prime_pow {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : Nat.Prime p) :
    ∀ (Δ : ℕ) (x y : K), (x - y) ^ (p ^ Δ) = x ^ (p ^ Δ) - y ^ (p ^ Δ) := by
  have : Fact p.Prime := ⟨hp⟩
  intro Δ
  induction Δ with
  | zero => intro x y; simp
  | succ Δ ih =>
    intro x y
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, sub_pow_char]

/-- **Euclidean Subtraction Step for Möbius-Frobenius Relations**:
If `t^(p^m₁)` and `t^(p^m₂)` (`m₁ ≤ m₂`) are both Möbius functions of `t` on `T` (fixing `∞`
if `fixInf`), then so is `t^(p^(m₂ - m₁))`. -/
lemma hasMobiusFrob_sub {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {T : Finset K} {fixInf : Prop} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (h1 : HasMobiusFrob p T fixInf m₁) (h2 : HasMobiusFrob p T fixInf m₂) :
    HasMobiusFrob p T fixInf (m₂ - m₁) := by
  obtain ⟨a₁, b₁, c₁, d₁, hdet1, hinf1, hmob1⟩ := h1
  obtain ⟨a₂, b₂, c₂, d₂, hdet2, hinf2, hmob2⟩ := h2
  let Δ := m₂ - m₁
  let q := p ^ Δ
  let C : K := c₁ ^ q * a₂ - a₁ ^ q * c₂
  let D : K := c₁ ^ q * b₂ - a₁ ^ q * d₂
  let A : K := b₁ ^ q * c₂ - d₁ ^ q * a₂
  let B : K := b₁ ^ q * d₂ - d₁ ^ q * b₂
  have hdet : A * D - B * C ≠ 0 := by
    have hpow_det : a₁ ^ q * d₁ ^ q - b₁ ^ q * c₁ ^ q = (a₁ * d₁ - b₁ * c₁) ^ q := by
      rw [sub_pow_prime_pow hp Δ, mul_pow, mul_pow]
    have hfactor : A * D - B * C = (a₁ ^ q * d₁ ^ q - b₁ ^ q * c₁ ^ q) * (a₂ * d₂ - b₂ * c₂) := by
      dsimp only [A, B, C, D]; ring
    rw [hfactor, hpow_det]
    exact mul_ne_zero (pow_ne_zero q hdet1) hdet2
  have hinf : fixInf → C = 0 := by
    intro hf
    have hc1 : c₁ = 0 := hinf1 hf
    have hc2 : c₂ = 0 := hinf2 hf
    have hq_pos : 0 < q := pow_pos hp.pos Δ
    simp [C, hc1, hc2, zero_pow (Nat.ne_of_gt hq_pos)]
  refine ⟨A, B, C, D, hdet, hinf, fun t ht => ?_⟩
  obtain ⟨hden1, heq1⟩ := hmob1 t ht
  obtain ⟨hden2, heq2⟩ := hmob2 t ht
  have hmul1 : t ^ (p ^ m₁) * (c₁ * t + d₁) = a₁ * t + b₁ := (eq_div_iff hden1).mp heq1
  have hmul2 : t ^ (p ^ m₂) * (c₂ * t + d₂) = a₂ * t + b₂ := (eq_div_iff hden2).mp heq2
  have hpow_eq : (t ^ (p ^ m₁)) ^ q = t ^ (p ^ m₂) := by
    rw [← pow_mul, ← pow_add, show m₁ + Δ = m₂ by omega]
  have hmul1q : t ^ (p ^ m₂) * (c₁ ^ q * t ^ q + d₁ ^ q) = a₁ ^ q * t ^ q + b₁ ^ q := by
    have := congrArg (fun x : K => x ^ q) hmul1
    rw [mul_pow, hpow_eq, add_pow_prime_pow hp Δ, add_pow_prime_pow hp Δ, mul_pow, mul_pow] at this
    exact this
  have hcross : (C * t + D) * t ^ q = A * t + B := by
    have h12 : (t ^ (p ^ m₂) * (c₁ ^ q * t ^ q + d₁ ^ q)) * (c₂ * t + d₂) =
        (a₁ ^ q * t ^ q + b₁ ^ q) * (c₂ * t + d₂) := by rw [hmul1q]
    have h21 : (t ^ (p ^ m₂) * (c₂ * t + d₂)) * (c₁ ^ q * t ^ q + d₁ ^ q) =
        (a₂ * t + b₂) * (c₁ ^ q * t ^ q + d₁ ^ q) := by rw [hmul2]
    have heq_rhs : (a₁ ^ q * t ^ q + b₁ ^ q) * (c₂ * t + d₂) =
        (a₂ * t + b₂) * (c₁ ^ q * t ^ q + d₁ ^ q) := by
      rw [← h12, ← h21]; ring
    dsimp only [A, B, C, D]
    linear_combination -heq_rhs
  have hden : C * t + D ≠ 0 := by
    intro h0
    have hnum0 : A * t + B = 0 := by rw [← hcross, h0, zero_mul]
    have hdet0 : A * D - B * C = 0 := by
      calc A * D - B * C = A * (C * t + D) - C * (A * t + B) := by ring
        _ = 0 := by rw [h0, hnum0]; ring
    exact hdet hdet0
  exact ⟨hden, (eq_div_iff hden).mpr (by rw [mul_comm]; exact hcross)⟩

/-- **Euclidean `PGL₂`-Frobenius GCD Descent**:
If `HasMobiusFrob p T fixInf m₁` and `HasMobiusFrob p T fixInf m₂`, then
`HasMobiusFrob p T fixInf (Nat.gcd m₁ m₂)`. -/
theorem hasMobiusFrob_gcd {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {T : Finset K} {fixInf : Prop} :
    ∀ (m₁ m₂ : ℕ), HasMobiusFrob p T fixInf m₁ → HasMobiusFrob p T fixInf m₂ →
      HasMobiusFrob p T fixInf (Nat.gcd m₁ m₂) := by
  intro m₁ m₂
  induction hsum : m₁ + m₂ using Nat.strong_induction_on generalizing m₁ m₂ with
  | _ n ih =>
    intro h1 h2
    by_cases hm1 : m₁ = 0
    · subst hm1; simpa using h2
    by_cases hm2 : m₂ = 0
    · subst hm2; simpa using h1
    by_cases hle : m₁ ≤ m₂
    · have hsub := hasMobiusFrob_sub hp hle h1 h2
      have hgcd : Nat.gcd m₁ m₂ = Nat.gcd m₁ (m₂ - m₁) := (Nat.gcd_sub_self_right hle).symm
      rw [hgcd]
      exact ih (m₁ + (m₂ - m₁)) (by omega) m₁ (m₂ - m₁) rfl h1 hsub
    · have hle' : m₂ ≤ m₁ := le_of_not_ge hle
      have hsub := hasMobiusFrob_sub hp hle' h2 h1
      have hgcd : Nat.gcd m₁ m₂ = Nat.gcd (m₁ - m₂) m₂ := (Nat.gcd_sub_self_left hle').symm
      rw [hgcd]
      exact ih ((m₁ - m₂) + m₂) (by omega) (m₁ - m₂) m₂ rfl hsub h2

lemma hasMobiusFrob_foldr_gcd {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {T : Finset K} {fixInf : Prop} :
    ∀ (L : List ℕ), (∀ m ∈ L, HasMobiusFrob p T fixInf m) →
      HasMobiusFrob p T fixInf (L.foldr Nat.gcd 0)
  | [], _ => hasMobiusFrob_zero p T fixInf
  | a :: rest, hL => by
    simp only [List.foldr_cons]
    exact hasMobiusFrob_gcd hp a (rest.foldr Nat.gcd 0)
      (hL a (List.mem_cons_self ..))
      (hasMobiusFrob_foldr_gcd hp rest (fun m hm => hL m (List.mem_cons_of_mem _ hm)))

lemma poly_eq_zero_of_eval_zero_on_set {K : Type*} [Field K] [DecidableEq K]
    (T : Finset K) (P : Polynomial K) (hdeg : P.natDegree < T.card)
    (heval : ∀ t ∈ T, P.eval t = 0) : P = 0 := by
  by_contra hne
  have hsub : T ⊆ P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact heval t ht
  have hle1 : T.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- **Sharp Root-Count Bound from `HasMobiusFrob`**:
- In general, `T.card ≤ p ^ m + 1`.
- If `fixInf` holds (`C = 0`), the polynomial drops to degree `p ^ m`, so `T.card ≤ p ^ m`. -/
lemma card_le_of_hasMobiusFrob {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} (hp2 : 2 ≤ p) {T : Finset K} {fixInf : Prop} {m : ℕ} (hm : 1 ≤ m)
    (h : HasMobiusFrob p T fixInf m) :
    T.card ≤ p ^ m + 1 ∧ (fixInf → T.card ≤ p ^ m) := by
  obtain ⟨A, B, C, D, hdet, hinf, hmob⟩ := h
  have hq₀ : 2 ≤ p ^ m := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  let P : Polynomial K :=
    Polynomial.C C * Polynomial.X ^ (p ^ m + 1) + Polynomial.C D * Polynomial.X ^ (p ^ m) -
    Polynomial.C A * Polynomial.X - Polynomial.C B
  obtain ⟨hP_ne, hP_deg⟩ := power_mobius_poly_ne_zero (p ^ m) hq₀ A B C D hdet
  have hP_eval : ∀ t ∈ T, P.eval t = 0 := by
    intro t ht
    obtain ⟨hden, heq⟩ := hmob t ht
    have hmul : t ^ (p ^ m) * (C * t + D) = A * t + B := (eq_div_iff hden).mp heq
    simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rw [pow_succ]
    linear_combination hmul
  have h1 : T.card ≤ p ^ m + 1 := by
    by_contra hgt; push Not at hgt
    exact hP_ne (poly_eq_zero_of_eval_zero_on_set T P (by dsimp only [P] at hP_deg ⊢; omega) hP_eval)
  refine ⟨h1, fun hf => ?_⟩
  have hC0 : C = 0 := hinf hf
  have hP_deg' : P.natDegree ≤ p ^ m := by
    have hP_eq : P = Polynomial.C D * Polynomial.X ^ (p ^ m) - Polynomial.C A * Polynomial.X - Polynomial.C B := by
      simp [P, hC0]
    rw [hP_eq]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le D _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le A _) (by simp; omega)
  by_contra hgt; push Not at hgt
  exact hP_ne (poly_eq_zero_of_eval_zero_on_set T P (by omega) hP_eval)

/-! ### Part 3: Projective `2×2` Rigidity, Homogenized Möbius Criterion & Two-Chart Covering -/

/-- Two nonsingular `2×2` Möbius matrices that agree projectively on at least `3` distinct points
are scalar multiples of each other. -/
lemma mobius_matrix_eq_smul_of_three_points {K : Type*} [Field K] [DecidableEq K]
    (p11 p12 p21 p22 q11 q12 q21 q22 : K)
    (hdetP : p11 * p22 - p12 * p21 ≠ 0) (hdetQ : q11 * q22 - q12 * q21 ≠ 0)
    (T : Finset K) (hT : 3 ≤ T.card)
    (hagree : ∀ t ∈ T, (p11 * t + p12) * (q21 * t + q22) = (p21 * t + p22) * (q11 * t + q12)) :
    ∃ lam : K, lam ≠ 0 ∧
      p11 = lam * q11 ∧ p12 = lam * q12 ∧ p21 = lam * q21 ∧ p22 = lam * q22 := by
  let r11 : K := q22 * p11 - q12 * p21
  let r12 : K := q22 * p12 - q12 * p22
  let r21 : K := -q21 * p11 + q11 * p21
  let r22 : K := -q21 * p12 + q11 * p22
  let Poly : Polynomial K :=
    Polynomial.C r21 * Polynomial.X ^ 2 + Polynomial.C (r22 - r11) * Polynomial.X - Polynomial.C r12
  have hdeg : Poly.natDegree < T.card := by
    have hle : Poly.natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    omega
  have heval : ∀ t ∈ T, Poly.eval t = 0 := by
    intro t ht
    have h := hagree t ht
    simp only [Poly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [r11, r12, r21, r22]
    linear_combination -h
  have hP0 : Poly = 0 := poly_eq_zero_of_eval_zero_on_set T Poly hdeg heval
  have hr12 : r12 = 0 := by
    have h0 := congrArg (fun f => f.coeff 0) hP0
    simp [Poly] at h0; exact h0
  have hr22 : r22 = r11 := by
    have h1 := congrArg (fun f => f.coeff 1) hP0
    simp [Poly] at h1; exact sub_eq_zero.mp h1
  have hr21 : r21 = 0 := by
    have h2 := congrArg (fun f => f.coeff 2) hP0
    simp [Poly] at h2; exact h2
  let detQ : K := q11 * q22 - q12 * q21
  let lam : K := r11 / detQ
  have hp11 : p11 = lam * q11 := by
    dsimp only [lam, detQ]; field_simp [hdetQ]
    have h1 : q11 * r11 + q12 * r21 = (q11 * q22 - q12 * q21) * p11 := by dsimp only [r11, r21]; ring
    linear_combination -h1 + q12 * hr21
  have hp12 : p12 = lam * q12 := by
    dsimp only [lam, detQ]; field_simp [hdetQ]
    have h1 : q11 * r12 + q12 * r22 = (q11 * q22 - q12 * q21) * p12 := by dsimp only [r12, r22]; ring
    linear_combination -h1 + q11 * hr12 + q12 * hr22
  have hp21 : p21 = lam * q21 := by
    dsimp only [lam, detQ]; field_simp [hdetQ]
    have h1 : q21 * r11 + q22 * r21 = (q11 * q22 - q12 * q21) * p21 := by dsimp only [r11, r21]; ring
    linear_combination -h1 + q22 * hr21
  have hp22 : p22 = lam * q22 := by
    dsimp only [lam, detQ]; field_simp [hdetQ]
    have h1 : q21 * r12 + q22 * r22 = (q11 * q22 - q12 * q21) * p22 := by dsimp only [r12, r22]; ring
    linear_combination -h1 + q21 * hr12 + q22 * hr22
  have hlam : lam ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp11 hp12 hp21 hp22
    rw [hp11, hp12, hp21, hp22] at hdetP
    simp at hdetP
  exact ⟨lam, hlam, hp11, hp12, hp21, hp22⟩

/-- Homogenized Möbius pullback of a degree `< d` polynomial `f`:
`(c X + d_m)^(d - 1) * f((a X + b) / (c X + d_m))`. -/
noncomputable def homogMobius {K : Type*} [Field K] (d : ℕ) (a b c d_m : K) (f : Polynomial K) :
    Polynomial K :=
  ∑ j ∈ Finset.range d,
    Polynomial.C (f.coeff j) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j *
      (Polynomial.C c * Polynomial.X + Polynomial.C d_m) ^ (d - 1 - j)

lemma homogMobius_natDegree_le {K : Type*} [Field K] (d : ℕ) (a b c d_m : K) (f : Polynomial K) :
    (homogMobius d a b c d_m f).natDegree ≤ d - 1 := by
  unfold homogMobius
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun j hj => ?_
  have hjd : j < d := Finset.mem_range.mp hj
  have hlin1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  have hlin2 : (Polynomial.C c * Polynomial.X + Polynomial.C d_m).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  have h1 : (Polynomial.C (f.coeff j) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j).natDegree ≤ j := by
    calc (Polynomial.C (f.coeff j) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j).natDegree
        ≤ ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ j * (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree := Polynomial.natDegree_pow_le
      _ ≤ j * 1 := Nat.mul_le_mul_left j hlin1
      _ = j := mul_one j
  have h2 : ((Polynomial.C c * Polynomial.X + Polynomial.C d_m) ^ (d - 1 - j)).natDegree ≤ d - 1 - j := by
    calc ((Polynomial.C c * Polynomial.X + Polynomial.C d_m) ^ (d - 1 - j)).natDegree
        ≤ (d - 1 - j) * (Polynomial.C c * Polynomial.X + Polynomial.C d_m).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (d - 1 - j) * 1 := Nat.mul_le_mul_left (d - 1 - j) hlin2
      _ = d - 1 - j := mul_one _
  calc (Polynomial.C (f.coeff j) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j *
        (Polynomial.C c * Polynomial.X + Polynomial.C d_m) ^ (d - 1 - j)).natDegree
      ≤ (Polynomial.C (f.coeff j) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j).natDegree +
        ((Polynomial.C c * Polynomial.X + Polynomial.C d_m) ^ (d - 1 - j)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ j + (d - 1 - j) := Nat.add_le_add h1 h2
    _ = d - 1 := by omega

lemma homogMobius_eval_of_ne_zero {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (a b c d_m t : K) (ht : c * t + d_m ≠ 0)
    (f : Polynomial K) (hf : f = 0 ∨ f.natDegree < d) :
    (homogMobius d a b c d_m f).eval t =
      (c * t + d_m) ^ (d - 1) * f.eval ((a * t + b) / (c * t + d_m)) := by
  unfold homogMobius
  change Polynomial.evalRingHom t _ = _; rw [map_sum]; simp only [Polynomial.coe_evalRingHom]
  have heval_f : f.eval ((a * t + b) / (c * t + d_m)) =
      ∑ j ∈ Finset.range d, f.coeff j * ((a * t + b) / (c * t + d_m)) ^ j := by
    rcases hf with rfl | hdeg
    · simp
    · exact Polynomial.eval_eq_sum_range' hdeg _
  rw [heval_f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j < d := Finset.mem_range.mp hj
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [div_pow]
  have hpow : (c * t + d_m) ^ (d - 1) = (c * t + d_m) ^ j * (c * t + d_m) ^ (d - 1 - j) := by
    rw [← pow_add, show j + (d - 1 - j) = d - 1 by omega]
  rw [hpow]
  have hne : (c * t + d_m) ^ j ≠ 0 := pow_ne_zero j ht
  calc f.coeff j * (a * t + b) ^ j * (c * t + d_m) ^ (d - 1 - j)
      = (c * t + d_m) ^ (d - 1 - j) * (f.coeff j * (((a * t + b) ^ j / (c * t + d_m) ^ j) * (c * t + d_m) ^ j)) := by
          rw [div_mul_cancel₀ _ hne]; ring
    _ = (c * t + d_m) ^ j * (c * t + d_m) ^ (d - 1 - j) * (f.coeff j * ((a * t + b) ^ j / (c * t + d_m) ^ j)) := by ring

lemma homogMobius_eval_of_eq_zero {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (a b c d_m t : K) (ht : c * t + d_m = 0) (f : Polynomial K) :
    (homogMobius d a b c d_m f).eval t = f.coeff (d - 1) * (a * t + b) ^ (d - 1) := by
  unfold homogMobius
  change Polynomial.evalRingHom t _ = _; rw [map_sum]; simp only [Polynomial.coe_evalRingHom]; rw [Finset.sum_eq_single (d - 1)]
  · simp
  · intro j hj hne
    have hjd : j < d := Finset.mem_range.mp hj
    have hpos : 0 < d - 1 - j := by omega
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, ht, zero_pow (Nat.ne_of_gt hpos), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **Exact Vanishing Criterion on a Second GRS Chart**. -/
lemma chart_vanishing_iff {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {U : Submodule K (ι → K)} {d : ℕ} (hd3 : 3 ≤ d)
    (I₁ I₂ : Finset ι) (w₁ α₁ : I₁ → K) (w₂ α₂ : I₂ → K)
    (hinter : 2 * d - 1 ≤ (I₁ ∩ I₂).card)
    (hα₂_inj : Function.Injective α₂)
    (hw₁_nz : ∀ x : I₁, w₁ x ≠ 0) (hw₂_nz : ∀ x : I₂, w₂ x ≠ 0)
    (hGRS₁ : U.map (restrictLM (Subtype.val : I₁ → ι)) = grsSpace d w₁ α₁)
    (hGRS₂ : U.map (restrictLM (Subtype.val : I₂ → ι)) = grsSpace d w₂ α₂)
    (a b c d_m : K) (hdet : a * d_m - b * c ≠ 0)
    (halign : ∀ x (hx1 : x ∈ I₁) (hx2 : x ∈ I₂),
      c * α₂ ⟨x, hx2⟩ + d_m ≠ 0 ∧
      α₁ ⟨x, hx1⟩ = (a * α₂ ⟨x, hx2⟩ + b) / (c * α₂ ⟨x, hx2⟩ + d_m))
    (cf : ι → K) (hcfU : cf ∈ U) (f : Polynomial K) (hf : f = 0 ∨ f.natDegree < d)
    (hcf₁ : ∀ x : I₁, cf x.1 = w₁ x * f.eval (α₁ x))
    (z : I₂) :
    (c * α₂ z + d_m ≠ 0 → (cf z.1 = 0 ↔ f.eval ((a * α₂ z + b) / (c * α₂ z + d_m)) = 0)) ∧
    (c * α₂ z + d_m = 0 → (cf z.1 = 0 ↔ f.coeff (d - 1) = 0)) := by
  have hex_poly : ∀ (q : Polynomial K), (q = 0 ∨ q.natDegree < d) →
      ∃ u ∈ U, (∀ x : I₁, u x.1 = w₁ x * q.eval (α₁ x)) := by
    intro q hq
    have hmem : (fun x : I₁ => w₁ x * q.eval (α₁ x)) ∈ grsSpace d w₁ α₁ :=
      (mem_grsSpace_iff d w₁ α₁ _).mpr ⟨q, hq, fun _ => rfl⟩
    rw [← hGRS₁] at hmem
    obtain ⟨u, huU, hu_eq⟩ := hmem
    exact ⟨u, huU, fun x => congr_fun hu_eq x⟩
  have hget_g : ∀ u ∈ U, ∃ g : Polynomial K, (g = 0 ∨ g.natDegree < d) ∧
      ∀ x : I₂, u x.1 = w₂ x * g.eval (α₂ x) := by
    intro u huU
    have hmem : restrictLM (Subtype.val : I₂ → ι) u ∈ grsSpace d w₂ α₂ := by
      rw [← hGRS₂]; exact ⟨u, huU, rfl⟩
    exact (mem_grsSpace_iff d w₂ α₂ _).mp hmem
  obtain ⟨c₁, hc₁U, hc₁⟩ := hex_poly 1 (Or.inr (by simp; omega))
  obtain ⟨c_top, hctU, hct⟩ := hex_poly (Polynomial.X ^ (d - 1)) (Or.inr (by simp; omega))
  obtain ⟨g₁, hg₁_deg, hg₁⟩ := hget_g c₁ hc₁U
  obtain ⟨g_top, hgt_deg, hgt⟩ := hget_g c_top hctU
  obtain ⟨g, hg_deg, hg⟩ := hget_g cf hcfU
  let S_int : Finset I₂ := I₂.attach.filter (fun x => x.1 ∈ I₁)
  have hSint_card : S_int.card = (I₁ ∩ I₂).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx; exact Finset.mem_inter.mpr ⟨hx.2, x.2⟩
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      exact ⟨⟨x, hx2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx1⟩, rfl⟩
  let T₂ : Finset K := S_int.image α₂
  have hT₂_card : 2 * d - 1 ≤ T₂.card := by
    rw [Finset.card_image_of_injective _ hα₂_inj, hSint_card]; exact hinter
  let L₁ : Polynomial K := Polynomial.C c * Polynomial.X + Polynomial.C d_m
  let L₂ : Polynomial K := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hL₁_deg : L₁.natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  have hL₂_deg : L₂.natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  have hpoly_rel : g_top * L₁ ^ (d - 1) = g₁ * L₂ ^ (d - 1) := by
    apply sub_eq_zero.mp
    apply poly_eq_zero_of_eval_zero_on_set T₂
    · have hd1 : (g_top * L₁ ^ (d - 1)).natDegree ≤ 2 * d - 2 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hgt' : g_top.natDegree ≤ d - 1 := by rcases hgt_deg with rfl | h <;> [simp; omega]
        have hpow : (L₁ ^ (d - 1)).natDegree ≤ d - 1 := by
          refine le_trans Polynomial.natDegree_pow_le ?_; have := Nat.mul_le_mul_left (d - 1) hL₁_deg; omega
        omega
      have hd2 : (g₁ * L₂ ^ (d - 1)).natDegree ≤ 2 * d - 2 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hg1' : g₁.natDegree ≤ d - 1 := by rcases hg₁_deg with rfl | h <;> [simp; omega]
        have hpow : (L₂ ^ (d - 1)).natDegree ≤ d - 1 := by
          refine le_trans Polynomial.natDegree_pow_le ?_; have := Nat.mul_le_mul_left (d - 1) hL₂_deg; omega
        omega
      have := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hd1 hd2); omega
    · intro t ht
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ht
      have hx1 : x.1 ∈ I₁ := (Finset.mem_filter.mp hxS).2
      obtain ⟨hden, hmob⟩ := halign x.1 hx1 x.2
      have h1 : w₂ x * g₁.eval (α₂ x) = w₁ ⟨x.1, hx1⟩ := by
        have := hc₁ ⟨x.1, hx1⟩; simp at this; rw [← hg₁ x, this]
      have h2 : w₂ x * g_top.eval (α₂ x) = w₁ ⟨x.1, hx1⟩ * (α₁ ⟨x.1, hx1⟩) ^ (d - 1) := by
        have := hct ⟨x.1, hx1⟩; simp at this; rw [← hgt x, this]
      have hw2 := hw₂_nz x
      have h3 : g_top.eval (α₂ x) = g₁.eval (α₂ x) * ((a * α₂ x + b) / (c * α₂ x + d_m)) ^ (d - 1) := by
        apply mul_left_cancel₀ hw2
        rw [h2, hmob, ← h1]; ring
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        L₁, L₂, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      rw [h3, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hden)]
      ring
  have hcop : IsCoprime L₁ L₂ := by
    refine ⟨Polynomial.C (a / (a * d_m - b * c)), Polynomial.C (-c / (a * d_m - b * c)), ?_⟩
    dsimp only [L₁, L₂]
    have h1 : Polynomial.C (a / (a * d_m - b * c)) * (Polynomial.C c * Polynomial.X + Polynomial.C d_m) +
        Polynomial.C (-c / (a * d_m - b * c)) * (Polynomial.C a * Polynomial.X + Polynomial.C b) =
        Polynomial.C ((a / (a * d_m - b * c)) * c + (-c / (a * d_m - b * c)) * a) * Polynomial.X +
        Polynomial.C ((a / (a * d_m - b * c)) * d_m + (-c / (a * d_m - b * c)) * b) := by
      simp only [map_add, map_mul]; ring
    rw [h1]
    have hcX : (a / (a * d_m - b * c)) * c + (-c / (a * d_m - b * c)) * a = 0 := by
      field_simp [hdet]; ring
    have hc0 : (a / (a * d_m - b * c)) * d_m + (-c / (a * d_m - b * c)) * b = 1 := by
      field_simp [hdet]; ring
    rw [hcX, hc0, map_zero, zero_mul, zero_add, map_one]
  have hcop_pow : IsCoprime (L₁ ^ (d - 1)) (L₂ ^ (d - 1)) := (hcop.pow_left).pow_right
  have hg₁_ne : g₁ ≠ 0 := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < T₂.card by omega)
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ht
    have hx1 : x.1 ∈ I₁ := (Finset.mem_filter.mp hxS).2
    intro h0
    have h1 := hc₁ ⟨x.1, hx1⟩; simp at h1
    rw [hg₁ x, h0, Polynomial.eval_zero, mul_zero] at h1
    exact hw₁_nz ⟨x.1, hx1⟩ h1.symm
  have hex_lam : ∃ lam : K, lam ≠ 0 ∧ g₁ = Polynomial.C lam * L₁ ^ (d - 1) := by
    by_cases hc0 : c = 0
    · have ha_ne : a ≠ 0 := fun h0 => hdet (by simp [hc0, h0])
      have hdvd : L₂ ^ (d - 1) ∣ g_top :=
        hcop_pow.symm.dvd_of_dvd_mul_right ⟨g₁, by linear_combination hpoly_rel⟩
      obtain ⟨q, hq⟩ := hdvd
      have hL2_deg_eq : (L₂ ^ (d - 1)).natDegree = d - 1 := by
        rw [Polynomial.natDegree_pow]
        have h1 : L₂.natDegree = 1 := by
          dsimp only [L₂]; rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ ha_ne]
        rw [h1, mul_one]
      have hL2_ne : L₂ ^ (d - 1) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hL2_deg_eq; omega
      have hgt_ne : g_top ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hpoly_rel
        rcases mul_eq_zero.mp hpoly_rel.symm with h | h
        · exact hg₁_ne h
        · exact hL2_ne h
      have hq_ne : q ≠ 0 := fun h0 => hgt_ne (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree = 0 := by
        have hsum : g_top.natDegree = (L₂ ^ (d - 1)).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hL2_ne hq_ne]
        have hgt' : g_top.natDegree ≤ d - 1 := by rcases hgt_deg with rfl | h <;> [simp; omega]
        omega
      have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      rw [hq, hq_C] at hpoly_rel
      have hmul_eq : g₁ * L₂ ^ (d - 1) = (Polynomial.C (q.coeff 0) * L₁ ^ (d - 1)) * L₂ ^ (d - 1) := by
        rw [← hpoly_rel]; ring
      have hg1_eq : g₁ = Polynomial.C (q.coeff 0) * L₁ ^ (d - 1) := mul_right_cancel₀ hL2_ne hmul_eq
      have hlam_ne : q.coeff 0 ≠ 0 := fun h0 => hg₁_ne (by rw [hg1_eq, h0, map_zero, zero_mul])
      exact ⟨q.coeff 0, hlam_ne, hg1_eq⟩
    · have hdvd : L₁ ^ (d - 1) ∣ g₁ :=
        hcop_pow.dvd_of_dvd_mul_right ⟨g_top, by linear_combination -hpoly_rel⟩
      obtain ⟨q, hq⟩ := hdvd
      have hL1_deg_eq : (L₁ ^ (d - 1)).natDegree = d - 1 := by
        rw [Polynomial.natDegree_pow]
        have h1 : L₁.natDegree = 1 := by
          dsimp only [L₁]; rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hc0]
        rw [h1, mul_one]
      have hL1_ne : L₁ ^ (d - 1) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hL1_deg_eq; omega
      have hq_ne : q ≠ 0 := fun h0 => hg₁_ne (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree = 0 := by
        have hsum : g₁.natDegree = (L₁ ^ (d - 1)).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hL1_ne hq_ne]
        have hg1' : g₁.natDegree ≤ d - 1 := by rcases hg₁_deg with rfl | h <;> [simp; omega]
        omega
      have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      have hlam_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
      exact ⟨q.coeff 0, hlam_ne, by rw [hq, mul_comm, ← hq_C]⟩
  obtain ⟨lam, hlam_ne, hg1_eq⟩ := hex_lam
  have hg_eq : g = Polynomial.C lam * homogMobius d a b c d_m f := by
    apply sub_eq_zero.mp
    apply poly_eq_zero_of_eval_zero_on_set T₂
    · have hd1 : g.natDegree ≤ d - 1 := by rcases hg_deg with rfl | h <;> [simp; omega]
      have hd2 : (Polynomial.C lam * homogMobius d a b c d_m f).natDegree ≤ d - 1 :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) (homogMobius_natDegree_le d a b c d_m f)
      have := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hd1 hd2); omega
    · intro t ht
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ht
      have hx1 : x.1 ∈ I₁ := (Finset.mem_filter.mp hxS).2
      obtain ⟨hden, hmob⟩ := halign x.1 hx1 x.2
      have h1 : w₂ x * g₁.eval (α₂ x) = w₁ ⟨x.1, hx1⟩ := by
        have := hc₁ ⟨x.1, hx1⟩; simp at this; rw [← hg₁ x, this]
      have h2 : w₂ x * g.eval (α₂ x) = w₁ ⟨x.1, hx1⟩ * f.eval (α₁ ⟨x.1, hx1⟩) := by
        rw [← hg x, hcf₁ ⟨x.1, hx1⟩]
      have h3 : g.eval (α₂ x) = g₁.eval (α₂ x) * f.eval ((a * α₂ x + b) / (c * α₂ x + d_m)) := by
        apply mul_left_cancel₀ (hw₂_nz x)
        rw [h2, hmob, ← h1]; ring
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        homogMobius_eval_of_ne_zero (by omega) a b c d_m (α₂ x) hden f hf, h3, hg1_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, L₁,
        Polynomial.eval_add, Polynomial.eval_X]
      ring
  have hcfz : cf z.1 = w₂ z * (lam * (homogMobius d a b c d_m f).eval (α₂ z)) := by
    rw [hg z, hg_eq, Polynomial.eval_mul, Polynomial.eval_C]
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · rw [hcfz, homogMobius_eval_of_ne_zero (by omega) a b c d_m (α₂ z) hne f hf]
    have hpref : w₂ z * (lam * (c * α₂ z + d_m) ^ (d - 1)) ≠ 0 :=
      mul_ne_zero (hw₂_nz z) (mul_ne_zero hlam_ne (pow_ne_zero _ hne))
    constructor
    · intro h0
      have h0' : (w₂ z * (lam * (c * α₂ z + d_m) ^ (d - 1))) *
          f.eval ((a * α₂ z + b) / (c * α₂ z + d_m)) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h0').resolve_left hpref
    · intro h0; rw [h0, mul_zero, mul_zero, mul_zero]
  · rw [hcfz, homogMobius_eval_of_eq_zero (by omega) a b c d_m (α₂ z) heq f]
    have hnum_ne : a * α₂ z + b ≠ 0 := by
      intro h0
      have hdet0 : a * d_m - b * c = 0 := by
        calc a * d_m - b * c = a * (c * α₂ z + d_m) - c * (a * α₂ z + b) := by ring
          _ = 0 := by rw [heq, h0]; ring
      exact hdet hdet0
    have hpref : w₂ z * (lam * (a * α₂ z + b) ^ (d - 1)) ≠ 0 :=
      mul_ne_zero (hw₂_nz z) (mul_ne_zero hlam_ne (pow_ne_zero _ hnum_ne))
    constructor
    · intro h0
      have h0' : (w₂ z * (lam * (a * α₂ z + b) ^ (d - 1))) * f.coeff (d - 1) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp h0').resolve_left hpref
    · intro h0; rw [h0, zero_mul, mul_zero, mul_zero]

/-- **Two-Chart Covering Construction for `d`-Dimensional MDS Codes (`3 ≤ d`, `3*d - 1 ≤ |ι|`)**:
Given a base chart `I₁ = {a | a ∉ S₁ ∧ u₁ a ≠ 0}` from a `(d-2)`-subset `S₁` and `u₁ ∈ U \ {0}`
vanishing on `S₁`, for **any** uncovered coordinate `z₀ ∉ I₁`, there exists a second `(d-2)`-subset
`S₂` and linearly independent `u₂, v₂ ∈ U` vanishing on `S₂` such that `z₀ ∈ I₂` and
`2 * d - 1 ≤ (I₁ ∩ I₂).card`. -/
lemma exists_covering_chart_of_mds {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (U : Submodule K (ι → K)) {d : ℕ} (hd3 : 3 ≤ d)
    (hU_dim : Module.finrank K U = d) (hmds : IsMDS U)
    (hN : 3 * d - 1 ≤ Fintype.card ι)
    (S₁ : Finset ι) (hS₁ : S₁.card = d - 2)
    (u₁ : ι → K) (hu₁U : u₁ ∈ U) (hu₁_ne : u₁ ≠ 0) (hu₁S : ∀ a ∈ S₁, u₁ a = 0)
    (z₀ : ι) (hz₀ : z₀ ∉ Finset.univ.filter (fun a : ι => a ∉ S₁ ∧ u₁ a ≠ 0)) :
    ∃ (S₂ : Finset ι) (u₂ v₂ : ι → K),
      S₂.card = d - 2 ∧ u₂ ∈ U ∧ v₂ ∈ U ∧
      (∀ a ∈ S₂, u₂ a = 0) ∧ (∀ a ∈ S₂, v₂ a = 0) ∧
      (∀ c₁ c₂ : K, c₁ • u₂ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0) ∧
      z₀ ∈ Finset.univ.filter (fun a : ι => a ∉ S₂ ∧ u₂ a ≠ 0) ∧
      2 * d - 1 ≤ (Finset.univ.filter (fun a : ι => a ∉ S₁ ∧ u₁ a ≠ 0) ∩
        Finset.univ.filter (fun a : ι => a ∉ S₂ ∧ u₂ a ≠ 0)).card := by
  let I₁ : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S₁ ∧ u₁ a ≠ 0)
  let Z₁ : Finset ι := Finset.univ.filter (fun a : ι => u₁ a = 0)
  have hS₁_sub : S₁ ⊆ Z₁ := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁S a ha⟩
  have hZ₁_le : Z₁.card ≤ d - 1 := by
    have := hmds u₁ hu₁U hu₁_ne; rw [hU_dim] at this; exact this
  have hZ₁_ge : d - 2 ≤ Z₁.card := hS₁ ▸ Finset.card_le_card hS₁_sub
  have hz₀_Z₁ : z₀ ∈ Z₁ := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    have hnotS : z₀ ∉ S₁ := fun hS => hne (hu₁S z₀ hS)
    exact hz₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotS, hne⟩)
  have hI₁_eq : I₁ = Finset.univ \ Z₁ := by
    ext a; simp only [I₁, Z₁, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hne⟩ => hne, fun hne => ⟨fun hS => hne (hu₁S a hS), hne⟩⟩
  have hex_S₂ : ∃ S₂ : Finset ι, S₂.card = d - 2 ∧ z₀ ∉ S₂ ∧ (Z₁ ∪ S₂).card ≤ d - 1 := by
    by_cases hfull : Z₁.card = d - 1
    · refine ⟨Z₁.erase z₀, ?_, Finset.notMem_erase _ _, ?_⟩
      · rw [Finset.card_erase_of_mem hz₀_Z₁, hfull]; omega
      · have hsub : Z₁ ∪ Z₁.erase z₀ = Z₁ := Finset.union_eq_left.mpr (Finset.erase_subset _ _)
        rw [hsub]; exact hZ₁_le
    · have hZ₁_eq : Z₁.card = d - 2 := by omega
      have hI₁_pos : 0 < I₁.card := by
        rw [hI₁_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hI₁_pos
      have hw₀_notZ : w₀ ∉ Z₁ := by rw [hI₁_eq, Finset.mem_sdiff] at hw₀; exact hw₀.2
      have hw₀_ne : w₀ ≠ z₀ := fun h => hw₀_notZ (h ▸ hz₀_Z₁)
      refine ⟨insert w₀ (Z₁.erase z₀), ?_, ?_, ?_⟩
      · have hnot : w₀ ∉ Z₁.erase z₀ := fun h => hw₀_notZ (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hz₀_Z₁, hZ₁_eq]; omega
      · simp [hw₀_ne.symm]
      · have hsub : Z₁ ∪ insert w₀ (Z₁.erase z₀) ⊆ insert w₀ Z₁ := by
          intro a ha
          rcases Finset.mem_union.mp ha with h1 | h2
          · exact Finset.mem_insert_of_mem h1
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h3)
        calc (Z₁ ∪ insert w₀ (Z₁.erase z₀)).card
            ≤ (insert w₀ Z₁).card := Finset.card_le_card hsub
          _ = Z₁.card + 1 := Finset.card_insert_of_notMem hw₀_notZ
          _ = d - 1 := by omega
  obtain ⟨S₂, hS₂_card, hz₀_notS₂, hZS_le⟩ := hex_S₂
  let resS₂ := (restrictLM (K := K) (Subtype.val : S₂ → ι)).domRestrict U
  have hsurj : Function.Surjective resS₂ := by
    have htop := isMDS_restrict_eq_top_of_card_le hmds (E := S₂) (by omega)
    intro g
    have hg : g ∈ U.map (restrictLM (Subtype.val : S₂ → ι)) := by rw [htop]; trivial
    rcases hg with ⟨x, hxU, hx⟩
    exact ⟨⟨x, hxU⟩, hx⟩
  have hker_dim : Module.finrank K (LinearMap.ker resS₂) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker resS₂
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hS₂_card, hU_dim] at hrk
    omega
  let K_sub : Submodule K (ι → K) := (LinearMap.ker resS₂).map U.subtype
  have hK_dim : Module.finrank K K_sub = 2 := by
    rw [(Submodule.equivMapOfInjective U.subtype Subtype.val_injective (LinearMap.ker resS₂)).finrank_eq.symm]
    exact hker_dim
  let b := (Module.finBasis K K_sub).reindex (finCongr hK_dim)
  let u₀ : ι → K := (b ⟨0, by omega⟩).1
  let v₀ : ι → K := (b ⟨1, by omega⟩).1
  rcases (b ⟨0, by omega⟩).2 with ⟨⟨u', hu'U⟩, hu'ker, hu_eq⟩
  rcases (b ⟨1, by omega⟩).2 with ⟨⟨v', hv'U⟩, hv'ker, hv_eq⟩
  dsimp only [Submodule.coe_subtype] at hu_eq hv_eq
  have hu₀U : u₀ ∈ U := by change (b ⟨0, by omega⟩).1 ∈ U; rw [← hu_eq]; exact hu'U
  have hv₀U : v₀ ∈ U := by change (b ⟨1, by omega⟩).1 ∈ U; rw [← hv_eq]; exact hv'U
  have hu₀S : ∀ a ∈ S₂, u₀ a = 0 := fun a ha => by
    change (b ⟨0, by omega⟩).1 a = 0; rw [← hu_eq]; exact congr_fun (LinearMap.mem_ker.mp hu'ker) ⟨a, ha⟩
  have hv₀S : ∀ a ∈ S₂, v₀ a = 0 := fun a ha => by
    change (b ⟨1, by omega⟩).1 a = 0; rw [← hv_eq]; exact congr_fun (LinearMap.mem_ker.mp hv'ker) ⟨a, ha⟩
  have hli₀ : ∀ c₁ c₂ : K, c₁ • u₀ + c₂ • v₀ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hlin
    let coeffs : Fin 2 → K := ![c₁, c₂]
    have hsum : ∑ i : Fin 2, coeffs i • b i = 0 := by
      apply Subtype.ext; rw [Fin.sum_univ_two]; simpa [coeffs, u₀, v₀] using hlin
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent coeffs hsum
    exact ⟨by simpa [coeffs] using h0 ⟨0, by omega⟩, by simpa [coeffs] using h0 ⟨1, by omega⟩⟩
  -- At least one of `u₀ z₀`, `v₀ z₀` is nonzero (else both vanish on `insert z₀ S₂`, contradicting MDS).
  have hne_z₀ : u₀ z₀ ≠ 0 ∨ v₀ z₀ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have h1 : ∀ a ∈ insert z₀ S₂, u₀ a = 0 := fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | hS
      · exact hboth.1
      · exact hu₀S a hS
    have h2 : ∀ a ∈ insert z₀ S₂, v₀ a = 0 := fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | hS
      · exact hboth.2
      · exact hv₀S a hS
    -- Pick a nonzero linear combination vanishing at an extra point `a₀ ∉ insert z₀ S₂`?
    -- Simpler: `res_{insert z₀ S₂}` has kernel containing both `u₀` and `v₀`, so `dim ker ≥ 2`,
    -- contradicting `dim range = d - 1` (MDS)!
    let E := insert z₀ S₂
    have hE_card : E.card = d - 1 := by rw [Finset.card_insert_of_notMem hz₀_notS₂, hS₂_card]; omega
    let resE := (restrictLM (K := K) (Subtype.val : E → ι)).domRestrict U
    have htopE := isMDS_restrict_eq_top_of_card_le hmds (E := E) (by omega)
    have hsurjE : Function.Surjective resE := fun g => by
      have hg : g ∈ U.map (restrictLM (Subtype.val : E → ι)) := by rw [htopE]; trivial
      rcases hg with ⟨x, hxU, hx⟩; exact ⟨⟨x, hxU⟩, hx⟩
    have hkerE_dim : Module.finrank K (LinearMap.ker resE) = 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker resE
      rw [LinearMap.range_eq_top.mpr hsurjE, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hE_card, hU_dim] at hrk
      omega
    have hsubK : K_sub ≤ (LinearMap.ker resE).map U.subtype := by
      intro x hx
      -- Express `x` in basis `b` of `K_sub`: `x = c₁ • u₀ + c₂ • v₀`.
      have hsp : (⟨x, hx⟩ : K_sub) = ∑ i : Fin 2, (b.repr ⟨x, hx⟩ i) • b i :=
        (b.sum_repr ⟨x, hx⟩).symm
      have hx_eq : x = (b.repr ⟨x, hx⟩ 0) • u₀ + (b.repr ⟨x, hx⟩ 1) • v₀ := by
        have := congrArg Subtype.val hsp
        rw [Fin.sum_univ_two] at this
        simpa [u₀, v₀] using this
      refine ⟨⟨x, ?_⟩, ?_, rfl⟩
      · rw [hx_eq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu₀U) (Submodule.smul_mem _ _ hv₀U)
      · change resE ⟨x, _⟩ = 0; ext ⟨a, ha⟩
        change x a = 0
        rw [hx_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h1 a ha, h2 a ha, smul_zero, smul_zero, add_zero]
    have hdim_le := Submodule.finrank_mono hsubK
    rw [hK_dim, (Submodule.equivMapOfInjective U.subtype Subtype.val_injective (LinearMap.ker resE)).finrank_eq.symm,
      hkerE_dim] at hdim_le
    omega
  -- Choose `(u₂, v₂)` as `(u₀, v₀)` or `(v₀, u₀)` so that `u₂ z₀ ≠ 0`.
  have hfinish : ∀ (u₂ v₂ : ι → K), u₂ ∈ U → v₂ ∈ U →
      (∀ a ∈ S₂, u₂ a = 0) → (∀ a ∈ S₂, v₂ a = 0) →
      (∀ c₁ c₂ : K, c₁ • u₂ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0) →
      u₂ z₀ ≠ 0 →
      ∃ (S₂' : Finset ι) (u₂' v₂' : ι → K),
        S₂'.card = d - 2 ∧ u₂' ∈ U ∧ v₂' ∈ U ∧
        (∀ a ∈ S₂', u₂' a = 0) ∧ (∀ a ∈ S₂', v₂' a = 0) ∧
        (∀ c₁ c₂ : K, c₁ • u₂' + c₂ • v₂' = 0 → c₁ = 0 ∧ c₂ = 0) ∧
        z₀ ∈ Finset.univ.filter (fun a : ι => a ∉ S₂' ∧ u₂' a ≠ 0) ∧
        2 * d - 1 ≤ (Finset.univ.filter (fun a : ι => a ∉ S₁ ∧ u₁ a ≠ 0) ∩
          Finset.univ.filter (fun a : ι => a ∉ S₂' ∧ u₂' a ≠ 0)).card := by
    intro u₂ v₂ hu₂U hv₂U hu₂S hv₂S hli₂ hu₂z₀
    refine ⟨S₂, u₂, v₂, hS₂_card, hu₂U, hv₂U, hu₂S, hv₂S, hli₂,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀_notS₂, hu₂z₀⟩, ?_⟩
    let Z₂ : Finset ι := Finset.univ.filter (fun a : ι => u₂ a = 0)
    have hS₂_sub : S₂ ⊆ Z₂ := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂S a ha⟩
    have hu₂_ne : u₂ ≠ 0 := fun h0 => hu₂z₀ (congr_fun h0 z₀)
    have hZ₂_le : Z₂.card ≤ d - 1 := by
      have := hmds u₂ hu₂U hu₂_ne; rw [hU_dim] at this; exact this
    have hZ₂_diff : (Z₂ \ S₂).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hS₂_sub, hS₂_card]; omega
    have hunion_sub : Z₁ ∪ Z₂ ⊆ (Z₁ ∪ S₂) ∪ (Z₂ \ S₂) := by
      intro a ha
      rcases Finset.mem_union.mp ha with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases hS : a ∈ S₂
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hS)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, hS⟩)
    have hunion_le : (Z₁ ∪ Z₂).card ≤ d := by
      calc (Z₁ ∪ Z₂).card ≤ ((Z₁ ∪ S₂) ∪ (Z₂ \ S₂)).card := Finset.card_le_card hunion_sub
        _ ≤ (Z₁ ∪ S₂).card + (Z₂ \ S₂).card := Finset.card_union_le _ _
        _ ≤ (d - 1) + 1 := Nat.add_le_add hZS_le hZ₂_diff
        _ = d := by omega
    have hinter_eq : Finset.univ.filter (fun a : ι => a ∉ S₁ ∧ u₁ a ≠ 0) ∩
        Finset.univ.filter (fun a : ι => a ∉ S₂ ∧ u₂ a ≠ 0) = Finset.univ \ (Z₁ ∪ Z₂) := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_univ, true_and, Z₁, Z₂, not_or]
      constructor
      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun hS => h1 (hu₁S a hS), h1⟩, ⟨fun hS => h2 (hu₂S a hS), h2⟩⟩
    rw [hinter_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  rcases hne_z₀ with hu | hv
  · exact hfinish u₀ v₀ hu₀U hv₀U hu₀S hv₀S hli₀ hu
  · exact hfinish v₀ u₀ hv₀U hu₀U hv₀S hu₀S
      (fun c₁ c₂ h => (hli₀ c₂ c₁ (by rwa [add_comm])).symm) hv


/-! ### Part 4: Sharp Global Frobenius-GCD Length Bound `|ι| ≤ p^(g(k)) + 1` -/

/-- Helper: extract pairwise critical Schur product bounds from a multicode critical bound. -/
lemma pair_crit_of_multicode_crit {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] {s : ℕ} (hs : 2 ≤ s)
    (C : Fin s → Submodule K (ι → K)) {d : ℕ} (hd : 2 ≤ d)
    (hdim : ∀ t : Fin s, Module.finrank K (C t) = d)
    (hmds : ∀ t : Fin s, IsMDS (C t))
    (hNs : 2 + s * (d - 1) ≤ Fintype.card ι)
    (hcrit : Module.finrank K (listHadamardProd (List.ofFn C)) ≤ 1 + s * (d - 1))
    (i₀ j : Fin s) (hjne : j ≠ i₀) :
    Module.finrank K (hadamardProd (C i₀) (C j)) ≤ 2 * d - 1 := by
  let R : Finset (Fin s) := (Finset.univ.erase i₀).erase j
  let L_rest : List (Submodule K (ι → K)) := R.toList.map C
  have hperm_idx : (Finset.univ : Finset (Fin s)).toList.Perm (R.toList ++ [i₀, j]) := by
    have h1 : (Finset.univ : Finset (Fin s)) = insert i₀ (insert j R) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, R, Finset.mem_erase, and_true, true_iff]
      by_cases hx1 : x = i₀
      · exact Or.inl hx1
      · by_cases hx2 : x = j
        · exact Or.inr (Or.inl hx2)
        · exact Or.inr (Or.inr ⟨hx2, hx1⟩)
    have hnotin1 : i₀ ∉ insert j R := by simp [R, hjne.symm]
    have hnotin2 : j ∉ R := by simp [R]
    rw [h1]
    exact (Finset.toList_insert hnotin1).trans
      (((Finset.toList_insert hnotin2).cons i₀).trans
        (List.perm_append_comm.symm.trans (List.Perm.append_left R.toList (List.Perm.refl [i₀, j]))))
  have hperm_ofFn : (List.ofFn C).Perm (L_rest ++ [C i₀, C j]) := by
    have hfin : (List.ofFn C).Perm ((Finset.univ : Finset (Fin s)).toList.map C) := by
      have h1 : (List.finRange s).Perm (Finset.univ : Finset (Fin s)).toList :=
        (List.perm_ext_iff_of_nodup (List.nodup_finRange s) (Finset.nodup_toList _)).mpr (fun _ => by simp)
      rw [List.ofFn_eq_map]; exact h1.map C
    exact hfin.trans (by simpa [L_rest] using hperm_idx.map C)
  have hprod_eq : listHadamardProd (List.ofFn C) =
      listHadamardProd (L_rest ++ [hadamardProd (C i₀) (C j)]) := by
    rw [listHadamardProd_perm hperm_ofFn]
    have hfold : ∀ (M : List (Submodule K (ι → K))) (A B : Submodule K (ι → K)),
        listHadamardProd (M ++ [A, B]) = listHadamardProd (M ++ [hadamardProd A B]) := by
      intro M A B
      induction M with
      | nil => rfl
      | cons X rest ih =>
        rw [List.cons_append, List.cons_append,
          listHadamardProd_cons_of_nonempty X _ (by simp),
          listHadamardProd_cons_of_nonempty X _ (by simp), ih]
    exact hfold L_rest (C i₀) (C j)
  have hfull_pair : HasFullSupport (hadamardProd (C i₀) (C j)) :=
    hasFullSupport_hadamardProd
      (isMDS_hasFullSupport (by rw [hdim]; omega) (hmds i₀))
      (isMDS_hasFullSupport (by rw [hdim]; omega) (hmds j))
  have hstep := mds_list_step_lower_bound L_rest (hadamardProd (C i₀) (C j))
    (fun X hX => by
      rcases List.mem_map.mp hX with ⟨idx, _, rfl⟩
      exact ⟨by rw [hdim]; omega, hmds idx⟩) hfull_pair
  rw [← hprod_eq] at hstep
  have hR_card : R.card = s - 2 := by
    have hj_in : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hsum_rest : (L_rest.map (fun X : Submodule K (ι → K) => Module.finrank K X - 1)).sum =
      (s - 2) * (d - 1) := by
    have h1 : (L_rest.map (fun X : Submodule K (ι → K) => Module.finrank K X - 1)).sum =
        ∑ r ∈ R, (Module.finrank K (C r) - 1) := by
      simp only [L_rest, List.map_map, Function.comp_def]
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList R, Multiset.map_coe, Multiset.sum_coe]
    rw [h1, Finset.sum_congr rfl (fun r _ => by rw [hdim r]), Finset.sum_const, smul_eq_mul, hR_card]
  rw [hsum_rest] at hstep
  have hmul_s : 2 * (d - 1) + (s - 2) * (d - 1) = s * (d - 1) := by
    rw [← add_mul, show 2 + (s - 2) = s by omega]
  by_contra hgt; push Not at hgt
  have hmin_ge : 2 + s * (d - 1) ≤ min (Fintype.card ι)
      (Module.finrank K (hadamardProd (C i₀) (C j)) + (s - 2) * (d - 1)) :=
    le_min hNs (by omega)
  omega

/-- **Sharp Multi-Code Frobenius-GCD Length Bound (`|ι| ≤ p^g + 1`, zero slack)**:
Over a finite field `K` of characteristic `p`, let `U ≤ (ι → K)` be a `d`-dimensional MDS code
(`3 ≤ d`, `3 * d - 1 ≤ |ι|`), and let `exps : Fin s → ℕ` (`2 ≤ s`) have minimum at `i₀` with
`g := ((List.ofFn exps).map (· - exps i₀)).foldr Nat.gcd 0 ≥ 1`.
If `2 + s * (d - 1) ≤ |ι|` and the iterated Frobenius-twisted Schur product hits the critical bound
  `finrank K (listHadamardProd (List.ofFn fun t => autTwist (frob (exps t)) U)) ≤ 1 + s * (d - 1)`,
then **`|ι| ≤ p ^ g + 1`** (eliminating both the `p^(r₂ - r₁)` gap and the `+ (d - 1)` puncturing slack!). -/
theorem multicode_frobenius_gcd_length_bound_sharp {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact (Nat.Prime p)] [CharP K p]
    {s : ℕ} (hs : 2 ≤ s) (exps : Fin s → ℕ)
    (i₀ : Fin s) (hmin_exp : ∀ t : Fin s, exps i₀ ≤ exps t)
    (U : Submodule K (ι → K)) {d : ℕ} (hd3 : 3 ≤ d)
    (hU_dim : Module.finrank K U = d) (hmds : IsMDS U)
    (hN1 : 3 * d - 1 ≤ Fintype.card ι)
    (hNs : 2 + s * (d - 1) ≤ Fintype.card ι)
    (hcrit : Module.finrank K (listHadamardProd (List.ofFn fun t : Fin s =>
      autTwist (finiteFieldFrobEquiv K p (exps t)) U)) ≤ 1 + s * (d - 1))
    (hg_pos : 1 ≤ ((List.ofFn exps).map (· - exps i₀)).foldr Nat.gcd 0) :
    Fintype.card ι ≤ p ^ (((List.ofFn exps).map (· - exps i₀)).foldr Nat.gcd 0) + 1 := by
  have hp : Nat.Prime p := Fact.out
  let C : Fin s → Submodule K (ι → K) := fun t => autTwist (finiteFieldFrobEquiv K p (exps t)) U
  have hC_dim : ∀ t : Fin s, Module.finrank K (C t) = d := fun t => by simp [C, finrank_autTwist, hU_dim]
  have hC_mds : ∀ t : Fin s, IsMDS (C t) := fun t => isMDS_autTwist _ hmds
  have hpair_crit : ∀ j : Fin s, j ≠ i₀ → Module.finrank K (hadamardProd (C i₀) (C j)) ≤ 2 * d - 1 :=
    fun j hj => pair_crit_of_multicode_crit hs C (by omega) hC_dim hC_mds hNs hcrit i₀ j hj
  have hex_other : ∃ j₀ : Fin s, j₀ ≠ i₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin s) = i₀
    · exact ⟨⟨1, by omega⟩, fun h => by have := h.trans h0.symm; simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_other with ⟨j₀, hj₀ne⟩
  have htwist : ∀ t : Fin s, C t = autTwist (finiteFieldFrobEquiv K p (exps t - exps i₀)) (C i₀) := by
    intro t
    have hadd : exps i₀ + (exps t - exps i₀) = exps t := Nat.add_sub_of_le (hmin_exp t)
    dsimp only [C]; rw [← hadd, autTwist_finiteFieldFrobEquiv_add]; rw [hadd]
  -- Chart extraction helper: from any `(S, u, v)` kernel of `C i₀`, extract GRS & Frobenius Möbius maps.
  have chart_data : ∀ (S : Finset ι) (u v : ι → K),
      S.card = d - 2 → u ∈ C i₀ → v ∈ C i₀ →
      (∀ a ∈ S, u a = 0) → (∀ a ∈ S, v a = 0) →
      (∀ c₁ c₂ : K, c₁ • u + c₂ • v = 0 → c₁ = 0 ∧ c₂ = 0) →
      let I : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S ∧ u a ≠ 0)
      let α : I → K := fun a => v a.1 / u a.1
      Fintype.card ι - (d - 1) ≤ I.card ∧ Function.Injective α ∧
      ∃ (w : Fin s → I → K),
        (∀ t : Fin s, (∀ x : I, w t x ≠ 0) ∧
          (C t).map (restrictLM (Subtype.val : I → ι)) = grsSpace d (w t) α) ∧
        (∀ t : Fin s, ∃ A B C₀ D : K, A * D - B * C₀ ≠ 0 ∧
          ∀ x : I, C₀ * α x + D ≠ 0 ∧
            (α x) ^ (p ^ (exps t - exps i₀)) = (A * α x + B) / (C₀ * α x + D)) := by
    intro S u v hS hu hv huS hvS hli
    let I : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S ∧ u a ≠ 0)
    let α : I → K := fun a => v a.1 / u a.1
    have hbase := asymmetric_mds_pair_fixed_alpha_grs (C i₀) (C j₀)
      (by rw [hC_dim]; omega) (by rw [hC_dim, hC_dim]) (hC_mds i₀) (hC_mds j₀)
      (by rw [hC_dim, hC_dim]; omega) (by rw [hC_dim, hC_dim]; have := hpair_crit j₀ hj₀ne; omega)
      S (by rw [hC_dim]; exact hS) u v hu hv huS hvS hli
    have hI_card : Fintype.card ι - (d - 1) ≤ I.card := by
      have := hbase.1; rw [hC_dim] at this; exact this
    have hα_inj : Function.Injective α := hbase.2.1
    have hall_w : ∀ t : Fin s, ∃ wt : I → K, (∀ x : I, wt x ≠ 0) ∧
        (C t).map (restrictLM (Subtype.val : I → ι)) = grsSpace d wt α := by
      intro t
      have hex_wt : ∃ wt : I → K, (C t).map (restrictLM (Subtype.val : I → ι)) = grsSpace d wt α := by
        by_cases ht : t = i₀
        · subst ht; obtain ⟨wt, _, _, hgrs⟩ := hbase.2.2.1
          rw [hC_dim] at hgrs; exact ⟨wt, hgrs⟩
        · have hpair := asymmetric_mds_pair_fixed_alpha_grs (C i₀) (C t)
            (by rw [hC_dim]; omega) (by rw [hC_dim, hC_dim]) (hC_mds i₀) (hC_mds t)
            (by rw [hC_dim, hC_dim]; omega) (by rw [hC_dim, hC_dim]; have := hpair_crit t ht; omega)
            S (by rw [hC_dim]; exact hS) u v hu hv huS hvS hli
          obtain ⟨wt, _, _, hgrs⟩ := hpair.2.2.2
          rw [hC_dim] at hgrs; exact ⟨wt, hgrs⟩
      obtain ⟨wt, hgrs⟩ := hex_wt
      have hnz : ∀ x : I, wt x ≠ 0 :=
        grs_restriction_multiplier_ne_zero (C t) d (by omega) (hC_dim t) (hC_mds t) (by omega) I wt α hgrs
      exact ⟨wt, hnz, hgrs⟩
    choose w hw_nz hw_grs using hall_w
    refine ⟨hI_card, hα_inj, w, fun t => ⟨hw_nz t, hw_grs t⟩, fun t => ?_⟩
    let τ := finiteFieldFrobEquiv K p (exps t - exps i₀)
    have hgrs_eq : grsSpace d (fun x => τ (w i₀ x)) (fun x => τ (α x)) = grsSpace d (w t) α := by
      calc grsSpace d (fun x => τ (w i₀ x)) (fun x => τ (α x))
          = autTwist τ (grsSpace d (w i₀) α) := (autTwist_grsSpace τ d (w i₀) α).symm
        _ = autTwist τ ((C i₀).map (restrictLM (Subtype.val : I → ι))) := by rw [← hw_grs i₀]
        _ = (autTwist τ (C i₀)).map (restrictLM (Subtype.val : I → ι)) :=
            (autTwist_map_restrictLM τ (C i₀) (Subtype.val : I → ι)).symm
        _ = (C t).map (restrictLM (Subtype.val : I → ι)) := by rw [← htwist t]
        _ = grsSpace d (w t) α := hw_grs t
    have hI_ge : 2 * (d - 1) + 1 ≤ (Finset.univ : Finset I).card := by
      rw [Finset.card_univ, Fintype.card_coe]; omega
    have hrep : ∀ j : ℕ, j ≤ d - 1 →
        ∃ f : Polynomial K, (f = 0 ∨ f.natDegree ≤ d - 1) ∧
          ∀ x ∈ (Finset.univ : Finset I), τ (w i₀ x) * (τ (α x)) ^ j = w t x * f.eval (α x) := by
      intro j hj
      have hmem : (fun x : I => τ (w i₀ x) * (τ (α x)) ^ j) ∈ grsSpace d (w t) α := by
        rw [← hgrs_eq]; exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
      obtain ⟨f, hf_deg, hfeq⟩ := (mem_grsSpace_iff d (w t) α _).mp hmem
      exact ⟨f, by rcases hf_deg with rfl | hlt <;> [exact Or.inl rfl; exact Or.inr (by omega)], fun x _ => hfeq x⟩
    obtain ⟨A, B, C₀, D, hdet, hmob⟩ :=
      grs_intersection_pgl2_alignment (Finset.univ : Finset I) (d - 1) (by omega) hI_ge
        (fun x => τ (w i₀ x)) (fun x => τ (α x)) (w t) α
        (fun x _ => (map_ne_zero_iff τ τ.injective).mpr (hw_nz i₀ x))
        (fun x _ => hw_nz t x)
        (fun x _ y _ h => hα_inj (τ.injective h))
        (fun x _ y _ h => hα_inj h) hrep
    refine ⟨A, B, C₀, D, hdet, fun x => ?_⟩
    obtain ⟨hden, heq⟩ := hmob x (Finset.mem_univ x)
    exact ⟨hden, by simpa [τ, finiteFieldFrobEquiv_apply] using heq⟩
  -- Step 1: Fix base chart `(S₁, u₁, v₁, I₁, α₁, w₁, M₁)`.
  obtain ⟨S₁, u₁, v₁, hS₁_card, hu₁, hv₁, hu₁S, hv₁S, hli₁⟩ :=
    exists_two_dim_mds_kernel (C i₀) (by rw [hC_dim]; omega) (hC_mds i₀) (by rw [hC_dim]; omega)
  rw [hC_dim] at hS₁_card
  have hu₁_ne : u₁ ≠ 0 := fun h0 => by
    have := (hli₁ 1 0 (by simp [h0])).1; exact one_ne_zero this
  let I₁ : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S₁ ∧ u₁ a ≠ 0)
  let α₁ : I₁ → K := fun a => v₁ a.1 / u₁ a.1
  obtain ⟨hI₁_card, hα₁_inj, w₁, hw₁, hM₁_ex⟩ := chart_data S₁ u₁ v₁ hS₁_card hu₁ hv₁ hu₁S hv₁S hli₁
  change Fintype.card ι - (d - 1) ≤ I₁.card at hI₁_card
  choose A₁ B₁ C₁ D₁ hM₁_det hM₁_eq using hM₁_ex
  -- Step 2: For every `z : ι`, construct `val z : Option K` with both the vanishing criterion and
  -- the Möbius-Frobenius consistency with `(A₁ t, B₁ t, C₁ t, D₁ t)`.
  have hex_val : ∀ z : ι, ∃ oz : Option K,
      (∀ hz : z ∈ I₁, oz = some (α₁ ⟨z, hz⟩)) ∧
      (∀ (cf : ι → K), cf ∈ C i₀ → ∀ (f : Polynomial K), (f = 0 ∨ f.natDegree < d) →
        (∀ x : I₁, cf x.1 = w₁ i₀ x * f.eval (α₁ x)) →
        match oz with
        | some β => (cf z = 0 ↔ f.eval β = 0)
        | none => (cf z = 0 ↔ f.coeff (d - 1) = 0)) ∧
      (∀ t : Fin s,
        match oz with
        | some β => C₁ t * β + D₁ t ≠ 0 ∧ β ^ (p ^ (exps t - exps i₀)) = (A₁ t * β + B₁ t) / (C₁ t * β + D₁ t)
        | none => C₁ t = 0) := by
    intro z
    by_cases hz1 : z ∈ I₁
    · refine ⟨some (α₁ ⟨z, hz1⟩), fun _ => rfl, ?_, fun t => hM₁_eq t ⟨z, hz1⟩⟩
      intro cf _ f _ hcf₁
      rw [hcf₁ ⟨z, hz1⟩]
      exact ⟨fun h0 => (mul_eq_zero.mp h0).resolve_left ((hw₁ i₀).1 ⟨z, hz1⟩), fun h0 => by rw [h0, mul_zero]⟩
    · -- Uncovered coordinate `z ∉ I₁`: build a covering chart `I₂` with `z ∈ I₂` and `|I₁ ∩ I₂| ≥ 2d - 1`.
      obtain ⟨S₂, u₂, v₂, hS₂_card, hu₂, hv₂, hu₂S, hv₂S, hli₂, hz2, hinter⟩ :=
        exists_covering_chart_of_mds (C i₀) hd3 (hC_dim i₀) (hC_mds i₀) hN1 S₁ hS₁_card u₁ hu₁ hu₁_ne hu₁S z hz1
      let I₂ : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S₂ ∧ u₂ a ≠ 0)
      let α₂ : I₂ → K := fun a => v₂ a.1 / u₂ a.1
      change 2 * d - 1 ≤ (I₁ ∩ I₂).card at hinter
      obtain ⟨_, hα₂_inj, w₂, hw₂, hM₂_ex⟩ := chart_data S₂ u₂ v₂ hS₂_card hu₂ hv₂ hu₂S hv₂S hli₂
      choose A₂ B₂ C₂ D₂ hM₂_det hM₂_eq using hM₂_ex
      -- Align `α₁` and `α₂` on `I₁ ∩ I₂` using `grs_intersection_pgl2_alignment`.
      let S_int : Finset I₂ := I₂.attach.filter (fun x => x.1 ∈ I₁)
      have hSint_card : S_int.card = (I₁ ∩ I₂).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_filter] at hx; exact Finset.mem_inter.mpr ⟨hx.2, x.2⟩
        · intro x _ y _ hxy; exact Subtype.ext hxy
        · intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          exact ⟨⟨x, hx2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx1⟩, rfl⟩
      let α₁' : I₂ → K := fun x => if hx : x.1 ∈ I₁ then α₁ ⟨x.1, hx⟩ else 0
      let w₁' : I₂ → K := fun x => if hx : x.1 ∈ I₁ then w₁ i₀ ⟨x.1, hx⟩ else 0
      have hrep_int : ∀ j : ℕ, j ≤ d - 1 →
          ∃ f : Polynomial K, (f = 0 ∨ f.natDegree ≤ d - 1) ∧
            ∀ x ∈ S_int, w₁' x * (α₁' x) ^ j = w₂ i₀ x * f.eval (α₂ x) := by
        intro j hj
        have hmem1 : (fun x : I₁ => w₁ i₀ x * (α₁ x) ^ j) ∈ grsSpace d (w₁ i₀) α₁ :=
          Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
        rw [← (hw₁ i₀).2] at hmem1
        obtain ⟨u, huC, hu_eq1⟩ := hmem1
        have hmem2 : restrictLM (Subtype.val : I₂ → ι) u ∈ grsSpace d (w₂ i₀) α₂ := by
          rw [← (hw₂ i₀).2]; exact ⟨u, huC, rfl⟩
        obtain ⟨f, hf_deg, hf_eq2⟩ := (mem_grsSpace_iff d (w₂ i₀) α₂ _).mp hmem2
        refine ⟨f, by rcases hf_deg with rfl | hlt <;> [exact Or.inl rfl; exact Or.inr (by omega)], fun x hx => ?_⟩
        have hx1 : x.1 ∈ I₁ := (Finset.mem_filter.mp hx).2
        have h1 : u x.1 = w₁ i₀ ⟨x.1, hx1⟩ * (α₁ ⟨x.1, hx1⟩) ^ j := congr_fun hu_eq1 ⟨x.1, hx1⟩
        have h2 : u x.1 = w₂ i₀ x * f.eval (α₂ x) := hf_eq2 x
        simp only [w₁', α₁', hx1, ↓reduceDIte]
        rw [← h1, h2]
      obtain ⟨a, b, c, d_m, hdetM, halign0⟩ :=
        grs_intersection_pgl2_alignment S_int (d - 1) (by omega) (by omega)
          w₁' α₁' (w₂ i₀) α₂
          (fun x hx => by
            have hx1 : x.1 ∈ I₁ := (Finset.mem_filter.mp hx).2
            simp only [w₁', hx1, ↓reduceDIte]; exact (hw₁ i₀).1 ⟨x.1, hx1⟩)
          (fun x _ => (hw₂ i₀).1 x)
          (fun x hx y hy hxy => by
            have hx1 : x.1 ∈ I₁ := (Finset.mem_filter.mp hx).2
            have hy1 : y.1 ∈ I₁ := (Finset.mem_filter.mp hy).2
            simp only [α₁', hx1, hy1, ↓reduceDIte] at hxy
            have hsub : (⟨x.1, hx1⟩ : I₁) = ⟨y.1, hy1⟩ := hα₁_inj hxy
            exact Subtype.ext (congrArg (Subtype.val : I₁ → ι) hsub))
          (fun x _ y _ hxy => hα₂_inj hxy) hrep_int
      have halign : ∀ x (hx1 : x ∈ I₁) (hx2 : x ∈ I₂),
          c * α₂ ⟨x, hx2⟩ + d_m ≠ 0 ∧
          α₁ ⟨x, hx1⟩ = (a * α₂ ⟨x, hx2⟩ + b) / (c * α₂ ⟨x, hx2⟩ + d_m) := by
        intro x hx1 hx2
        have hxS : (⟨x, hx2⟩ : I₂) ∈ S_int := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx1⟩
        obtain ⟨hden, heq⟩ := halign0 ⟨x, hx2⟩ hxS
        simp only [α₁', hx1, ↓reduceDIte] at heq
        exact ⟨hden, heq⟩
      -- Projective `2×2` matrix rigidity for every `t : Fin s` on `T₂ = α₂ '' S_int` (`|T₂| ≥ 2d - 1 ≥ 3`).
      let T₂ : Finset K := S_int.image α₂
      have hT₂_card : 3 ≤ T₂.card := by
        rw [Finset.card_image_of_injective _ hα₂_inj, hSint_card]; omega
      let t₀ : K := α₂ ⟨z, hz2⟩
      have hmob_at_z : ∀ t : Fin s,
          (c * t₀ + d_m ≠ 0 →
            let β := (a * t₀ + b) / (c * t₀ + d_m)
            C₁ t * β + D₁ t ≠ 0 ∧ β ^ (p ^ (exps t - exps i₀)) = (A₁ t * β + B₁ t) / (C₁ t * β + D₁ t)) ∧
          (c * t₀ + d_m = 0 → C₁ t = 0) := by
        intro t
        let m := exps t - exps i₀
        let q := p ^ m
        -- `P = M₁_t * M` and `Q = M^(q) * M₂_t`.
        let p11 : K := A₁ t * a + B₁ t * c
        let p12 : K := A₁ t * b + B₁ t * d_m
        let p21 : K := C₁ t * a + D₁ t * c
        let p22 : K := C₁ t * b + D₁ t * d_m
        let q11 : K := a ^ q * A₂ t + b ^ q * C₂ t
        let q12 : K := a ^ q * B₂ t + b ^ q * D₂ t
        let q21 : K := c ^ q * A₂ t + d_m ^ q * C₂ t
        let q22 : K := c ^ q * B₂ t + d_m ^ q * D₂ t
        have hdetP : p11 * p22 - p12 * p21 ≠ 0 := by
          have hf : p11 * p22 - p12 * p21 = (A₁ t * D₁ t - B₁ t * C₁ t) * (a * d_m - b * c) := by
            dsimp only [p11, p12, p21, p22]; ring
          rw [hf]; exact mul_ne_zero (hM₁_det t) hdetM
        have hdetQ : q11 * q22 - q12 * q21 ≠ 0 := by
          have hpow_det : a ^ q * d_m ^ q - b ^ q * c ^ q = (a * d_m - b * c) ^ q := by
            rw [sub_pow_prime_pow hp m, mul_pow, mul_pow]
          have hf : q11 * q22 - q12 * q21 = (a ^ q * d_m ^ q - b ^ q * c ^ q) * (A₂ t * D₂ t - B₂ t * C₂ t) := by
            dsimp only [q11, q12, q21, q22]; ring
          rw [hf, hpow_det]; exact mul_ne_zero (pow_ne_zero q hdetM) (hM₂_det t)
        have hagree : ∀ s_val ∈ T₂,
            (p11 * s_val + p12) * (q21 * s_val + q22) = (p21 * s_val + p22) * (q11 * s_val + q12) := by
          intro s_val hs_val
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hs_val
          have hx1 : x.1 ∈ I₁ := (Finset.mem_filter.mp hxS).2
          obtain ⟨hdenM, hmobM⟩ := halign x.1 hx1 x.2
          obtain ⟨hden1, hmob1⟩ := hM₁_eq t ⟨x.1, hx1⟩
          obtain ⟨hden2, hmob2⟩ := hM₂_eq t x
          have hP1 : p11 * α₂ x + p12 = (c * α₂ x + d_m) * (A₁ t * α₁ ⟨x.1, hx1⟩ + B₁ t) := by
            rw [hmobM]; dsimp only [p11, p12]; field_simp [hdenM]; ring
          have hP2 : p21 * α₂ x + p22 = (c * α₂ x + d_m) * (C₁ t * α₁ ⟨x.1, hx1⟩ + D₁ t) := by
            rw [hmobM]; dsimp only [p21, p22]; field_simp [hdenM]; ring
          have hmul2 : (α₂ x) ^ q * (C₂ t * α₂ x + D₂ t) = A₂ t * α₂ x + B₂ t :=
            (eq_div_iff hden2).mp hmob2
          have hQ1 : q11 * α₂ x + q12 = (C₂ t * α₂ x + D₂ t) * (a * α₂ x + b) ^ q := by
            rw [add_pow_prime_pow hp m, mul_pow]
            dsimp only [q11, q12]
            linear_combination -a ^ q * hmul2
          have hQ2 : q21 * α₂ x + q22 = (C₂ t * α₂ x + D₂ t) * (c * α₂ x + d_m) ^ q := by
            rw [add_pow_prime_pow hp m, mul_pow]
            dsimp only [q21, q22]
            linear_combination -c ^ q * hmul2
          have hmul1 : (α₁ ⟨x.1, hx1⟩) ^ q * (C₁ t * α₁ ⟨x.1, hx1⟩ + D₁ t) = A₁ t * α₁ ⟨x.1, hx1⟩ + B₁ t :=
            (eq_div_iff hden1).mp hmob1
          have hpowM : (α₁ ⟨x.1, hx1⟩) ^ q * (c * α₂ x + d_m) ^ q = (a * α₂ x + b) ^ q := by
            rw [hmobM, div_pow, div_mul_cancel₀ _ (pow_ne_zero q hdenM)]
          rw [hP1, hP2, hQ1, hQ2, ← hmul1]
          calc (c * α₂ x + d_m) * ((α₁ ⟨x.1, hx1⟩) ^ q * (C₁ t * α₁ ⟨x.1, hx1⟩ + D₁ t)) *
                ((C₂ t * α₂ x + D₂ t) * (c * α₂ x + d_m) ^ q)
              = (c * α₂ x + d_m) * (C₁ t * α₁ ⟨x.1, hx1⟩ + D₁ t) * (C₂ t * α₂ x + D₂ t) *
                ((α₁ ⟨x.1, hx1⟩) ^ q * (c * α₂ x + d_m) ^ q) := by ring
            _ = (c * α₂ x + d_m) * (C₁ t * α₁ ⟨x.1, hx1⟩ + D₁ t) *
                ((C₂ t * α₂ x + D₂ t) * (a * α₂ x + b) ^ q) := by rw [hpowM]; ring
        obtain ⟨lam, hlam, hp11, hp12, hp21, hp22⟩ :=
          mobius_matrix_eq_smul_of_three_points p11 p12 p21 p22 q11 q12 q21 q22 hdetP hdetQ T₂ hT₂_card hagree
        obtain ⟨hden2z, hmob2z⟩ := hM₂_eq t ⟨z, hz2⟩
        have hmul2z : t₀ ^ q * (C₂ t * t₀ + D₂ t) = A₂ t * t₀ + B₂ t :=
          (eq_div_iff hden2z).mp hmob2z
        have hQ1z : q11 * t₀ + q12 = (C₂ t * t₀ + D₂ t) * (a * t₀ + b) ^ q := by
          rw [add_pow_prime_pow hp m, mul_pow]; dsimp only [q11, q12]; linear_combination -a ^ q * hmul2z
        have hQ2z : q21 * t₀ + q22 = (C₂ t * t₀ + D₂ t) * (c * t₀ + d_m) ^ q := by
          rw [add_pow_prime_pow hp m, mul_pow]; dsimp only [q21, q22]; linear_combination -c ^ q * hmul2z
        have hP1_eq : p11 * t₀ + p12 = lam * ((C₂ t * t₀ + D₂ t) * (a * t₀ + b) ^ q) := by
          rw [← hQ1z, hp11, hp12]; ring
        have hP2_eq : p21 * t₀ + p22 = lam * ((C₂ t * t₀ + D₂ t) * (c * t₀ + d_m) ^ q) := by
          rw [← hQ2z, hp21, hp22]; ring
        refine ⟨fun hne => ?_, fun heq => ?_⟩
        · let β : K := (a * t₀ + b) / (c * t₀ + d_m)
          have hP1β : p11 * t₀ + p12 = (c * t₀ + d_m) * (A₁ t * β + B₁ t) := by
            dsimp only [p11, p12, β]; field_simp [hne]; ring
          have hP2β : p21 * t₀ + p22 = (c * t₀ + d_m) * (C₁ t * β + D₁ t) := by
            dsimp only [p21, p22, β]; field_simp [hne]; ring
          have hdenβ : C₁ t * β + D₁ t ≠ 0 := by
            intro h0
            have hzero : lam * ((C₂ t * t₀ + D₂ t) * (c * t₀ + d_m) ^ q) = 0 := by
              rw [← hP2_eq, hP2β, h0, mul_zero]
            exact mul_ne_zero hlam (mul_ne_zero hden2z (pow_ne_zero q hne)) hzero
          refine ⟨hdenβ, ?_⟩
          apply (eq_div_iff hdenβ).mpr
          have hmul_eq : (c * t₀ + d_m) * (β ^ q * (C₁ t * β + D₁ t)) = (c * t₀ + d_m) * (A₁ t * β + B₁ t) := by
            rw [← hP1β, hP1_eq]
            have : (c * t₀ + d_m) * (β ^ q * (C₁ t * β + D₁ t)) = β ^ q * (p21 * t₀ + p22) := by
              rw [hP2β]; ring
            rw [this, hP2_eq]
            have hβq : β ^ q * (c * t₀ + d_m) ^ q = (a * t₀ + b) ^ q := by
              dsimp only [β]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero q hne)]
            calc β ^ q * (lam * ((C₂ t * t₀ + D₂ t) * (c * t₀ + d_m) ^ q))
                = lam * ((C₂ t * t₀ + D₂ t) * (β ^ q * (c * t₀ + d_m) ^ q)) := by ring
              _ = lam * ((C₂ t * t₀ + D₂ t) * (a * t₀ + b) ^ q) := by rw [hβq]
          exact mul_left_cancel₀ hne hmul_eq
        · have hP2_zero : p21 * t₀ + p22 = 0 := by
            rw [hP2_eq, heq, zero_pow (Nat.ne_of_gt (pow_pos hp.pos m)), mul_zero, mul_zero]
          have hP2_val : p21 * t₀ + p22 = C₁ t * (a * t₀ + b) := by
            dsimp only [p21, p22]; linear_combination D₁ t * heq
          have hnum_ne : a * t₀ + b ≠ 0 := by
            intro h0
            have hdet0 : a * d_m - b * c = 0 := by
              calc a * d_m - b * c = a * (c * t₀ + d_m) - c * (a * t₀ + b) := by ring
                _ = 0 := by rw [heq, h0]; ring
            exact hdetM hdet0
          exact (mul_eq_zero.mp (hP2_val.symm.trans hP2_zero)).resolve_right hnum_ne
      by_cases hden_z : c * t₀ + d_m ≠ 0
      · refine ⟨some ((a * t₀ + b) / (c * t₀ + d_m)), fun h => absurd h hz1, ?_, fun t => (hmob_at_z t).1 hden_z⟩
        intro cf hcfU f hf hcf₁
        exact (chart_vanishing_iff hd3 I₁ I₂ (w₁ i₀) α₁ (w₂ i₀) α₂ hinter hα₂_inj
          (hw₁ i₀).1 (hw₂ i₀).1 (hw₁ i₀).2 (hw₂ i₀).2 a b c d_m hdetM halign
          cf hcfU f hf hcf₁ ⟨z, hz2⟩).1 hden_z
      · push Not at hden_z
        refine ⟨none, fun h => absurd h hz1, ?_, fun t => (hmob_at_z t).2 hden_z⟩
        intro cf hcfU f hf hcf₁
        exact (chart_vanishing_iff hd3 I₁ I₂ (w₁ i₀) α₁ (w₂ i₀) α₂ hinter hα₂_inj
          (hw₁ i₀).1 (hw₂ i₀).1 (hw₁ i₀).2 (hw₂ i₀).2 a b c d_m hdetM halign
          cf hcfU f hf hcf₁ ⟨z, hz2⟩).2 hden_z
  choose val hval_I₁ hval_vanish hval_mob using hex_val
  -- Step 3: Prove `val : ι → Option K` is injective using `IsMDS (C i₀)`.
  have hval_inj : Function.Injective val := by
    have hex_cf : ∀ (f : Polynomial K), (f = 0 ∨ f.natDegree < d) →
        ∃ cf ∈ C i₀, ∀ x : I₁, cf x.1 = w₁ i₀ x * f.eval (α₁ x) := by
      intro f hf
      have hmem : (fun x : I₁ => w₁ i₀ x * f.eval (α₁ x)) ∈ grsSpace d (w₁ i₀) α₁ :=
        (mem_grsSpace_iff d (w₁ i₀) α₁ _).mpr ⟨f, hf, fun _ => rfl⟩
      rw [← (hw₁ i₀).2] at hmem
      obtain ⟨cf, hcfU, hcf_eq⟩ := hmem
      exact ⟨cf, hcfU, fun x => congr_fun hcf_eq x⟩
    intro z₁ z₂ hveq
    by_contra hne
    match hv1 : val z₁ with
    | some β =>
      have hv2 : val z₂ = some β := hveq.symm.trans hv1
      by_cases hz1 : z₁ ∈ I₁
      · by_cases hz2 : z₂ ∈ I₁
        · rw [hval_I₁ z₁ hz1] at hv1
          rw [hval_I₁ z₂ hz2] at hv2
          have hαeq : α₁ ⟨z₁, hz1⟩ = α₁ ⟨z₂, hz2⟩ := Option.some.inj (hv1.trans hv2.symm)
          exact hne (congrArg Subtype.val (hα₁_inj hαeq))
        · -- `z₁ ∈ I₁`, `z₂ ∉ I₁`: pick `T ⊆ I₁.erase z₁` of size `d - 2`.
          have hcard_er : d - 2 ≤ (I₁.erase z₁).card := by
            rw [Finset.card_erase_of_mem hz1]; omega
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_er
          let f : Polynomial K := (Polynomial.X - Polynomial.C β) *
            ∏ y ∈ T.attach, (Polynomial.X - Polynomial.C (α₁ ⟨y.1, Finset.mem_of_mem_erase (hT_sub y.2)⟩))
          have hf_monic : f.Monic :=
            (Polynomial.monic_X_sub_C β).mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _))
          have hf_ne : f ≠ 0 := hf_monic.ne_zero
          have hf_deg : f.natDegree = d - 1 := by
            rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C β).ne_zero
              (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero,
              Polynomial.natDegree_X_sub_C,
              Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
            simp [hT_card]; omega
          obtain ⟨cf, hcfU, hcf₁⟩ := hex_cf f (Or.inr (by omega))
          have hcf_ne : cf ≠ 0 := by
            intro h0
            have hf0 : ∀ x : I₁, f.eval (α₁ x) = 0 := fun x => by
              have h1 := hcf₁ x; rw [h0, Pi.zero_apply] at h1
              exact (mul_eq_zero.mp h1.symm).resolve_left ((hw₁ i₀).1 x)
            have hT₁ : (Finset.univ.image α₁).card = I₁.card := by
              rw [Finset.card_image_of_injective _ hα₁_inj, Finset.card_univ, Fintype.card_coe]
            exact hf_ne (poly_eq_zero_of_eval_zero_on_set (Finset.univ.image α₁) f (by omega)
              (fun t ht => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact hf0 x))
          have hsub_Z : insert z₂ (insert z₁ T) ⊆ Finset.univ.filter (fun a : ι => cf a = 0) := by
            intro a ha
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | ha1
            · have hv := hval_vanish a cf hcfU f (Or.inr (by omega)) hcf₁
              rw [hv2] at hv; exact hv.mpr (by simp [f])
            · rcases Finset.mem_insert.mp ha1 with rfl | haT
              · rw [hcf₁ ⟨a, hz1⟩]
                have hβ : α₁ ⟨a, hz1⟩ = β := Option.some.inj ((hval_I₁ a hz1).symm.trans hv1)
                simp [f, hβ]
              · have haI : a ∈ I₁ := Finset.mem_of_mem_erase (hT_sub haT)
                rw [hcf₁ ⟨a, haI⟩, Polynomial.eval_mul, Polynomial.eval_prod]
                have hprod0 : (∏ y ∈ T.attach,
                    (Polynomial.X - Polynomial.C (α₁ ⟨y.1, Finset.mem_of_mem_erase (hT_sub y.2)⟩)).eval (α₁ ⟨a, haI⟩)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_attach T ⟨a, haT⟩) (by simp)
                rw [hprod0, mul_zero, mul_zero]
          have hz1_notT : z₁ ∉ T := fun h => (Finset.mem_erase.mp (hT_sub h)).1 rfl
          have hz2_not : z₂ ∉ insert z₁ T := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hT
            · exact hz2 hz1
            · exact hz2 (Finset.mem_of_mem_erase (hT_sub hT))
          have hcard_Z := Finset.card_le_card hsub_Z
          rw [Finset.card_insert_of_notMem hz2_not, Finset.card_insert_of_notMem hz1_notT, hT_card] at hcard_Z
          have hmds_bd := hC_mds i₀ cf hcfU hcf_ne; rw [hC_dim] at hmds_bd
          omega
      · by_cases hz2 : z₂ ∈ I₁
        · -- Symmetric: `z₂ ∈ I₁`, `z₁ ∉ I₁`.
          have hcard_er : d - 2 ≤ (I₁.erase z₂).card := by
            rw [Finset.card_erase_of_mem hz2]; omega
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_er
          let f : Polynomial K := (Polynomial.X - Polynomial.C β) *
            ∏ y ∈ T.attach, (Polynomial.X - Polynomial.C (α₁ ⟨y.1, Finset.mem_of_mem_erase (hT_sub y.2)⟩))
          have hf_monic : f.Monic :=
            (Polynomial.monic_X_sub_C β).mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _))
          have hf_ne : f ≠ 0 := hf_monic.ne_zero
          have hf_deg : f.natDegree = d - 1 := by
            rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C β).ne_zero
              (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero,
              Polynomial.natDegree_X_sub_C,
              Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
            simp [hT_card]; omega
          obtain ⟨cf, hcfU, hcf₁⟩ := hex_cf f (Or.inr (by omega))
          have hcf_ne : cf ≠ 0 := by
            intro h0
            have hf0 : ∀ x : I₁, f.eval (α₁ x) = 0 := fun x => by
              have h1 := hcf₁ x; rw [h0, Pi.zero_apply] at h1
              exact (mul_eq_zero.mp h1.symm).resolve_left ((hw₁ i₀).1 x)
            have hT₁ : (Finset.univ.image α₁).card = I₁.card := by
              rw [Finset.card_image_of_injective _ hα₁_inj, Finset.card_univ, Fintype.card_coe]
            exact hf_ne (poly_eq_zero_of_eval_zero_on_set (Finset.univ.image α₁) f (by omega)
              (fun t ht => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact hf0 x))
          have hsub_Z : insert z₁ (insert z₂ T) ⊆ Finset.univ.filter (fun a : ι => cf a = 0) := by
            intro a ha
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | ha1
            · have hv := hval_vanish a cf hcfU f (Or.inr (by omega)) hcf₁
              rw [hv1] at hv; exact hv.mpr (by simp [f])
            · rcases Finset.mem_insert.mp ha1 with rfl | haT
              · rw [hcf₁ ⟨a, hz2⟩]
                have hβ : α₁ ⟨a, hz2⟩ = β := Option.some.inj ((hval_I₁ a hz2).symm.trans hv2)
                simp [f, hβ]
              · have haI : a ∈ I₁ := Finset.mem_of_mem_erase (hT_sub haT)
                rw [hcf₁ ⟨a, haI⟩, Polynomial.eval_mul, Polynomial.eval_prod]
                have hprod0 : (∏ y ∈ T.attach,
                    (Polynomial.X - Polynomial.C (α₁ ⟨y.1, Finset.mem_of_mem_erase (hT_sub y.2)⟩)).eval (α₁ ⟨a, haI⟩)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_attach T ⟨a, haT⟩) (by simp)
                rw [hprod0, mul_zero, mul_zero]
          have hz2_notT : z₂ ∉ T := fun h => (Finset.mem_erase.mp (hT_sub h)).1 rfl
          have hz1_not : z₁ ∉ insert z₂ T := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hT
            · exact hz1 hz2
            · exact hz1 (Finset.mem_of_mem_erase (hT_sub hT))
          have hcard_Z := Finset.card_le_card hsub_Z
          rw [Finset.card_insert_of_notMem hz1_not, Finset.card_insert_of_notMem hz2_notT, hT_card] at hcard_Z
          have hmds_bd := hC_mds i₀ cf hcfU hcf_ne; rw [hC_dim] at hmds_bd
          omega
        · -- Both `z₁ ∉ I₁` and `z₂ ∉ I₁`: pick any `T ⊆ I₁` of size `d - 2`.
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (show d - 2 ≤ I₁.card by omega)
          let f : Polynomial K := (Polynomial.X - Polynomial.C β) *
            ∏ y ∈ T.attach, (Polynomial.X - Polynomial.C (α₁ ⟨y.1, hT_sub y.2⟩))
          have hf_monic : f.Monic :=
            (Polynomial.monic_X_sub_C β).mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _))
          have hf_ne : f ≠ 0 := hf_monic.ne_zero
          have hf_deg : f.natDegree = d - 1 := by
            rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C β).ne_zero
              (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero,
              Polynomial.natDegree_X_sub_C,
              Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
            simp [hT_card]; omega
          obtain ⟨cf, hcfU, hcf₁⟩ := hex_cf f (Or.inr (by omega))
          have hcf_ne : cf ≠ 0 := by
            intro h0
            have hf0 : ∀ x : I₁, f.eval (α₁ x) = 0 := fun x => by
              have h1 := hcf₁ x; rw [h0, Pi.zero_apply] at h1
              exact (mul_eq_zero.mp h1.symm).resolve_left ((hw₁ i₀).1 x)
            have hT₁ : (Finset.univ.image α₁).card = I₁.card := by
              rw [Finset.card_image_of_injective _ hα₁_inj, Finset.card_univ, Fintype.card_coe]
            exact hf_ne (poly_eq_zero_of_eval_zero_on_set (Finset.univ.image α₁) f (by omega)
              (fun t ht => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact hf0 x))
          have hsub_Z : insert z₁ (insert z₂ T) ⊆ Finset.univ.filter (fun a : ι => cf a = 0) := by
            intro a ha
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | ha1
            · have hv := hval_vanish a cf hcfU f (Or.inr (by omega)) hcf₁
              rw [hv1] at hv; exact hv.mpr (by simp [f])
            · rcases Finset.mem_insert.mp ha1 with rfl | haT
              · have hv := hval_vanish a cf hcfU f (Or.inr (by omega)) hcf₁
                rw [hv2] at hv; exact hv.mpr (by simp [f])
              · have haI : a ∈ I₁ := hT_sub haT
                rw [hcf₁ ⟨a, haI⟩, Polynomial.eval_mul, Polynomial.eval_prod]
                have hprod0 : (∏ y ∈ T.attach,
                    (Polynomial.X - Polynomial.C (α₁ ⟨y.1, hT_sub y.2⟩)).eval (α₁ ⟨a, haI⟩)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_attach T ⟨a, haT⟩) (by simp)
                rw [hprod0, mul_zero, mul_zero]
          have hz2_notT : z₂ ∉ T := fun h => hz2 (hT_sub h)
          have hz1_not : z₁ ∉ insert z₂ T := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hT
            · exact hne rfl
            · exact hz1 (hT_sub hT)
          have hcard_Z := Finset.card_le_card hsub_Z
          rw [Finset.card_insert_of_notMem hz1_not, Finset.card_insert_of_notMem hz2_notT, hT_card] at hcard_Z
          have hmds_bd := hC_mds i₀ cf hcfU hcf_ne; rw [hC_dim] at hmds_bd
          omega
    | none =>
      have hv2 : val z₂ = none := hveq.symm.trans hv1
      have hz1 : z₁ ∉ I₁ := fun h => by rw [hval_I₁ z₁ h] at hv1; simp at hv1
      have hz2 : z₂ ∉ I₁ := fun h => by rw [hval_I₁ z₂ h] at hv2; simp at hv2
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (show d - 2 ≤ I₁.card by omega)
      let f : Polynomial K := ∏ y ∈ T.attach, (Polynomial.X - Polynomial.C (α₁ ⟨y.1, hT_sub y.2⟩))
      have hf_monic : f.Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
      have hf_ne : f ≠ 0 := hf_monic.ne_zero
      have hf_deg : f.natDegree = d - 2 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
        simp [hT_card]
      have hf_top : f.coeff (d - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      obtain ⟨cf, hcfU, hcf₁⟩ := hex_cf f (Or.inr (by omega))
      have hcf_ne : cf ≠ 0 := by
        intro h0
        have hf0 : ∀ x : I₁, f.eval (α₁ x) = 0 := fun x => by
          have h1 := hcf₁ x; rw [h0, Pi.zero_apply] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left ((hw₁ i₀).1 x)
        have hT₁ : (Finset.univ.image α₁).card = I₁.card := by
          rw [Finset.card_image_of_injective _ hα₁_inj, Finset.card_univ, Fintype.card_coe]
        exact hf_ne (poly_eq_zero_of_eval_zero_on_set (Finset.univ.image α₁) f (by omega)
          (fun t ht => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact hf0 x))
      have hsub_Z : insert z₁ (insert z₂ T) ⊆ Finset.univ.filter (fun a : ι => cf a = 0) := by
        intro a ha
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · have hv := hval_vanish a cf hcfU f (Or.inr (by omega)) hcf₁
          rw [hv1] at hv; exact hv.mpr hf_top
        · rcases Finset.mem_insert.mp ha1 with rfl | haT
          · have hv := hval_vanish a cf hcfU f (Or.inr (by omega)) hcf₁
            rw [hv2] at hv; exact hv.mpr hf_top
          · have haI : a ∈ I₁ := hT_sub haT
            rw [hcf₁ ⟨a, haI⟩, Polynomial.eval_prod]
            have hprod0 : (∏ y ∈ T.attach,
                (Polynomial.X - Polynomial.C (α₁ ⟨y.1, hT_sub y.2⟩)).eval (α₁ ⟨a, haI⟩)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_attach T ⟨a, haT⟩) (by simp)
            rw [hprod0, mul_zero]
      have hz2_notT : z₂ ∉ T := fun h => hz2 (hT_sub h)
      have hz1_not : z₁ ∉ insert z₂ T := fun h => by
        rcases Finset.mem_insert.mp h with rfl | hT
        · exact hne rfl
        · exact hz1 (hT_sub hT)
      have hcard_Z := Finset.card_le_card hsub_Z
      rw [Finset.card_insert_of_notMem hz1_not, Finset.card_insert_of_notMem hz2_notT, hT_card] at hcard_Z
      have hmds_bd := hC_mds i₀ cf hcfU hcf_ne; rw [hC_dim] at hmds_bd
      omega
  -- Step 4: Count finite vs. `∞` coordinates and apply Euclidean GCD descent + sharp root bound!
  let ι_fin : Finset ι := Finset.univ.filter (fun z : ι => (val z).isSome)
  let ι_inf : Finset ι := Finset.univ.filter (fun z : ι => val z = none)
  have hpart : ι_fin.card + ι_inf.card = Fintype.card ι := by
    have hdisj : Disjoint ι_fin ι_inf := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [ι_fin, ι_inf, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      rw [hz2] at hz1; simp at hz1
    have hunion : ι_fin ∪ ι_inf = Finset.univ := by
      ext z; simp only [ι_fin, ι_inf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases h : val z <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hinf_le : ι_inf.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [ι_inf, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hval_inj (ha.trans hb.symm)
  let T : Finset K := ι_fin.attach.image (fun z => (val z.1).get (by have hz := z.2; simp only [ι_fin, Finset.mem_filter, Finset.mem_univ, true_and] at hz; exact hz))
  have hT_card : T.card = ι_fin.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    apply Subtype.ext; apply hval_inj
    have ha : (val a.1).isSome := (Finset.mem_filter.mp a.2).2
    have hb : (val b.1).isSome := (Finset.mem_filter.mp b.2).2
    rw [← Option.some_get ha, ← Option.some_get hb]; exact congrArg some hab
  let fixInf : Prop := ∃ z : ι, val z = none
  have hall_mob : ∀ m ∈ (List.ofFn exps).map (· - exps i₀), HasMobiusFrob p T fixInf m := by
    intro m hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he
    refine ⟨A₁ t, B₁ t, C₁ t, D₁ t, hM₁_det t, fun ⟨z, hz⟩ => ?_, fun β hβ => ?_⟩
    · have := hval_mob z t; rw [hz] at this; exact this
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hβ
      have hsome : (val z.1).isSome := (Finset.mem_filter.mp z.2).2
      have hvm := hval_mob z.1 t
      rw [← Option.some_get hsome] at hvm
      exact hvm
  have hgcd_mob := hasMobiusFrob_foldr_gcd hp _ hall_mob
  obtain ⟨hbd_all, hbd_inf⟩ := card_le_of_hasMobiusFrob hp.two_le hg_pos hgcd_mob
  by_cases hinf : fixInf
  · have hT_le := hbd_inf hinf
    omega
  · have hinf0 : ι_inf.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; simp only [ι_inf, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact hinf ⟨z, hz⟩
    omega

/-- **Theorem C1' (Sharp Frobenius-GCD Rigidity Length Bound: `|ι| ≤ p^(g(k)) + 1`)**:
Under Theorem B's hypotheses, if `3 ≤ d`, `3 * d - 1 ≤ |ι|`, `k < |K|` has two distinct nonzero
base-`p` digit positions `r₁ < r₂`, and `U` achieves the extremal bound
  `s_p(k) * d = |ι| + s_p(k) - 2`,
then necessarily
  **`|ι| ≤ p ^ (padicDigitGcd p k) + 1`**
(exact sharp bound, with zero `+ (d - 1)` puncturing slack and full GCD exponent descent). -/
theorem padic_frobenius_gcd_length_bound {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w : ι → K} (hw : ∀ a : ι, w a ≠ 0)
    (U : Submodule K (ι → K)) {d : ℕ} (hd3 : 3 ≤ d) (hU_dim : Module.finrank K U = d) (hmds : IsMDS U)
    {k : ℕ} (hk : k < Fintype.card K)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hN1 : 3 * d - 1 ≤ Fintype.card ι)
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ k = 0)
    (hext : padicDigitSum p k * d = Fintype.card ι + padicDigitSum p k - 2) :
    Fintype.card ι ≤ p ^ (padicDigitGcd p k) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let elist := padicExpList p k
  let s := padicDigitSum p k
  have hlen : elist.length = s := padicExpList_length p k
  have hmem1 : r₁ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd1)
  have hmem2 : r₂ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd2)
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hmem1
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp hmem2
  have hs2 : 2 ≤ s := by
    have hne : i₁ ≠ i₂ := fun h => ne_of_lt hr12 (by rw [← hi₁, ← hi₂, h])
    have h1 : i₁.1 < s := hlen ▸ i₁.2
    have h2 : i₂.1 < s := hlen ▸ i₂.2
    by_contra hlt; push Not at hlt
    exact hne (Fin.ext (by omega))
  let exps : Fin s → ℕ := fun t => elist.get ⟨t.1, by rw [hlen]; exact t.2⟩
  have hofFn : List.ofFn exps = elist := by
    apply List.ext_getElem (by simp [hlen])
    intro n h1 h2; simp [exps]
  have hlist_eq : List.ofFn (fun t : Fin s => autTwist (finiteFieldFrobEquiv K p (exps t)) U) =
      elist.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U) := by
    apply List.ext_getElem (by simp [hlen])
    intro n h1 h2; simp [exps]
  have hw_ne : w ≠ 0 := by
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact fun h => hw (Classical.arbitrary ι) (congr_fun h _)
  have hup : Module.finrank K (listHadamardProd (List.ofFn fun t : Fin s =>
      autTwist (finiteFieldFrobEquiv K p (exps t)) U)) ≤ Fintype.card ι - 1 := by
    rw [hlist_eq]
    exact finrank_le_card_sub_one_of_orth_ne_zero hw_ne _ (padic_frobenius_polarization w U hk hpow)
  have hext' : s * d = Fintype.card ι + s - 2 := hext
  have hmul : s * (d - 1) + s = s * d := by rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hNs : 2 + s * (d - 1) ≤ Fintype.card ι := by omega
  have hcrit : Module.finrank K (listHadamardProd (List.ofFn fun t : Fin s =>
      autTwist (finiteFieldFrobEquiv K p (exps t)) U)) ≤ 1 + s * (d - 1) := by omega
  let i₀ : Fin s := ⟨0, by omega⟩
  have hpw := padicExpList_pairwise_le p k
  have hmin_exp : ∀ t : Fin s, exps i₀ ≤ exps t := by
    intro t
    by_cases ht0 : t.1 = 0
    · have : t = i₀ := Fin.ext ht0; rw [this]
    · have hlt : (⟨0, by rw [hlen]; omega⟩ : Fin elist.length) < ⟨t.1, by rw [hlen]; exact t.2⟩ := by
        simp; omega
      exact (List.pairwise_iff_get.mp hpw) _ _ hlt
  have hgcd_eq : ((List.ofFn exps).map (· - exps i₀)).foldr Nat.gcd 0 = padicDigitGcd p k := by
    rw [hofFn]
    dsimp only [elist]
    unfold padicDigitGcd
    cases hel : padicExpList p k with
    | nil =>
      have : (padicExpList p k).length = 0 := by rw [hel]; rfl
      have : s = 0 := by rw [← hlen]; exact this
      omega
    | cons r₀ rest =>
      have hr0 : exps i₀ = r₀ := by
        change (padicExpList p k).get ⟨0, _⟩ = r₀
        simp [hel]
      rw [hr0, List.map_cons, Nat.sub_self, List.foldr_cons, Nat.gcd_zero_left]
  have hg_pos : 1 ≤ ((List.ofFn exps).map (· - exps i₀)).foldr Nat.gcd 0 := by
    rw [hgcd_eq]; exact padicDigitGcd_pos_of_two_digits hp.two_le hr12 hd1 hd2
  have hres := multicode_frobenius_gcd_length_bound_sharp hs2 exps i₀ hmin_exp U hd3 hU_dim hmds hN1 hNs hcrit hg_pos
  rwa [hgcd_eq] at hres

/-- **Theorem C2' (Sharp Strict Dimension Jump Above `p^(g(k)) + 1`)**:
Whenever `p ^ (padicDigitGcd p k) + 1 < |ι|` (with `3 ≤ d`, `3 * d - 1 ≤ |ι|`, and two distinct
nonzero base-`p` digits `r₁ < r₂` of `k < |K|`), the extremal bound is unreachable and strictly
improves to:
  `s_p(k) * d ≤ |ι| + s_p(k) - 3`. -/
theorem padic_strict_mds_k_orthogonal_bound_sharp {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w : ι → K} (hw : ∀ a : ι, w a ≠ 0)
    (U : Submodule K (ι → K)) {d : ℕ} (hd3 : 3 ≤ d) (hU_dim : Module.finrank K U = d) (hmds : IsMDS U)
    {k : ℕ} (hk : k < Fintype.card K)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hN1 : 3 * d - 1 ≤ Fintype.card ι)
    (hN_gt : p ^ (padicDigitGcd p k) + 1 < Fintype.card ι)
    (hpow : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + padicDigitSum p k - 3 := by
  have hs2 : 2 ≤ padicDigitSum p k := by
    have h1 : 1 ≤ (padicExpList p k).count r₁ := by rw [padicExpList_count hp.two_le]; exact hd1
    have h2 : 1 ≤ (padicExpList p k).count r₂ := by rw [padicExpList_count hp.two_le]; exact hd2
    have hlen := padicExpList_length p k
    obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp (List.count_pos_iff.mp (by omega : 0 < (padicExpList p k).count r₁))
    obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp (List.count_pos_iff.mp (by omega : 0 < (padicExpList p k).count r₂))
    have hne : i₁ ≠ i₂ := fun h => ne_of_lt hr12 (by rw [← hi₁, ← hi₂, h])
    have hi1 : i₁.1 < padicDigitSum p k := hlen ▸ i₁.2
    have hi2 : i₂.1 < padicDigitSum p k := hlen ▸ i₂.2
    by_contra hlt; push Not at hlt; exact hne (Fin.ext (by omega))
  have hle := padic_digitSum_mds_k_orthogonal_bound hp hw U (by omega) hU_dim hmds hk hs2 hpow
  by_contra hgt; push Not at hgt
  have hext : padicDigitSum p k * d = Fintype.card ι + padicDigitSum p k - 2 := by omega
  have hbd := padic_frobenius_gcd_length_bound hp hw U hd3 hU_dim hmds hk hr12 hd1 hd2 hN1 hpow hext
  omega

/-- **Corollary D2' (Sharp Local-Ring Free MDR Strict Bound Above `p^(g(k)) + 1`)**. -/
theorem localRing_free_mdr_padic_strict_bound_sharp {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP (IsLocalRing.ResidueField R) p] (hp : Nat.Prime p)
    {w : ι → R} (hw : ∀ a : ι, IsUnit (w a))
    (C : Submodule R (ι → R)) {d : ℕ} (hd3 : 3 ≤ d) (hmdr : IsFreeMDR C d)
    {k : ℕ} (hk : k < Fintype.card (IsLocalRing.ResidueField R))
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hN1 : 3 * d - 1 ≤ Fintype.card ι)
    (hN_gt : p ^ (padicDigitGcd p k) + 1 < Fintype.card ι)
    (hpow : ∀ x ∈ C, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + padicDigitSum p k - 3 :=
  padic_strict_mds_k_orthogonal_bound_sharp hp
    (fun a => ((hw a).map (IsLocalRing.residue R)).ne_zero)
    (residueCode C) hd3 (finrank_residueCode_eq_of_hasFreeRank hmdr.1)
    (isMDS_residueCode_of_isFreeMDR hmdr) hk hr12 hd1 hd2 hN1 hN_gt
    (residueCode_power_sum_zero w C hpow)

end SharpFrobeniusGcdRigidity


/-! ## Conjecture 1 (`t = 1` Staircase Step for `d = 3` GRS Codes) -/

section GRSStaircaseStep
open FiniteFieldFermat.ShorteningGluing

lemma coprime_quadratic_poly_isUnit {K : Type*} [Field K]
    {p q A₀ B₀ : K[X]} (hcop : IsCoprime p q)
    (hzero : p ^ 2 + B₀ * p * q - A₀ * q ^ 2 = 0) :
    IsUnit q := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨⟨q, a ^ 2 * (-(B₀ * p - A₀ * q)) + 2 * a * b * p + b ^ 2 * q, ?_, ?_⟩, rfl⟩
  · linear_combination -a ^ 2 * hzero + (a * p + b * q + 1) * hab
  · linear_combination -a ^ 2 * hzero + (a * p + b * q + 1) * hab

lemma poly_zero_of_eval_vanish_on_image {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    {P : K[X]} (hdeg : P.natDegree < Fintype.card ι)
    (heval : ∀ a : ι, P.eval (α a) = 0) :
    P = 0 := by
  by_contra hP
  have hsub : Finset.univ.image α ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (heval a))
  have hcard1 : (Finset.univ.image α).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ]
  have hcard2 := Finset.card_le_card hsub
  have hcard3 := Multiset.toFinset_card_le P.roots
  have hcard4 := Polynomial.card_roots' P
  omega

lemma card_le_natDegree_of_eval_vanish {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    {P : K[X]} (hP : P ≠ 0)
    (heval : ∀ a : ι, P.eval (α a) = 0) :
    Fintype.card ι ≤ P.natDegree := by
  by_contra hlt
  push Not at hlt
  exact hP (poly_zero_of_eval_vanish_on_image hα hlt heval)

lemma grs_three_frob_two_dim_gt_six {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [hp : Fact (Nat.Prime p)]
    {m : ℕ} (hpm2 : p ^ m = 2)
    {u α : ι → K} (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (hN : 7 ≤ Fintype.card ι) :
    ¬ Module.finrank K (hadamardProd (grsSpace 3 u α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace 3 u α))) ≤ 6 := by
  let τ := finiteFieldFrobEquiv K p m
  let W := hadamardProd (grsSpace 3 u α) (autTwist τ (grsSpace 3 u α))
  let w₂ : ι → K := fun a => u a * (u a) ^ (p ^ m)
  have hw₂ : ∀ a : ι, w₂ a ≠ 0 := fun a => mul_ne_zero (hu a) (pow_ne_zero _ (hu a))
  let v : Fin 7 → ι → K := fun j a => w₂ a * (α a) ^ j.1
  have hv_mem : ∀ j : Fin 7, v j ∈ W := by
    intro j
    have hpow_mem : ∀ i : ℕ, i < 3 → (fun a => u a * (α a) ^ i) ∈ grsSpace 3 u α := by
      intro i hi
      rw [mem_grsSpace_iff]
      refine ⟨X ^ i, ?_, fun a => by simp⟩
      simpa using hi
    have hpow_twist : ∀ r : ℕ, r < 3 → (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m * r)) ∈ autTwist τ (grsSpace 3 u α) := by
      intro r hr
      change (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m * r))) ∈ grsSpace 3 u α
      have hsimp : (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m * r))) =
          (fun a => u a * (α a) ^ r) := by
        ext a
        rw [map_mul]
        have h1 : τ (u a) = (u a) ^ (p ^ m) := finiteFieldFrobEquiv_apply K p m (u a)
        have h2 : τ ((α a) ^ r) = (α a) ^ (p ^ m * r) := by
          rw [finiteFieldFrobEquiv_apply, ← pow_mul, mul_comm]
        rw [← h1, ← h2, τ.symm_apply_apply, τ.symm_apply_apply]
      rw [hsimp]
      exact hpow_mem r hr
    have hmul_eq : ∀ i r : ℕ, i < 3 → r < 3 → i + 2 * r = j.1 → v j ∈ W := by
      intro i r hi hr hij
      have hmem := mul_mem_hadamardProd (hpow_mem i hi) (hpow_twist r hr)
      have heq : (fun a => u a * (α a) ^ i) * (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m * r)) = v j := by
        ext a
        simp only [Pi.mul_apply, v, w₂, hpm2]
        rw [← hij, pow_add]
        ring
      rwa [heq] at hmem
    fin_cases j
    · exact hmul_eq 0 0 (by omega) (by omega) rfl
    · exact hmul_eq 1 0 (by omega) (by omega) rfl
    · exact hmul_eq 2 0 (by omega) (by omega) rfl
    · exact hmul_eq 1 1 (by omega) (by omega) rfl
    · exact hmul_eq 2 1 (by omega) (by omega) rfl
    · exact hmul_eq 1 2 (by omega) (by omega) rfl
    · exact hmul_eq 2 2 (by omega) (by omega) rfl
  let wVec : Fin 7 → W := fun j => ⟨v j, hv_mem j⟩
  have hli : LinearIndependent K wVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ i : Fin 7, c i • v i = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa [wVec] using h0
    let P : K[X] := ∑ i : Fin 7, C (c i) * X ^ i.1
    have hP_deg : P.natDegree < Fintype.card ι := by
      have hsup : (Finset.univ : Finset (Fin 7)).sup (fun i => (C (c i) * X ^ i.1).natDegree) ≤ 6 := by
        refine Finset.sup_le fun i _ => ?_
        have hi : i.1 ≤ 6 := by omega
        calc (C (c i) * X ^ i.1).natDegree ≤ (C (c i)).natDegree + (X ^ i.1).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + i.1 := by simp [Polynomial.natDegree_C]
          _ ≤ 6 := by simpa using hi
      exact lt_of_le_of_lt (le_trans (Polynomial.natDegree_sum_le _ _) hsup) (by omega)
    have hP_eval : ∀ a : ι, P.eval (α a) = 0 := by
      intro a
      have ha := congr_fun hsum a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at ha
      have ha' : w₂ a * (∑ i : Fin 7, c i * (α a) ^ i.1) = 0 := by
        simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using ha
      have hsum0 := (mul_eq_zero.mp ha').resolve_left (hw₂ a)
      dsimp only [P]; rw [← Polynomial.coe_evalRingHom, map_sum]; simpa using hsum0
    have hP0 := poly_zero_of_eval_vanish_on_image hα hP_deg hP_eval
    have hcoeff := congrArg (fun Q : K[X] => Q.coeff j.1) hP0
    simpa [P, Polynomial.coeff_sum, Fin.val_inj] using hcoeff
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  change 7 ≤ Module.finrank K W at hle
  intro hdim
  change Module.finrank K W ≤ 6 at hdim
  omega

private lemma grs_pair_eliminator_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p m : ℕ} (hpm3 : 3 ≤ p ^ m)
    {α : ι → K} (hα : Function.Injective α)
    (hβ_inj : Function.Injective (fun a : ι => (α a) ^ (p ^ m)))
    (hN : 9 ≤ Fintype.card ι)
    {A₀ B₀ P Q : K[X]} (hA₀ : A₀.natDegree ≤ 2) (hB₀ : B₀.natDegree ≤ 2)
    (hPd : P.natDegree ≤ 3) (hQd : Q.natDegree ≤ 3)
    (hne : P ≠ 0 ∨ Q ≠ 0)
    (heq0 : ∀ a : ι, (α a) ^ (2 * p ^ m) = A₀.eval (α a) + (α a) ^ (p ^ m) * B₀.eval (α a))
    (hPQ : ∀ a : ι, P.eval (α a) + (α a) ^ (p ^ m) * Q.eval (α a) = 0) :
    Fintype.card ι ≤ p ^ m + 2 := by
  let G := EuclideanDomain.gcd P Q
  have hG_ne : G ≠ 0 := by
    intro hG0
    have hP0 : P = 0 := zero_dvd_iff.mp (hG0 ▸ EuclideanDomain.gcd_dvd_left P Q)
    have hQ0 : Q = 0 := zero_dvd_iff.mp (hG0 ▸ EuclideanDomain.gcd_dvd_right P Q)
    rcases hne with h | h <;> exact h (by assumption)
  obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hp'G : P = G * p' := hp'
  have hq'G : Q = G * q' := hq'
  have hcop : IsCoprime p' q' := by
    have huv := EuclideanDomain.gcd_eq_gcd_ab P Q
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    apply mul_left_cancel₀ hG_ne
    calc G * (EuclideanDomain.gcdA P Q * p' + EuclideanDomain.gcdB P Q * q')
        = EuclideanDomain.gcdA P Q * (G * p') + EuclideanDomain.gcdB P Q * (G * q') := by ring
      _ = EuclideanDomain.gcdA P Q * P + EuclideanDomain.gcdB P Q * Q := by rw [← hp'G, ← hq'G]
      _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by ring
      _ = G * 1 := by rw [mul_one]; exact huv.symm
  have hp'_deg : G.natDegree + p'.natDegree ≤ 3 := by
    by_cases hp0 : p' = 0
    · simp only [hp0, Polynomial.natDegree_zero, add_zero]
      have hP0 : P = 0 := by rw [hp'G, hp0, mul_zero]
      have hQ_ne : Q ≠ 0 := hne.resolve_left (not_not.mpr hP0)
      exact le_trans (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right P Q) hQ_ne) hQd
    · have hP_ne : P ≠ 0 := by rw [hp'G]; exact mul_ne_zero hG_ne hp0
      rw [← Polynomial.natDegree_mul hG_ne hp0, ← hp'G]; exact hPd
  have hq'_deg : G.natDegree + q'.natDegree ≤ 3 := by
    by_cases hq0 : q' = 0
    · simp only [hq0, Polynomial.natDegree_zero, add_zero]
      have hQ0 : Q = 0 := by rw [hq'G, hq0, mul_zero]
      have hP_ne : P ≠ 0 := hne.resolve_right (not_not.mpr hQ0)
      exact le_trans (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P Q) hP_ne) hPd
    · have hQ_ne : Q ≠ 0 := by rw [hq'G]; exact mul_ne_zero hG_ne hq0
      rw [← Polynomial.natDegree_mul hG_ne hq0, ← hq'G]; exact hQd
  let S_poly : K[X] := p' ^ 2 + B₀ * p' * q' - A₀ * q' ^ 2
  have hS_eval : ∀ a : ι, (G * S_poly).eval (α a) = 0 := by
    intro a
    have hP_ev : P.eval (α a) = G.eval (α a) * p'.eval (α a) := by
      rw [hp'G, Polynomial.eval_mul]
    have hQ_ev : Q.eval (α a) = G.eval (α a) * q'.eval (α a) := by
      rw [hq'G, Polynomial.eval_mul]
    have h1 : G.eval (α a) * p'.eval (α a) + (α a) ^ (p ^ m) * (G.eval (α a) * q'.eval (α a)) = 0 := by
      have := hPQ a; rwa [hP_ev, hQ_ev] at this
    have h2 : (α a) ^ (2 * p ^ m) = A₀.eval (α a) + (α a) ^ (p ^ m) * B₀.eval (α a) := heq0 a
    have hpow2 : (α a) ^ (2 * p ^ m) = ((α a) ^ (p ^ m)) ^ 2 := by rw [← pow_mul, mul_comm]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, S_poly]
    linear_combination (p'.eval (α a) + (B₀.eval (α a) - (α a) ^ (p ^ m)) * q'.eval (α a)) * h1 -
      G.eval (α a) * q'.eval (α a) ^ 2 * h2.symm +
      G.eval (α a) * q'.eval (α a) ^ 2 * hpow2
  have hS_deg : (G * S_poly).natDegree ≤ 8 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hS1 : (p' ^ 2).natDegree ≤ 2 * p'.natDegree := by
      rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
    have hS2 : (B₀ * p' * q').natDegree ≤ 2 + p'.natDegree + q'.natDegree := by
      calc (B₀ * p' * q').natDegree ≤ (B₀ * p').natDegree + q'.natDegree := Polynomial.natDegree_mul_le
        _ ≤ B₀.natDegree + p'.natDegree + q'.natDegree := by gcongr; exact Polynomial.natDegree_mul_le
        _ ≤ 2 + p'.natDegree + q'.natDegree := by gcongr
    have hS3 : (A₀ * q' ^ 2).natDegree ≤ 2 + 2 * q'.natDegree := by
      calc (A₀ * q' ^ 2).natDegree ≤ A₀.natDegree + (q' ^ 2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 2 + 2 * q'.natDegree := by
          gcongr; rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
    have hS_nat : S_poly.natDegree ≤ max (2 * p'.natDegree)
        (max (2 + p'.natDegree + q'.natDegree) (2 + 2 * q'.natDegree)) := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans hS3 (le_max_right _ _ |>.trans (le_max_right _ _))))
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans hS1 (le_max_left _ _))
        (le_trans hS2 (le_max_left _ _ |>.trans (le_max_right _ _))))
    omega
  have hGS0 : G * S_poly = 0 := poly_zero_of_eval_vanish_on_image hα (by omega) hS_eval
  have hS0 : S_poly = 0 := (mul_eq_zero.mp hGS0).resolve_left hG_ne
  have hq'_unit : IsUnit q' := coprime_quadratic_poly_isUnit hcop hS0
  have hq'_ne : q' ≠ 0 := hq'_unit.ne_zero
  have hq'_deg0 : q'.natDegree = 0 := by
    have hdvd1 : q' ∣ (1 : K[X]) := hq'_unit.dvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
    simpa using hle
  have hlin_ne : p' + X ^ (p ^ m) * q' ≠ 0 := by
    intro hlin0
    have hp'_eq : p' = -(X ^ (p ^ m) * q') := eq_neg_of_add_eq_zero_left hlin0
    have hp'_deg_eq : p'.natDegree = p ^ m := by
      rw [hp'_eq, Polynomial.natDegree_neg,
        Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq'_ne,
        Polynomial.natDegree_X_pow, hq'_deg0, add_zero]
    have hpm_eq3 : p ^ m = 3 := by omega
    have hX6 : q' ^ 2 * (X ^ 6 - B₀ * X ^ 3 - A₀) = 0 := by
      have hS0' : p' ^ 2 + B₀ * p' * q' - A₀ * q' ^ 2 = 0 := hS0
      rw [hp'_eq, hpm_eq3] at hS0'
      linear_combination hS0'
    have hX6_eq : X ^ 6 = B₀ * X ^ 3 + A₀ := by linear_combination ((mul_eq_zero.mp hX6).resolve_left (pow_ne_zero 2 hq'_ne))
    have hdeg_lhs : (X ^ 6 : K[X]).natDegree = 6 := Polynomial.natDegree_X_pow 6
    have hdeg_rhs : (B₀ * X ^ 3 + A₀).natDegree ≤ 5 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by omega))
      calc (B₀ * X ^ 3).natDegree ≤ B₀.natDegree + (X ^ 3).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 2 + 3 := by simp; omega
    rw [hX6_eq] at hdeg_lhs
    omega
  by_cases hG2 : G.natDegree ≤ 2
  · have hprod_ne : G * (p' + X ^ (p ^ m) * q') ≠ 0 := mul_ne_zero hG_ne hlin_ne
    have hprod_eval : ∀ a : ι, (G * (p' + X ^ (p ^ m) * q')).eval (α a) = 0 := by
      intro a
      have hP_ev : P.eval (α a) = G.eval (α a) * p'.eval (α a) := by rw [hp'G, Polynomial.eval_mul]
      have hQ_ev : Q.eval (α a) = G.eval (α a) * q'.eval (α a) := by rw [hq'G, Polynomial.eval_mul]
      have h1 := hPQ a
      rw [hP_ev, hQ_ev] at h1
      rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination h1
    have hprod_deg : (G * (p' + X ^ (p ^ m) * q')).natDegree ≤ p ^ m + 2 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hlin_deg : (p' + X ^ (p ^ m) * q').natDegree ≤ p ^ m := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
        calc (X ^ (p ^ m) * q').natDegree ≤ (X ^ (p ^ m)).natDegree + q'.natDegree := Polynomial.natDegree_mul_le
          _ ≤ p ^ m + 0 := by simp [hq'_deg0]
          _ = p ^ m := add_zero _
      omega
    exact le_trans (card_le_natDegree_of_eval_vanish hα hprod_ne hprod_eval) hprod_deg
  · have hG3 : G.natDegree = 3 := by omega
    have hp'_deg0 : p'.natDegree = 0 := by omega
    let p₀ := p'.coeff 0
    let q₀ := q'.coeff 0
    have hp'_C : p' = C p₀ := Polynomial.eq_C_of_natDegree_eq_zero hp'_deg0
    have hq'_C : q' = C q₀ := Polynomial.eq_C_of_natDegree_eq_zero hq'_deg0
    have hq0_ne : q₀ ≠ 0 := fun h => hq'_ne (by rw [hq'_C, h, map_zero])
    let S_G := Finset.univ.filter (fun a : ι => G.eval (α a) = 0)
    let S_L := Finset.univ.filter (fun a : ι => G.eval (α a) ≠ 0)
    have hS_G_card : S_G.card ≤ 3 := by
      have hsub : S_G.image α ⊆ G.roots.toFinset := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr (Finset.mem_filter.mp ha).2)
      calc S_G.card = (S_G.image α).card := (Finset.card_image_of_injective _ hα).symm
        _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ G.roots.card := Multiset.toFinset_card_le _
        _ ≤ G.natDegree := Polynomial.card_roots' G
        _ = 3 := hG3
    have hS_L_card : S_L.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha_ne := (Finset.mem_filter.mp ha).2
      have hb_ne := (Finset.mem_filter.mp hb).2
      have hlin_a : p₀ + (α a) ^ (p ^ m) * q₀ = 0 := by
        have hP_ev : P.eval (α a) = G.eval (α a) * p₀ := by rw [hp'G, hp'_C, Polynomial.eval_mul, Polynomial.eval_C]
        have hQ_ev : Q.eval (α a) = G.eval (α a) * q₀ := by rw [hq'G, hq'_C, Polynomial.eval_mul, Polynomial.eval_C]
        have h1 := hPQ a
        rw [hP_ev, hQ_ev] at h1
        exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left ha_ne
      have hlin_b : p₀ + (α b) ^ (p ^ m) * q₀ = 0 := by
        have hP_ev : P.eval (α b) = G.eval (α b) * p₀ := by rw [hp'G, hp'_C, Polynomial.eval_mul, Polynomial.eval_C]
        have hQ_ev : Q.eval (α b) = G.eval (α b) * q₀ := by rw [hq'G, hq'_C, Polynomial.eval_mul, Polynomial.eval_C]
        have h1 := hPQ b
        rw [hP_ev, hQ_ev] at h1
        exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hb_ne
      apply hβ_inj
      apply mul_right_cancel₀ hq0_ne
      linear_combination hlin_a - hlin_b
    have huniv : Fintype.card ι = S_G.card + S_L.card := by
      rw [← Finset.card_univ]
      exact (Finset.card_filter_add_card_filter_not (fun a : ι => G.eval (α a) = 0)).symm
    omega

/-- **Conjecture 1 (`t = 1` Staircase Step for `d = 3` GRS Codes)**:
If `U = grsSpace 3 u α` (`u` nowhere zero, `α` injective) has `1 ≤ m`, `9 ≤ |ι|`, and
`finrank K (U ⊙ U^(p^m)) ≤ 6`, then `|ι| ≤ p ^ m + 2`. -/
theorem grs_frobenius_pair_dim_le_six_length_bound
    {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [hp : Fact (Nat.Prime p)]
    {m : ℕ} (hm : 1 ≤ m)
    {u α : ι → K} (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (hN : 9 ≤ Fintype.card ι)
    (hdim : Module.finrank K (hadamardProd (grsSpace 3 u α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace 3 u α))) ≤ 6) :
    Fintype.card ι ≤ p ^ m + 2 := by
  have hpm2 : 2 ≤ p ^ m := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  by_cases hpm_eq2 : p ^ m = 2
  · exfalso; exact grs_three_frob_two_dim_gt_six hpm_eq2 hu hα (by omega) hdim
  have hpm3 : 3 ≤ p ^ m := by omega
  let τ := finiteFieldFrobEquiv K p m
  let W := hadamardProd (grsSpace 3 u α) (autTwist τ (grsSpace 3 u α))
  let w₂ : ι → K := fun a => u a * (u a) ^ (p ^ m)
  have hw₂ : ∀ a : ι, w₂ a ≠ 0 := fun a => mul_ne_zero (hu a) (pow_ne_zero _ (hu a))
  let polyOf : (Fin 3 → K) → K[X] := fun c => ∑ j : Fin 3, C (c j) * X ^ j.1
  have hpoly_deg : ∀ c : Fin 3 → K, (polyOf c).natDegree ≤ 2 := by
    intro c
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    have hj : j.1 ≤ 2 := by omega
    calc (C (c j) * X ^ j.1).natDegree ≤ (C (c j)).natDegree + (X ^ j.1).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j.1 := by simp [Polynomial.natDegree_C]
      _ ≤ 2 := by simpa using hj
  have hpoly_zero : ∀ c : Fin 3 → K, polyOf c = 0 → c = 0 := by
    intro c hc; ext j
    have := congrArg (fun Q : K[X] => Q.coeff j.1) hc
    simpa [polyOf, Polynomial.coeff_sum, Fin.val_inj] using this
  have hmem_grs : ∀ (A B : K[X]), A.natDegree ≤ 2 → B.natDegree ≤ 2 →
      (fun a => w₂ a * (A.eval (α a) + (α a) ^ (p ^ m) * B.eval (α a))) ∈ W := by
    intro A B hA hB
    have hA_mem : (fun a => u a * A.eval (α a)) ∈ grsSpace 3 u α :=
      (mem_grsSpace_iff 3 u α _).mpr ⟨A, by omega, fun a => rfl⟩
    have hB_mem : (fun a => u a * B.eval (α a)) ∈ grsSpace 3 u α :=
      (mem_grsSpace_iff 3 u α _).mpr ⟨B, by omega, fun a => rfl⟩
    have h1_mem : (fun a => (u a) ^ (p ^ m)) ∈ autTwist τ (grsSpace 3 u α) := by
      change (fun a => τ.symm ((u a) ^ (p ^ m))) ∈ grsSpace 3 u α
      have : (fun a => τ.symm ((u a) ^ (p ^ m))) = u := by
        ext a; rw [← finiteFieldFrobEquiv_apply K p m (u a)]; exact τ.symm_apply_apply (u a)
      rw [this]
      exact (mem_grsSpace_iff 3 u α u).mpr ⟨1, by simp, fun a => by simp⟩
    have hα_mem : (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m)) ∈ autTwist τ (grsSpace 3 u α) := by
      change (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m))) ∈ grsSpace 3 u α
      have : (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m))) = (fun a => u a * α a) := by
        ext a
        rw [map_mul, ← finiteFieldFrobEquiv_apply K p m (u a), ← finiteFieldFrobEquiv_apply K p m (α a),
          τ.symm_apply_apply, τ.symm_apply_apply]
      rw [this]
      exact (mem_grsSpace_iff 3 u α _).mpr ⟨X, by simp, fun a => by simp⟩
    have hm1 := mul_mem_hadamardProd hA_mem h1_mem
    have hm2 := mul_mem_hadamardProd hB_mem hα_mem
    have heq : (fun a => u a * A.eval (α a)) * (fun a => (u a) ^ (p ^ m)) +
        (fun a => u a * B.eval (α a)) * (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m)) =
        (fun a => w₂ a * (A.eval (α a) + (α a) ^ (p ^ m) * B.eval (α a))) := by
      ext a; simp only [Pi.add_apply, Pi.mul_apply, w₂]; ring
    rw [← heq]
    exact W.add_mem hm1 hm2
  let φ : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] W :=
    { toFun := fun ab => ⟨fun a => w₂ a * ((polyOf ab.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf ab.2).eval (α a)),
        hmem_grs _ _ (hpoly_deg ab.1) (hpoly_deg ab.2)⟩
      map_add' := fun x y => by
        ext a
        have hpa : polyOf (x.1 + y.1) = polyOf x.1 + polyOf y.1 := by
          simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
        have hpb : polyOf (x.2 + y.2) = polyOf x.2 + polyOf y.2 := by
          simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
        change w₂ a * ((polyOf (x.1 + y.1)).eval (α a) + (α a) ^ (p ^ m) * (polyOf (x.2 + y.2)).eval (α a)) =
          w₂ a * ((polyOf x.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf x.2).eval (α a)) +
          w₂ a * ((polyOf y.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf y.2).eval (α a))
        rw [hpa, hpb, Polynomial.eval_add, Polynomial.eval_add]; ring
      map_smul' := fun c x => by
        ext a
        have hpa : polyOf (c • x.1) = C c * polyOf x.1 := by
          simp [polyOf, Finset.mul_sum, map_mul, mul_assoc]
        have hpb : polyOf (c • x.2) = C c * polyOf x.2 := by
          simp [polyOf, Finset.mul_sum, map_mul, mul_assoc]
        change w₂ a * ((polyOf (c • x.1)).eval (α a) + (α a) ^ (p ^ m) * (polyOf (c • x.2)).eval (α a)) =
          c * (w₂ a * ((polyOf x.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf x.2).eval (α a)))
        rw [hpa, hpb, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]; ring }
  by_cases hker : LinearMap.ker φ = ⊥
  · -- Case 2: `φ` is injective, hence surjective onto `W` (`finrank = 6 ≥ finrank W`).
    have hsurj : Function.Surjective φ := by
      have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
      have hdom : Module.finrank K ((Fin 3 → K) × (Fin 3 → K)) = 6 := by
        simp [Module.finrank_prod]
      have hle_dom : Module.finrank K W ≤ 6 := hdim
      have hge_dom : 6 ≤ Module.finrank K W := by
        rw [← hdom]; exact φ.finrank_le_finrank_of_injective hinj
      have hrk : Module.finrank K (LinearMap.range φ) = Module.finrank K W := by
        rw [LinearMap.finrank_range_of_inj hinj, hdom]; omega
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq hrk
    have hbeta2_mem : ∀ i : ℕ, i < 3 →
        (fun a => w₂ a * ((α a) ^ i * (α a) ^ (2 * p ^ m))) ∈ W := by
      intro i hi
      have h1 : (fun a => u a * (α a) ^ i) ∈ grsSpace 3 u α :=
        (mem_grsSpace_iff 3 u α _).mpr ⟨X ^ i, by simpa using hi, fun a => by simp⟩
      have h2 : (fun a => (u a) ^ (p ^ m) * (α a) ^ (2 * p ^ m)) ∈ autTwist τ (grsSpace 3 u α) := by
        change (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (2 * p ^ m))) ∈ grsSpace 3 u α
        have hsimp : (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (2 * p ^ m))) =
            (fun a => u a * (α a) ^ 2) := by
          ext a
          rw [map_mul, ← finiteFieldFrobEquiv_apply K p m (u a)]
          have hpow2 : τ ((α a) ^ 2) = (α a) ^ (2 * p ^ m) := by
            rw [finiteFieldFrobEquiv_apply, ← pow_mul]
          rw [← hpow2, τ.symm_apply_apply, τ.symm_apply_apply]
        rw [hsimp]
        exact (mem_grsSpace_iff 3 u α _).mpr ⟨X ^ 2, by simp, fun a => by simp⟩
      have hm := mul_mem_hadamardProd h1 h2
      have heq : (fun a => u a * (α a) ^ i) * (fun a => (u a) ^ (p ^ m) * (α a) ^ (2 * p ^ m)) =
          (fun a => w₂ a * ((α a) ^ i * (α a) ^ (2 * p ^ m))) := by
        ext a; simp only [Pi.mul_apply, w₂]; ring
      rwa [heq] at hm
    obtain ⟨⟨cA0, cB0⟩, h0⟩ := hsurj ⟨_, hbeta2_mem 0 (by omega)⟩
    obtain ⟨⟨cA1, cB1⟩, h1⟩ := hsurj ⟨_, hbeta2_mem 1 (by omega)⟩
    obtain ⟨⟨cA2, cB2⟩, h2⟩ := hsurj ⟨_, hbeta2_mem 2 (by omega)⟩
    let A₀ := polyOf cA0; let B₀ := polyOf cB0
    let A₁ := polyOf cA1; let B₁ := polyOf cB1
    let A₂ := polyOf cA2; let B₂ := polyOf cB2
    have hA₀ : A₀.natDegree ≤ 2 := hpoly_deg cA0
    have hB₀ : B₀.natDegree ≤ 2 := hpoly_deg cB0
    have hA₁ : A₁.natDegree ≤ 2 := hpoly_deg cA1
    have hB₁ : B₁.natDegree ≤ 2 := hpoly_deg cB1
    have hA₂ : A₂.natDegree ≤ 2 := hpoly_deg cA2
    have hB₂ : B₂.natDegree ≤ 2 := hpoly_deg cB2
    have heq0 : ∀ a : ι, (α a) ^ (2 * p ^ m) = A₀.eval (α a) + (α a) ^ (p ^ m) * B₀.eval (α a) := by
      intro a
      have ha := congr_fun (congrArg Subtype.val h0) a
      simpa [φ, w₂] using (mul_left_cancel₀ (hw₂ a) (by simpa [φ] using ha)).symm
    have heq1 : ∀ a : ι, α a * (α a) ^ (2 * p ^ m) = A₁.eval (α a) + (α a) ^ (p ^ m) * B₁.eval (α a) := by
      intro a
      have ha := congr_fun (congrArg Subtype.val h1) a
      simpa [φ, w₂] using (mul_left_cancel₀ (hw₂ a) (by simpa [φ] using ha)).symm
    have heq2 : ∀ a : ι, (α a) ^ 2 * (α a) ^ (2 * p ^ m) = A₂.eval (α a) + (α a) ^ (p ^ m) * B₂.eval (α a) := by
      intro a
      have ha := congr_fun (congrArg Subtype.val h2) a
      simpa [φ, w₂] using (mul_left_cancel₀ (hw₂ a) (by simpa [φ] using ha)).symm
    let P₁ : K[X] := X * A₀ - A₁
    let Q₁ : K[X] := X * B₀ - B₁
    let P₂ : K[X] := X * A₁ - A₂
    let Q₂ : K[X] := X * B₁ - B₂
    have hP₁_deg : P₁.natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp; omega)) (by omega))
    have hQ₁_deg : Q₁.natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp; omega)) (by omega))
    have hP₂_deg : P₂.natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp; omega)) (by omega))
    have hQ₂_deg : Q₂.natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_trans Polynomial.natDegree_mul_le (by simp; omega)) (by omega))
    have hPQ1 : ∀ a : ι, P₁.eval (α a) + (α a) ^ (p ^ m) * Q₁.eval (α a) = 0 := by
      intro a
      simp only [P₁, Q₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      linear_combination α a * (heq0 a).symm - (heq1 a).symm
    have hPQ2 : ∀ a : ι, P₂.eval (α a) + (α a) ^ (p ^ m) * Q₂.eval (α a) = 0 := by
      intro a
      simp only [P₂, Q₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have hpow : (α a) ^ 2 * (α a) ^ (2 * p ^ m) = α a * (α a * (α a) ^ (2 * p ^ m)) := by ring
      linear_combination α a * (heq1 a).symm - (heq2 a).symm + hpow
    have hβ_inj : Function.Injective (fun a : ι => (α a) ^ (p ^ m)) := by
      intro a b hab
      apply hα
      exact τ.injective (by simpa [τ, finiteFieldFrobEquiv_apply] using hab)
    by_cases hne1 : P₁ ≠ 0 ∨ Q₁ ≠ 0
    · exact grs_pair_eliminator_bound hpm3 hα hβ_inj hN hA₀ hB₀ hP₁_deg hQ₁_deg hne1 heq0 hPQ1
    · push Not at hne1
      by_cases hne2 : P₂ ≠ 0 ∨ Q₂ ≠ 0
      · exact grs_pair_eliminator_bound hpm3 hα hβ_inj hN hA₀ hB₀ hP₂_deg hQ₂_deg hne2 heq0 hPQ2
      · push Not at hne2
        have hA_eq : X ^ 2 * A₀ = A₂ := by
          have h1 : X * A₀ = A₁ := sub_eq_zero.mp hne1.1
          have h2 : X * A₁ = A₂ := sub_eq_zero.mp hne2.1
          rw [← h2, ← h1]; ring
        have hB_eq : X ^ 2 * B₀ = B₂ := by
          have h1 : X * B₀ = B₁ := sub_eq_zero.mp hne1.2
          have h2 : X * B₁ = B₂ := sub_eq_zero.mp hne2.2
          rw [← h2, ← h1]; ring
        have hA₀_deg0 : A₀.natDegree = 0 := by
          by_cases hA0 : A₀ = 0
          · simp [hA0]
          · have hmul := Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hA0
            rw [hA_eq, Polynomial.natDegree_X_pow] at hmul
            omega
        have hB₀_deg0 : B₀.natDegree = 0 := by
          by_cases hB0 : B₀ = 0
          · simp [hB0]
          · have hmul := Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hB0
            rw [hB_eq, Polynomial.natDegree_X_pow] at hmul
            omega
        let a₀ := A₀.coeff 0
        let b₀ := B₀.coeff 0
        have hA₀_C : A₀ = C a₀ := Polynomial.eq_C_of_natDegree_eq_zero hA₀_deg0
        have hB₀_C : B₀ = C b₀ := Polynomial.eq_C_of_natDegree_eq_zero hB₀_deg0
        let Q_quad : K[X] := X ^ 2 - C b₀ * X - C a₀
        have hQ_ne : Q_quad ≠ 0 := by
          intro hQ0
          have hdeg : Q_quad.natDegree = 2 := by
            have hlin : (C b₀ * X + C a₀).natDegree ≤ 1 := by
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
              exact le_trans Polynomial.natDegree_mul_le (by simp)
            have hsub : Q_quad = X ^ 2 - (C b₀ * X + C a₀) := by simp only [Q_quad]; ring
            rw [hsub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa [Polynomial.natDegree_X_pow] using hlin)]
            exact Polynomial.natDegree_X_pow 2
          rw [hQ0, Polynomial.natDegree_zero] at hdeg
          omega
        have hQ_eval : ∀ a : ι, Q_quad.eval ((α a) ^ (p ^ m)) = 0 := by
          intro a
          have ha := heq0 a
          rw [hA₀_C, hB₀_C, Polynomial.eval_C, Polynomial.eval_C] at ha
          have hpow2 : (α a) ^ (2 * p ^ m) = ((α a) ^ (p ^ m)) ^ 2 := by rw [← pow_mul, mul_comm]
          simp only [Q_quad, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          linear_combination hpow2.symm - ha.symm
        have hle2 : Fintype.card ι ≤ Q_quad.natDegree :=
          card_le_natDegree_of_eval_vanish hβ_inj hQ_ne hQ_eval
        have hdeg_le : Q_quad.natDegree ≤ 2 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by simp)
        omega
  · -- Case 1: `ker φ ≠ ⊥`
    obtain ⟨⟨cA, cB⟩, hmem_ker, hne_ker⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let A := polyOf cA
    let B := polyOf cB
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra h
      push Not at h
      exact hne_ker (Prod.ext (hpoly_zero cA h.1) (hpoly_zero cB h.2))
    let P : K[X] := A + X ^ (p ^ m) * B
    have hP_deg : P.natDegree ≤ p ^ m + 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (hpoly_deg cA) (by omega)) ?_)
      calc (X ^ (p ^ m) * B).natDegree ≤ (X ^ (p ^ m)).natDegree + B.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ p ^ m + 2 := by simp; exact hpoly_deg cB
    have hP_ne : P ≠ 0 := by
      by_cases hB0 : B = 0
      · have hA0 : A ≠ 0 := hAB_ne.resolve_right (not_not.mpr hB0)
        simpa [P, hB0] using hA0
      · intro hP0
        have hA_eq : A = -(X ^ (p ^ m) * B) := eq_neg_of_add_eq_zero_left hP0
        have hdeg_eq : A.natDegree = (X ^ (p ^ m) * B).natDegree := by
          rw [hA_eq, Polynomial.natDegree_neg]
        rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hB0,
          Polynomial.natDegree_X_pow] at hdeg_eq
        have hA2 : A.natDegree ≤ 2 := hpoly_deg cA
        omega
    have hP_eval : ∀ a : ι, P.eval (α a) = 0 := by
      intro a
      have ha := congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hmem_ker)) a
      have ha'' := (by simpa [φ] using ha : w₂ a = 0 ∨ _).resolve_left (hw₂ a)
      simpa [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using ha''
    exact le_trans (card_le_natDegree_of_eval_vanish hα hP_ne hP_eval) hP_deg


lemma grsSpace_finrank {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (d : ℕ) (u α : ι → K) (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (hd : d ≤ Fintype.card ι) :
    Module.finrank K (grsSpace d u α) = d := by
  have hle : Module.finrank K (grsSpace d u α) ≤ d := by
    unfold grsSpace
    refine le_trans (finrank_span_le_card _) ?_
    simpa using Finset.card_image_le.trans (by simp)
  have hge : d ≤ Module.finrank K (grsSpace d u α) := by
    let v : Fin d → grsSpace d u α := fun j =>
      ⟨fun a => u a * (α a) ^ j.1, Submodule.subset_span ⟨j, rfl⟩⟩
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hsum : ∑ i : Fin d, c i • (fun a => u a * (α a) ^ i.1) = 0 := by
        have h0 := congrArg Subtype.val hc
        simpa [v] using h0
      let P : K[X] := ∑ i : Fin d, C (c i) * X ^ i.1
      have hP_deg : P.natDegree < Fintype.card ι := by
        have hsup : (Finset.univ : Finset (Fin d)).sup (fun i => (C (c i) * X ^ i.1).natDegree) < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · exact Fin.elim0 j
          · rw [Finset.sup_lt_iff hd_pos]
            intro i _
            have hi : i.1 < d := i.2
            calc (C (c i) * X ^ i.1).natDegree ≤ (C (c i)).natDegree + (X ^ i.1).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + i.1 := by simp [Polynomial.natDegree_C]
              _ < d := by simp [hi]
        exact lt_of_lt_of_le (lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) hsup) hd
      have hP_eval : ∀ a : ι, P.eval (α a) = 0 := by
        intro a
        have ha := congr_fun hsum a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
        have ha' : u a * (∑ i : Fin d, c i * (α a) ^ i.1) = 0 := by
          simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using ha
        have hsum0 := (mul_eq_zero.mp ha').resolve_left (hu a)
        dsimp only [P]; rw [← Polynomial.coe_evalRingHom, map_sum]; simpa using hsum0
      have hP0 := poly_zero_of_eval_vanish_on_image hα hP_deg hP_eval
      have hcoeff := congrArg (fun Q : K[X] => Q.coeff j.1) hP0
      simpa [P, Polynomial.coeff_sum, Fin.val_inj] using hcoeff
    simpa using hli.fintype_card_le_finrank
  omega

lemma grsSpace_isMDS {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (d : ℕ) (u α : ι → K) (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (hd : d ≤ Fintype.card ι) :
    IsMDS (grsSpace d u α) := by
  intro v hv hv0
  obtain ⟨f, hf_deg, hvf⟩ := (mem_grsSpace_iff d u α v).mp hv
  have hf_ne : f ≠ 0 := by
    intro hf0; apply hv0; ext a; simp [hvf a, hf0]
  have hsub : (Finset.univ.filter (fun a : ι => v a = 0)).image α ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have hva : v a = 0 := (Finset.mem_filter.mp ha).2
    rw [hvf a] at hva
    have hfa : f.eval (α a) = 0 := (mul_eq_zero.mp hva).resolve_left (hu a)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr hfa)
  have hle1 : (Finset.univ.filter (fun a : ι => v a = 0)).card ≤ f.natDegree := by
    calc (Finset.univ.filter (fun a : ι => v a = 0)).card
        = ((Finset.univ.filter (fun a : ι => v a = 0)).image α).card :=
          (Finset.card_image_of_injective _ hα).symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  have hf_lt : f.natDegree < d := hf_deg.resolve_left hf_ne
  rw [grsSpace_finrank d u α hu hα hd]
  omega

lemma mds_listHadamardProd_base_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (B : Submodule K (ι → K)) (hfullB : HasFullSupport B) (L : List (Submodule K (ι → K)))
    (hL : ∀ C ∈ L, 1 ≤ Module.finrank K C ∧ IsMDS C ∧ HasFullSupport C) :
    min (Fintype.card ι) (Module.finrank K B + (L.map fun C : Submodule K (ι → K) => Module.finrank K C - 1).sum) ≤
      Module.finrank K (listHadamardProd (L ++ [B])) := by
  induction L with
  | nil =>
    simp [listHadamardProd]; exact Or.inr le_rfl
  | cons C rest ih =>
    have hC := hL C List.mem_cons_self
    have hrest : ∀ D ∈ rest, 1 ≤ Module.finrank K D ∧ IsMDS D ∧ HasFullSupport D :=
      fun D hD => hL D (List.mem_cons_of_mem _ hD)
    have hih := ih hrest
    have hfull_tail : HasFullSupport (listHadamardProd (rest ++ [B])) := by
      refine hasFullSupport_listHadamardProd (rest ++ [B]) (by simp) fun D hD => ?_
      simp only [List.mem_append, List.mem_singleton] at hD
      rcases hD with hD | rfl
      · exact (hrest D hD).2.2
      · exact hfullB
    rw [List.cons_append, listHadamardProd_cons_of_nonempty C (rest ++ [B]) (by simp)]
    have hstep := mds_hadamardProd_lower_bound C (listHadamardProd (rest ++ [B])) hC.1 hC.2.1 hfull_tail
    have hC1 : 1 ≤ Module.finrank K C := hC.1
    simp only [List.map_cons, List.sum_cons]
    omega

lemma autTwist_hadamardProd {K ι : Type*} [Field K] [Fintype ι]
    (τ : K ≃+* K) (A B : Submodule K (ι → K)) :
    autTwist τ (hadamardProd A B) = hadamardProd (autTwist τ A) (autTwist τ B) := by
  apply le_antisymm
  · intro x hx
    have hstep : ∀ y ∈ hadamardProd A B,
        (fun a => τ (y a)) ∈ hadamardProd (autTwist τ A) (autTwist τ B) := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ => (fun a => τ (y a)) ∈ hadamardProd (autTwist τ A) (autTwist τ B))
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨u, hu, v, hv, rfl⟩
        have hu' : (fun a => τ (u a)) ∈ autTwist τ A := by
          change (fun a => τ.symm (τ (u a))) ∈ A; simpa using hu
        have hv' : (fun a => τ (v a)) ∈ autTwist τ B := by
          change (fun a => τ.symm (τ (v a))) ∈ B; simpa using hv
        have heq : (fun a => τ (u a)) * (fun a => τ (v a)) = (fun a => τ ((u * v) a)) := by
          ext a; simp [map_mul]
        rw [← heq]
        exact mul_mem_hadamardProd hu' hv'
      · convert Submodule.zero_mem _ using 1; ext a; simp
      · intro u v _ _ hu' hv'
        convert Submodule.add_mem _ hu' hv' using 1; ext a; simp [map_add]
      · intro c u _ hu'
        convert Submodule.smul_mem _ (τ c) hu' using 1; ext a; simp [map_mul]
    have hx' := hstep (fun a => τ.symm (x a)) hx
    convert hx' using 1; ext a; simp
  · rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change (fun a => τ.symm ((u * v) a)) ∈ hadamardProd A B
    have heq : (fun a => τ.symm ((u * v) a)) = (fun a => τ.symm (u a)) * (fun a => τ.symm (v a)) := by
      ext a; simp [map_mul]
    rw [heq]
    exact mul_mem_hadamardProd hu hv

/-- **Conjecture 1 (`t = 1` Staircase Jump for `d = 3` GRS Codes, `s_p(k) ≥ 3`)**:
For any `d = 3` GRS code `U = grsSpace 3 u α` (`u` nowhere zero, `α` injective) of length
`9 ≤ |ι|` over `K` of characteristic `p`, if `U` is weighted `k`-self-orthogonal (`k < |K|`,
`s_p(k) ≥ 3`, with two distinct nonzero base-`p` digit positions `r₁ < r₂`) and
`|ι| > p ^ (r₂ - r₁) + 2`, then the bound strictly improves by one more step to:
  `s_p(k) * 3 ≤ |ι| + s_p(k) - 4`. -/
theorem grs_padic_strict_dim3_jump {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w u α : ι → K} (hw : ∀ a : ι, w a ≠ 0) (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    {k : ℕ} (hk : k < Fintype.card K)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hs3 : 3 ≤ padicDigitSum p k)
    (hN : 9 ≤ Fintype.card ι)
    (hN_gt : p ^ (r₂ - r₁) + 2 < Fintype.card ι)
    (hpow : ∀ x ∈ grsSpace 3 u α, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * 3 ≤ Fintype.card ι + padicDigitSum p k - 4 := by
  have : Fact p.Prime := ⟨hp⟩
  let U := grsSpace 3 u α
  have hU_dim : Module.finrank K U = 3 := grsSpace_finrank 3 u α hu hα (by omega)
  have hU_mds : IsMDS U := grsSpace_isMDS 3 u α hu hα (by omega)
  let elist := padicExpList p k
  let s := padicDigitSum p k
  have hlen : elist.length = s := padicExpList_length p k
  have hmem1 : r₁ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd1)
  have hmem2 : r₂ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd2)
  have hmem2' : r₂ ∈ elist.erase r₁ := (List.mem_erase_of_ne (ne_of_gt hr12)).mpr hmem2
  let rest := (elist.erase r₁).erase r₂
  have hperm1 : elist.Perm (r₁ :: elist.erase r₁) := List.perm_cons_erase hmem1
  have hperm2 : (elist.erase r₁).Perm (r₂ :: rest) := List.perm_cons_erase hmem2'
  have hperm_all : elist.Perm (rest ++ [r₁, r₂]) :=
    hperm1.trans ((hperm2.cons r₁).trans (List.perm_append_comm (l₁ := [r₁, r₂]) (l₂ := rest)))
  let L := elist.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
  let L_rest := rest.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
  let C₁ := autTwist (finiteFieldFrobEquiv K p r₁) U
  let C₂ := autTwist (finiteFieldFrobEquiv K p r₂) U
  let B := hadamardProd C₁ C₂
  have hlist_eq : listHadamardProd L = listHadamardProd (L_rest ++ [B]) := by
    have hpermL : L.Perm (L_rest ++ [C₁, C₂]) := by
      simpa [L, L_rest, C₁, C₂, List.map_append] using hperm_all.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
    rw [listHadamardProd_perm hpermL]
    clear hpermL
    induction L_rest with
    | nil => simp [listHadamardProd, B]
    | cons X xs ih =>
      rw [List.cons_append, List.cons_append,
        listHadamardProd_cons_of_nonempty X (xs ++ [C₁, C₂]) (by simp),
        listHadamardProd_cons_of_nonempty X (xs ++ [B]) (by simp), ih]
  have hB_dim : 7 ≤ Module.finrank K B := by
    have hC2_eq : C₂ = autTwist (finiteFieldFrobEquiv K p r₁)
        (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U) := by
      dsimp only [C₂]
      rw [← autTwist_finiteFieldFrobEquiv_add, Nat.sub_add_cancel (le_of_lt hr12)]
    have hB_eq : B = autTwist (finiteFieldFrobEquiv K p r₁)
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) := by
      dsimp only [B, C₁]
      rw [hC2_eq, autTwist_hadamardProd]
    have hfin_eq : Module.finrank K B = Module.finrank K
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) := by
      rw [hB_eq, finrank_autTwist]
    by_contra hlt
    push Not at hlt
    have hle6 : Module.finrank K
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) ≤ 6 := by omega
    have hbd := grs_frobenius_pair_dim_le_six_length_bound (by omega : 1 ≤ r₂ - r₁) hu hα hN hle6
    omega
  have hU_full : HasFullSupport U := by
    intro a
    refine ⟨u, (mem_grsSpace_iff 3 u α u).mpr ⟨1, by simp, fun b => by simp⟩, hu a⟩
  have hB_full : HasFullSupport B := by
    intro a
    have h1 : (fun b => (u b) ^ (p ^ r₁)) ∈ C₁ := by
      change (fun b => (finiteFieldFrobEquiv K p r₁).symm ((u b) ^ (p ^ r₁))) ∈ U
      have : (fun b => (finiteFieldFrobEquiv K p r₁).symm ((u b) ^ (p ^ r₁))) = u := by
        ext b; rw [← finiteFieldFrobEquiv_apply K p r₁ (u b)]; exact (finiteFieldFrobEquiv K p r₁).symm_apply_apply _
      rw [this]; exact (mem_grsSpace_iff 3 u α u).mpr ⟨1, by simp, fun b => by simp⟩
    have h2 : (fun b => (u b) ^ (p ^ r₂)) ∈ C₂ := by
      change (fun b => (finiteFieldFrobEquiv K p r₂).symm ((u b) ^ (p ^ r₂))) ∈ U
      have : (fun b => (finiteFieldFrobEquiv K p r₂).symm ((u b) ^ (p ^ r₂))) = u := by
        ext b; rw [← finiteFieldFrobEquiv_apply K p r₂ (u b)]; exact (finiteFieldFrobEquiv K p r₂).symm_apply_apply _
      rw [this]; exact (mem_grsSpace_iff 3 u α u).mpr ⟨1, by simp, fun b => by simp⟩
    exact ⟨_, mul_mem_hadamardProd h1 h2, mul_ne_zero (pow_ne_zero _ (hu a)) (pow_ne_zero _ (hu a))⟩
  have hL_rest_mds : ∀ C ∈ L_rest, 1 ≤ Module.finrank K C ∧ IsMDS C ∧ HasFullSupport C := by
    intro C hC
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
    exact ⟨by rw [finrank_autTwist, hU_dim]; omega, isMDS_autTwist _ hU_mds, hasFullSupport_autTwist _ hU_full⟩
  have hlow := mds_listHadamardProd_base_lower_bound B hB_full L_rest hL_rest_mds
  have hsum_rest : (L_rest.map fun C : Submodule K (ι → K) => Module.finrank K C - 1).sum = 2 * rest.length := by
    have hrep : L_rest.map (fun C : Submodule K (ι → K) => Module.finrank K C - 1) =
        List.replicate rest.length 2 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp [L_rest], fun x hx => ?_⟩
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
      rw [finrank_autTwist, hU_dim]
    rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm]
  have hrest_len : rest.length = s - 2 := by
    have hlen_perm := hperm_all.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen_perm
    omega
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hw_ne : w ≠ 0 := fun h => hw (Classical.arbitrary ι) (congr_fun h _)
  have hup : Module.finrank K (listHadamardProd L) ≤ Fintype.card ι - 1 :=
    finrank_le_card_sub_one_of_orth_ne_zero hw_ne (listHadamardProd L) (padic_frobenius_polarization w U hk hpow)
  rw [hlist_eq] at hup
  rw [hsum_rest, hrest_len] at hlow
  omega



lemma grs_general_frob_small_dim_gt {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [hp : Fact (Nat.Prime p)]
    {d m : ℕ} (hd3 : 3 ≤ d) (hm : 1 ≤ m) (hpm_le : p ^ m ≤ d)
    {u α : ι → K} (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (hN : 2 * d + 1 ≤ Fintype.card ι) :
    ¬ Module.finrank K (hadamardProd (grsSpace d u α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace d u α))) ≤ 2 * d := by
  let τ := finiteFieldFrobEquiv K p m
  let W := hadamardProd (grsSpace d u α) (autTwist τ (grsSpace d u α))
  let w₂ : ι → K := fun a => u a * (u a) ^ (p ^ m)
  have hw₂ : ∀ a : ι, w₂ a ≠ 0 := fun a => mul_ne_zero (hu a) (pow_ne_zero _ (hu a))
  have hpm2 : 2 ≤ p ^ m := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  let v : Fin (2 * d + 1) → ι → K := fun j a => w₂ a * (α a) ^ j.1
  have hv_mem : ∀ j : Fin (2 * d + 1), v j ∈ W := by
    intro j
    have hpow_mem : ∀ i : ℕ, i < d → (fun a => u a * (α a) ^ i) ∈ grsSpace d u α := by
      intro i hi
      rw [mem_grsSpace_iff]
      refine ⟨X ^ i, Or.inr ?_, fun a => by simp⟩
      simpa using hi
    have hpow_twist : ∀ r : ℕ, r < d → (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m * r)) ∈ autTwist τ (grsSpace d u α) := by
      intro r hr
      change (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m * r))) ∈ grsSpace d u α
      have hsimp : (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m * r))) =
          (fun a => u a * (α a) ^ r) := by
        ext a
        rw [map_mul]
        have h1 : τ (u a) = (u a) ^ (p ^ m) := finiteFieldFrobEquiv_apply K p m (u a)
        have h2 : τ ((α a) ^ r) = (α a) ^ (p ^ m * r) := by
          rw [finiteFieldFrobEquiv_apply, ← pow_mul, mul_comm]
        rw [← h1, ← h2, τ.symm_apply_apply, τ.symm_apply_apply]
      rw [hsimp]
      exact hpow_mem r hr
    have hmul_eq : ∀ i r : ℕ, i < d → r < d → i + p ^ m * r = j.1 → v j ∈ W := by
      intro i r hi hr hij
      have hmem := mul_mem_hadamardProd (hpow_mem i hi) (hpow_twist r hr)
      have heq : (fun a => u a * (α a) ^ i) * (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m * r)) = v j := by
        ext a
        simp only [Pi.mul_apply, v, w₂]
        rw [← hij, pow_add]
        ring
      rwa [heq] at hmem
    by_cases hlt : j.1 < d * p ^ m
    · have hr : j.1 / p ^ m < d := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (p ^ m) d]; exact hlt)
      have hi : j.1 % p ^ m < d := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hpm_le
      exact hmul_eq (j.1 % p ^ m) (j.1 / p ^ m) hi hr (by rw [add_comm]; exact Nat.div_add_mod j.1 (p ^ m))
    · have hpm_eq2 : p ^ m = 2 := by
        have hj_le : j.1 ≤ 2 * d := by omega
        have hge : d * p ^ m ≤ 2 * d := le_trans (le_of_not_gt hlt) hj_le
        nlinarith
      have hj_eq : j.1 = 2 * d := by
        have hj_le : j.1 ≤ 2 * d := by omega
        have hge : 2 * d ≤ j.1 := by have hle' := le_of_not_gt hlt; rw [hpm_eq2, mul_comm] at hle'; exact hle'
        omega
      exact hmul_eq 2 (d - 1) (by omega) (by omega) (by rw [hpm_eq2, hj_eq]; omega)
  let wVec : Fin (2 * d + 1) → W := fun j => ⟨v j, hv_mem j⟩
  have hli : LinearIndependent K wVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ i : Fin (2 * d + 1), c i • v i = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa [wVec] using h0
    let P : K[X] := ∑ i : Fin (2 * d + 1), C (c i) * X ^ i.1
    have hP_deg : P.natDegree < Fintype.card ι := by
      have hsup : (Finset.univ : Finset (Fin (2 * d + 1))).sup (fun i => (C (c i) * X ^ i.1).natDegree) ≤ 2 * d := by
        refine Finset.sup_le fun i _ => ?_
        have hi : i.1 ≤ 2 * d := by omega
        calc (C (c i) * X ^ i.1).natDegree ≤ (C (c i)).natDegree + (X ^ i.1).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + i.1 := by simp [Polynomial.natDegree_C]
          _ ≤ 2 * d := by simp [hi]
      exact lt_of_le_of_lt (le_trans (Polynomial.natDegree_sum_le _ _) hsup) (by omega)
    have hP_eval : ∀ a : ι, P.eval (α a) = 0 := by
      intro a
      have ha := congr_fun hsum a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at ha
      have ha' : w₂ a * (∑ i : Fin (2 * d + 1), c i * (α a) ^ i.1) = 0 := by
        simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using ha
      have hsum0 := (mul_eq_zero.mp ha').resolve_left (hw₂ a)
      dsimp only [P]; rw [← Polynomial.coe_evalRingHom, map_sum]; simpa using hsum0
    have hP0 := poly_zero_of_eval_vanish_on_image hα hP_deg hP_eval
    have hcoeff := congrArg (fun Q : K[X] => Q.coeff j.1) hP0
    simpa [P, Polynomial.coeff_sum, Fin.val_inj] using hcoeff
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  change 2 * d + 1 ≤ Module.finrank K W at hle
  intro hdim
  change Module.finrank K W ≤ 2 * d at hdim
  omega

private lemma grs_pair_eliminator_bound_gen {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {d p m : ℕ} (hd3 : 3 ≤ d) (hpm_gt : d + 1 ≤ p ^ m)
    {α : ι → K} (hα : Function.Injective α)
    (hβ_inj : Function.Injective (fun a : ι => (α a) ^ (p ^ m)))
    (hN : 3 * d ≤ Fintype.card ι)
    {A₀ B₀ A_last B_last P Q : K[X]}
    (hA₀ : A₀.natDegree ≤ d - 1) (hB₀ : B₀.natDegree ≤ d - 1)
    (hAlast : A_last.natDegree ≤ d - 1) (hBlast : B_last.natDegree ≤ d - 1)
    (hPd : P.natDegree ≤ d) (hQd : Q.natDegree ≤ d)
    (hne : P ≠ 0 ∨ Q ≠ 0)
    (heq0 : ∀ a : ι, (α a) ^ (2 * p ^ m) = A₀.eval (α a) + (α a) ^ (p ^ m) * B₀.eval (α a))
    (heq_last : ∀ a : ι, (α a) ^ (d - 1) * (α a) ^ (2 * p ^ m) = A_last.eval (α a) + (α a) ^ (p ^ m) * B_last.eval (α a))
    (hPQ : ∀ a : ι, P.eval (α a) + (α a) ^ (p ^ m) * Q.eval (α a) = 0) :
    Fintype.card ι ≤ p ^ m + 2 := by
  let G := EuclideanDomain.gcd P Q
  have hG_ne : G ≠ 0 := by
    intro hG0
    have hP0 : P = 0 := zero_dvd_iff.mp (hG0 ▸ EuclideanDomain.gcd_dvd_left P Q)
    have hQ0 : Q = 0 := zero_dvd_iff.mp (hG0 ▸ EuclideanDomain.gcd_dvd_right P Q)
    rcases hne with h | h <;> exact h (by assumption)
  obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hp'G : P = G * p' := hp'
  have hq'G : Q = G * q' := hq'
  have hcop : IsCoprime p' q' := by
    have huv := EuclideanDomain.gcd_eq_gcd_ab P Q
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    apply mul_left_cancel₀ hG_ne
    calc G * (EuclideanDomain.gcdA P Q * p' + EuclideanDomain.gcdB P Q * q')
        = EuclideanDomain.gcdA P Q * (G * p') + EuclideanDomain.gcdB P Q * (G * q') := by ring
      _ = EuclideanDomain.gcdA P Q * P + EuclideanDomain.gcdB P Q * Q := by rw [← hp'G, ← hq'G]
      _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by ring
      _ = G * 1 := by rw [mul_one]; exact huv.symm
  have hp'_deg : G.natDegree + p'.natDegree ≤ d := by
    by_cases hp0 : p' = 0
    · simp only [hp0, Polynomial.natDegree_zero, add_zero]
      have hP0 : P = 0 := by rw [hp'G, hp0, mul_zero]
      have hQ_ne : Q ≠ 0 := hne.resolve_left (not_not.mpr hP0)
      exact le_trans (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right P Q) hQ_ne) hQd
    · have hP_ne : P ≠ 0 := by rw [hp'G]; exact mul_ne_zero hG_ne hp0
      rw [← Polynomial.natDegree_mul hG_ne hp0, ← hp'G]; exact hPd
  have hq'_deg : G.natDegree + q'.natDegree ≤ d := by
    by_cases hq0 : q' = 0
    · simp only [hq0, Polynomial.natDegree_zero, add_zero]
      have hQ0 : Q = 0 := by rw [hq'G, hq0, mul_zero]
      have hP_ne : P ≠ 0 := hne.resolve_right (not_not.mpr hQ0)
      exact le_trans (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P Q) hP_ne) hPd
    · have hQ_ne : Q ≠ 0 := by rw [hq'G]; exact mul_ne_zero hG_ne hq0
      rw [← Polynomial.natDegree_mul hG_ne hq0, ← hq'G]; exact hQd
  let S_poly : K[X] := p' ^ 2 + B₀ * p' * q' - A₀ * q' ^ 2
  have hS_eval : ∀ a : ι, (G * S_poly).eval (α a) = 0 := by
    intro a
    have hP_ev : P.eval (α a) = G.eval (α a) * p'.eval (α a) := by rw [hp'G, Polynomial.eval_mul]
    have hQ_ev : Q.eval (α a) = G.eval (α a) * q'.eval (α a) := by rw [hq'G, Polynomial.eval_mul]
    have h1 : G.eval (α a) * p'.eval (α a) + (α a) ^ (p ^ m) * (G.eval (α a) * q'.eval (α a)) = 0 := by
      have := hPQ a; rwa [hP_ev, hQ_ev] at this
    have h2 : (α a) ^ (2 * p ^ m) = A₀.eval (α a) + (α a) ^ (p ^ m) * B₀.eval (α a) := heq0 a
    have hpow2 : (α a) ^ (2 * p ^ m) = ((α a) ^ (p ^ m)) ^ 2 := by rw [← pow_mul, mul_comm]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, S_poly]
    linear_combination (p'.eval (α a) + (B₀.eval (α a) - (α a) ^ (p ^ m)) * q'.eval (α a)) * h1 -
      G.eval (α a) * q'.eval (α a) ^ 2 * h2.symm +
      G.eval (α a) * q'.eval (α a) ^ 2 * hpow2
  have hS_deg : (G * S_poly).natDegree ≤ 3 * d - 1 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hS1 : (p' ^ 2).natDegree ≤ 2 * p'.natDegree := by
      rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
    have hS2 : (B₀ * p' * q').natDegree ≤ (d - 1) + p'.natDegree + q'.natDegree := by
      calc (B₀ * p' * q').natDegree ≤ (B₀ * p').natDegree + q'.natDegree := Polynomial.natDegree_mul_le
        _ ≤ B₀.natDegree + p'.natDegree + q'.natDegree := by gcongr; exact Polynomial.natDegree_mul_le
        _ ≤ (d - 1) + p'.natDegree + q'.natDegree := by gcongr
    have hS3 : (A₀ * q' ^ 2).natDegree ≤ (d - 1) + 2 * q'.natDegree := by
      calc (A₀ * q' ^ 2).natDegree ≤ A₀.natDegree + (q' ^ 2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (d - 1) + 2 * q'.natDegree := by
          gcongr; rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
    have hS_nat : S_poly.natDegree ≤ max (2 * p'.natDegree)
        (max ((d - 1) + p'.natDegree + q'.natDegree) ((d - 1) + 2 * q'.natDegree)) := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans hS3 (le_max_right _ _ |>.trans (le_max_right _ _))))
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans hS1 (le_max_left _ _))
        (le_trans hS2 (le_max_left _ _ |>.trans (le_max_right _ _))))
    omega
  have hGS0 : G * S_poly = 0 := poly_zero_of_eval_vanish_on_image hα (by omega) hS_eval
  have hS0 : S_poly = 0 := (mul_eq_zero.mp hGS0).resolve_left hG_ne
  have hq'_unit : IsUnit q' := coprime_quadratic_poly_isUnit hcop hS0
  have hq'_ne : q' ≠ 0 := hq'_unit.ne_zero
  have hq'_deg0 : q'.natDegree = 0 := by
    have hdvd1 : q' ∣ (1 : K[X]) := hq'_unit.dvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
    simpa using hle
  have hlin_ne : p' + X ^ (p ^ m) * q' ≠ 0 := by
    intro hlin0
    have hp'_eq : p' = -(X ^ (p ^ m) * q') := eq_neg_of_add_eq_zero_left hlin0
    have hp'_deg_eq : p'.natDegree = p ^ m := by
      rw [hp'_eq, Polynomial.natDegree_neg,
        Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq'_ne,
        Polynomial.natDegree_X_pow, hq'_deg0, add_zero]
    omega
  by_cases hG2 : G.natDegree ≤ 2
  · have hprod_ne : G * (p' + X ^ (p ^ m) * q') ≠ 0 := mul_ne_zero hG_ne hlin_ne
    have hprod_eval : ∀ a : ι, (G * (p' + X ^ (p ^ m) * q')).eval (α a) = 0 := by
      intro a
      have hP_ev : P.eval (α a) = G.eval (α a) * p'.eval (α a) := by rw [hp'G, Polynomial.eval_mul]
      have hQ_ev : Q.eval (α a) = G.eval (α a) * q'.eval (α a) := by rw [hq'G, Polynomial.eval_mul]
      have h1 := hPQ a
      rw [hP_ev, hQ_ev] at h1
      rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination h1
    have hprod_deg : (G * (p' + X ^ (p ^ m) * q')).natDegree ≤ p ^ m + 2 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hlin_deg : (p' + X ^ (p ^ m) * q').natDegree ≤ p ^ m := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
        calc (X ^ (p ^ m) * q').natDegree ≤ (X ^ (p ^ m)).natDegree + q'.natDegree := Polynomial.natDegree_mul_le
          _ ≤ p ^ m + 0 := by simp [hq'_deg0]
          _ = p ^ m := add_zero _
      omega
    exact le_trans (card_le_natDegree_of_eval_vanish hα hprod_ne hprod_eval) hprod_deg
  · have hG3 : 3 ≤ G.natDegree := by omega
    let S_G := Finset.univ.filter (fun a : ι => G.eval (α a) = 0)
    let S_L := Finset.univ.filter (fun a : ι => G.eval (α a) ≠ 0)
    have hS_G_card : S_G.card ≤ G.natDegree := by
      have hsub : S_G.image α ⊆ G.roots.toFinset := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr (Finset.mem_filter.mp ha).2)
      calc S_G.card = (S_G.image α).card := (Finset.card_image_of_injective _ hα).symm
        _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ G.roots.card := Multiset.toFinset_card_le _
        _ ≤ G.natDegree := Polynomial.card_roots' G
    have huniv : Fintype.card ι = S_G.card + S_L.card := by
      rw [← Finset.card_univ]
      exact (Finset.card_filter_add_card_filter_not (fun a : ι => G.eval (α a) = 0)).symm
    let q₀ := q'.coeff 0
    have hq'_C : q' = C q₀ := Polynomial.eq_C_of_natDegree_eq_zero hq'_deg0
    have hq0_ne : q₀ ≠ 0 := fun h => hq'_ne (by rw [hq'_C, h, map_zero])
    by_cases hp0 : p'.natDegree = 0
    · let p₀ := p'.coeff 0
      have hp'_C : p' = C p₀ := Polynomial.eq_C_of_natDegree_eq_zero hp0
      have hS_L_card : S_L.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have ha_ne := (Finset.mem_filter.mp ha).2
        have hb_ne := (Finset.mem_filter.mp hb).2
        have hlin_a : p₀ + (α a) ^ (p ^ m) * q₀ = 0 := by
          have hP_ev : P.eval (α a) = G.eval (α a) * p₀ := by rw [hp'G, hp'_C, Polynomial.eval_mul, Polynomial.eval_C]
          have hQ_ev : Q.eval (α a) = G.eval (α a) * q₀ := by rw [hq'G, hq'_C, Polynomial.eval_mul, Polynomial.eval_C]
          have h1 := hPQ a
          rw [hP_ev, hQ_ev] at h1
          exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left ha_ne
        have hlin_b : p₀ + (α b) ^ (p ^ m) * q₀ = 0 := by
          have hP_ev : P.eval (α b) = G.eval (α b) * p₀ := by rw [hp'G, hp'_C, Polynomial.eval_mul, Polynomial.eval_C]
          have hQ_ev : Q.eval (α b) = G.eval (α b) * q₀ := by rw [hq'G, hq'_C, Polynomial.eval_mul, Polynomial.eval_C]
          have h1 := hPQ b
          rw [hP_ev, hQ_ev] at h1
          exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hb_ne
        apply hβ_inj
        apply mul_right_cancel₀ hq0_ne
        linear_combination hlin_a - hlin_b
      omega
    · have hp_pos : 1 ≤ p'.natDegree := by omega
      have hp'_ne : p' ≠ 0 := fun h => by simp [h] at hp_pos
      let E_poly : K[X] := X ^ (d - 1) * p' ^ 2 - q' ^ 2 * A_last + q' * p' * B_last
      have hE_eval : ∀ a ∈ S_L, E_poly.eval (α a) = 0 := by
        intro a ha
        have ha_ne := (Finset.mem_filter.mp ha).2
        have hP_ev : P.eval (α a) = G.eval (α a) * p'.eval (α a) := by rw [hp'G, Polynomial.eval_mul]
        have hQ_ev : Q.eval (α a) = G.eval (α a) * q'.eval (α a) := by rw [hq'G, Polynomial.eval_mul]
        have h1 : p'.eval (α a) + (α a) ^ (p ^ m) * q'.eval (α a) = 0 := by
          have h1' := hPQ a; rw [hP_ev, hQ_ev] at h1'
          exact (mul_eq_zero.mp (by linear_combination h1')).resolve_left ha_ne
        have hlast := heq_last a
        have hpow2 : (α a) ^ (2 * p ^ m) = ((α a) ^ (p ^ m)) ^ 2 := by rw [← pow_mul, mul_comm]
        simp only [E_poly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination ((α a) ^ (d - 1) * (p'.eval (α a) - (α a) ^ (p ^ m) * q'.eval (α a)) + q'.eval (α a) * B_last.eval (α a)) * h1 +
          q'.eval (α a) ^ 2 * hlast - (α a) ^ (d - 1) * q'.eval (α a) ^ 2 * hpow2
      have hE_deg : E_poly.natDegree ≤ d - 1 + 2 * p'.natDegree := by
        have h1 : (X ^ (d - 1) * p' ^ 2).natDegree ≤ d - 1 + 2 * p'.natDegree := by
          calc (X ^ (d - 1) * p' ^ 2).natDegree ≤ (X ^ (d - 1)).natDegree + (p' ^ 2).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ (d - 1) + 2 * p'.natDegree := by
                gcongr; simp; rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
        have h2 : (q' ^ 2 * A_last).natDegree ≤ d - 1 := by
          calc (q' ^ 2 * A_last).natDegree ≤ (q' ^ 2).natDegree + A_last.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 2 * q'.natDegree + (d - 1) := by
                gcongr; rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
            _ = d - 1 := by simp [hq'_deg0]
        have h3 : (q' * p' * B_last).natDegree ≤ p'.natDegree + (d - 1) := by
          calc (q' * p' * B_last).natDegree ≤ (q' * p').natDegree + B_last.natDegree := Polynomial.natDegree_mul_le
            _ ≤ q'.natDegree + p'.natDegree + (d - 1) := by gcongr; exact Polynomial.natDegree_mul_le
            _ = p'.natDegree + (d - 1) := by simp [hq'_deg0]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by omega))
        exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 (by omega))
      have hE_lt : E_poly.natDegree < S_L.card := by omega
      have hE0 : E_poly = 0 := by
        by_contra hE
        have hsub : S_L.image α ⊆ E_poly.roots.toFinset := by
          intro y hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE).mpr (hE_eval a ha))
        have hc1 : S_L.card = (S_L.image α).card := (Finset.card_image_of_injective _ hα).symm
        have hc2 := Finset.card_le_card hsub
        have hc3 := Multiset.toFinset_card_le E_poly.roots
        have hc4 := Polynomial.card_roots' E_poly
        omega
      have hEq_poly : X ^ (d - 1) * p' ^ 2 = q' ^ 2 * A_last - q' * p' * B_last := by
        linear_combination hE0
      have hdeg_lhs : (X ^ (d - 1) * p' ^ 2).natDegree = (d - 1) + 2 * p'.natDegree := by
        rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero 2 hp'_ne),
          Polynomial.natDegree_X_pow, pow_two, Polynomial.natDegree_mul hp'_ne hp'_ne, two_mul]
      have hdeg_rhs : (q' ^ 2 * A_last - q' * p' * B_last).natDegree ≤ d - 1 + p'.natDegree := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · calc (q' ^ 2 * A_last).natDegree ≤ (q' ^ 2).natDegree + A_last.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 2 * q'.natDegree + (d - 1) := by
                gcongr; rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
            _ ≤ d - 1 + p'.natDegree := by simp [hq'_deg0]
        · calc (q' * p' * B_last).natDegree ≤ (q' * p').natDegree + B_last.natDegree := Polynomial.natDegree_mul_le
            _ ≤ q'.natDegree + p'.natDegree + (d - 1) := by gcongr; exact Polynomial.natDegree_mul_le
            _ = d - 1 + p'.natDegree := by simp [hq'_deg0, add_comm]
      rw [hEq_poly] at hdeg_lhs
      omega

/-- **Conjecture 1 (`t = 1` Staircase Step for General `d ≥ 3` GRS Codes)**:
If `U = grsSpace d u α` (`d ≥ 3`, `u` nowhere zero, `α` injective) has `1 ≤ m`, `3 * d ≤ |ι|`, and
`finrank K (U ⊙ U^(p^m)) ≤ 2 * d`, then `|ι| ≤ p ^ m + d - 1`. -/
theorem grs_frobenius_pair_dim_le_two_mul_length_bound
    {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [hp : Fact (Nat.Prime p)]
    {d m : ℕ} (hd3 : 3 ≤ d) (hm : 1 ≤ m)
    {u α : ι → K} (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (hN : 3 * d ≤ Fintype.card ι)
    (hdim : Module.finrank K (hadamardProd (grsSpace d u α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace d u α))) ≤ 2 * d) :
    Fintype.card ι ≤ p ^ m + d - 1 := by
  by_cases hpm_le : p ^ m ≤ d
  · exfalso; exact grs_general_frob_small_dim_gt hd3 hm hpm_le hu hα (by omega) hdim
  have hpm_gt : d + 1 ≤ p ^ m := by omega
  let τ := finiteFieldFrobEquiv K p m
  let W := hadamardProd (grsSpace d u α) (autTwist τ (grsSpace d u α))
  let w₂ : ι → K := fun a => u a * (u a) ^ (p ^ m)
  have hw₂ : ∀ a : ι, w₂ a ≠ 0 := fun a => mul_ne_zero (hu a) (pow_ne_zero _ (hu a))
  let polyOf : (Fin d → K) → K[X] := fun c => ∑ j : Fin d, C (c j) * X ^ j.1
  have hpoly_deg : ∀ c : Fin d → K, (polyOf c).natDegree ≤ d - 1 := by
    intro c
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    have hj : j.1 ≤ d - 1 := by omega
    calc (C (c j) * X ^ j.1).natDegree ≤ (C (c j)).natDegree + (X ^ j.1).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j.1 := by simp [Polynomial.natDegree_C]
      _ ≤ d - 1 := by simp [hj]
  have hpoly_zero : ∀ c : Fin d → K, polyOf c = 0 → c = 0 := by
    intro c hc; ext j
    have := congrArg (fun Q : K[X] => Q.coeff j.1) hc
    simpa [polyOf, Polynomial.coeff_sum, Fin.val_inj] using this
  have hmem_grs : ∀ (A B : K[X]), A.natDegree ≤ d - 1 → B.natDegree ≤ d - 1 →
      (fun a => w₂ a * (A.eval (α a) + (α a) ^ (p ^ m) * B.eval (α a))) ∈ W := by
    intro A B hA hB
    have hA_mem : (fun a => u a * A.eval (α a)) ∈ grsSpace d u α :=
      (mem_grsSpace_iff d u α _).mpr ⟨A, Or.inr (by omega), fun a => rfl⟩
    have hB_mem : (fun a => u a * B.eval (α a)) ∈ grsSpace d u α :=
      (mem_grsSpace_iff d u α _).mpr ⟨B, Or.inr (by omega), fun a => rfl⟩
    have h1_mem : (fun a => (u a) ^ (p ^ m)) ∈ autTwist τ (grsSpace d u α) := by
      change (fun a => τ.symm ((u a) ^ (p ^ m))) ∈ grsSpace d u α
      have : (fun a => τ.symm ((u a) ^ (p ^ m))) = u := by
        ext a; rw [← finiteFieldFrobEquiv_apply K p m (u a)]; exact τ.symm_apply_apply (u a)
      rw [this]
      exact (mem_grsSpace_iff d u α u).mpr ⟨1, Or.inr (by simp; omega), fun a => by simp⟩
    have hα_mem : (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m)) ∈ autTwist τ (grsSpace d u α) := by
      change (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m))) ∈ grsSpace d u α
      have : (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m))) = (fun a => u a * α a) := by
        ext a
        rw [map_mul, ← finiteFieldFrobEquiv_apply K p m (u a), ← finiteFieldFrobEquiv_apply K p m (α a),
          τ.symm_apply_apply, τ.symm_apply_apply]
      rw [this]
      exact (mem_grsSpace_iff d u α _).mpr ⟨X, Or.inr (by simp; omega), fun a => by simp⟩
    have hm1 := mul_mem_hadamardProd hA_mem h1_mem
    have hm2 := mul_mem_hadamardProd hB_mem hα_mem
    have heq : (fun a => u a * A.eval (α a)) * (fun a => (u a) ^ (p ^ m)) +
        (fun a => u a * B.eval (α a)) * (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m)) =
        (fun a => w₂ a * (A.eval (α a) + (α a) ^ (p ^ m) * B.eval (α a))) := by
      ext a; simp only [Pi.add_apply, Pi.mul_apply, w₂]; ring
    rw [← heq]
    exact W.add_mem hm1 hm2
  let φ : ((Fin d → K) × (Fin d → K)) →ₗ[K] W :=
    { toFun := fun ab => ⟨fun a => w₂ a * ((polyOf ab.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf ab.2).eval (α a)),
        hmem_grs _ _ (hpoly_deg ab.1) (hpoly_deg ab.2)⟩
      map_add' := fun x y => by
        ext a
        have hpa : polyOf (x.1 + y.1) = polyOf x.1 + polyOf y.1 := by
          simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
        have hpb : polyOf (x.2 + y.2) = polyOf x.2 + polyOf y.2 := by
          simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
        change w₂ a * ((polyOf (x.1 + y.1)).eval (α a) + (α a) ^ (p ^ m) * (polyOf (x.2 + y.2)).eval (α a)) =
          w₂ a * ((polyOf x.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf x.2).eval (α a)) +
          w₂ a * ((polyOf y.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf y.2).eval (α a))
        rw [hpa, hpb, Polynomial.eval_add, Polynomial.eval_add]; ring
      map_smul' := fun c x => by
        ext a
        have hpa : polyOf (c • x.1) = C c * polyOf x.1 := by
          simp [polyOf, Finset.mul_sum, map_mul, mul_assoc]
        have hpb : polyOf (c • x.2) = C c * polyOf x.2 := by
          simp [polyOf, Finset.mul_sum, map_mul, mul_assoc]
        change w₂ a * ((polyOf (c • x.1)).eval (α a) + (α a) ^ (p ^ m) * (polyOf (c • x.2)).eval (α a)) =
          c * (w₂ a * ((polyOf x.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf x.2).eval (α a)))
        rw [hpa, hpb, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]; ring }
  by_cases hker : LinearMap.ker φ = ⊥
  · have hsurj : Function.Surjective φ := by
      have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
      have hdom : Module.finrank K ((Fin d → K) × (Fin d → K)) = 2 * d := by
        simp [Module.finrank_prod]; omega
      have hle_dom : Module.finrank K W ≤ 2 * d := hdim
      have hge_dom : 2 * d ≤ Module.finrank K W := by
        rw [← hdom]; exact φ.finrank_le_finrank_of_injective hinj
      have hrk : Module.finrank K (LinearMap.range φ) = Module.finrank K W := by
        rw [LinearMap.finrank_range_of_inj hinj, hdom]; omega
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq hrk
    have hbeta2_mem : ∀ i : ℕ, i < d →
        (fun a => w₂ a * ((α a) ^ i * (α a) ^ (2 * p ^ m))) ∈ W := by
      intro i hi
      have h1 : (fun a => u a * (α a) ^ i) ∈ grsSpace d u α :=
        (mem_grsSpace_iff d u α _).mpr ⟨X ^ i, Or.inr (by simpa using hi), fun a => by simp⟩
      have h2 : (fun a => (u a) ^ (p ^ m) * (α a) ^ (2 * p ^ m)) ∈ autTwist τ (grsSpace d u α) := by
        change (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (2 * p ^ m))) ∈ grsSpace d u α
        have hsimp : (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (2 * p ^ m))) =
            (fun a => u a * (α a) ^ 2) := by
          ext a
          rw [map_mul, ← finiteFieldFrobEquiv_apply K p m (u a)]
          have hpow2 : τ ((α a) ^ 2) = (α a) ^ (2 * p ^ m) := by
            rw [finiteFieldFrobEquiv_apply, ← pow_mul]
          rw [← hpow2, τ.symm_apply_apply, τ.symm_apply_apply]
        rw [hsimp]
        exact (mem_grsSpace_iff d u α _).mpr ⟨X ^ 2, Or.inr (by simp; omega), fun a => by simp⟩
      have hm := mul_mem_hadamardProd h1 h2
      have heq : (fun a => u a * (α a) ^ i) * (fun a => (u a) ^ (p ^ m) * (α a) ^ (2 * p ^ m)) =
          (fun a => w₂ a * ((α a) ^ i * (α a) ^ (2 * p ^ m))) := by
        ext a; simp only [Pi.mul_apply, w₂]; ring
      rwa [heq] at hm
    choose cAB hAB using fun i : Fin d => hsurj ⟨_, hbeta2_mem i.1 i.2⟩
    let A : Fin d → K[X] := fun i => polyOf (cAB i).1
    let B : Fin d → K[X] := fun i => polyOf (cAB i).2
    have hA_deg : ∀ i : Fin d, (A i).natDegree ≤ d - 1 := fun i => hpoly_deg (cAB i).1
    have hB_deg : ∀ i : Fin d, (B i).natDegree ≤ d - 1 := fun i => hpoly_deg (cAB i).2
    have heq : ∀ (i : Fin d) (a : ι),
        (α a) ^ i.1 * (α a) ^ (2 * p ^ m) = (A i).eval (α a) + (α a) ^ (p ^ m) * (B i).eval (α a) := by
      intro i a
      have ha := congr_fun (congrArg Subtype.val (hAB i)) a
      simpa [φ, w₂] using (mul_left_cancel₀ (hw₂ a) (by simpa [φ] using ha)).symm
    have heq0 : ∀ a : ι,
        (α a) ^ (2 * p ^ m) = (A ⟨0, by omega⟩).eval (α a) + (α a) ^ (p ^ m) * (B ⟨0, by omega⟩).eval (α a) := by
      intro a; simpa using heq ⟨0, by omega⟩ a
    let P : Fin (d - 1) → K[X] := fun i => X * A ⟨i.1, by omega⟩ - A ⟨i.1 + 1, by omega⟩
    let Q : Fin (d - 1) → K[X] := fun i => X * B ⟨i.1, by omega⟩ - B ⟨i.1 + 1, by omega⟩
    have hP_deg : ∀ i : Fin (d - 1), (P i).natDegree ≤ d := by
      intro i
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans (hA_deg _) (by omega)))
      exact le_trans Polynomial.natDegree_mul_le (by simp; have := hA_deg ⟨i.1, by omega⟩; omega)
    have hQ_deg : ∀ i : Fin (d - 1), (Q i).natDegree ≤ d := by
      intro i
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans (hB_deg _) (by omega)))
      exact le_trans Polynomial.natDegree_mul_le (by simp; have := hB_deg ⟨i.1, by omega⟩; omega)
    have hPQ : ∀ (i : Fin (d - 1)) (a : ι), (P i).eval (α a) + (α a) ^ (p ^ m) * (Q i).eval (α a) = 0 := by
      intro i a
      simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have hi0 := heq ⟨i.1, by omega⟩ a
      have hi1 := heq ⟨i.1 + 1, by omega⟩ a
      have hpow : (α a) ^ (i.1 + 1) * (α a) ^ (2 * p ^ m) = α a * ((α a) ^ i.1 * (α a) ^ (2 * p ^ m)) := by
        rw [pow_succ']; ring
      linear_combination α a * hi0.symm - hi1.symm + hpow
    have hβ_inj : Function.Injective (fun a : ι => (α a) ^ (p ^ m)) := by
      intro a b hab
      apply hα
      exact τ.injective (by simpa [τ, finiteFieldFrobEquiv_apply] using hab)
    by_cases hne : ∃ i : Fin (d - 1), P i ≠ 0 ∨ Q i ≠ 0
    · obtain ⟨i, hi⟩ := hne
      have heq_last : ∀ a : ι, (α a) ^ (d - 1) * (α a) ^ (2 * p ^ m) =
          (A ⟨d - 1, by omega⟩).eval (α a) + (α a) ^ (p ^ m) * (B ⟨d - 1, by omega⟩).eval (α a) := by
        intro a; simpa using heq ⟨d - 1, by omega⟩ a
      have hbd2 := grs_pair_eliminator_bound_gen hd3 hpm_gt hα hβ_inj hN
        (hA_deg ⟨0, by omega⟩) (hB_deg ⟨0, by omega⟩)
        (hA_deg ⟨d - 1, by omega⟩) (hB_deg ⟨d - 1, by omega⟩)
        (hP_deg i) (hQ_deg i) hi heq0 heq_last (hPQ i)
      omega
    · push Not at hne
      have hshift_A : ∀ k (hk : k < d), X ^ k * A ⟨0, by omega⟩ = A ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          have hstep : X * A ⟨k, by omega⟩ = A ⟨k + 1, hk⟩ := sub_eq_zero.mp (hne ⟨k, by omega⟩).1
          rw [pow_succ', mul_assoc, ih (by omega), hstep]
      have hshift_B : ∀ k (hk : k < d), X ^ k * B ⟨0, by omega⟩ = B ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          have hstep : X * B ⟨k, by omega⟩ = B ⟨k + 1, hk⟩ := sub_eq_zero.mp (hne ⟨k, by omega⟩).2
          rw [pow_succ', mul_assoc, ih (by omega), hstep]
      have hA_eq := hshift_A (d - 1) (by omega)
      have hB_eq := hshift_B (d - 1) (by omega)
      have hA₀_deg0 : (A ⟨0, by omega⟩).natDegree = 0 := by
        by_cases hA0 : A ⟨0, by omega⟩ = 0
        · rw [hA0, Polynomial.natDegree_zero]
        · have hmul := Polynomial.natDegree_mul (pow_ne_zero (d - 1) Polynomial.X_ne_zero) hA0
          rw [hA_eq, Polynomial.natDegree_X_pow] at hmul
          have := hA_deg ⟨d - 1, by omega⟩
          omega
      have hB₀_deg0 : (B ⟨0, by omega⟩).natDegree = 0 := by
        by_cases hB0 : B ⟨0, by omega⟩ = 0
        · rw [hB0, Polynomial.natDegree_zero]
        · have hmul := Polynomial.natDegree_mul (pow_ne_zero (d - 1) Polynomial.X_ne_zero) hB0
          rw [hB_eq, Polynomial.natDegree_X_pow] at hmul
          have := hB_deg ⟨d - 1, by omega⟩
          omega
      let a₀ := (A ⟨0, by omega⟩).coeff 0
      let b₀ := (B ⟨0, by omega⟩).coeff 0
      have hA₀_C : A ⟨0, by omega⟩ = C a₀ := Polynomial.eq_C_of_natDegree_eq_zero hA₀_deg0
      have hB₀_C : B ⟨0, by omega⟩ = C b₀ := Polynomial.eq_C_of_natDegree_eq_zero hB₀_deg0
      let Q_quad : K[X] := X ^ 2 - C b₀ * X - C a₀
      have hQ_ne : Q_quad ≠ 0 := by
        intro hQ0
        have hdeg : Q_quad.natDegree = 2 := by
          have hlin : (C b₀ * X + C a₀).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
            exact le_trans Polynomial.natDegree_mul_le (by simp)
          have hsub : Q_quad = X ^ 2 - (C b₀ * X + C a₀) := by simp only [Q_quad]; ring
          rw [hsub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa [Polynomial.natDegree_X_pow] using hlin)]
          exact Polynomial.natDegree_X_pow 2
        rw [hQ0, Polynomial.natDegree_zero] at hdeg
        omega
      have hQ_eval : ∀ a : ι, Q_quad.eval ((α a) ^ (p ^ m)) = 0 := by
        intro a
        have ha := heq0 a
        rw [hA₀_C, hB₀_C, Polynomial.eval_C, Polynomial.eval_C] at ha
        have hpow2 : (α a) ^ (2 * p ^ m) = ((α a) ^ (p ^ m)) ^ 2 := by rw [← pow_mul, mul_comm]
        simp only [Q_quad, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination hpow2.symm - ha.symm
      have hle2 : Fintype.card ι ≤ Q_quad.natDegree :=
        card_le_natDegree_of_eval_vanish hβ_inj hQ_ne hQ_eval
      have hdeg_le : Q_quad.natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        exact le_trans Polynomial.natDegree_mul_le (by simp)
      omega
  · obtain ⟨⟨cA, cB⟩, hmem_ker, hne_ker⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let A := polyOf cA
    let B := polyOf cB
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra h
      push Not at h
      exact hne_ker (Prod.ext (hpoly_zero cA h.1) (hpoly_zero cB h.2))
    let P : K[X] := A + X ^ (p ^ m) * B
    have hP_deg : P.natDegree ≤ p ^ m + d - 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (hpoly_deg cA) (by omega)) ?_)
      calc (X ^ (p ^ m) * B).natDegree ≤ (X ^ (p ^ m)).natDegree + B.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ p ^ m + (d - 1) := by simp; exact hpoly_deg cB
        _ = p ^ m + d - 1 := by omega
    have hP_ne : P ≠ 0 := by
      by_cases hB0 : B = 0
      · have hA0 : A ≠ 0 := hAB_ne.resolve_right (not_not.mpr hB0)
        simpa [P, hB0] using hA0
      · intro hP0
        have hA_eq : A = -(X ^ (p ^ m) * B) := eq_neg_of_add_eq_zero_left hP0
        have hdeg_eq : A.natDegree = (X ^ (p ^ m) * B).natDegree := by
          rw [hA_eq, Polynomial.natDegree_neg]
        rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hB0,
          Polynomial.natDegree_X_pow] at hdeg_eq
        have hA2 : A.natDegree ≤ d - 1 := hpoly_deg cA
        omega
    have hP_eval : ∀ a : ι, P.eval (α a) = 0 := by
      intro a
      have ha := congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hmem_ker)) a
      have ha'' := (by simpa [φ] using ha : w₂ a = 0 ∨ _).resolve_left (hw₂ a)
      simpa [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using ha''
    exact le_trans (card_le_natDegree_of_eval_vanish hα hP_ne hP_eval) hP_deg

/-- **Conjecture 1 (`t = 1` Staircase Jump for General `d ≥ 3` GRS Codes, `s_p(k) ≥ 3`)**:
For any `d`-dimensional GRS code `U = grsSpace d u α` (`d ≥ 3`, `u` nowhere zero, `α` injective)
of length `3 * d ≤ |ι|` over `K` of characteristic `p`, if `U` is weighted `k`-self-orthogonal
(`k < |K|`, `s_p(k) ≥ 3`, with two distinct nonzero base-`p` digit positions `r₁ < r₂`) and
`|ι| > p ^ (r₂ - r₁) + d - 1`, then the bound strictly improves to:
  `s_p(k) * d ≤ |ι| + s_p(k) - 4`. -/
theorem grs_padic_strict_dim_jump {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {d : ℕ} (hd3 : 3 ≤ d)
    {w u α : ι → K} (hw : ∀ a : ι, w a ≠ 0) (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    {k : ℕ} (hk : k < Fintype.card K)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hs3 : 3 ≤ padicDigitSum p k)
    (hN : 3 * d ≤ Fintype.card ι)
    (hN_gt : p ^ (r₂ - r₁) + d - 1 < Fintype.card ι)
    (hpow : ∀ x ∈ grsSpace d u α, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + padicDigitSum p k - 4 := by
  have : Fact p.Prime := ⟨hp⟩
  let U := grsSpace d u α
  have hU_dim : Module.finrank K U = d := grsSpace_finrank d u α hu hα (by omega)
  have hU_mds : IsMDS U := grsSpace_isMDS d u α hu hα (by omega)
  let elist := padicExpList p k
  let s := padicDigitSum p k
  have hlen : elist.length = s := padicExpList_length p k
  have hmem1 : r₁ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd1)
  have hmem2 : r₂ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd2)
  have hmem2' : r₂ ∈ elist.erase r₁ := (List.mem_erase_of_ne (ne_of_gt hr12)).mpr hmem2
  let rest := (elist.erase r₁).erase r₂
  have hperm1 : elist.Perm (r₁ :: elist.erase r₁) := List.perm_cons_erase hmem1
  have hperm2 : (elist.erase r₁).Perm (r₂ :: rest) := List.perm_cons_erase hmem2'
  have hperm_all : elist.Perm (rest ++ [r₁, r₂]) :=
    hperm1.trans ((hperm2.cons r₁).trans (List.perm_append_comm (l₁ := [r₁, r₂]) (l₂ := rest)))
  let L := elist.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
  let L_rest := rest.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
  let C₁ := autTwist (finiteFieldFrobEquiv K p r₁) U
  let C₂ := autTwist (finiteFieldFrobEquiv K p r₂) U
  let B := hadamardProd C₁ C₂
  have hlist_eq : listHadamardProd L = listHadamardProd (L_rest ++ [B]) := by
    have hpermL : L.Perm (L_rest ++ [C₁, C₂]) := by
      simpa [L, L_rest, C₁, C₂, List.map_append] using hperm_all.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
    rw [listHadamardProd_perm hpermL]
    clear hpermL
    induction L_rest with
    | nil => simp [listHadamardProd, B]
    | cons X xs ih =>
      rw [List.cons_append, List.cons_append,
        listHadamardProd_cons_of_nonempty X (xs ++ [C₁, C₂]) (by simp),
        listHadamardProd_cons_of_nonempty X (xs ++ [B]) (by simp), ih]
  have hB_dim : 2 * d + 1 ≤ Module.finrank K B := by
    have hC2_eq : C₂ = autTwist (finiteFieldFrobEquiv K p r₁)
        (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U) := by
      dsimp only [C₂]
      rw [← autTwist_finiteFieldFrobEquiv_add, Nat.sub_add_cancel (le_of_lt hr12)]
    have hB_eq : B = autTwist (finiteFieldFrobEquiv K p r₁)
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) := by
      dsimp only [B, C₁]
      rw [hC2_eq, autTwist_hadamardProd]
    have hfin_eq : Module.finrank K B = Module.finrank K
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) := by
      rw [hB_eq, finrank_autTwist]
    by_contra hlt
    push Not at hlt
    have hle2d : Module.finrank K
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) ≤ 2 * d := by omega
    have hbd := grs_frobenius_pair_dim_le_two_mul_length_bound hd3 (by omega : 1 ≤ r₂ - r₁) hu hα hN hle2d
    omega
  have hU_full : HasFullSupport U := by
    intro a
    refine ⟨u, (mem_grsSpace_iff d u α u).mpr ⟨1, Or.inr (by simp; omega), fun b => by simp⟩, hu a⟩
  have hB_full : HasFullSupport B := by
    intro a
    have h1 : (fun b => (u b) ^ (p ^ r₁)) ∈ C₁ := by
      change (fun b => (finiteFieldFrobEquiv K p r₁).symm ((u b) ^ (p ^ r₁))) ∈ U
      have : (fun b => (finiteFieldFrobEquiv K p r₁).symm ((u b) ^ (p ^ r₁))) = u := by
        ext b; rw [← finiteFieldFrobEquiv_apply K p r₁ (u b)]; exact (finiteFieldFrobEquiv K p r₁).symm_apply_apply _
      rw [this]; exact (mem_grsSpace_iff d u α u).mpr ⟨1, Or.inr (by simp; omega), fun b => by simp⟩
    have h2 : (fun b => (u b) ^ (p ^ r₂)) ∈ C₂ := by
      change (fun b => (finiteFieldFrobEquiv K p r₂).symm ((u b) ^ (p ^ r₂))) ∈ U
      have : (fun b => (finiteFieldFrobEquiv K p r₂).symm ((u b) ^ (p ^ r₂))) = u := by
        ext b; rw [← finiteFieldFrobEquiv_apply K p r₂ (u b)]; exact (finiteFieldFrobEquiv K p r₂).symm_apply_apply _
      rw [this]; exact (mem_grsSpace_iff d u α u).mpr ⟨1, Or.inr (by simp; omega), fun b => by simp⟩
    exact ⟨_, mul_mem_hadamardProd h1 h2, mul_ne_zero (pow_ne_zero _ (hu a)) (pow_ne_zero _ (hu a))⟩
  have hL_rest_mds : ∀ C ∈ L_rest, 1 ≤ Module.finrank K C ∧ IsMDS C ∧ HasFullSupport C := by
    intro C hC
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
    exact ⟨by rw [finrank_autTwist, hU_dim]; omega, isMDS_autTwist _ hU_mds, hasFullSupport_autTwist _ hU_full⟩
  have hlow := mds_listHadamardProd_base_lower_bound B hB_full L_rest hL_rest_mds
  have hsum_rest : (L_rest.map fun C : Submodule K (ι → K) => Module.finrank K C - 1).sum = (d - 1) * rest.length := by
    have hrep : L_rest.map (fun C : Submodule K (ι → K) => Module.finrank K C - 1) =
        List.replicate rest.length (d - 1) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp [L_rest], fun x hx => ?_⟩
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
      rw [finrank_autTwist, hU_dim]
    rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm]
  have hrest_len : rest.length = s - 2 := by
    have hlen_perm := hperm_all.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen_perm
    omega
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hw_ne : w ≠ 0 := fun h => hw (Classical.arbitrary ι) (congr_fun h _)
  have hup : Module.finrank K (listHadamardProd L) ≤ Fintype.card ι - 1 :=
    finrank_le_card_sub_one_of_orth_ne_zero hw_ne (listHadamardProd L) (padic_frobenius_polarization w U hk hpow)
  rw [hlist_eq] at hup
  rw [hsum_rest, hrest_len] at hlow
  have hmul : (d - 1) * (s - 2) = d * (s - 2) - (s - 2) := by
    rw [Nat.sub_mul, one_mul]
  have hmul2 : s * d = 2 * d + d * (s - 2) := by
    have : s = 2 + (s - 2) := (Nat.add_sub_of_le (by omega)).symm
    conv_lhs => rw [this, add_mul]
    rw [mul_comm (s - 2) d]
  rw [hmul] at hlow
  have hle_sub : s - 2 ≤ d * (s - 2) := Nat.le_mul_of_pos_left (s - 2) (by omega)
  dsimp only [s] at hlow hmul2 hle_sub
  omega

/-- **Local-Ring Free GRS Strict Bound Above `p^(r₂ - r₁) + d - 1`**. -/
theorem grs_localRing_padic_strict_dim_jump {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP (IsLocalRing.ResidueField R) p] (hp : Nat.Prime p)
    {d : ℕ} (hd3 : 3 ≤ d)
    {w : ι → R} (hw : ∀ a : ι, IsUnit (w a))
    {u α : ι → IsLocalRing.ResidueField R} (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (C : Submodule R (ι → R)) (hres : residueCode C = grsSpace d u α)
    {k : ℕ} (hk : k < Fintype.card (IsLocalRing.ResidueField R))
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hs3 : 3 ≤ padicDigitSum p k)
    (hN : 3 * d ≤ Fintype.card ι)
    (hN_gt : p ^ (r₂ - r₁) + d - 1 < Fintype.card ι)
    (hpow : ∀ x ∈ C, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * d ≤ Fintype.card ι + padicDigitSum p k - 4 :=
  grs_padic_strict_dim_jump hp hd3
    (fun a => ((hw a).map (IsLocalRing.residue R)).ne_zero) hu hα hk hr12 hd1 hd2 hs3 hN hN_gt
    (fun x hx => residueCode_power_sum_zero w C hpow x (hres ▸ hx))



private lemma finrank_poly_dvd_le_two {K : Type*} [Field K]
    (Q : K[X]) (hQ_ne : Q ≠ 0) (hQ_deg : 2 ≤ Q.natDegree)
    (S : Submodule K K[X]) (hS_deg : ∀ f ∈ S, f.natDegree ≤ 3)
    (hS_dvd : ∀ f ∈ S, Q ∣ f) :
    Module.finrank K S ≤ 2 := by
  let ψ : (Fin 2 → K) →ₗ[K] K[X] :=
    { toFun := fun c => (C (c 0) + C (c 1) * X) * Q
      map_add' := fun x y => by simp only [Pi.add_apply, map_add]; ring
      map_smul' := fun r x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Polynomial.smul_eq_C_mul]; ring }
  have hle : S ≤ LinearMap.range ψ := by
    intro f hf
    obtain ⟨H, rfl⟩ := hS_dvd f hf
    by_cases hH0 : H = 0
    · refine ⟨0, by simp [ψ, hH0]⟩
    · have hmul := Polynomial.natDegree_mul hQ_ne hH0
      have hdeg3 := hS_deg (Q * H) hf
      have hH_deg : H.natDegree ≤ 1 := by omega
      refine ⟨![H.coeff 0, H.coeff 1], ?_⟩
      change (C (H.coeff 0) + C (H.coeff 1) * X) * Q = Q * H
      have hH_eq : H = C (H.coeff 0) + C (H.coeff 1) * X := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
      rw [← hH_eq]; ring
  have hrk := le_trans (Submodule.finrank_mono hle) (LinearMap.finrank_range_le ψ)
  simpa [Module.finrank_pi] using hrk

/-- **Conjecture 1 (`t = 1` Sharp Staircase Step for `d = 4` GRS Codes)**:
If `U = grsSpace 4 u α` (`u` nowhere zero, `α` injective) has `1 ≤ m`, `12 ≤ |ι|`, and
`finrank K (U ⊙ U^(p^m)) ≤ 8`, then `|ι| ≤ p ^ m + 2`. -/
theorem grs_four_frobenius_pair_dim_le_eight_length_bound
    {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] [hp : Fact (Nat.Prime p)]
    {m : ℕ} (hm : 1 ≤ m)
    {u α : ι → K} (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (hN : 12 ≤ Fintype.card ι)
    (hdim : Module.finrank K (hadamardProd (grsSpace 4 u α)
      (autTwist (finiteFieldFrobEquiv K p m) (grsSpace 4 u α))) ≤ 8) :
    Fintype.card ι ≤ p ^ m + 2 := by
  by_cases hpm_le : p ^ m ≤ 4
  · exfalso; exact grs_general_frob_small_dim_gt (by omega) hm hpm_le hu hα (by omega) hdim
  have hpm5 : 5 ≤ p ^ m := by omega
  let τ := finiteFieldFrobEquiv K p m
  let W := hadamardProd (grsSpace 4 u α) (autTwist τ (grsSpace 4 u α))
  let w₂ : ι → K := fun a => u a * (u a) ^ (p ^ m)
  have hw₂ : ∀ a : ι, w₂ a ≠ 0 := fun a => mul_ne_zero (hu a) (pow_ne_zero _ (hu a))
  let polyOf : (Fin 4 → K) → K[X] := fun c => ∑ j : Fin 4, C (c j) * X ^ j.1
  have hpoly_deg : ∀ c : Fin 4 → K, (polyOf c).natDegree ≤ 3 := by
    intro c
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    have hj : j.1 ≤ 3 := by omega
    calc (C (c j) * X ^ j.1).natDegree ≤ (C (c j)).natDegree + (X ^ j.1).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j.1 := by simp [Polynomial.natDegree_C]
      _ ≤ 3 := by simp [hj]
  have hpoly_zero : ∀ c : Fin 4 → K, polyOf c = 0 → c = 0 := by
    intro c hc; ext j
    have := congrArg (fun Q : K[X] => Q.coeff j.1) hc
    simpa [polyOf, Polynomial.coeff_sum, Fin.val_inj] using this
  have hpoly_inj : Function.Injective polyOf := fun c₁ c₂ h => by
    have hsub : polyOf (c₁ - c₂) = 0 := by
      simp only [polyOf, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (hpoly_zero (c₁ - c₂) hsub)
  let polyLM : (Fin 4 → K) →ₗ[K] K[X] :=
    { toFun := polyOf
      map_add' := fun x y => by simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
      map_smul' := fun r x => by
        simp only [polyOf, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Polynomial.smul_eq_C_mul, mul_assoc] }
  have hmem_grs : ∀ (A B : K[X]), A.natDegree ≤ 3 → B.natDegree ≤ 3 →
      (fun a => w₂ a * (A.eval (α a) + (α a) ^ (p ^ m) * B.eval (α a))) ∈ W := by
    intro A B hA hB
    have hA_mem : (fun a => u a * A.eval (α a)) ∈ grsSpace 4 u α :=
      (mem_grsSpace_iff 4 u α _).mpr ⟨A, Or.inr (by omega), fun a => rfl⟩
    have hB_mem : (fun a => u a * B.eval (α a)) ∈ grsSpace 4 u α :=
      (mem_grsSpace_iff 4 u α _).mpr ⟨B, Or.inr (by omega), fun a => rfl⟩
    have h1_mem : (fun a => (u a) ^ (p ^ m)) ∈ autTwist τ (grsSpace 4 u α) := by
      change (fun a => τ.symm ((u a) ^ (p ^ m))) ∈ grsSpace 4 u α
      have : (fun a => τ.symm ((u a) ^ (p ^ m))) = u := by
        ext a; rw [← finiteFieldFrobEquiv_apply K p m (u a)]; exact τ.symm_apply_apply (u a)
      rw [this]; exact (mem_grsSpace_iff 4 u α u).mpr ⟨1, Or.inr (by simp), fun a => by simp⟩
    have hα_mem : (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m)) ∈ autTwist τ (grsSpace 4 u α) := by
      change (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m))) ∈ grsSpace 4 u α
      have : (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (p ^ m))) = (fun a => u a * α a) := by
        ext a
        rw [map_mul, ← finiteFieldFrobEquiv_apply K p m (u a), ← finiteFieldFrobEquiv_apply K p m (α a),
          τ.symm_apply_apply, τ.symm_apply_apply]
      rw [this]; exact (mem_grsSpace_iff 4 u α _).mpr ⟨X, Or.inr (by simp), fun a => by simp⟩
    have hm1 := mul_mem_hadamardProd hA_mem h1_mem
    have hm2 := mul_mem_hadamardProd hB_mem hα_mem
    have heq : (fun a => u a * A.eval (α a)) * (fun a => (u a) ^ (p ^ m)) +
        (fun a => u a * B.eval (α a)) * (fun a => (u a) ^ (p ^ m) * (α a) ^ (p ^ m)) =
        (fun a => w₂ a * (A.eval (α a) + (α a) ^ (p ^ m) * B.eval (α a))) := by
      ext a; simp only [Pi.add_apply, Pi.mul_apply, w₂]; ring
    rw [← heq]
    exact W.add_mem hm1 hm2
  let φ : ((Fin 4 → K) × (Fin 4 → K)) →ₗ[K] W :=
    { toFun := fun ab => ⟨fun a => w₂ a * ((polyOf ab.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf ab.2).eval (α a)),
        hmem_grs _ _ (hpoly_deg ab.1) (hpoly_deg ab.2)⟩
      map_add' := fun x y => by
        ext a
        have hpa : polyOf (x.1 + y.1) = polyOf x.1 + polyOf y.1 := by
          simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
        have hpb : polyOf (x.2 + y.2) = polyOf x.2 + polyOf y.2 := by
          simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
        change w₂ a * ((polyOf (x.1 + y.1)).eval (α a) + (α a) ^ (p ^ m) * (polyOf (x.2 + y.2)).eval (α a)) =
          w₂ a * ((polyOf x.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf x.2).eval (α a)) +
          w₂ a * ((polyOf y.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf y.2).eval (α a))
        rw [hpa, hpb, Polynomial.eval_add, Polynomial.eval_add]; ring
      map_smul' := fun c x => by
        ext a
        have hpa : polyOf (c • x.1) = C c * polyOf x.1 := by
          simp [polyOf, Finset.mul_sum, map_mul, mul_assoc]
        have hpb : polyOf (c • x.2) = C c * polyOf x.2 := by
          simp [polyOf, Finset.mul_sum, map_mul, mul_assoc]
        change w₂ a * ((polyOf (c • x.1)).eval (α a) + (α a) ^ (p ^ m) * (polyOf (c • x.2)).eval (α a)) =
          c * (w₂ a * ((polyOf x.1).eval (α a) + (α a) ^ (p ^ m) * (polyOf x.2).eval (α a)))
        rw [hpa, hpb, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]; ring }
  have hβ_inj : Function.Injective (fun a : ι => (α a) ^ (p ^ m)) := by
    intro a b hab
    apply hα
    exact τ.injective (by simpa [τ, finiteFieldFrobEquiv_apply] using hab)
  have hbeta_k_mem : ∀ (k_pow : ℕ) (hk_lt : k_pow < 4) (L : K[X]) (hL : L.natDegree ≤ 3),
      (fun a => w₂ a * (L.eval (α a) * (α a) ^ (k_pow * p ^ m))) ∈ W := by
    intro k_pow hk_lt L hL
    have h1 : (fun a => u a * L.eval (α a)) ∈ grsSpace 4 u α :=
      (mem_grsSpace_iff 4 u α _).mpr ⟨L, Or.inr (by omega), fun a => rfl⟩
    have h2 : (fun a => (u a) ^ (p ^ m) * (α a) ^ (k_pow * p ^ m)) ∈ autTwist τ (grsSpace 4 u α) := by
      change (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (k_pow * p ^ m))) ∈ grsSpace 4 u α
      have hsimp : (fun a => τ.symm ((u a) ^ (p ^ m) * (α a) ^ (k_pow * p ^ m))) =
          (fun a => u a * (α a) ^ k_pow) := by
        ext a
        rw [map_mul, ← finiteFieldFrobEquiv_apply K p m (u a)]
        have hpowk : τ ((α a) ^ k_pow) = (α a) ^ (k_pow * p ^ m) := by
          rw [finiteFieldFrobEquiv_apply, ← pow_mul]
        rw [← hpowk, τ.symm_apply_apply, τ.symm_apply_apply]
      rw [hsimp]
      exact (mem_grsSpace_iff 4 u α _).mpr ⟨X ^ k_pow, Or.inr (by simpa using hk_lt), fun a => by simp⟩
    have hm := mul_mem_hadamardProd h1 h2
    have heq : (fun a => u a * L.eval (α a)) * (fun a => (u a) ^ (p ^ m) * (α a) ^ (k_pow * p ^ m)) =
        (fun a => w₂ a * (L.eval (α a) * (α a) ^ (k_pow * p ^ m))) := by
      ext a; simp only [Pi.mul_apply, w₂]; ring
    rwa [heq] at hm
  by_cases hker : LinearMap.ker φ = ⊥
  · -- Case `ker φ = ⊥`: `φ` is surjective, closed by `grs_pair_eliminator_bound_gen`!
    have hsurj : Function.Surjective φ := by
      have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
      have hdom : Module.finrank K ((Fin 4 → K) × (Fin 4 → K)) = 8 := by
        simp [Module.finrank_prod]
      have hle_dom : Module.finrank K W ≤ 8 := hdim
      have hge_dom : 8 ≤ Module.finrank K W := by
        rw [← hdom]; exact φ.finrank_le_finrank_of_injective hinj
      have hrk : Module.finrank K (LinearMap.range φ) = Module.finrank K W := by
        rw [LinearMap.finrank_range_of_inj hinj, hdom]; omega
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq hrk
    have hbeta2_mem : ∀ i : ℕ, i < 4 →
        (fun a => w₂ a * ((α a) ^ i * (α a) ^ (2 * p ^ m))) ∈ W := by
      intro i hi
      simpa [Polynomial.eval_X_pow] using hbeta_k_mem 2 (by omega) (X ^ i) (by simp; omega)
    choose cAB hAB using fun i : Fin 4 => hsurj ⟨_, hbeta2_mem i.1 i.2⟩
    let A : Fin 4 → K[X] := fun i => polyOf (cAB i).1
    let B : Fin 4 → K[X] := fun i => polyOf (cAB i).2
    have hA_deg : ∀ i : Fin 4, (A i).natDegree ≤ 3 := fun i => hpoly_deg (cAB i).1
    have hB_deg : ∀ i : Fin 4, (B i).natDegree ≤ 3 := fun i => hpoly_deg (cAB i).2
    have heq : ∀ (i : Fin 4) (a : ι),
        (α a) ^ i.1 * (α a) ^ (2 * p ^ m) = (A i).eval (α a) + (α a) ^ (p ^ m) * (B i).eval (α a) := by
      intro i a
      have ha := congr_fun (congrArg Subtype.val (hAB i)) a
      simpa [φ, w₂] using (mul_left_cancel₀ (hw₂ a) (by simpa [φ] using ha)).symm
    have heq0 : ∀ a : ι,
        (α a) ^ (2 * p ^ m) = (A ⟨0, by omega⟩).eval (α a) + (α a) ^ (p ^ m) * (B ⟨0, by omega⟩).eval (α a) := by
      intro a; simpa using heq ⟨0, by omega⟩ a
    have heq_last : ∀ a : ι,
        (α a) ^ 3 * (α a) ^ (2 * p ^ m) = (A ⟨3, by omega⟩).eval (α a) + (α a) ^ (p ^ m) * (B ⟨3, by omega⟩).eval (α a) := by
      intro a; simpa using heq ⟨3, by omega⟩ a
    let P : Fin 3 → K[X] := fun i => X * A ⟨i.1, by omega⟩ - A ⟨i.1 + 1, by omega⟩
    let Q : Fin 3 → K[X] := fun i => X * B ⟨i.1, by omega⟩ - B ⟨i.1 + 1, by omega⟩
    have hP_deg : ∀ i : Fin 3, (P i).natDegree ≤ 4 := by
      intro i
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans (hA_deg _) (by omega)))
      exact le_trans Polynomial.natDegree_mul_le (by simp; have := hA_deg ⟨i.1, by omega⟩; omega)
    have hQ_deg : ∀ i : Fin 3, (Q i).natDegree ≤ 4 := by
      intro i
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans (hB_deg _) (by omega)))
      exact le_trans Polynomial.natDegree_mul_le (by simp; have := hB_deg ⟨i.1, by omega⟩; omega)
    have hPQ : ∀ (i : Fin 3) (a : ι), (P i).eval (α a) + (α a) ^ (p ^ m) * (Q i).eval (α a) = 0 := by
      intro i a
      simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have hi0 := heq ⟨i.1, by omega⟩ a
      have hi1 := heq ⟨i.1 + 1, by omega⟩ a
      have hpow : (α a) ^ (i.1 + 1) * (α a) ^ (2 * p ^ m) = α a * ((α a) ^ i.1 * (α a) ^ (2 * p ^ m)) := by
        rw [pow_succ']; ring
      linear_combination α a * hi0.symm - hi1.symm + hpow
    by_cases hne : ∃ i : Fin 3, P i ≠ 0 ∨ Q i ≠ 0
    · obtain ⟨i, hi⟩ := hne
      exact grs_pair_eliminator_bound_gen (d := 4) (by omega) hpm5 hα hβ_inj hN
        (hA_deg ⟨0, by omega⟩) (hB_deg ⟨0, by omega⟩)
        (hA_deg ⟨3, by omega⟩) (hB_deg ⟨3, by omega⟩)
        (hP_deg i) (hQ_deg i) hi heq0 heq_last (hPQ i)
    · push Not at hne
      have hshift_A : ∀ k (hk : k < 4), X ^ k * A ⟨0, by omega⟩ = A ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          have hstep : X * A ⟨k, by omega⟩ = A ⟨k + 1, hk⟩ := sub_eq_zero.mp (hne ⟨k, by omega⟩).1
          rw [pow_succ', mul_assoc, ih (by omega), hstep]
      have hshift_B : ∀ k (hk : k < 4), X ^ k * B ⟨0, by omega⟩ = B ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          have hstep : X * B ⟨k, by omega⟩ = B ⟨k + 1, hk⟩ := sub_eq_zero.mp (hne ⟨k, by omega⟩).2
          rw [pow_succ', mul_assoc, ih (by omega), hstep]
      have hA_eq := hshift_A 3 (by omega)
      have hB_eq := hshift_B 3 (by omega)
      have hA₀_deg0 : (A ⟨0, by omega⟩).natDegree = 0 := by
        by_cases hA0 : A ⟨0, by omega⟩ = 0
        · rw [hA0, Polynomial.natDegree_zero]
        · have hmul := Polynomial.natDegree_mul (pow_ne_zero 3 Polynomial.X_ne_zero) hA0
          rw [hA_eq, Polynomial.natDegree_X_pow] at hmul
          have := hA_deg ⟨3, by omega⟩; omega
      have hB₀_deg0 : (B ⟨0, by omega⟩).natDegree = 0 := by
        by_cases hB0 : B ⟨0, by omega⟩ = 0
        · rw [hB0, Polynomial.natDegree_zero]
        · have hmul := Polynomial.natDegree_mul (pow_ne_zero 3 Polynomial.X_ne_zero) hB0
          rw [hB_eq, Polynomial.natDegree_X_pow] at hmul
          have := hB_deg ⟨3, by omega⟩; omega
      let a₀ := (A ⟨0, by omega⟩).coeff 0
      let b₀ := (B ⟨0, by omega⟩).coeff 0
      have hA₀_C : A ⟨0, by omega⟩ = C a₀ := Polynomial.eq_C_of_natDegree_eq_zero hA₀_deg0
      have hB₀_C : B ⟨0, by omega⟩ = C b₀ := Polynomial.eq_C_of_natDegree_eq_zero hB₀_deg0
      let Q_quad : K[X] := X ^ 2 - C b₀ * X - C a₀
      have hQ_ne : Q_quad ≠ 0 := by
        intro hQ0
        have hdeg : Q_quad.natDegree = 2 := by
          have hlin : (C b₀ * X + C a₀).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
            exact le_trans Polynomial.natDegree_mul_le (by simp)
          have hsub : Q_quad = X ^ 2 - (C b₀ * X + C a₀) := by simp only [Q_quad]; ring
          rw [hsub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa [Polynomial.natDegree_X_pow] using hlin)]
          exact Polynomial.natDegree_X_pow 2
        rw [hQ0, Polynomial.natDegree_zero] at hdeg
        omega
      have hQ_eval : ∀ a : ι, Q_quad.eval ((α a) ^ (p ^ m)) = 0 := by
        intro a
        have ha := heq0 a
        rw [hA₀_C, hB₀_C, Polynomial.eval_C, Polynomial.eval_C] at ha
        have hpow2 : (α a) ^ (2 * p ^ m) = ((α a) ^ (p ^ m)) ^ 2 := by rw [← pow_mul, mul_comm]
        simp only [Q_quad, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination hpow2.symm - ha.symm
      have hle2 : Fintype.card ι ≤ Q_quad.natDegree :=
        card_le_natDegree_of_eval_vanish hβ_inj hQ_ne hQ_eval
      have hdeg_le : Q_quad.natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        exact le_trans Polynomial.natDegree_mul_le (by simp)
      omega
  · -- Case `ker φ ≠ ⊥`:
    obtain ⟨⟨cA, cB⟩, hmem_ker, hne_ker⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let A := polyOf cA
    let B := polyOf cB
    have hA_deg : A.natDegree ≤ 3 := hpoly_deg cA
    have hB_deg : B.natDegree ≤ 3 := hpoly_deg cB
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra h; push Not at h
      exact hne_ker (Prod.ext (hpoly_zero cA h.1) (hpoly_zero cB h.2))
    have hAB_eval : ∀ a : ι, A.eval (α a) + (α a) ^ (p ^ m) * B.eval (α a) = 0 := by
      intro a
      have ha := congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hmem_ker)) a
      exact (by simpa [φ] using ha : w₂ a = 0 ∨ _).resolve_left (hw₂ a)
    by_cases hB0 : B = 0
    · have hA0 : A ≠ 0 := hAB_ne.resolve_right (not_not.mpr hB0)
      have hA_eval : ∀ a : ι, A.eval (α a) = 0 := fun a => by simpa [hB0] using hAB_eval a
      have hle := card_le_natDegree_of_eval_vanish hα hA0 hA_eval
      omega
    let G := EuclideanDomain.gcd A B
    have hG_ne : G ≠ 0 := fun hG0 => hB0 (zero_dvd_iff.mp (hG0 ▸ EuclideanDomain.gcd_dvd_right A B))
    obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right A B
    have hp'G : A = G * p' := hp'
    have hq'G : B = G * q' := hq'
    have hq'_ne : q' ≠ 0 := fun h => hB0 (by rw [hq'G, h, mul_zero])
    have hcop : IsCoprime p' q' := by
      have huv := EuclideanDomain.gcd_eq_gcd_ab A B
      refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
      apply mul_left_cancel₀ hG_ne
      calc G * (EuclideanDomain.gcdA A B * p' + EuclideanDomain.gcdB A B * q')
          = EuclideanDomain.gcdA A B * (G * p') + EuclideanDomain.gcdB A B * (G * q') := by ring
        _ = EuclideanDomain.gcdA A B * A + EuclideanDomain.gcdB A B * B := by rw [← hp'G, ← hq'G]
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by ring
        _ = G * 1 := by rw [mul_one]; exact huv.symm
    have hp'_deg : G.natDegree + p'.natDegree ≤ 3 := by
      by_cases hp0 : p' = 0
      · simp only [hp0, Polynomial.natDegree_zero, add_zero]
        exact le_trans (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right A B) hB0) hB_deg
      · have hA_ne : A ≠ 0 := by rw [hp'G]; exact mul_ne_zero hG_ne hp0
        rw [← Polynomial.natDegree_mul hG_ne hp0, ← hp'G]; exact hA_deg
    have hq'_deg : G.natDegree + q'.natDegree ≤ 3 := by
      rw [← Polynomial.natDegree_mul hG_ne hq'_ne, ← hq'G]; exact hB_deg
    have hlin_ne : p' + X ^ (p ^ m) * q' ≠ 0 := by
      intro hlin0
      have hp'_eq : p' = -(X ^ (p ^ m) * q') := eq_neg_of_add_eq_zero_left hlin0
      have hp'_deg_eq : p'.natDegree = p ^ m + q'.natDegree := by
        rw [hp'_eq, Polynomial.natDegree_neg,
          Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq'_ne,
          Polynomial.natDegree_X_pow]
      omega
    by_cases hGq2 : G.natDegree + q'.natDegree ≤ 2
    · have hprod_ne : G * (p' + X ^ (p ^ m) * q') ≠ 0 := mul_ne_zero hG_ne hlin_ne
      have hprod_eval : ∀ a : ι, (G * (p' + X ^ (p ^ m) * q')).eval (α a) = 0 := by
        intro a
        have hA_ev : A.eval (α a) = G.eval (α a) * p'.eval (α a) := by rw [hp'G, Polynomial.eval_mul]
        have hB_ev : B.eval (α a) = G.eval (α a) * q'.eval (α a) := by rw [hq'G, Polynomial.eval_mul]
        have h1 := hAB_eval a; rw [hA_ev, hB_ev] at h1
        rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination h1
      have hprod_deg : (G * (p' + X ^ (p ^ m) * q')).natDegree ≤ p ^ m + 2 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hlin_deg : (p' + X ^ (p ^ m) * q').natDegree ≤ p ^ m + q'.natDegree := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
          calc (X ^ (p ^ m) * q').natDegree ≤ (X ^ (p ^ m)).natDegree + q'.natDegree := Polynomial.natDegree_mul_le
            _ ≤ p ^ m + q'.natDegree := by simp
        omega
      exact le_trans (card_le_natDegree_of_eval_vanish hα hprod_ne hprod_eval) hprod_deg
    · have hGq3 : G.natDegree + q'.natDegree = 3 := by omega
      by_cases hq0 : q'.natDegree = 0
      · have hG3 : G.natDegree = 3 := by omega
        have hp0 : p'.natDegree = 0 := by omega
        let p₀ := p'.coeff 0; let q₀ := q'.coeff 0
        have hp'_C : p' = C p₀ := Polynomial.eq_C_of_natDegree_eq_zero hp0
        have hq'_C : q' = C q₀ := Polynomial.eq_C_of_natDegree_eq_zero hq0
        have hq0_ne : q₀ ≠ 0 := fun h => hq'_ne (by rw [hq'_C, h, map_zero])
        let S_G := Finset.univ.filter (fun a : ι => G.eval (α a) = 0)
        let S_L := Finset.univ.filter (fun a : ι => G.eval (α a) ≠ 0)
        have hS_G_card : S_G.card ≤ 3 := by
          have hsub : S_G.image α ⊆ G.roots.toFinset := by
            intro y hy
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr (Finset.mem_filter.mp ha).2)
          calc S_G.card = (S_G.image α).card := (Finset.card_image_of_injective _ hα).symm
            _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ G.roots.card := Multiset.toFinset_card_le _
            _ ≤ G.natDegree := Polynomial.card_roots' G
            _ = 3 := hG3
        have hS_L_card : S_L.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          have ha_ne := (Finset.mem_filter.mp ha).2
          have hb_ne := (Finset.mem_filter.mp hb).2
          have hlin_a : p₀ + (α a) ^ (p ^ m) * q₀ = 0 := by
            have hA_ev : A.eval (α a) = G.eval (α a) * p₀ := by rw [hp'G, hp'_C, Polynomial.eval_mul, Polynomial.eval_C]
            have hB_ev : B.eval (α a) = G.eval (α a) * q₀ := by rw [hq'G, hq'_C, Polynomial.eval_mul, Polynomial.eval_C]
            have h1 := hAB_eval a; rw [hA_ev, hB_ev] at h1
            exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left ha_ne
          have hlin_b : p₀ + (α b) ^ (p ^ m) * q₀ = 0 := by
            have hA_ev : A.eval (α b) = G.eval (α b) * p₀ := by rw [hp'G, hp'_C, Polynomial.eval_mul, Polynomial.eval_C]
            have hB_ev : B.eval (α b) = G.eval (α b) * q₀ := by rw [hq'G, hq'_C, Polynomial.eval_mul, Polynomial.eval_C]
            have h1 := hAB_eval b; rw [hA_ev, hB_ev] at h1
            exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hb_ne
          apply hβ_inj
          apply mul_right_cancel₀ hq0_ne
          linear_combination hlin_a - hlin_b
        have huniv : Fintype.card ι = S_G.card + S_L.card := by
          rw [← Finset.card_univ]
          exact (Finset.card_filter_add_card_filter_not (fun a : ι => G.eval (α a) = 0)).symm
        omega
      · have hq_pos : 1 ≤ q'.natDegree := by omega
        have hG2 : G.natDegree ≤ 2 := by omega
        let S_bad := Finset.univ.filter (fun a : ι => p'.eval (α a) + (α a) ^ (p ^ m) * q'.eval (α a) ≠ 0)
        have hS_bad_sub : S_bad ⊆ Finset.univ.filter (fun a : ι => G.eval (α a) = 0) := by
          intro a ha
          simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          have hA_ev : A.eval (α a) = G.eval (α a) * p'.eval (α a) := by rw [hp'G, Polynomial.eval_mul]
          have hB_ev : B.eval (α a) = G.eval (α a) * q'.eval (α a) := by rw [hq'G, Polynomial.eval_mul]
          have h1 := hAB_eval a; rw [hA_ev, hB_ev] at h1
          by_contra hGa
          exact ha ((mul_eq_zero.mp (by linear_combination h1)).resolve_left hGa)
        have hS_G_card : (Finset.univ.filter (fun a : ι => G.eval (α a) = 0)).card ≤ G.natDegree := by
          have hsub : (Finset.univ.filter (fun a : ι => G.eval (α a) = 0)).image α ⊆ G.roots.toFinset := by
            intro y hy
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr (Finset.mem_filter.mp ha).2)
          calc (Finset.univ.filter (fun a : ι => G.eval (α a) = 0)).card
              = ((Finset.univ.filter (fun a : ι => G.eval (α a) = 0)).image α).card :=
                (Finset.card_image_of_injective _ hα).symm
            _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ G.roots.card := Multiset.toFinset_card_le _
            _ ≤ G.natDegree := Polynomial.card_roots' G
        have hS_bad_card : S_bad.card ≤ G.natDegree := le_trans (Finset.card_le_card hS_bad_sub) hS_G_card
        by_cases hbad_lt : S_bad.card < G.natDegree
        · let G' : K[X] := ∏ a ∈ S_bad, (X - C (α a))
          have hG'_ne : G' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => Polynomial.X_sub_C_ne_zero (α a)
          have hG'_deg : G'.natDegree ≤ S_bad.card := by
            calc G'.natDegree ≤ ∑ a ∈ S_bad, (X - C (α a)).natDegree := Polynomial.natDegree_prod_le _ _
              _ = ∑ _a ∈ S_bad, 1 := Finset.sum_congr rfl fun a _ => Polynomial.natDegree_X_sub_C (α a)
              _ = S_bad.card := by simp
          have hprod_ne : G' * (p' + X ^ (p ^ m) * q') ≠ 0 := mul_ne_zero hG'_ne hlin_ne
          have hprod_eval : ∀ a : ι, (G' * (p' + X ^ (p ^ m) * q')).eval (α a) = 0 := by
            intro a
            rw [Polynomial.eval_mul]
            by_cases ha : a ∈ S_bad
            · have hG'0 : G'.eval (α a) = 0 := by
                dsimp only [G']
                rw [← Polynomial.coe_evalRingHom, map_prod]
                exact Finset.prod_eq_zero ha (by simp)
              rw [hG'0, zero_mul]
            · simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
              rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ha, mul_zero]
          have hprod_deg : (G' * (p' + X ^ (p ^ m) * q')).natDegree ≤ p ^ m + 2 := by
            refine le_trans Polynomial.natDegree_mul_le ?_
            have hlin_deg : (p' + X ^ (p ^ m) * q').natDegree ≤ p ^ m + q'.natDegree := by
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
              calc (X ^ (p ^ m) * q').natDegree ≤ (X ^ (p ^ m)).natDegree + q'.natDegree := Polynomial.natDegree_mul_le
                _ ≤ p ^ m + q'.natDegree := by simp
            omega
          exact le_trans (card_le_natDegree_of_eval_vanish hα hprod_ne hprod_eval) hprod_deg
        · have hS_bad_eq : S_bad.card = G.natDegree := by omega
          let S_L := Finset.univ.filter (fun a : ι => p'.eval (α a) + (α a) ^ (p ^ m) * q'.eval (α a) = 0)
          have hS_L_card : 10 ≤ S_L.card := by
            have huniv : Fintype.card ι = S_bad.card + S_L.card := by
              rw [← Finset.card_univ]
              exact (Finset.card_filter_add_card_filter_not (fun a : ι => p'.eval (α a) + (α a) ^ (p ^ m) * q'.eval (α a) ≠ 0)).symm.trans
                (by congr 2; ext a; simp [S_L])
            omega
          by_cases hr1 : Module.finrank K (LinearMap.ker φ) = 1
          · -- Subcase `r = 1`: `dim(W / range φ) ≤ 1`, use `β^2` then `β^3`!
            have hdom : Module.finrank K ((Fin 4 → K) × (Fin 4 → K)) = 8 := by simp [Module.finrank_prod]
            have hrk_range : Module.finrank K (LinearMap.range φ) = 7 := by
              have hrt := LinearMap.finrank_range_add_finrank_ker φ
              omega
            let Q_mod := W ⧸ LinearMap.range φ
            have hQ_mod_dim : Module.finrank K Q_mod ≤ 1 := by
              have hqt := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
              change Module.finrank K W ≤ 8 at hdim
              dsimp only [Q_mod] at hqt ⊢
              omega
            let mkQ := Submodule.mkQ (LinearMap.range φ)
            let T₂ : (Fin 4 → K) →ₗ[K] Q_mod :=
              { toFun := fun cL => mkQ ⟨fun a => w₂ a * ((polyOf cL).eval (α a) * (α a) ^ (2 * p ^ m)),
                  hbeta_k_mem 2 (by omega) (polyOf cL) (hpoly_deg cL)⟩
                map_add' := fun x y => by
                  rw [← map_add]; congr 1; ext a
                  have hpa : polyOf (x + y) = polyOf x + polyOf y := by
                    simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
                  change w₂ a * ((polyOf (x + y)).eval (α a) * (α a) ^ (2 * p ^ m)) =
                    w₂ a * ((polyOf x).eval (α a) * (α a) ^ (2 * p ^ m)) +
                    w₂ a * ((polyOf y).eval (α a) * (α a) ^ (2 * p ^ m))
                  rw [hpa, Polynomial.eval_add]; ring
                map_smul' := fun r x => by
                  rw [← map_smul]; congr 1; ext a
                  have hpa : polyOf (r • x) = C r * polyOf x := by
                    simp [polyOf, Finset.mul_sum, map_mul, mul_assoc]
                  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                  rw [hpa, Polynomial.eval_mul, Polynomial.eval_C]; ring }
            have hT₂_ker_dim : 3 ≤ Module.finrank K (LinearMap.ker T₂) := by
              have hrt := LinearMap.finrank_range_add_finrank_ker T₂
              have hrng := Submodule.finrank_le (LinearMap.range T₂)
              have hfin4 : Module.finrank K (Fin 4 → K) = 4 := by simp
              omega
            have hT₂_dvd : ∀ f ∈ Submodule.map polyLM (LinearMap.ker T₂), q' ∣ f := by
              intro f hf
              obtain ⟨cL, hcL, rfl⟩ := Submodule.mem_map.mp hf
              have hmem_rng : ⟨fun a => w₂ a * ((polyOf cL).eval (α a) * (α a) ^ (2 * p ^ m)),
                  hbeta_k_mem 2 (by omega) (polyOf cL) (hpoly_deg cL)⟩ ∈ LinearMap.range φ := by
                exact (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mp (LinearMap.mem_ker.mp hcL)
              obtain ⟨⟨cC, cD⟩, hCD⟩ := hmem_rng
              let L := polyOf cL; let C_p := polyOf cC; let D_p := polyOf cD
              let E₂ : K[X] := L * p' ^ 2 - q' ^ 2 * C_p + q' * p' * D_p
              have hE₂_eval : ∀ a ∈ S_L, E₂.eval (α a) = 0 := by
                intro a ha
                simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                have hCDa := congr_fun (congrArg Subtype.val hCD) a
                have hCDa' : (C_p.eval (α a) + (α a) ^ (p ^ m) * D_p.eval (α a)) =
                    L.eval (α a) * (α a) ^ (2 * p ^ m) :=
                  mul_left_cancel₀ (hw₂ a) (by simpa [φ, L, C_p, D_p] using hCDa)
                have hpow2 : (α a) ^ (2 * p ^ m) = ((α a) ^ (p ^ m)) ^ 2 := by rw [← pow_mul, mul_comm]
                simp only [E₂, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
                linear_combination (L.eval (α a) * (p'.eval (α a) - (α a) ^ (p ^ m) * q'.eval (α a)) + q'.eval (α a) * D_p.eval (α a)) * ha +
                  q'.eval (α a) ^ 2 * hCDa'.symm - L.eval (α a) * q'.eval (α a) ^ 2 * hpow2
              have hE₂_deg : E₂.natDegree ≤ 9 := by
                have hL3 : L.natDegree ≤ 3 := hpoly_deg cL
                have hC3 : C_p.natDegree ≤ 3 := hpoly_deg cC
                have hD3 : D_p.natDegree ≤ 3 := hpoly_deg cD
                have hp3 : p'.natDegree ≤ 3 := by omega
                have hq3 : q'.natDegree ≤ 3 := by omega
                have h1 : (L * p' ^ 2).natDegree ≤ 9 := by
                  calc (L * p' ^ 2).natDegree ≤ L.natDegree + (p' ^ 2).natDegree := Polynomial.natDegree_mul_le
                    _ ≤ 3 + 2 * p'.natDegree := by
                        gcongr; rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
                    _ ≤ 9 := by omega
                have h2 : (q' ^ 2 * C_p).natDegree ≤ 9 := by
                  calc (q' ^ 2 * C_p).natDegree ≤ (q' ^ 2).natDegree + C_p.natDegree := Polynomial.natDegree_mul_le
                    _ ≤ 2 * q'.natDegree + 3 := by
                        gcongr; rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
                    _ ≤ 9 := by omega
                have h3 : (q' * p' * D_p).natDegree ≤ 9 := by
                  calc (q' * p' * D_p).natDegree ≤ (q' * p').natDegree + D_p.natDegree := Polynomial.natDegree_mul_le
                    _ ≤ q'.natDegree + p'.natDegree + 3 := by gcongr; exact Polynomial.natDegree_mul_le
                    _ ≤ 9 := by omega
                exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)) h3)
              have hE₂0 : E₂ = 0 := by
                by_contra hE
                have hsub : S_L.image α ⊆ E₂.roots.toFinset := by
                  intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
                  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE).mpr (hE₂_eval a ha))
                have hc1 : S_L.card = (S_L.image α).card := (Finset.card_image_of_injective _ hα).symm
                have hc2 := Finset.card_le_card hsub
                have hc3 := Multiset.toFinset_card_le E₂.roots
                have hc4 := Polynomial.card_roots' E₂
                omega
              have hdvd_p2 : q' ∣ L * p' ^ 2 := by
                refine ⟨q' * C_p - p' * D_p, ?_⟩
                linear_combination hE₂0
              exact hcop.symm.pow_right.dvd_of_dvd_mul_right hdvd_p2
            have hT₂_deg : ∀ f ∈ Submodule.map polyLM (LinearMap.ker T₂), f.natDegree ≤ 3 := by
              intro f hf; obtain ⟨cL, _, rfl⟩ := Submodule.mem_map.mp hf; exact hpoly_deg cL
            have hq_deg1 : q'.natDegree = 1 := by
              by_contra hq_ne1
              have hq_ge2 : 2 ≤ q'.natDegree := by omega
              have hle2 := finrank_poly_dvd_le_two q' hq'_ne hq_ge2 (Submodule.map polyLM (LinearMap.ker T₂)) hT₂_deg hT₂_dvd
              have hinj_map : Module.finrank K (Submodule.map polyLM (LinearMap.ker T₂)) =
                  Module.finrank K (LinearMap.ker T₂) :=
                (Submodule.equivMapOfInjective polyLM hpoly_inj (LinearMap.ker T₂)).finrank_eq.symm
              omega
            -- Now `q'.natDegree = 1`, use `β^3`!
            let T₃ : (Fin 4 → K) →ₗ[K] Q_mod :=
              { toFun := fun cM => mkQ ⟨fun a => w₂ a * ((polyOf cM).eval (α a) * (α a) ^ (3 * p ^ m)),
                  hbeta_k_mem 3 (by omega) (polyOf cM) (hpoly_deg cM)⟩
                map_add' := fun x y => by
                  rw [← map_add]; congr 1; ext a
                  have hpa : polyOf (x + y) = polyOf x + polyOf y := by
                    simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
                  change w₂ a * ((polyOf (x + y)).eval (α a) * (α a) ^ (3 * p ^ m)) =
                    w₂ a * ((polyOf x).eval (α a) * (α a) ^ (3 * p ^ m)) +
                    w₂ a * ((polyOf y).eval (α a) * (α a) ^ (3 * p ^ m))
                  rw [hpa, Polynomial.eval_add]; ring
                map_smul' := fun r x => by
                  rw [← map_smul]; congr 1; ext a
                  have hpa : polyOf (r • x) = C r * polyOf x := by
                    simp [polyOf, Finset.mul_sum, map_mul, mul_assoc]
                  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                  rw [hpa, Polynomial.eval_mul, Polynomial.eval_C]; ring }
            have hT₃_ker_dim : 3 ≤ Module.finrank K (LinearMap.ker T₃) := by
              have hrt := LinearMap.finrank_range_add_finrank_ker T₃
              have hrng := Submodule.finrank_le (LinearMap.range T₃)
              have hfin4 : Module.finrank K (Fin 4 → K) = 4 := by simp
              omega
            have hT₃_dvd : ∀ f ∈ Submodule.map polyLM (LinearMap.ker T₃), q' ^ 2 ∣ f := by
              intro f hf
              obtain ⟨cM, hcM, rfl⟩ := Submodule.mem_map.mp hf
              have hmem_rng : ⟨fun a => w₂ a * ((polyOf cM).eval (α a) * (α a) ^ (3 * p ^ m)),
                  hbeta_k_mem 3 (by omega) (polyOf cM) (hpoly_deg cM)⟩ ∈ LinearMap.range φ :=
                (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mp (LinearMap.mem_ker.mp hcM)
              obtain ⟨⟨cC, cD⟩, hCD⟩ := hmem_rng
              let M := polyOf cM; let C_p := polyOf cC; let D_p := polyOf cD
              let E₃ : K[X] := M * p' ^ 3 + q' ^ 3 * C_p - p' * q' ^ 2 * D_p
              have hE₃_eval : ∀ a ∈ S_L, E₃.eval (α a) = 0 := by
                intro a ha
                simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                have hCDa := congr_fun (congrArg Subtype.val hCD) a
                have hCDa' : (C_p.eval (α a) + (α a) ^ (p ^ m) * D_p.eval (α a)) =
                    M.eval (α a) * (α a) ^ (3 * p ^ m) :=
                  mul_left_cancel₀ (hw₂ a) (by simpa [φ, M, C_p, D_p] using hCDa)
                have hpow3 : (α a) ^ (3 * p ^ m) = ((α a) ^ (p ^ m)) ^ 3 := by rw [← pow_mul, mul_comm]
                simp only [E₃, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
                linear_combination (M.eval (α a) * (p'.eval (α a) ^ 2 - p'.eval (α a) * (α a) ^ (p ^ m) * q'.eval (α a) +
                  ((α a) ^ (p ^ m)) ^ 2 * q'.eval (α a) ^ 2) - q'.eval (α a) ^ 2 * D_p.eval (α a)) * ha +
                  q'.eval (α a) ^ 3 * hCDa' - M.eval (α a) * q'.eval (α a) ^ 3 * hpow3
              have hE₃_deg : E₃.natDegree ≤ 6 := by
                have hM3 : M.natDegree ≤ 3 := hpoly_deg cM
                have hC3 : C_p.natDegree ≤ 3 := hpoly_deg cC
                have hD3 : D_p.natDegree ≤ 3 := hpoly_deg cD
                have hp1 : p'.natDegree ≤ 1 := by omega
                have h1 : (M * p' ^ 3).natDegree ≤ 6 := by
                  calc (M * p' ^ 3).natDegree ≤ M.natDegree + (p' ^ 3).natDegree := Polynomial.natDegree_mul_le
                    _ ≤ 3 + 3 * p'.natDegree := by
                        gcongr; exact Polynomial.natDegree_pow_le
                    _ ≤ 6 := by omega
                have h2 : (q' ^ 3 * C_p).natDegree ≤ 6 := by
                  calc (q' ^ 3 * C_p).natDegree ≤ (q' ^ 3).natDegree + C_p.natDegree := Polynomial.natDegree_mul_le
                    _ ≤ 3 * q'.natDegree + 3 := by
                        gcongr; exact Polynomial.natDegree_pow_le
                    _ ≤ 6 := by omega
                have h3 : (p' * q' ^ 2 * D_p).natDegree ≤ 6 := by
                  calc (p' * q' ^ 2 * D_p).natDegree ≤ (p' * q' ^ 2).natDegree + D_p.natDegree := Polynomial.natDegree_mul_le
                    _ ≤ p'.natDegree + (q' ^ 2).natDegree + 3 := by gcongr; exact Polynomial.natDegree_mul_le
                    _ ≤ p'.natDegree + 2 * q'.natDegree + 3 := by
                        gcongr; rw [pow_two, two_mul]; exact Polynomial.natDegree_mul_le
                    _ ≤ 6 := by omega
                exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)) h3)
              have hE₃0 : E₃ = 0 := by
                by_contra hE
                have hsub : S_L.image α ⊆ E₃.roots.toFinset := by
                  intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
                  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE).mpr (hE₃_eval a ha))
                have hc1 : S_L.card = (S_L.image α).card := (Finset.card_image_of_injective _ hα).symm
                have hc2 := Finset.card_le_card hsub
                have hc3 := Multiset.toFinset_card_le E₃.roots
                have hc4 := Polynomial.card_roots' E₃
                omega
              have hdvd_p3 : q' ^ 2 ∣ M * p' ^ 3 := by
                refine ⟨-q' * C_p + p' * D_p, ?_⟩
                linear_combination hE₃0
              exact ((hcop.symm.pow_right (n := 3)).pow_left (m := 2)).dvd_of_dvd_mul_right hdvd_p3
            have hT₃_deg : ∀ f ∈ Submodule.map polyLM (LinearMap.ker T₃), f.natDegree ≤ 3 := by
              intro f hf; obtain ⟨cM, _, rfl⟩ := Submodule.mem_map.mp hf; exact hpoly_deg cM
            have hq2_deg : (q' ^ 2).natDegree = 2 := by
              rw [pow_two, Polynomial.natDegree_mul hq'_ne hq'_ne, hq_deg1]
            have hle2 := finrank_poly_dvd_le_two (q' ^ 2) (pow_ne_zero 2 hq'_ne) (by omega)
              (Submodule.map polyLM (LinearMap.ker T₃)) hT₃_deg hT₃_dvd
            have hinj_map : Module.finrank K (Submodule.map polyLM (LinearMap.ker T₃)) =
                Module.finrank K (LinearMap.ker T₃) :=
              (Submodule.equivMapOfInjective polyLM hpoly_inj (LinearMap.ker T₃)).finrank_eq.symm
            omega
          · -- Subcase `2 ≤ r`: show `ker φ` has `finrank ≤ 1`, contradiction!
            have hr2 : 2 ≤ Module.finrank K (LinearMap.ker φ) := by
              have hbot : 1 ≤ Module.finrank K (LinearMap.ker φ) :=
                Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨⟨cA, cB⟩, hmem_ker⟩, by simpa using hne_ker⟩
              omega
            let G₀ : K[X] := ∏ a ∈ S_bad, (X - C (α a))
            have hG₀_ne : G₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => Polynomial.X_sub_C_ne_zero (α a)
            have hG₀_deg : G₀.natDegree = G.natDegree := by
              have h1 : G₀.natDegree ≤ S_bad.card := by
                calc G₀.natDegree ≤ ∑ a ∈ S_bad, (X - C (α a)).natDegree := Polynomial.natDegree_prod_le _ _
                  _ = S_bad.card := by simp
              have h2 : S_bad.card ≤ G₀.natDegree := by
                have hsub : S_bad.image α ⊆ G₀.roots.toFinset := by
                  intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
                  refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG₀_ne).mpr ?_)
                  rw [Polynomial.IsRoot.def]
                  dsimp only [G₀]; rw [← Polynomial.coe_evalRingHom, map_prod]
                  exact Finset.prod_eq_zero ha (by simp)
                calc S_bad.card = (S_bad.image α).card := (Finset.card_image_of_injective _ hα).symm
                  _ ≤ G₀.roots.toFinset.card := Finset.card_le_card hsub
                  _ ≤ G₀.roots.card := Multiset.toFinset_card_le _
                  _ ≤ G₀.natDegree := Polynomial.card_roots' G₀
              omega
            let pairPolyLM : ((Fin 4 → K) × (Fin 4 → K)) →ₗ[K] (K[X] × K[X]) :=
              { toFun := fun ab => (polyOf ab.1, polyOf ab.2)
                map_add' := fun x y => by ext <;> simp [polyOf, Finset.sum_add_distrib, map_add, add_mul]
                map_smul' := fun r x => by ext <;> simp [polyOf, Finset.mul_sum, map_mul, mul_assoc] }
            have hpair_inj : Function.Injective pairPolyLM := fun x y h =>
              Prod.ext (hpoly_inj (congrArg Prod.fst h)) (hpoly_inj (congrArg Prod.snd h))
            have hker_le_span : Submodule.map pairPolyLM (LinearMap.ker φ) ≤
                K ∙ (G₀ * p', G₀ * q') := by
              intro uv huv
              obtain ⟨⟨cA₂, cB₂⟩, hc2, rfl⟩ := Submodule.mem_map.mp huv
              let A₂ := polyOf cA₂; let B₂ := polyOf cB₂
              have hA₂_deg : A₂.natDegree ≤ 3 := hpoly_deg cA₂
              have hB₂_deg : B₂.natDegree ≤ 3 := hpoly_deg cB₂
              have hAB₂_eval : ∀ a : ι, A₂.eval (α a) + (α a) ^ (p ^ m) * B₂.eval (α a) = 0 := by
                intro a
                have ha := congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hc2)) a
                exact (by simpa [φ] using ha : w₂ a = 0 ∨ _).resolve_left (hw₂ a)
              let E_lin : K[X] := q' * A₂ - p' * B₂
              have hE_lin_eval : ∀ a ∈ S_L, E_lin.eval (α a) = 0 := by
                intro a ha
                simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                have h2 := hAB₂_eval a
                simp only [E_lin, Polynomial.eval_sub, Polynomial.eval_mul]
                linear_combination q'.eval (α a) * h2 - B₂.eval (α a) * ha
              have hE_lin_deg : E_lin.natDegree ≤ 6 := by
                have hp3 : p'.natDegree ≤ 3 := by omega
                have hq3 : q'.natDegree ≤ 3 := by omega
                refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
                · exact le_trans Polynomial.natDegree_mul_le (by omega)
                · exact le_trans Polynomial.natDegree_mul_le (by omega)
              have hE_lin0 : E_lin = 0 := by
                by_contra hE
                have hsub : S_L.image α ⊆ E_lin.roots.toFinset := by
                  intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
                  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE).mpr (hE_lin_eval a ha))
                have hc1 : S_L.card = (S_L.image α).card := (Finset.card_image_of_injective _ hα).symm
                have hc2' := Finset.card_le_card hsub
                have hc3 := Multiset.toFinset_card_le E_lin.roots
                have hc4 := Polynomial.card_roots' E_lin
                omega
              have hdvd_B₂ : q' ∣ B₂ := hcop.symm.dvd_of_dvd_mul_left ⟨A₂, (sub_eq_zero.mp hE_lin0).symm⟩
              obtain ⟨H, hH_eq⟩ := hdvd_B₂
              have hA₂_eq : A₂ = H * p' := by
                have hqB : q' * A₂ = q' * (H * p') := by
                  calc q' * A₂ = p' * B₂ := sub_eq_zero.mp hE_lin0
                    _ = p' * (q' * H) := by rw [hH_eq]
                    _ = q' * (H * p') := by ring
                have := mul_left_cancel₀ hq'_ne hqB
                exact this
              have hB₂_eq : B₂ = H * q' := by rw [hH_eq, mul_comm]
              have hH_bad : ∀ a ∈ S_bad, H.eval (α a) = 0 := by
                intro a ha
                simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                have h2 := hAB₂_eval a
                rw [hA₂_eq, hB₂_eq, Polynomial.eval_mul, Polynomial.eval_mul] at h2
                exact (mul_eq_zero.mp (by linear_combination h2)).resolve_right ha
              have hG₀_dvd_H : G₀ ∣ H := by
                dsimp only [G₀]
                refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun a ha => ?_)
                · have hne : α a ≠ α b := fun h => hab (hα h)
                  have hsub : α b - α a ≠ 0 := sub_ne_zero.mpr hne.symm
                  refine ⟨C (α b - α a)⁻¹, -C (α b - α a)⁻¹, ?_⟩
                  calc C (α b - α a)⁻¹ * (X - C (α a)) + (-C (α b - α a)⁻¹) * (X - C (α b))
                      = C (α b - α a)⁻¹ * (C (α b) - C (α a)) := by ring
                    _ = C ((α b - α a)⁻¹ * (α b - α a)) := by rw [← map_sub, ← map_mul]
                    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
                · rw [Polynomial.dvd_iff_isRoot]; exact hH_bad a ha
              obtain ⟨K₀, hK₀_eq⟩ := hG₀_dvd_H
              by_cases hK0 : K₀ = 0
              · have hH0 : H = 0 := by rw [hK₀_eq, hK0, mul_zero]
                have hA0 : A₂ = 0 := by rw [hA₂_eq, hH0, zero_mul]
                have hB0' : B₂ = 0 := by rw [hB₂_eq, hH0, zero_mul]
                simp only [pairPolyLM, LinearMap.coe_mk, AddHom.coe_mk, A₂, B₂] at *
                rw [hA0, hB0']
                exact Submodule.zero_mem _
              · have hH_ne : H ≠ 0 := by rw [hK₀_eq]; exact mul_ne_zero hG₀_ne hK0
                have hK₀_deg : K₀.natDegree = 0 := by
                  have hm1 := Polynomial.natDegree_mul hH_ne hq'_ne
                  have hm2 := Polynomial.natDegree_mul hG₀_ne hK0
                  rw [← hB₂_eq] at hm1
                  rw [← hK₀_eq] at hm2
                  omega
                let c₀ := K₀.coeff 0
                have hK₀_C : K₀ = C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hK₀_deg
                rw [Submodule.mem_span_singleton]
                refine ⟨c₀, ?_⟩
                refine Prod.ext ?_ ?_
                · simp [pairPolyLM, A₂, hA₂_eq, hK₀_eq, hK₀_C, Polynomial.smul_eq_C_mul]; ring
                · simp [pairPolyLM, B₂, hB₂_eq, hK₀_eq, hK₀_C, Polynomial.smul_eq_C_mul]; ring
            have hspan_le1 : Module.finrank K (K ∙ (G₀ * p', G₀ * q')) ≤ 1 := le_trans (finrank_span_le_card _) (by simp)
            have hmap_dim : Module.finrank K (Submodule.map pairPolyLM (LinearMap.ker φ)) =
                Module.finrank K (LinearMap.ker φ) :=
              (Submodule.equivMapOfInjective pairPolyLM hpair_inj (LinearMap.ker φ)).finrank_eq.symm
            have hle1 := le_trans (Submodule.finrank_mono hker_le_span) hspan_le1
            omega

/-- **Conjecture 1 (`t = 1` Sharp Staircase Jump for `d = 4` GRS Codes, `s_p(k) ≥ 3`)**:
For any `d = 4` GRS code `U = grsSpace 4 u α` (`u` nowhere zero, `α` injective) of length
`12 ≤ |ι|` over `K` of characteristic `p`, if `U` is weighted `k`-self-orthogonal (`k < |K|`,
`s_p(k) ≥ 3`, with two distinct nonzero base-`p` digit positions `r₁ < r₂`) and
`|ι| > p ^ (r₂ - r₁) + 2`, then the bound strictly improves to:
  `s_p(k) * 4 ≤ |ι| + s_p(k) - 4`. -/
theorem grs_padic_strict_dim4_jump {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {w u α : ι → K} (hw : ∀ a : ι, w a ≠ 0) (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    {k : ℕ} (hk : k < Fintype.card K)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hs3 : 3 ≤ padicDigitSum p k)
    (hN : 12 ≤ Fintype.card ι)
    (hN_gt : p ^ (r₂ - r₁) + 2 < Fintype.card ι)
    (hpow : ∀ x ∈ grsSpace 4 u α, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * 4 ≤ Fintype.card ι + padicDigitSum p k - 4 := by
  have : Fact p.Prime := ⟨hp⟩
  let U := grsSpace 4 u α
  have hU_dim : Module.finrank K U = 4 := grsSpace_finrank 4 u α hu hα (by omega)
  have hU_mds : IsMDS U := grsSpace_isMDS 4 u α hu hα (by omega)
  let elist := padicExpList p k
  let s := padicDigitSum p k
  have hlen : elist.length = s := padicExpList_length p k
  have hmem1 : r₁ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd1)
  have hmem2 : r₂ ∈ elist := List.count_pos_iff.mp (by rw [padicExpList_count hp.two_le]; exact hd2)
  have hmem2' : r₂ ∈ elist.erase r₁ := (List.mem_erase_of_ne (ne_of_gt hr12)).mpr hmem2
  let rest := (elist.erase r₁).erase r₂
  have hperm1 : elist.Perm (r₁ :: elist.erase r₁) := List.perm_cons_erase hmem1
  have hperm2 : (elist.erase r₁).Perm (r₂ :: rest) := List.perm_cons_erase hmem2'
  have hperm_all : elist.Perm (rest ++ [r₁, r₂]) :=
    hperm1.trans ((hperm2.cons r₁).trans (List.perm_append_comm (l₁ := [r₁, r₂]) (l₂ := rest)))
  let L := elist.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
  let L_rest := rest.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
  let C₁ := autTwist (finiteFieldFrobEquiv K p r₁) U
  let C₂ := autTwist (finiteFieldFrobEquiv K p r₂) U
  let B := hadamardProd C₁ C₂
  have hlist_eq : listHadamardProd L = listHadamardProd (L_rest ++ [B]) := by
    have hpermL : L.Perm (L_rest ++ [C₁, C₂]) := by
      simpa [L, L_rest, C₁, C₂, List.map_append] using hperm_all.map (fun e => autTwist (finiteFieldFrobEquiv K p e) U)
    rw [listHadamardProd_perm hpermL]
    clear hpermL
    induction L_rest with
    | nil => simp [listHadamardProd, B]
    | cons X xs ih =>
      rw [List.cons_append, List.cons_append,
        listHadamardProd_cons_of_nonempty X (xs ++ [C₁, C₂]) (by simp),
        listHadamardProd_cons_of_nonempty X (xs ++ [B]) (by simp), ih]
  have hB_dim : 9 ≤ Module.finrank K B := by
    have hC2_eq : C₂ = autTwist (finiteFieldFrobEquiv K p r₁)
        (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U) := by
      dsimp only [C₂]
      rw [← autTwist_finiteFieldFrobEquiv_add, Nat.sub_add_cancel (le_of_lt hr12)]
    have hB_eq : B = autTwist (finiteFieldFrobEquiv K p r₁)
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) := by
      dsimp only [B, C₁]
      rw [hC2_eq, autTwist_hadamardProd]
    have hfin_eq : Module.finrank K B = Module.finrank K
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) := by
      rw [hB_eq, finrank_autTwist]
    by_contra hlt
    push Not at hlt
    have hle8 : Module.finrank K
        (hadamardProd U (autTwist (finiteFieldFrobEquiv K p (r₂ - r₁)) U)) ≤ 8 := by omega
    have hbd := grs_four_frobenius_pair_dim_le_eight_length_bound (by omega : 1 ≤ r₂ - r₁) hu hα hN hle8
    omega
  have hU_full : HasFullSupport U := by
    intro a
    refine ⟨u, (mem_grsSpace_iff 4 u α u).mpr ⟨1, Or.inr (by simp), fun b => by simp⟩, hu a⟩
  have hB_full : HasFullSupport B := by
    intro a
    have h1 : (fun b => (u b) ^ (p ^ r₁)) ∈ C₁ := by
      change (fun b => (finiteFieldFrobEquiv K p r₁).symm ((u b) ^ (p ^ r₁))) ∈ U
      have : (fun b => (finiteFieldFrobEquiv K p r₁).symm ((u b) ^ (p ^ r₁))) = u := by
        ext b; rw [← finiteFieldFrobEquiv_apply K p r₁ (u b)]; exact (finiteFieldFrobEquiv K p r₁).symm_apply_apply _
      rw [this]; exact (mem_grsSpace_iff 4 u α u).mpr ⟨1, Or.inr (by simp), fun b => by simp⟩
    have h2 : (fun b => (u b) ^ (p ^ r₂)) ∈ C₂ := by
      change (fun b => (finiteFieldFrobEquiv K p r₂).symm ((u b) ^ (p ^ r₂))) ∈ U
      have : (fun b => (finiteFieldFrobEquiv K p r₂).symm ((u b) ^ (p ^ r₂))) = u := by
        ext b; rw [← finiteFieldFrobEquiv_apply K p r₂ (u b)]; exact (finiteFieldFrobEquiv K p r₂).symm_apply_apply _
      rw [this]; exact (mem_grsSpace_iff 4 u α u).mpr ⟨1, Or.inr (by simp), fun b => by simp⟩
    exact ⟨_, mul_mem_hadamardProd h1 h2, mul_ne_zero (pow_ne_zero _ (hu a)) (pow_ne_zero _ (hu a))⟩
  have hL_rest_mds : ∀ C ∈ L_rest, 1 ≤ Module.finrank K C ∧ IsMDS C ∧ HasFullSupport C := by
    intro C hC
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
    exact ⟨by rw [finrank_autTwist, hU_dim]; omega, isMDS_autTwist _ hU_mds, hasFullSupport_autTwist _ hU_full⟩
  have hlow := mds_listHadamardProd_base_lower_bound B hB_full L_rest hL_rest_mds
  have hsum_rest : (L_rest.map fun C : Submodule K (ι → K) => Module.finrank K C - 1).sum = 3 * rest.length := by
    have hrep : L_rest.map (fun C : Submodule K (ι → K) => Module.finrank K C - 1) =
        List.replicate rest.length 3 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp [L_rest], fun x hx => ?_⟩
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hC
      rw [finrank_autTwist, hU_dim]
    rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm]
  have hrest_len : rest.length = s - 2 := by
    have hlen_perm := hperm_all.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen_perm
    omega
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hw_ne : w ≠ 0 := fun h => hw (Classical.arbitrary ι) (congr_fun h _)
  have hup : Module.finrank K (listHadamardProd L) ≤ Fintype.card ι - 1 :=
    finrank_le_card_sub_one_of_orth_ne_zero hw_ne (listHadamardProd L) (padic_frobenius_polarization w U hk hpow)
  rw [hlist_eq] at hup
  rw [hsum_rest, hrest_len] at hlow
  omega

/-- **Local-Ring Free `d = 4` GRS Sharp Strict Bound Above `p^(r₂ - r₁) + 2`**. -/
theorem grs_localRing_padic_strict_dim4_jump {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP (IsLocalRing.ResidueField R) p] (hp : Nat.Prime p)
    {w : ι → R} (hw : ∀ a : ι, IsUnit (w a))
    {u α : ι → IsLocalRing.ResidueField R} (hu : ∀ a : ι, u a ≠ 0) (hα : Function.Injective α)
    (C : Submodule R (ι → R)) (hres : residueCode C = grsSpace 4 u α)
    {k : ℕ} (hk : k < Fintype.card (IsLocalRing.ResidueField R))
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂)
    (hd1 : 0 < (k / p ^ r₁) % p) (hd2 : 0 < (k / p ^ r₂) % p)
    (hs3 : 3 ≤ padicDigitSum p k)
    (hN : 12 ≤ Fintype.card ι)
    (hN_gt : p ^ (r₂ - r₁) + 2 < Fintype.card ι)
    (hpow : ∀ x ∈ C, ∑ a : ι, w a * (x a) ^ k = 0) :
    padicDigitSum p k * 4 ≤ Fintype.card ι + padicDigitSum p k - 4 :=
  grs_padic_strict_dim4_jump hp
    (fun a => ((hw a).map (IsLocalRing.residue R)).ne_zero) hu hα hk hr12 hd1 hd2 hs3 hN hN_gt
    (fun x hx => residueCode_power_sum_zero w C hpow x (hres ▸ hx))


end GRSStaircaseStep

end FiniteFieldFermat.PAdicFrobeniusOrthogonality
