import FiniteFieldFermat.Stage19ProjectionAndTwistedUnitary

/-!
# Stage 20: Exact `σ`-Twisted Veronese Rank of the Rational Normal Curve `RNC_r`

This module formalizes the exact rank of the `σ`-twisted Veronese matrix on the
Rational Normal Curve `RNC_r` in `ℙ^r(F)` over any field `F` equipped with a
power automorphism `σ : F ≃+* F` satisfying `∀ x : F, σ x = x ^ m` (`m ≥ 1`,
covering `σ = id` with `m = 1` and Frobenius `σ(x) = x ^ (p ^ e)` with `m = p ^ e`):

1. **Combinatorics of the Twisted Exponent Set `twistedExpSet r m`**:
   - `twistedExpSet r m := {a + m * b | 0 ≤ a ≤ r, 0 ≤ b ≤ r}`.
   - **Below the threshold (`r < m`)**: `card_twistedExpSet_of_lt` proves
     `(twistedExpSet r m).card = (r + 1) ^ 2` (base-`m` uniqueness).
   - **At or above the threshold (`m ≤ r + 1`)**: `twistedExpSet_eq_range_of_le` and
     `card_twistedExpSet_of_le` prove `twistedExpSet r m = Finset.range ((m + 1) * r + 1)`
     and `(twistedExpSet r m).card = (m + 1) * r + 1`.
   - Thus the phase transition occurs sharply at `r = m` (i.e. `k = r + 1 = p + 1` for
     Frobenius `m = p`), matching Ball's `k ≤ p` rigidity threshold.
2. **Exact Rank, Nullity, and Vanishing-Form Dimension on Affine `rncArc`**:
   - For `N` distinct affine points `t : Fin N → F` with `(m + 1) * r < N`,
     `finrank_range_twistedVeroneseMat_rncArc` proves that the rank of
     `twistedVeroneseMat σ (rncArc r t)` equals `(twistedExpSet r m).card`.
   - `finrank_twistedVeroneseDep_rncArc` proves the exact nullity
     `finrank (twistedVeroneseDep σ (rncArc r t)) = N - (twistedExpSet r m).card`.
   - `finrank_ker_transpose_twistedVeroneseMat_rncArc` proves the exact dimension of the
     space of `(1, m)`-Hermitian forms vanishing on `rncArc r t`:
     `0` when `r < m`, and `r * (r + 1 - m)` when `m ≤ r + 1`.
3. **Exact Rank on the Full Projective `rncProjArc` (including `∞ = e_r`)**:
   - Adding the point at infinity `rncInfPoint r = Pi.single (Fin.last r) 1` relaxes the
     point-count condition from `(m + 1) * r < N` to `(m + 1) * r ≤ N` (covering the full
     `(q + 1)`-point curve `RNC_r(𝔽_q)` whenever `(m + 1) * r ≤ q`), with the same exact
     rank `(twistedExpSet r m).card` (`finrank_range_twistedVeroneseMat_rncProjArc`).

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage20

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage19
open scoped Matrix

/-! ### Part 1: Combinatorics of the Twisted Exponent Set -/

/-- The set of exponents `a + m * b` for `0 ≤ a ≤ r` and `0 ≤ b ≤ r`. -/
def twistedExpSet (r m : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).image
    (fun ab => (ab.1 : ℕ) + m * (ab.2 : ℕ))

lemma mem_twistedExpSet_iff {r m e : ℕ} :
    e ∈ twistedExpSet r m ↔
      ∃ ab : Fin (r + 1) × Fin (r + 1), (ab.1 : ℕ) + m * (ab.2 : ℕ) = e := by
  simp [twistedExpSet]

lemma twistedExpSet_le {r m e : ℕ} (he : e ∈ twistedExpSet r m) :
    e ≤ (m + 1) * r := by
  rcases mem_twistedExpSet_iff.mp he with ⟨⟨a, b⟩, rfl⟩
  have ha : (a : ℕ) ≤ r := Nat.lt_succ_iff.mp a.2
  have hb : (b : ℕ) ≤ r := Nat.lt_succ_iff.mp b.2
  calc
    (a : ℕ) + m * (b : ℕ) ≤ r + m * r := Nat.add_le_add ha (Nat.mul_le_mul_left m hb)
    _ = (m + 1) * r := by ring

lemma max_mem_twistedExpSet (r m : ℕ) :
    (m + 1) * r ∈ twistedExpSet r m := by
  rw [mem_twistedExpSet_iff]
  refine ⟨(Fin.last r, Fin.last r), ?_⟩
  simp only [Fin.val_last]
  ring

lemma twistedExp_eq_max_iff {r m : ℕ} (hm : 1 ≤ m) (ab : Fin (r + 1) × Fin (r + 1)) :
    (ab.1 : ℕ) + m * (ab.2 : ℕ) = (m + 1) * r ↔ ab = (Fin.last r, Fin.last r) := by
  constructor
  · intro h
    have ha : (ab.1 : ℕ) ≤ r := Nat.lt_succ_iff.mp ab.1.2
    have hb : (ab.2 : ℕ) ≤ r := Nat.lt_succ_iff.mp ab.2.2
    have hmul : (m + 1) * r = r + m * r := by ring
    have ha_eq : (ab.1 : ℕ) = r := by
      have hmb : m * (ab.2 : ℕ) ≤ m * r := Nat.mul_le_mul_left m hb
      omega
    have hb_eq : (ab.2 : ℕ) = r := by
      have hmb : m * (ab.2 : ℕ) = m * r := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmb
    exact Prod.ext (Fin.ext (by simpa using ha_eq)) (Fin.ext (by simpa using hb_eq))
  · rintro rfl
    simp only [Fin.val_last]
    ring

/-- **Below the threshold (`r < m`)**: base-`m` representation is unique on `[0, r]²`,
so `twistedExpSet r m` has full cardinality `(r + 1) ^ 2`. -/
theorem card_twistedExpSet_of_lt {r m : ℕ} (hrm : r < m) :
    (twistedExpSet r m).card = (r + 1) ^ 2 := by
  rw [twistedExpSet, Finset.card_image_of_injective]
  · simp [sq]
  · intro ab₁ ab₂ h
    dsimp only at h
    have ha₁ : (ab₁.1 : ℕ) < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp ab₁.1.2) hrm
    have ha₂ : (ab₂.1 : ℕ) < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp ab₂.1.2) hrm
    have hb : (ab₁.2 : ℕ) = (ab₂.2 : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : m * ((ab₁.2 : ℕ) + 1) ≤ m * (ab₂.2 : ℕ) :=
          Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      · have hle : m * ((ab₂.2 : ℕ) + 1) ≤ m * (ab₁.2 : ℕ) :=
          Nat.mul_le_mul_left m (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
    have ha : (ab₁.1 : ℕ) = (ab₂.1 : ℕ) := by
      rw [hb] at h
      omega
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)

/-- **At or above the threshold (`m ≤ r + 1`)**: `twistedExpSet r m` fills the entire
interval `Finset.range ((m + 1) * r + 1)`. -/
theorem twistedExpSet_eq_range_of_le {r m : ℕ} (hm : 1 ≤ m) (hrm : m ≤ r + 1) :
    twistedExpSet r m = Finset.range ((m + 1) * r + 1) := by
  ext e
  rw [mem_twistedExpSet_iff, Finset.mem_range]
  constructor
  · rintro ⟨ab, rfl⟩
    have hle : (ab.1 : ℕ) + m * (ab.2 : ℕ) ≤ (m + 1) * r :=
      twistedExpSet_le (r := r) (m := m) (mem_twistedExpSet_iff.mpr ⟨ab, rfl⟩)
    omega
  · intro he
    by_cases hle : e ≤ m * r
    · have hb_le : e / m ≤ r := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        omega
      have ha_le : e % m ≤ r := by
        have := Nat.mod_lt e (by omega : 0 < m)
        omega
      refine ⟨(⟨e % m, by omega⟩, ⟨e / m, by omega⟩), ?_⟩
      simpa [add_comm] using Nat.div_add_mod e m
    · have ha_le : e - m * r ≤ r := by
        have : (m + 1) * r = m * r + r := by ring
        omega
      refine ⟨(⟨e - m * r, by omega⟩, Fin.last r), ?_⟩
      simp only [Fin.val_last]
      omega

/-- **At or above the threshold (`m ≤ r + 1`)**: `(twistedExpSet r m).card = (m + 1) * r + 1`. -/
theorem card_twistedExpSet_of_le {r m : ℕ} (hm : 1 ≤ m) (hrm : m ≤ r + 1) :
    (twistedExpSet r m).card = (m + 1) * r + 1 := by
  rw [twistedExpSet_eq_range_of_le hm hrm, Finset.card_range]

/-! ### Part 2: Factorization of `twistedVeroneseMat` on Affine `RNC_r` -/

section AffineRNC

variable {F : Type*} [Field F]

/-- The affine Rational Normal Curve point `(1, t, t^2, ..., t^r)` in `F^(r+1)`. -/
def rncPoint (r : ℕ) (t : F) : Fin (r + 1) → F :=
  fun i => t ^ (i : ℕ)

/-- An `N`-point affine tuple on `RNC_r`. -/
def rncArc (r : ℕ) {N : ℕ} (t : Fin N → F) : Fin N → Fin (r + 1) → F :=
  fun j => rncPoint r (t j)

/-- Collapse a `(r+1) × (r+1)` coefficient vector onto the distinct exponents `twistedExpSet r m`
by summing all entries `(a, b)` with `a + m * b = e`. -/
def collapseMap (F : Type*) [Field F] (r m : ℕ) :
    (Fin (r + 1) × Fin (r + 1) → F) →ₗ[F] (twistedExpSet r m → F) where
  toFun w e := ∑ ab ∈ (Finset.univ.filter fun ab : Fin (r + 1) × Fin (r + 1) =>
      (ab.1 : ℕ) + m * (ab.2 : ℕ) = (e : ℕ)), w ab
  map_add' w₁ w₂ := by
    ext e
    simp [Finset.sum_add_distrib]
  map_smul' c w := by
    ext e
    simp [Finset.mul_sum]

/-- `collapseMap` is surjective: every exponent in `twistedExpSet r m` has a preimage pair. -/
lemma collapseMap_surjective (r m : ℕ) :
    Function.Surjective (collapseMap F r m) := by
  classical
  let pick : twistedExpSet r m → Fin (r + 1) × Fin (r + 1) :=
    fun e => Classical.choose (mem_twistedExpSet_iff.mp e.2)
  have hpick : ∀ e : twistedExpSet r m,
      ((pick e).1 : ℕ) + m * ((pick e).2 : ℕ) = (e : ℕ) :=
    fun e => Classical.choose_spec (mem_twistedExpSet_iff.mp e.2)
  have hpick_inj : Function.Injective pick := by
    intro e₁ e₂ h
    apply Subtype.ext
    rw [← hpick e₁, ← hpick e₂, h]
  intro c
  refine ⟨fun ab => if h : ∃ e : twistedExpSet r m, pick e = ab then c (Classical.choose h) else 0, ?_⟩
  ext e
  simp only [collapseMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (pick e)]
  · have hex : ∃ e' : twistedExpSet r m, pick e' = pick e := ⟨e, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact hpick_inj (Classical.choose_spec hex)
  · intro ab hab hne
    have hneg : ¬ ∃ e' : twistedExpSet r m, pick e' = ab := by
      rintro ⟨e', he'⟩
      have hval : (e' : ℕ) = (e : ℕ) := by
        have hab_eq : (ab.1 : ℕ) + m * (ab.2 : ℕ) = (e : ℕ) := (Finset.mem_filter.mp hab).2
        rw [← hpick e', he', hab_eq]
      have he'_eq : e' = e := Subtype.ext hval
      exact hne (by rw [← he', he'_eq])
    simp only [hneg, ↓reduceDIte]
  · intro hnotmem
    exfalso
    exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick e⟩)

/-- Evaluation of a polynomial supported on `S : Finset ℕ` at the points `t : Fin N → F`. -/
def expEvalMap {N : ℕ} (t : Fin N → F) (S : Finset ℕ) :
    (S → F) →ₗ[F] (Fin N → F) where
  toFun c j := ∑ e : S, c e * (t j) ^ (e : ℕ)
  map_add' c₁ c₂ := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext j
    simp [Finset.mul_sum, mul_assoc]

/-- If `t : Fin N → F` is injective and every exponent in `S` is `< N`, then `expEvalMap t S`
is injective (Vandermonde / polynomial root-count bound). -/
lemma expEvalMap_injective {N : ℕ} {t : Fin N → F} (ht : Function.Injective t)
    {S : Finset ℕ} (hS : ∀ e ∈ S, e < N) :
    Function.Injective (expEvalMap t S) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  let P : Polynomial F := ∑ e : S, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)
  have hP_eval : ∀ j : Fin N, P.eval (t j) = 0 := by
    intro j
    have hj := congr_fun hc j
    have hev : P.eval (t j) = ∑ e : S, c e * (t j) ^ (e : ℕ) := by
      change (Polynomial.evalRingHom (t j)) P = _
      simp [P, map_sum, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    rw [hev]
    simpa [expEvalMap] using hj
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg_lt : P.natDegree < N := by
      rcases Finset.eq_empty_or_nonempty S with rfl | hneS
      · simp [P] at hne
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨?_, ?_⟩
        · have ⟨e₀, he₀⟩ := hneS
          exact lt_of_le_of_lt (Nat.zero_le _) (hS e₀ he₀)
        · intro e _
          exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (c e) (e : ℕ)) (hS e.1 e.2)
    have hsub : Finset.univ.image t ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hP_eval j
    have hcard_le : (Finset.univ.image t).card ≤ P.natDegree := by
      calc
        (Finset.univ.image t).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    have hcard_eq : (Finset.univ.image t).card = N := by
      rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
    omega
  ext e
  have hcoeff : P.coeff (e : ℕ) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hcoeff_sum : P.coeff (e : ℕ) =
      ∑ e' : S, (Polynomial.C (c e') * Polynomial.X ^ (e' : ℕ)).coeff (e : ℕ) := by
    change (Polynomial.lcoeff F (e : ℕ)) P = _
    simp [P, map_sum]
  rw [hcoeff_sum] at hcoeff
  rw [Finset.sum_eq_single e] at hcoeff
  · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hcoeff
  · intro e' _ he'
    have hval_ne : (e' : ℕ) ≠ (e : ℕ) := fun h => he' (Subtype.ext h)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hval_ne]
  · intro hnotmem
    exact absurd (Finset.mem_univ e) hnotmem

/-- Exact factorization of `(twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin` through
`collapseMap` and `expEvalMap`. -/
lemma twistedVeroneseMat_transpose_rncArc_eq (σ : F ≃+* F) {r N m : ℕ}
    (hσ : ∀ x : F, σ x = x ^ m) (t : Fin N → F) :
    (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin =
      (expEvalMap t (twistedExpSet r m)).comp (collapseMap F r m) := by
  classical
  refine LinearMap.ext fun w => funext fun j => ?_
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    LinearMap.comp_apply, expEvalMap, collapseMap, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_mul]
  rw [Finset.sum_coe_sort (twistedExpSet r m)
    (fun e => ∑ ab ∈ Finset.univ.filter (fun ab : Fin (r + 1) × Fin (r + 1) =>
      (ab.1 : ℕ) + m * (ab.2 : ℕ) = e), w ab * t j ^ e)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : Fin (r + 1) × Fin (r + 1) =>
      (ab.1 : ℕ) + m * (ab.2 : ℕ))
      (s := (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))))
      (t := twistedExpSet r m)
      (fun ab _ => mem_twistedExpSet_iff.mpr ⟨ab, rfl⟩)]
  refine Finset.sum_congr rfl ?_
  intro e _
  refine Finset.sum_congr rfl ?_
  intro ab hab
  have hab_eq : (ab.1 : ℕ) + m * (ab.2 : ℕ) = e := (Finset.mem_filter.mp hab).2
  simp only [twistedVeroneseMat, Matrix.of_apply, rncArc, rncPoint, hσ]
  rw [← pow_mul, ← pow_add, mul_comm (ab.2 : ℕ) m, hab_eq, mul_comm]

/-- **Exact Rank Theorem (Affine `RNC_r`)**: For `N` distinct points `t : Fin N → F`
with `(m + 1) * r < N` and `∀ x, σ x = x ^ m`, the rank of the `σ`-twisted Veronese
matrix on `rncArc r t` is exactly `(twistedExpSet r m).card`. -/
theorem finrank_range_twistedVeroneseMat_rncArc (σ : F ≃+* F) {r N m : ℕ}
    (hσ : ∀ x : F, σ x = x ^ m) {t : Fin N → F} (ht : Function.Injective t)
    (hN : (m + 1) * r < N) :
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t)).mulVecLin) =
      (twistedExpSet r m).card := by
  have hS : ∀ e ∈ twistedExpSet r m, e < N := fun e he =>
    lt_of_le_of_lt (twistedExpSet_le he) hN
  have hinj : Function.Injective (expEvalMap t (twistedExpSet r m)) :=
    expEvalMap_injective ht hS
  have hsurj : Function.Surjective (collapseMap F r m) := collapseMap_surjective r m
  have hrankT :
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin) =
        (twistedExpSet r m).card := by
    rw [twistedVeroneseMat_transpose_rncArc_eq σ hσ t,
      LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj).symm]
    simp
  have hrank_eq :
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t)).mulVecLin) =
        Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin) := by
    simpa [Matrix.rank] using (Matrix.rank_transpose (twistedVeroneseMat σ (rncArc r t))).symm
  rw [hrank_eq, hrankT]

/-- **Exact Nullity Theorem (Affine `RNC_r`)**: Under the same hypotheses, the dimension of
`twistedVeroneseDep σ (rncArc r t)` is `N - (twistedExpSet r m).card`. -/
theorem finrank_twistedVeroneseDep_rncArc (σ : F ≃+* F) {r N m : ℕ}
    (hσ : ∀ x : F, σ x = x ^ m) {t : Fin N → F} (ht : Function.Injective t)
    (hN : (m + 1) * r < N) :
    Module.finrank F (twistedVeroneseDep σ (rncArc r t)) = N - (twistedExpSet r m).card := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (twistedVeroneseMat σ (rncArc r t)).mulVecLin
  have hdom : Module.finrank F (Fin N → F) = N := by simp
  have hrange := finrank_range_twistedVeroneseMat_rncArc σ hσ ht hN
  change Module.finrank F (LinearMap.ker (twistedVeroneseMat σ (rncArc r t)).mulVecLin) = _
  omega

/-- **Exact Vanishing `(1, m)`-Hermitian Form Dimension (Affine `RNC_r`)**:
The space of `(1, m)`-Hermitian forms vanishing on `rncArc r t` has dimension
`(r + 1) ^ 2 - (twistedExpSet r m).card`. -/
theorem finrank_ker_transpose_twistedVeroneseMat_rncArc (σ : F ≃+* F) {r N m : ℕ}
    (hσ : ∀ x : F, σ x = x ^ m) {t : Fin N → F} (ht : Function.Injective t)
    (hN : (m + 1) * r < N) :
    Module.finrank F (LinearMap.ker (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin) =
      (r + 1) ^ 2 - (twistedExpSet r m).card := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin
  have hdom : Module.finrank F (Fin (r + 1) × Fin (r + 1) → F) = (r + 1) ^ 2 := by
    simp [sq]
  have hrank_eq :
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin) =
        (twistedExpSet r m).card := by
    have h1 := finrank_range_twistedVeroneseMat_rncArc σ hσ ht hN
    have h2 : Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin) =
        Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t)).mulVecLin) := by
      simpa [Matrix.rank] using Matrix.rank_transpose (twistedVeroneseMat σ (rncArc r t))
    rw [h2, h1]
  omega

/-- **Phase Transition Corollary (Below Threshold `r < m`)**:
When `r < m` and `(m + 1) * r < N`, `twistedVeroneseMat σ (rncArc r t)` has full rank
`(r + 1) ^ 2`, and no nonzero `(1, m)`-Hermitian form vanishes on `rncArc r t`. -/
theorem rncArc_full_rank_of_lt (σ : F ≃+* F) {r N m : ℕ}
    (hσ : ∀ x : F, σ x = x ^ m) {t : Fin N → F} (ht : Function.Injective t)
    (hrm : r < m) (hN : (m + 1) * r < N) :
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t)).mulVecLin) =
        (r + 1) ^ 2 ∧
      LinearMap.ker (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin = ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [finrank_range_twistedVeroneseMat_rncArc σ hσ ht hN, card_twistedExpSet_of_lt hrm]
  · rw [← Submodule.finrank_eq_zero]
    rw [finrank_ker_transpose_twistedVeroneseMat_rncArc σ hσ ht hN, card_twistedExpSet_of_lt hrm]
    omega

/-- **Phase Transition Corollary (At/Above Threshold `m ≤ r + 1`)**:
When `1 ≤ m`, `m ≤ r + 1`, and `(m + 1) * r < N`, `twistedVeroneseMat σ (rncArc r t)` has
exact rank `(m + 1) * r + 1`, and the space of vanishing `(1, m)`-Hermitian forms has
exact dimension `r * (r + 1 - m)`. -/
theorem rncArc_drop_rank_of_le (σ : F ≃+* F) {r N m : ℕ}
    (hσ : ∀ x : F, σ x = x ^ m) {t : Fin N → F} (ht : Function.Injective t)
    (hm : 1 ≤ m) (hrm : m ≤ r + 1) (hN : (m + 1) * r < N) :
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncArc r t)).mulVecLin) =
        (m + 1) * r + 1 ∧
      Module.finrank F (LinearMap.ker (twistedVeroneseMat σ (rncArc r t))ᵀ.mulVecLin) =
        r * (r + 1 - m) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_range_twistedVeroneseMat_rncArc σ hσ ht hN, card_twistedExpSet_of_le hm hrm]
  · rw [finrank_ker_transpose_twistedVeroneseMat_rncArc σ hσ ht hN, card_twistedExpSet_of_le hm hrm]
    have hsub : (r + 1) ^ 2 = (m + 1) * r + 1 + r * (r + 1 - m) := by
      zify [hrm]
      ring
    omega

/-! ### Part 3: Full Projective `RNC_r` Including `∞ = e_r` -/

/-- The point at infinity `∞ = (0, ..., 0, 1)` on `RNC_r`. -/
def rncInfPoint (r : ℕ) : Fin (r + 1) → F :=
  Pi.single (Fin.last r) 1

/-- The projective `(N + 1)`-point tuple on `RNC_r`: `N` affine points plus `∞`. -/
def rncProjArc (r : ℕ) {N : ℕ} (t : Fin N → F) : Fin (N + 1) → Fin (r + 1) → F :=
  Fin.snoc (rncArc r t) (rncInfPoint r)

/-- Evaluation of a polynomial supported on `twistedExpSet r m` at `N` affine points plus
the leading coefficient at `∞` (the coefficient of `X ^ ((m + 1) * r)`). -/
def expEvalProjMap {N : ℕ} (r m : ℕ) (t : Fin N → F) :
    (twistedExpSet r m → F) →ₗ[F] (Fin (N + 1) → F) where
  toFun c := Fin.snoc (expEvalMap t (twistedExpSet r m) c) (c ⟨(m + 1) * r, max_mem_twistedExpSet r m⟩)
  map_add' c₁ c₂ := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp [Fin.snoc_castSucc]
  map_smul' a c := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp [Fin.snoc_castSucc]

/-- Adding `∞` relaxes the bound from `(m + 1) * r < N` to `(m + 1) * r ≤ N`. -/
lemma expEvalProjMap_injective {N r m : ℕ} {t : Fin N → F} (ht : Function.Injective t)
    (hN : (m + 1) * r ≤ N) :
    Function.Injective (expEvalProjMap r m t) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have hlast : c ⟨(m + 1) * r, max_mem_twistedExpSet r m⟩ = 0 := by
    have := congr_fun hc (Fin.last N)
    simpa [expEvalProjMap] using this
  let S' : Finset ℕ := (twistedExpSet r m).erase ((m + 1) * r)
  have hS' : ∀ e ∈ S', e < N := by
    intro e he
    have hne : e ≠ (m + 1) * r := (Finset.mem_erase.mp he).1
    have hle : e ≤ (m + 1) * r := twistedExpSet_le (Finset.mem_erase.mp he).2
    omega
  let c' : S' → F := fun e => c ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
  have hc'_zero : expEvalMap t S' c' = 0 := by
    ext j
    have hj := congr_fun hc j.castSucc
    simp only [expEvalProjMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc,
      Pi.zero_apply, expEvalMap] at hj ⊢
    let g : ℕ → F := fun e => (if h : e ∈ twistedExpSet r m then c ⟨e, h⟩ else 0) * t j ^ e
    have hsum_full : ∑ e ∈ twistedExpSet r m, g e = ∑ e : twistedExpSet r m, c e * t j ^ (e : ℕ) := by
      rw [← Finset.sum_coe_sort (twistedExpSet r m) g]
      refine Finset.sum_congr rfl ?_
      intro e _
      simp [g, e.2]
    have hsum_erased : ∑ e ∈ S', g e = ∑ e : S', c' e * t j ^ (e : ℕ) := by
      rw [← Finset.sum_coe_sort S' g]
      refine Finset.sum_congr rfl ?_
      intro e _
      have hmem : (e : ℕ) ∈ twistedExpSet r m := (Finset.mem_erase.mp e.2).2
      simp [g, c', hmem]
    have hsplit := Finset.add_sum_erase (twistedExpSet r m) g (max_mem_twistedExpSet r m)
    have htop : g ((m + 1) * r) = 0 := by
      simp [g, max_mem_twistedExpSet r m, hlast]
    rw [htop, zero_add] at hsplit
    rw [← hsum_erased, hsplit, hsum_full, hj]
  have hc' : c' = 0 := expEvalMap_injective ht hS' (by simpa using hc'_zero)
  ext e
  by_cases he : (e : ℕ) = (m + 1) * r
  · have : e = ⟨(m + 1) * r, max_mem_twistedExpSet r m⟩ := Subtype.ext he
    rw [this, hlast]
    rfl
  · have hmem : (e : ℕ) ∈ S' := Finset.mem_erase.mpr ⟨he, e.2⟩
    have := congr_fun hc' ⟨e.1, hmem⟩
    simpa [c'] using this

/-- Exact factorization of `(twistedVeroneseMat σ (rncProjArc r t))ᵀ.mulVecLin` through
`collapseMap` and `expEvalProjMap`. -/
lemma twistedVeroneseMat_transpose_rncProjArc_eq (σ : F ≃+* F) {r N m : ℕ}
    (hm : 1 ≤ m) (hσ : ∀ x : F, σ x = x ^ m) (t : Fin N → F) :
    (twistedVeroneseMat σ (rncProjArc r t))ᵀ.mulVecLin =
      (expEvalProjMap r m t).comp (collapseMap F r m) := by
  classical
  refine LinearMap.ext fun w => funext fun j => ?_
  refine Fin.lastCases ?_ ?_ j
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      LinearMap.comp_apply, expEvalProjMap, collapseMap, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.snoc_last]
    have hfilt :
        Finset.univ.filter (fun ab : Fin (r + 1) × Fin (r + 1) =>
          (ab.1 : ℕ) + m * (ab.2 : ℕ) = (m + 1) * r) = {(Fin.last r, Fin.last r)} := by
      ext ab
      simp [twistedExp_eq_max_iff hm]
    rw [hfilt, Finset.sum_singleton]
    rw [Finset.sum_eq_single (Fin.last r, Fin.last r)]
    · simp [twistedVeroneseMat, rncProjArc, rncInfPoint]
    · intro ab _ hne
      simp only [twistedVeroneseMat, rncProjArc, rncInfPoint]
      by_cases h1 : ab.1 = Fin.last r
      · have h2 : ab.2 ≠ Fin.last r := fun h2 => hne (Prod.ext h1 h2)
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
    · intro hnotmem
      exact absurd (Finset.mem_univ _) hnotmem
  · intro i
    have haff := congr_fun (congr_arg (fun f => f w)
      (twistedVeroneseMat_transpose_rncArc_eq σ (r := r) hσ t)) i
    simpa [expEvalProjMap, rncProjArc, twistedVeroneseMat, Matrix.mulVec, dotProduct,
      Function.swap, Fin.snoc_castSucc] using haff

/-- **Exact Rank Theorem (Projective `RNC_r` including `∞`)**:
For `N` distinct affine points plus `∞` with `1 ≤ m` and `(m + 1) * r ≤ N`,
the rank of `twistedVeroneseMat σ (rncProjArc r t)` is exactly `(twistedExpSet r m).card`. -/
theorem finrank_range_twistedVeroneseMat_rncProjArc (σ : F ≃+* F) {r N m : ℕ}
    (hm : 1 ≤ m) (hσ : ∀ x : F, σ x = x ^ m) {t : Fin N → F} (ht : Function.Injective t)
    (hN : (m + 1) * r ≤ N) :
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncProjArc r t)).mulVecLin) =
      (twistedExpSet r m).card := by
  have hinj : Function.Injective (expEvalProjMap r m t) := expEvalProjMap_injective ht hN
  have hsurj : Function.Surjective (collapseMap F r m) := collapseMap_surjective r m
  have hrankT :
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncProjArc r t))ᵀ.mulVecLin) =
        (twistedExpSet r m).card := by
    rw [twistedVeroneseMat_transpose_rncProjArc_eq σ hm hσ t,
      LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj).symm]
    simp
  have hrank_eq :
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncProjArc r t)).mulVecLin) =
        Module.finrank F (LinearMap.range (twistedVeroneseMat σ (rncProjArc r t))ᵀ.mulVecLin) := by
    simpa [Matrix.rank] using (Matrix.rank_transpose (twistedVeroneseMat σ (rncProjArc r t))).symm
  rw [hrank_eq, hrankT]

/-- **Exact Nullity Theorem (Projective `RNC_r` including `∞`)**:
Under `1 ≤ m` and `(m + 1) * r ≤ N`,
`finrank (twistedVeroneseDep σ (rncProjArc r t)) = N + 1 - (twistedExpSet r m).card`. -/
theorem finrank_twistedVeroneseDep_rncProjArc (σ : F ≃+* F) {r N m : ℕ}
    (hm : 1 ≤ m) (hσ : ∀ x : F, σ x = x ^ m) {t : Fin N → F} (ht : Function.Injective t)
    (hN : (m + 1) * r ≤ N) :
    Module.finrank F (twistedVeroneseDep σ (rncProjArc r t)) =
      N + 1 - (twistedExpSet r m).card := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (twistedVeroneseMat σ (rncProjArc r t)).mulVecLin
  have hdom : Module.finrank F (Fin (N + 1) → F) = N + 1 := by simp
  have hrange := finrank_range_twistedVeroneseMat_rncProjArc σ hm hσ ht hN
  change Module.finrank F (LinearMap.ker (twistedVeroneseMat σ (rncProjArc r t)).mulVecLin) = _
  omega

end AffineRNC

end FiniteFieldFermat.Stage20
