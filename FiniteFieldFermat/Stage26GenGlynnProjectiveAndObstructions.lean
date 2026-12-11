import FiniteFieldFermat.Stage16TwistedLiftObstruction
import FiniteFieldFermat.Stage17MultiDimTwistedLift
import FiniteFieldFermat.Stage25TwistedCurveFamilies

/-!
# Stage 26: Projective Completion of the Infinite Glynn–Frobenius Family and Lift Obstructions

This module completes the infinite Glynn–Frobenius affine curve family of Stage 25 by adjoining
the point at infinity in two canonical projective embeddings over every square finite field
`𝔽_{(r+1)²}` (`r ≥ 2`) with order-2 Frobenius `σ : x ↦ x ^ (r + 1)`:

1. **Compact Projective Completion `genGlynnProj` in `ℙ^r(𝔽_{(r+1)²})`** (`q + 1` points):
   - Appends `∞ = e_r` to Stage 25's `genGlynnAffine r σ c eF`.
   - `genGlynnProjWeight_mem_twistedVeroneseDep`: for **any** `c : F` (with no norm restriction!),
     the weight vector equal to `1` on all affine points and `1 + c * σ c` at `∞` lies in
     `twistedVeroneseDep σ (genGlynnProj r σ c eF)`.
   - `genGlynnProjWeight_ne_zero`: whenever `1 + c * σ c ≠ 0`, this weight is nowhere-zero.
   - `genGlynnProj_no_multiLift_of_secant_cover` & `genGlynnProj_multiLift_hyperplane_incidence_lt`:
     whenever `genGlynnProj` is a complete arc (or secant-hyperplane covered) and `1 + c * σ c ≠ 0`,
     it admits no one-step arc lift to `ℙ^{r+1}(F)` and satisfies the multi-lift hyperplane-incidence
     obstruction from Stage 16/17.
2. **Full-Dimension Projective Glynn–Frobenius Family `genGlynnFullProj` in `ℙ^{2r}(𝔽_{(r+1)²})`**
   (`q + 1` points, recovering Glynn's `10`-arc `glynnArc` in `ℙ⁴(𝔽₉)` at `r = 2`):
   - Coordinates `0, …, 2r` with `t ^ r + c * σ t ^ r` at index `r`, `t ^ a` elsewhere, plus `∞ = e_{2r}`.
   - `genGlynnFullProj_uniform_mem_twistedVeroneseDep`: for every `r ≥ 2` and norm-`(-1)` parameter
     `1 + c * σ c = 0`, the **uniform nowhere-zero weight** `fun _ => 1` lies in
     `twistedVeroneseDep σ (genGlynnFullProj r σ c eF)`.
   - `genGlynnFullProj_uniform_not_mem_id_twistedVeroneseDep`: in odd characteristic (`(2 : F) ≠ 0`)
     with `c ≠ 0`, `fun _ => 1 ∉ twistedVeroneseDep (RingEquiv.refl F) (genGlynnFullProj r σ c eF)`,
     strictly separating `σ` from `id` across the entire infinite projective family.
   - `genGlynnFullProj_no_multiLift_of_secant_cover` & `genGlynnFullProj_multiLift_hyperplane_incidence_lt`:
     whenever `genGlynnFullProj` is a complete arc in `ℙ^{2r}(F)` (e.g. `r = 2`), it admits no
     one-step arc lift to `ℙ^{2r+1}(F)` and satisfies the multi-lift hyperplane-incidence obstruction
     for all `d ≤ 2 * r + 1`.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage26

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17
open FiniteFieldFermat.Stage25

section Helpers

private lemma not_dvd_of_lt_of_pos {d m : ℕ} (hm : 0 < m) (hlt : m < d) : ¬ d ∣ m :=
  fun h => absurd (Nat.le_of_dvd hm h) (not_le_of_gt hlt)

private lemma not_dvd_of_lt_two_mul {d m : ℕ} (hgt : d < m) (hlt : m < 2 * d) : ¬ d ∣ m := by
  rintro ⟨k, hk⟩
  have h1 : 1 < k := by nlinarith
  have h2 : k < 2 := by nlinarith
  omega

private lemma not_dvd_of_lt_three_mul {d m : ℕ} (hgt : 2 * d < m) (hlt : m < 3 * d) : ¬ d ∣ m := by
  rintro ⟨k, hk⟩
  have h1 : 2 < k := by nlinarith
  have h2 : k < 3 := by nlinarith
  omega

private lemma not_dvd_mul_succ_of_not_dvd {r k : ℕ} (hndvd : ¬ (r ^ 2 + 2 * r) ∣ k) :
    ¬ (r ^ 2 + 2 * r) ∣ ((r + 1) * k) := by
  intro hdvd
  have hcop : Nat.Coprime (r ^ 2 + 2 * r) (r + 1) := by
    have h1 : r ^ 2 + 2 * r + 1 = (r + 1) * (r + 1) := by ring
    refine Nat.coprime_of_dvd fun p hp hpd1 hpd2 => ?_
    have hpsq : p ∣ (r + 1) * (r + 1) := dvd_mul_of_dvd_left hpd2 (r + 1)
    rw [← h1] at hpsq
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpd1).mp hpsq
    exact hp.not_dvd_one hp1
  exact hndvd (hcop.dvd_of_dvd_mul_left hdvd)

/-- A standard basis vector in `Fin (k + 1) → F` at the top coordinate `last k`. -/
def topBasisVec (F : Type*) [Zero F] [One F] (k : ℕ) : Fin (k + 1) → F :=
  fun a => if a.1 = k then 1 else 0

end Helpers

/-! ### Part 1: Compact Projective Completion `genGlynnProj` in `ℙ^r(𝔽_{(r+1)²})` -/

section CompactProjective

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Projective completion of `genGlynnAffine r σ c eF` in `ℙ^r(𝔽_{(r+1)²})` obtained by
adjoining `∞ = (0, …, 0, 1)` as the last point. -/
def genGlynnProj (r : ℕ) (σ : F ≃+* F) (c : F) (eF : Fin ((r + 1) ^ 2) ≃ F) :
    Fin ((r + 1) ^ 2 + 1) → Fin (r + 1) → F :=
  Fin.snoc (genGlynnAffine r σ c eF) (topBasisVec F r)

/-- Canonical weight vector on `genGlynnProj`: `1` on all affine points, `1 + c * σ c` at `∞`. -/
def genGlynnProjWeight (r : ℕ) (σ : F ≃+* F) (c : F) : Fin ((r + 1) ^ 2 + 1) → F :=
  Fin.snoc (fun _ : Fin ((r + 1) ^ 2) => (1 : F)) (1 + c * σ c)

omit [Fintype F] [DecidableEq F] in
/-- Whenever `1 + c * σ c ≠ 0`, `genGlynnProjWeight r σ c` is nowhere-zero on all `q + 1` points. -/
theorem genGlynnProjWeight_ne_zero (r : ℕ) (σ : F ≃+* F) (c : F) (hc : 1 + c * σ c ≠ 0) :
    ∀ j : Fin ((r + 1) ^ 2 + 1), genGlynnProjWeight r σ c j ≠ 0 := by
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp [genGlynnProjWeight, hc]
  · intro i
    simp [genGlynnProjWeight]

/-- **Projective Compact Glynn–Frobenius Dependency Theorem (Unrestricted `c`)**:
Over ANY finite field `F` of cardinality `(r + 1)²` (`r ≥ 2`) with `σ x = x ^ (r + 1)` and ANY
parameter `c : F`, `genGlynnProjWeight r σ c` lies in `twistedVeroneseDep σ (genGlynnProj r σ c eF)`. -/
theorem genGlynnProjWeight_mem_twistedVeroneseDep {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (eF : Fin ((r + 1) ^ 2) ≃ F) :
    genGlynnProjWeight r σ c ∈ twistedVeroneseDep σ (genGlynnProj r σ c eF) := by
  rw [mem_twistedVeroneseDep_iff]
  intro a b
  rw [Fin.sum_univ_castSucc]
  simp only [genGlynnProj, genGlynnProjWeight, Fin.snoc_castSucc, Fin.snoc_last]
  have hq1 : Fintype.card F - 1 = r ^ 2 + 2 * r := by
    rw [hcard]
    have hsq : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hσσ : ∀ t : F, σ (σ t) = t := by
    intro t
    rw [hσ, hσ, ← pow_mul, ← sq, ← hcard]
    exact FiniteField.pow_card t
  have hreindex : ∀ f : F → F, ∑ j : Fin ((r + 1) ^ 2), 1 * f (eF j) = ∑ t : F, f t := by
    intro f
    simp only [one_mul]
    exact Fintype.sum_equiv eF _ _ fun _ => rfl
  by_cases ha : a.1 = r <;> by_cases hb : b.1 = r
  · -- Case `a = r, b = r`: affine sum equals `-(1 + c * σ c)`, cancelling `+(1 + c * σ c)` at `∞`.
    have hpt : ∀ t : F,
        (t ^ r + c * σ t ^ r) * σ (t ^ r + c * σ t ^ r) =
          (1 + c * σ c) * t ^ (r ^ 2 + 2 * r) +
            c * t ^ (2 * r * (r + 1)) + σ c * t ^ (2 * r) := by
      intro t
      rw [map_add, map_mul, map_pow, map_pow, hσσ, hσ, ← pow_mul]
      have hp1 : t ^ r * t ^ ((r + 1) * r) = t ^ (r ^ 2 + 2 * r) := by
        rw [← pow_add]; congr 1; ring
      have hp2 : t ^ ((r + 1) * r) * t ^ r = t ^ (r ^ 2 + 2 * r) := by
        rw [mul_comm, hp1]
      have hp3 : t ^ ((r + 1) * r) * t ^ ((r + 1) * r) = t ^ (2 * r * (r + 1)) := by
        rw [← pow_add]; congr 1; ring
      have hp4 : t ^ r * t ^ r = t ^ (2 * r) := by
        rw [← pow_add]; congr 1; ring
      linear_combination hp1 + c * σ c * hp2 + c * hp3 + σ c * hp4
    have haff :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnAffine r σ c eF j a * σ (genGlynnAffine r σ c eF j b)) =
          (1 + c * σ c) * (∑ t : F, t ^ (r ^ 2 + 2 * r)) +
            c * (∑ t : F, t ^ (2 * r * (r + 1))) + σ c * (∑ t : F, t ^ (2 * r)) := by
      simp only [genGlynnAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => (t ^ r + c * σ t ^ r) * σ (t ^ r + c * σ t ^ r))]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ t : F, t ^ (r ^ 2 + 2 * r) = -1 := by
      apply sum_pow_eq_neg_one_of_dvd
      · nlinarith
      · rw [hq1]
    have hs2 : ∑ t : F, t ^ (2 * r * (r + 1)) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_of_lt_two_mul (by nlinarith) (by nlinarith)
    have hs3 : ∑ t : F, t ^ (2 * r) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
    rw [haff, hs1, hs2, hs3]
    simp [topBasisVec, ha, hb]
  · -- Case `a = r, b < r`: `∞` contributes `0` since `b ≠ r`; affine sum vanishes.
    have hb_lt : b.1 < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) hb
    have haff :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnAffine r σ c eF j a * σ (genGlynnAffine r σ c eF j b)) =
          (∑ t : F, t ^ (r + (r + 1) * b.1)) +
            c * (∑ t : F, t ^ ((r + 1) * r + (r + 1) * b.1)) := by
      simp only [genGlynnAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => (t ^ r + c * σ t ^ r) * σ (t ^ b.1))]
      have hpt : ∀ t : F,
          (t ^ r + c * σ t ^ r) * σ (t ^ b.1) =
            t ^ (r + (r + 1) * b.1) + c * t ^ ((r + 1) * r + (r + 1) * b.1) := by
        intro t
        rw [map_pow, hσ, ← pow_mul, ← pow_mul, add_mul, mul_assoc, ← pow_add, ← pow_add]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ t : F, t ^ (r + (r + 1) * b.1) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
    have hs2 : ∑ t : F, t ^ ((r + 1) * r + (r + 1) * b.1) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      have hfac : (r + 1) * r + (r + 1) * b.1 = (r + 1) * (r + b.1) := by ring
      rw [hfac]
      exact not_dvd_mul_succ_of_not_dvd (not_dvd_of_lt_of_pos (by omega) (by nlinarith))
    rw [haff, hs1, hs2]
    simp [topBasisVec, hb]
  · -- Case `a < r, b = r`: `∞` contributes `0` since `a ≠ r`; affine sum vanishes.
    have ha_lt : a.1 < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2) ha
    have haff :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnAffine r σ c eF j a * σ (genGlynnAffine r σ c eF j b)) =
          (∑ t : F, t ^ (a.1 + (r + 1) * r)) +
            σ c * (∑ t : F, t ^ (a.1 + r)) := by
      simp only [genGlynnAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => t ^ a.1 * σ (t ^ r + c * σ t ^ r))]
      have hpt : ∀ t : F,
          t ^ a.1 * σ (t ^ r + c * σ t ^ r) =
            t ^ (a.1 + (r + 1) * r) + σ c * t ^ (a.1 + r) := by
        intro t
        rw [map_add, map_mul, map_pow, map_pow, hσσ, hσ, ← pow_mul, mul_add, ← pow_add]
        congr 1
        rw [← mul_assoc, mul_comm (t ^ a.1) (σ c), mul_assoc, ← pow_add]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ t : F, t ^ (a.1 + (r + 1) * r) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_of_lt_of_pos (by nlinarith) (by nlinarith)
    have hs2 : ∑ t : F, t ^ (a.1 + r) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
    rw [haff, hs1, hs2]
    simp [topBasisVec, ha]
  · -- Case `a < r, b < r`: `∞` contributes `0`; affine sum vanishes.
    have ha_lt : a.1 < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2) ha
    have hb_lt : b.1 < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) hb
    have haff :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnAffine r σ c eF j a * σ (genGlynnAffine r σ c eF j b)) =
          ∑ t : F, t ^ (a.1 + (r + 1) * b.1) := by
      simp only [genGlynnAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => t ^ a.1 * σ (t ^ b.1))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_pow, hσ, ← pow_mul, ← pow_add]
    have hs : ∑ t : F, t ^ (a.1 + (r + 1) * b.1) = 0 := by
      by_cases hab0 : a.1 + (r + 1) * b.1 = 0
      · rw [hab0]
        simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact natCast_card_eq_zero
      · apply sum_pow_eq_zero_of_not_dvd
        rw [hq1]
        exact not_dvd_of_lt_of_pos (Nat.pos_of_ne_zero hab0) (by nlinarith)
    rw [haff, hs]
    simp [topBasisVec, ha]

/-- **Multi-Dimensional Hyperplane-Incidence Obstruction for `genGlynnProj`**:
Whenever `1 + c * σ c ≠ 0` and `genGlynnProj r σ c eF` is an arc in `ℙ^r(𝔽_{(r+1)²})` lifted by
`d` coordinates (`(r + 1) + d ≤ (r + 1)² + 1`), every nonzero hyperplane orthogonal to all `d`
dual target points meets `genGlynnProj` in strictly fewer than `(r + 1)² + 1 - (r + 1 + d)` points. -/
theorem genGlynnProj_multiLift_hyperplane_incidence_lt {r d : ℕ} (hr : 2 ≤ r)
    (hN : (r + 1) + d ≤ (r + 1) ^ 2 + 1) (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc : 1 + c * σ c ≠ 0) (eF : Fin ((r + 1) ^ 2) ≃ F)
    (harc : ∀ S : Finset (Fin ((r + 1) ^ 2 + 1)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => genGlynnProj r σ c eF j.1))
    {Z : Fin d → Fin ((r + 1) ^ 2 + 1) → F}
    (hlift : ∀ T : Finset (Fin ((r + 1) ^ 2 + 1)), T.card = (r + 1) + d →
      LinearIndependent F (fun j : T => multiLiftPoint (genGlynnProj r σ c eF) Z j.1))
    {α : Fin (r + 1) → F} (hα_ne : α ≠ 0)
    (horth : ∀ t : Fin d, ∑ a : Fin (r + 1), α a *
      dualTargetPoint σ (genGlynnProj r σ c eF) (genGlynnProjWeight r σ c) (Z t) a = 0) :
    (Finset.univ.filter fun j : Fin ((r + 1) ^ 2 + 1) =>
      ∑ a : Fin (r + 1), α a * genGlynnProj r σ c eF j a = 0).card +
        ((r + 1) + d) < (r + 1) ^ 2 + 1 :=
  multiLift_hyperplane_incidence_le σ harc hN
    (genGlynnProjWeight_mem_twistedVeroneseDep hr hcard σ hσ c eF)
    (genGlynnProjWeight_ne_zero r σ c hc) hlift hα_ne horth

/-- **No Multi-Step Arc Lift for Secant-Covered `genGlynnProj`**:
Whenever `1 + c * σ c ≠ 0` and every `d`-tuple in `F^{r+1}` lies on a hyperplane meeting
`genGlynnProj` in at least `(r + 1)² + 1 - (r + 1 + d)` points, no `d`-dimensional arc lift exists. -/
theorem genGlynnProj_no_multiLift_of_secant_cover {r d : ℕ} (hr : 2 ≤ r)
    (hN : (r + 1) + d ≤ (r + 1) ^ 2 + 1) (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc : 1 + c * σ c ≠ 0) (eF : Fin ((r + 1) ^ 2) ≃ F)
    (harc : ∀ S : Finset (Fin ((r + 1) ^ 2 + 1)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => genGlynnProj r σ c eF j.1))
    (hcover : ∀ w : Fin d → Fin (r + 1) → F,
      ∃ α : Fin (r + 1) → F, α ≠ 0 ∧
        (∀ t : Fin d, ∑ a : Fin (r + 1), α a * w t a = 0) ∧
        (r + 1) ^ 2 + 1 ≤ (Finset.univ.filter (fun j : Fin ((r + 1) ^ 2 + 1) =>
          ∑ a : Fin (r + 1), α a * genGlynnProj r σ c eF j a = 0)).card + ((r + 1) + d))
    (Z : Fin d → Fin ((r + 1) ^ 2 + 1) → F) :
    ¬ (∀ T : Finset (Fin ((r + 1) ^ 2 + 1)), T.card = (r + 1) + d →
        LinearIndependent F (fun j : T => multiLiftPoint (genGlynnProj r σ c eF) Z j.1)) :=
  no_multiLift_of_secant_hyperplane_cover σ harc hN
    (genGlynnProjWeight_mem_twistedVeroneseDep hr hcard σ hσ c eF)
    (genGlynnProjWeight_ne_zero r σ c hc) hcover Z

end CompactProjective

/-! ### Part 2: Full-Dimension Projective Glynn–Frobenius Family in `ℙ^{2r}(𝔽_{(r+1)²})` -/

section FullProjective

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Full-dimension affine Glynn–Frobenius curve in `ℙ^{2r}(𝔽_{(r+1)²})`:
coordinate `r` is `t ^ r + c * σ t ^ r`, and every other coordinate `a ≠ r` is `t ^ a`. -/
def genGlynnFullAffine (r : ℕ) (σ : F ≃+* F) (c : F) (eF : Fin ((r + 1) ^ 2) ≃ F) :
    Fin ((r + 1) ^ 2) → Fin (2 * r + 1) → F :=
  fun j a =>
    let t := eF j
    if a.1 = r then t ^ r + c * σ t ^ r else t ^ a.1

/-- Full-dimension projective Glynn–Frobenius curve in `ℙ^{2r}(𝔽_{(r+1)²})` obtained by
adjoining `∞ = (0, …, 0, 1)` (`e_{2r}`) to `genGlynnFullAffine`.
At `r = 2` over `𝔽₉`, this is Glynn's non-RNC `10`-arc in `ℙ⁴(𝔽₉)`. -/
def genGlynnFullProj (r : ℕ) (σ : F ≃+* F) (c : F) (eF : Fin ((r + 1) ^ 2) ≃ F) :
    Fin ((r + 1) ^ 2 + 1) → Fin (2 * r + 1) → F :=
  Fin.snoc (genGlynnFullAffine r σ c eF) (topBasisVec F (2 * r))

/-- Key arithmetic non-divisibility lemma for the full-dimension Glynn–Frobenius curve:
for `2 ≤ r` and `a, b ≤ 2r` with `(a, b) ∉ {(0,0), (r,r), (2r,2r)}`, `(r² + 2r) ∤ (a + (r + 1)b)`. -/
private lemma full_exp_not_dvd {r a b : ℕ} (hr : 2 ≤ r) (ha : a ≤ 2 * r) (hb : b ≤ 2 * r)
    (h0 : ¬ (a = 0 ∧ b = 0)) (hrr : ¬ (a = r ∧ b = r)) (h22 : ¬ (a = 2 * r ∧ b = 2 * r)) :
    ¬ (r ^ 2 + 2 * r) ∣ (a + (r + 1) * b) := by
  rintro ⟨k, hk⟩
  have hpos : 0 < a + (r + 1) * b := by
    by_contra hle
    have hzero : a + (r + 1) * b = 0 := by omega
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by nlinarith
    exact h0 ⟨ha0, hb0⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hk2 : k ≤ 2 := by
    by_contra hk3
    have : 3 ≤ k := by omega
    nlinarith
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · -- `a + (r + 1) * b = r ^ 2 + 2 * r = r + (r + 1) * r`
    have hbeq : b = r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : b + 1 ≤ r := hlt
        nlinarith
      · have : r + 1 ≤ b := hgt
        nlinarith
    rw [hbeq] at hk
    have haeq : a = r := by nlinarith
    exact hrr ⟨haeq, hbeq⟩
  · -- `a + (r + 1) * b = 2 * (r ^ 2 + 2 * r) = 2 * r + (r + 1) * (2 * r)`
    have hbeq : b = 2 * r := by
      by_contra hne
      have hlt : b < 2 * r := lt_of_le_of_ne hb hne
      nlinarith
    rw [hbeq] at hk
    have haeq : a = 2 * r := by nlinarith
    exact h22 ⟨haeq, hbeq⟩

/-- **Infinite Full-Dimension Projective Glynn–Frobenius Uniform Dependency Theorem**:
Over ANY finite field `F` of cardinality `(r + 1)²` (`r ≥ 2`) with order-2 Frobenius
`σ x = x ^ (r + 1)` and norm-`(-1)` parameter `1 + c * σ c = 0`, the **uniform nowhere-zero
weight** `fun _ => 1` lies in `twistedVeroneseDep σ (genGlynnFullProj r σ c eF)`. -/
theorem genGlynnFullProj_uniform_mem_twistedVeroneseDep {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc : 1 + c * σ c = 0)
    (eF : Fin ((r + 1) ^ 2) ≃ F) :
    (fun _ : Fin ((r + 1) ^ 2 + 1) => (1 : F)) ∈
      twistedVeroneseDep σ (genGlynnFullProj r σ c eF) := by
  rw [mem_twistedVeroneseDep_iff]
  intro a b
  rw [Fin.sum_univ_castSucc]
  simp only [genGlynnFullProj, Fin.snoc_castSucc, Fin.snoc_last]
  have hq1 : Fintype.card F - 1 = r ^ 2 + 2 * r := by
    rw [hcard]
    have hsq : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hσσ : ∀ t : F, σ (σ t) = t := by
    intro t
    rw [hσ, hσ, ← pow_mul, ← sq, ← hcard]
    exact FiniteField.pow_card t
  have hreindex : ∀ f : F → F, ∑ j : Fin ((r + 1) ^ 2), 1 * f (eF j) = ∑ t : F, f t := by
    intro f
    simp only [one_mul]
    exact Fintype.sum_equiv eF _ _ fun _ => rfl
  have ha_le : a.1 ≤ 2 * r := Nat.lt_succ_iff.mp a.2
  have hb_le : b.1 ≤ 2 * r := Nat.lt_succ_iff.mp b.2
  by_cases ha : a.1 = r <;> by_cases hb : b.1 = r
  · -- Case `a = r, b = r`: `∞` has `0` at coord `r` (since `r ≠ 2r`), affine sum vanishes via `hc`.
    have hne2r : a.1 ≠ 2 * r := by omega
    have hpt : ∀ t : F,
        (t ^ r + c * σ t ^ r) * σ (t ^ r + c * σ t ^ r) =
          c * t ^ (2 * r * (r + 1)) + σ c * t ^ (2 * r) := by
      intro t
      rw [map_add, map_mul, map_pow, map_pow, hσσ, hσ, ← pow_mul]
      have hp1 : t ^ r * t ^ ((r + 1) * r) = t ^ (r ^ 2 + 2 * r) := by
        rw [← pow_add]; congr 1; ring
      have hp2 : t ^ ((r + 1) * r) * t ^ r = t ^ (r ^ 2 + 2 * r) := by
        rw [mul_comm, hp1]
      have hp3 : t ^ ((r + 1) * r) * t ^ ((r + 1) * r) = t ^ (2 * r * (r + 1)) := by
        rw [← pow_add]; congr 1; ring
      have hp4 : t ^ r * t ^ r = t ^ (2 * r) := by
        rw [← pow_add]; congr 1; ring
      have hmid :
          (t ^ r + c * t ^ ((r + 1) * r)) * (t ^ ((r + 1) * r) + σ c * t ^ r) =
            (1 + c * σ c) * t ^ (r ^ 2 + 2 * r) +
              c * t ^ (2 * r * (r + 1)) + σ c * t ^ (2 * r) := by
        linear_combination hp1 + c * σ c * hp2 + c * hp3 + σ c * hp4
      rw [hmid, hc, zero_mul, zero_add]
    have haff :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnFullAffine r σ c eF j a * σ (genGlynnFullAffine r σ c eF j b)) =
          c * (∑ t : F, t ^ (2 * r * (r + 1))) + σ c * (∑ t : F, t ^ (2 * r)) := by
      simp only [genGlynnFullAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => (t ^ r + c * σ t ^ r) * σ (t ^ r + c * σ t ^ r))]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ t : F, t ^ (2 * r * (r + 1)) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_of_lt_two_mul (by nlinarith) (by nlinarith)
    have hs2 : ∑ t : F, t ^ (2 * r) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
    rw [haff, hs1, hs2]
    simp [topBasisVec, hne2r]
  · -- Case `a = r, b ≠ r`: `∞` contributes `0` (since `a = r ≠ 2r`), affine sum vanishes.
    have hne2r : a.1 ≠ 2 * r := by omega
    have haff :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnFullAffine r σ c eF j a * σ (genGlynnFullAffine r σ c eF j b)) =
          (∑ t : F, t ^ (r + (r + 1) * b.1)) +
            c * (∑ t : F, t ^ ((r + 1) * (r + b.1))) := by
      simp only [genGlynnFullAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => (t ^ r + c * σ t ^ r) * σ (t ^ b.1))]
      have hpt : ∀ t : F,
          (t ^ r + c * σ t ^ r) * σ (t ^ b.1) =
            t ^ (r + (r + 1) * b.1) + c * t ^ ((r + 1) * (r + b.1)) := by
        intro t
        rw [map_pow, hσ, ← pow_mul, ← pow_mul, add_mul, mul_assoc, ← pow_add, ← pow_add]
        congr 2; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ t : F, t ^ (r + (r + 1) * b.1) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact full_exp_not_dvd hr (by omega) hb_le (by omega) (by omega) (by omega)
    have hs2 : ∑ t : F, t ^ ((r + 1) * (r + b.1)) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_mul_succ_of_not_dvd (not_dvd_of_lt_of_pos (by omega) (by nlinarith))
    rw [haff, hs1, hs2]
    simp [topBasisVec, hne2r]
  · -- Case `a ≠ r, b = r`: `∞` contributes `0` (since `b = r ≠ 2r`), affine sum vanishes.
    have hne2r : b.1 ≠ 2 * r := by omega
    have haff :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnFullAffine r σ c eF j a * σ (genGlynnFullAffine r σ c eF j b)) =
          (∑ t : F, t ^ (a.1 + (r + 1) * r)) +
            σ c * (∑ t : F, t ^ (a.1 + r)) := by
      simp only [genGlynnFullAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => t ^ a.1 * σ (t ^ r + c * σ t ^ r))]
      have hpt : ∀ t : F,
          t ^ a.1 * σ (t ^ r + c * σ t ^ r) =
            t ^ (a.1 + (r + 1) * r) + σ c * t ^ (a.1 + r) := by
        intro t
        rw [map_add, map_mul, map_pow, map_pow, hσσ, hσ, ← pow_mul, mul_add, ← pow_add]
        congr 1
        rw [← mul_assoc, mul_comm (t ^ a.1) (σ c), mul_assoc, ← pow_add]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ t : F, t ^ (a.1 + (r + 1) * r) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact full_exp_not_dvd hr ha_le (by omega) (by omega) (by omega) (by omega)
    have hs2 : ∑ t : F, t ^ (a.1 + r) = 0 := by
      apply sum_pow_eq_zero_of_not_dvd
      rw [hq1]
      exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
    rw [haff, hs1, hs2]
    simp [topBasisVec, hne2r]
  · -- Case `a ≠ r, b ≠ r`: either `(a, b) = (2r, 2r)` (`-1 + 1 = 0`), `(0, 0)` (`card F = 0`), or `0 + 0 = 0`.
    have haff :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnFullAffine r σ c eF j a * σ (genGlynnFullAffine r σ c eF j b)) =
          ∑ t : F, t ^ (a.1 + (r + 1) * b.1) := by
      simp only [genGlynnFullAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => t ^ a.1 * σ (t ^ b.1))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_pow, hσ, ← pow_mul, ← pow_add]
    by_cases h22 : a.1 = 2 * r ∧ b.1 = 2 * r
    · rcases h22 with ⟨ha2, hb2⟩
      have hs : ∑ t : F, t ^ (a.1 + (r + 1) * b.1) = -1 := by
        apply sum_pow_eq_neg_one_of_dvd
        · omega
        · rw [hq1, ha2, hb2]
          exact ⟨2, by ring⟩
      rw [haff, hs]
      simp [topBasisVec, ha2, hb2]
    · by_cases h00 : a.1 = 0 ∧ b.1 = 0
      · rcases h00 with ⟨ha0, hb0⟩
        have hs : ∑ t : F, t ^ (a.1 + (r + 1) * b.1) = 0 := by
          rw [ha0, hb0]
          simp only [mul_zero, add_zero, pow_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
          exact natCast_card_eq_zero
        have hne2r : a.1 ≠ 2 * r := by omega
        rw [haff, hs]
        simp [topBasisVec, hne2r]
      · have hs : ∑ t : F, t ^ (a.1 + (r + 1) * b.1) = 0 := by
          apply sum_pow_eq_zero_of_not_dvd
          rw [hq1]
          exact full_exp_not_dvd hr ha_le hb_le h00 (by omega) h22
        rw [haff, hs, zero_add]
        by_cases ha2 : a.1 = 2 * r
        · have hb2 : b.1 ≠ 2 * r := fun h => h22 ⟨ha2, h⟩
          simp [topBasisVec, hb2]
        · simp [topBasisVec, ha2]

/-- Nontriviality of `twistedVeroneseDep σ` for the full-dimension projective family. -/
theorem genGlynnFullProj_twistedVeroneseDep_ne_bot {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc : 1 + c * σ c = 0)
    (eF : Fin ((r + 1) ^ 2) ≃ F) :
    twistedVeroneseDep σ (genGlynnFullProj r σ c eF) ≠ ⊥ := by
  intro hbot
  have hmem := genGlynnFullProj_uniform_mem_twistedVeroneseDep hr hcard σ hσ c hc eF
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 : (1 : F) = 0 := congr_fun hmem ⟨0, by positivity⟩
  exact one_ne_zero h0

/-- **Uniform-Weight Separation from `id` for `genGlynnFullProj` in Odd Characteristic**:
For every `r ≥ 2`, `card F = (r + 1)²`, odd characteristic (`(2 : F) ≠ 0`), and `c ≠ 0`,
the uniform weight `fun _ => 1` does NOT lie in `twistedVeroneseDep (RingEquiv.refl F)`. -/
theorem genGlynnFullProj_uniform_not_mem_id_twistedVeroneseDep {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card F = (r + 1) ^ 2)
    (hchar2 : (2 : F) ≠ 0)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc0 : c ≠ 0) (eF : Fin ((r + 1) ^ 2) ≃ F) :
    (fun _ : Fin ((r + 1) ^ 2 + 1) => (1 : F)) ∉
      twistedVeroneseDep (RingEquiv.refl F) (genGlynnFullProj r σ c eF) := by
  intro hmem
  rw [mem_twistedVeroneseDep_iff] at hmem
  have hrr := hmem ⟨r, by omega⟩ ⟨r, by omega⟩
  rw [Fin.sum_univ_castSucc] at hrr
  simp only [genGlynnFullProj, genGlynnFullAffine, topBasisVec, Fin.snoc_castSucc, Fin.snoc_last,
    RingEquiv.refl_apply, ↓reduceIte, show r ≠ 2 * r by omega, mul_zero, add_zero, one_mul] at hrr
  have hq1 : Fintype.card F - 1 = r ^ 2 + 2 * r := by
    rw [hcard]
    have hsq : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hreindex :
      ∑ j : Fin ((r + 1) ^ 2),
          (eF j ^ r + c * σ (eF j) ^ r) * (eF j ^ r + c * σ (eF j) ^ r) =
        ∑ t : F, (t ^ r + c * σ t ^ r) * (t ^ r + c * σ t ^ r) :=
    Fintype.sum_equiv eF _ _ fun _ => rfl
  rw [hreindex] at hrr
  have hpt : ∀ t : F,
      (t ^ r + c * σ t ^ r) * (t ^ r + c * σ t ^ r) =
        t ^ (2 * r) + (2 * c) * t ^ (r ^ 2 + 2 * r) + c ^ 2 * t ^ (2 * r * (r + 1)) := by
    intro t
    rw [hσ, ← pow_mul]
    have hp1 : t ^ r * t ^ r = t ^ (2 * r) := by rw [← pow_add]; congr 1; ring
    have hp2 : t ^ r * t ^ ((r + 1) * r) = t ^ (r ^ 2 + 2 * r) := by
      rw [← pow_add]; congr 1; ring
    have hp3 : t ^ ((r + 1) * r) * t ^ ((r + 1) * r) = t ^ (2 * r * (r + 1)) := by
      rw [← pow_add]; congr 1; ring
    linear_combination hp1 + 2 * c * hp2 + c ^ 2 * hp3
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum] at hrr
  have hs1 : ∑ t : F, t ^ (2 * r) = 0 := by
    apply sum_pow_eq_zero_of_not_dvd
    rw [hq1]
    exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
  have hs2 : ∑ t : F, t ^ (r ^ 2 + 2 * r) = -1 := by
    apply sum_pow_eq_neg_one_of_dvd (by nlinarith) (by rw [hq1])
  have hs3 : ∑ t : F, t ^ (2 * r * (r + 1)) = 0 := by
    apply sum_pow_eq_zero_of_not_dvd
    rw [hq1]
    exact not_dvd_of_lt_two_mul (by nlinarith) (by nlinarith)
  rw [hs1, hs2, hs3] at hrr
  have h2c : (2 : F) * c = 0 := by linear_combination -hrr
  exact (mul_ne_zero hchar2 hc0) h2c

/-- **Multi-Dimensional Hyperplane-Incidence Obstruction for `genGlynnFullProj`**:
Whenever `1 + c * σ c = 0` and `genGlynnFullProj r σ c eF` is an arc in `ℙ^{2r}(𝔽_{(r+1)²})`
lifted by `d` coordinates (`(2r + 1) + d ≤ (r + 1)² + 1`), every nonzero hyperplane orthogonal
to all `d` dual target points meets `genGlynnFullProj` in strictly fewer than
`(r + 1)² + 1 - (2r + 1 + d)` points. -/
theorem genGlynnFullProj_multiLift_hyperplane_incidence_lt {r d : ℕ} (hr : 2 ≤ r)
    (hN : (2 * r + 1) + d ≤ (r + 1) ^ 2 + 1) (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc : 1 + c * σ c = 0) (eF : Fin ((r + 1) ^ 2) ≃ F)
    (harc : ∀ S : Finset (Fin ((r + 1) ^ 2 + 1)), S.card ≤ 2 * r + 1 →
      LinearIndependent F (fun j : S => genGlynnFullProj r σ c eF j.1))
    {Z : Fin d → Fin ((r + 1) ^ 2 + 1) → F}
    (hlift : ∀ T : Finset (Fin ((r + 1) ^ 2 + 1)), T.card = (2 * r + 1) + d →
      LinearIndependent F (fun j : T => multiLiftPoint (genGlynnFullProj r σ c eF) Z j.1))
    {α : Fin (2 * r + 1) → F} (hα_ne : α ≠ 0)
    (horth : ∀ t : Fin d, ∑ a : Fin (2 * r + 1), α a *
      dualTargetPoint σ (genGlynnFullProj r σ c eF) (fun _ => 1) (Z t) a = 0) :
    (Finset.univ.filter fun j : Fin ((r + 1) ^ 2 + 1) =>
      ∑ a : Fin (2 * r + 1), α a * genGlynnFullProj r σ c eF j a = 0).card +
        ((2 * r + 1) + d) < (r + 1) ^ 2 + 1 :=
  multiLift_hyperplane_incidence_le σ harc hN
    (genGlynnFullProj_uniform_mem_twistedVeroneseDep hr hcard σ hσ c hc eF)
    (fun _ => one_ne_zero) hlift hα_ne horth

/-- **No Multi-Step Arc Lift for Secant-Covered `genGlynnFullProj`**:
Whenever `1 + c * σ c = 0` and every `d`-tuple in `F^{2r+1}` lies on a hyperplane meeting
`genGlynnFullProj` in at least `(r + 1)² + 1 - (2r + 1 + d)` points (generalizing `glynnArc`
at `r = 2`), no `d`-dimensional arc lift exists. -/
theorem genGlynnFullProj_no_multiLift_of_secant_cover {r d : ℕ} (hr : 2 ≤ r)
    (hN : (2 * r + 1) + d ≤ (r + 1) ^ 2 + 1) (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc : 1 + c * σ c = 0) (eF : Fin ((r + 1) ^ 2) ≃ F)
    (harc : ∀ S : Finset (Fin ((r + 1) ^ 2 + 1)), S.card ≤ 2 * r + 1 →
      LinearIndependent F (fun j : S => genGlynnFullProj r σ c eF j.1))
    (hcover : ∀ w : Fin d → Fin (2 * r + 1) → F,
      ∃ α : Fin (2 * r + 1) → F, α ≠ 0 ∧
        (∀ t : Fin d, ∑ a : Fin (2 * r + 1), α a * w t a = 0) ∧
        (r + 1) ^ 2 + 1 ≤ (Finset.univ.filter (fun j : Fin ((r + 1) ^ 2 + 1) =>
          ∑ a : Fin (2 * r + 1), α a * genGlynnFullProj r σ c eF j a = 0)).card + ((2 * r + 1) + d))
    (Z : Fin d → Fin ((r + 1) ^ 2 + 1) → F) :
    ¬ (∀ T : Finset (Fin ((r + 1) ^ 2 + 1)), T.card = (2 * r + 1) + d →
        LinearIndependent F (fun j : T => multiLiftPoint (genGlynnFullProj r σ c eF) Z j.1)) :=
  no_multiLift_of_secant_hyperplane_cover σ harc hN
    (genGlynnFullProj_uniform_mem_twistedVeroneseDep hr hcard σ hσ c hc eF)
    (fun _ => one_ne_zero) hcover Z

end FullProjective

end FiniteFieldFermat.Stage26
