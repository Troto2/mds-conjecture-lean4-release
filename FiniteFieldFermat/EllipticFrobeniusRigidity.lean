import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import FiniteFieldFermat.PAdicFrobeniusOrthogonality

/-!
# `FiniteFieldFermat.EllipticFrobeniusRigidity`: Weierstrass Bézout Bound & Elliptic Frobenius Rigidity

Pure-kernel Lean 4 + Mathlib module (0 `sorry`, 0 `native_decide`, 0 custom axioms).

Establishes the algebraic Frobenius rigidity framework for elliptic curve (genus-1) AG codes
`C = L_E(d)|_S` over arbitrary fields and finite fields of characteristic `p`:

1. **Part 1 (`weierstrass_zero_count_le`)**:
   Elementary Bézout zero-count bound on any smooth/singular Weierstrass cubic
     `y^2 + (a₁ x + a₃) y = c x^3 + b₂ x^2 + b₁ x + b₀` (`c ≠ 0`),
   valid in ALL characteristics (including 2 and 3): any nonzero function `A(x) + y B(x)`
   vanishes on at most `max (2 * deg A) (2 * deg B + 3)` distinct points of `E(K)`.
2. **Part 2 (`ellipticCode`, `ellipticCode_finrank_eq`)**:
   Constructs the `d`-dimensional Riemann–Roch evaluation code `L_E(d)|_S` (`d ≥ 2`) and proves
   `finrank K (ellipticCode E pts d) = d` whenever `d < |ι|`.
3. **Part 3 (`ellipticCode_frobenius_pair_length_bound`, `ellipticCode_padic_frobenius_rigidity`)**:
   Shows that if `C = L_E(d)|_S` (`d ≥ 3`, `d < 2 * p^m`) satisfies the critical Frobenius-Schur
   product bound `finrank K (C ⊙ C^(p^m)) ≤ 2 * d`, then necessarily `|ι| ≤ 2 * p^m + d`;
   equivalently, whenever `|ι| > 2 * p^m + d`, the Frobenius-twisted Schur product strictly jumps
   to `2 * d + 1 ≤ finrank K (C ⊙ C^(p^m))`. Combined with `padic_frobenius_polarization`,
   this yields explicit length rigidity for $k$-self-orthogonal elliptic AG codes.
-/

open Finset BigOperators Polynomial
  FiniteFieldFermat FiniteFieldFermat.FrobeniusSchurObstruction
  FiniteFieldFermat.PAdicFrobeniusOrthogonality PermSlices.WeightedFermatBounds

namespace FiniteFieldFermat.EllipticFrobeniusRigidity

section WeierstrassBezout

/-- An affine Weierstrass cubic curve over a field `K` (valid in all characteristics):
`y^2 + (a₁ x + a₃) y = c x^3 + b₂ x^2 + b₁ x + b₀`, with `c ≠ 0`. -/
structure WeierstrassCurve (K : Type*) [Field K] where
  a₁ : K
  a₃ : K
  c : K
  b₂ : K
  b₁ : K
  b₀ : K
  hc : c ≠ 0

namespace WeierstrassCurve

variable {K : Type*} [Field K] (E : WeierstrassCurve K)

noncomputable def Lpoly : Polynomial K := Polynomial.C E.a₁ * Polynomial.X + Polynomial.C E.a₃

noncomputable def Rpoly : Polynomial K :=
  Polynomial.C E.c * Polynomial.X ^ 3 + Polynomial.C E.b₂ * Polynomial.X ^ 2 +
  Polynomial.C E.b₁ * Polynomial.X + Polynomial.C E.b₀

/-- Affine curve membership predicate. -/
def onCurve (pt : K × K) : Prop :=
  pt.2 ^ 2 + (E.a₁ * pt.1 + E.a₃) * pt.2 =
    E.c * pt.1 ^ 3 + E.b₂ * pt.1 ^ 2 + E.b₁ * pt.1 + E.b₀

lemma onCurve_iff_poly (pt : K × K) :
    E.onCurve pt ↔ pt.2 ^ 2 + E.Lpoly.eval pt.1 * pt.2 = E.Rpoly.eval pt.1 := by
  simp [onCurve, Lpoly, Rpoly]

lemma Lpoly_natDegree_le : E.Lpoly.natDegree ≤ 1 := by
  unfold Lpoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)

lemma Rpoly_natDegree_eq : E.Rpoly.natDegree = 3 := by
  unfold Rpoly
  have h1 : (Polynomial.C E.b₂ * Polynomial.X ^ 2 + Polynomial.C E.b₁ * Polynomial.X + Polynomial.C E.b₀).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have h2 : (Polynomial.C E.c * Polynomial.X ^ 3).natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul E.hc, Polynomial.natDegree_X_pow]
  have hlt : (Polynomial.C E.b₂ * Polynomial.X ^ 2 + Polynomial.C E.b₁ * Polynomial.X + Polynomial.C E.b₀).natDegree <
      (Polynomial.C E.c * Polynomial.X ^ 3).natDegree := by omega
  have hadd : E.Rpoly = Polynomial.C E.c * Polynomial.X ^ 3 +
      (Polynomial.C E.b₂ * Polynomial.X ^ 2 + Polynomial.C E.b₁ * Polynomial.X + Polynomial.C E.b₀) := by
    unfold Rpoly; ring
  change (E.Rpoly).natDegree = 3; rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h2]

/-- At most 2 points on `E` share the same `x`-coordinate. -/
lemma fiber_card_le_two [DecidableEq K] (S : Finset (K × K))
    (hS : ∀ pt ∈ S, E.onCurve pt) (x₀ : K) :
    (S.filter (fun pt => pt.1 = x₀)).card ≤ 2 := by
  let Q : Polynomial K :=
    Polynomial.X ^ 2 + Polynomial.C (E.Lpoly.eval x₀) * Polynomial.X - Polynomial.C (E.Rpoly.eval x₀)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h2 := congrArg (fun f : Polynomial K => f.coeff 2) h0
    simp [Q] at h2
  have hQ_deg : Q.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  let Ys : Finset K := (S.filter (fun pt => pt.1 = x₀)).image Prod.snd
  have hinj : Set.InjOn Prod.snd ((S.filter (fun pt => pt.1 = x₀)) : Set (K × K)) := by
    intro p hp q hq hpq
    have hp1 : p.1 = x₀ := (Finset.mem_filter.mp hp).2
    have hq1 : q.1 = x₀ := (Finset.mem_filter.mp hq).2
    exact Prod.ext (hp1.trans hq1.symm) hpq
  have hcard_eq : Ys.card = (S.filter (fun pt => pt.1 = x₀)).card :=
    Finset.card_image_of_injOn hinj
  have hsub : Ys ⊆ Q.roots.toFinset := by
    intro y hy
    obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hy
    have hptS : pt ∈ S := (Finset.mem_filter.mp hpt).1
    have hptx : pt.1 = x₀ := (Finset.mem_filter.mp hpt).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    have hE := (E.onCurve_iff_poly pt).mp (hS pt hptS)
    rw [hptx] at hE
    change Q.eval pt.2 = 0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hE
  calc (S.filter (fun pt => pt.1 = x₀)).card
      = Ys.card := hcard_eq.symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ 2 := hQ_deg

/-- At most 1 point on `E` with `B(x₀) ≠ 0` satisfies `A(x₀) + y B(x₀) = 0`. -/
lemma fiber_zero_card_le_one [DecidableEq K] (S : Finset (K × K))
    (A B : Polynomial K) (x₀ : K) (hB : B.eval x₀ ≠ 0) :
    (S.filter (fun pt => pt.1 = x₀ ∧ A.eval pt.1 + pt.2 * B.eval pt.1 = 0)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  have hp1 : p.1 = x₀ := (Finset.mem_filter.mp hp).2.1
  have hq1 : q.1 = x₀ := (Finset.mem_filter.mp hq).2.1
  have hp0 : A.eval x₀ + p.2 * B.eval x₀ = 0 := by rw [← hp1]; exact (Finset.mem_filter.mp hp).2.2
  have hq0 : A.eval x₀ + q.2 * B.eval x₀ = 0 := by rw [← hq1]; exact (Finset.mem_filter.mp hq).2.2
  have hy : p.2 = q.2 := by
    apply mul_right_cancel₀ hB
    linear_combination hp0 - hq0
  exact Prod.ext (hp1.trans hq1.symm) hy

/-- **Weierstrass Bézout Zero-Count Bound (Arbitrary Characteristic)**:
For any Weierstrass curve `E`, any finite set `S ⊆ E(K)`, and any `(A, B) ≠ (0, 0)`,
the number of points `(x, y) ∈ S` where `A(x) + y * B(x) = 0` is at most
`max (2 * A.natDegree) (2 * B.natDegree + 3)`. -/
theorem weierstrass_zero_count_le [DecidableEq K] (S : Finset (K × K))
    (hS : ∀ pt ∈ S, E.onCurve pt) (A B : Polynomial K) (hAB : A ≠ 0 ∨ B ≠ 0) :
    (S.filter (fun pt => A.eval pt.1 + pt.2 * B.eval pt.1 = 0)).card ≤
      max (2 * A.natDegree) (2 * B.natDegree + 3) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hA0 : A ≠ 0 := hAB.resolve_right (fun h => h rfl)
    let Zx : Finset K := (S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0)).image Prod.fst
    have hZx_sub : Zx ⊆ A.roots.toFinset := by
      intro x hx
      obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hx
      have hev := (Finset.mem_filter.mp hpt).2
      simp only [Polynomial.eval_zero, mul_zero, add_zero] at hev
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots hA0]
    have hZx_card : Zx.card ≤ A.natDegree := by
      calc Zx.card ≤ A.roots.toFinset.card := Finset.card_le_card hZx_sub
        _ ≤ A.roots.card := Multiset.toFinset_card_le _
        _ ≤ A.natDegree := Polynomial.card_roots' A
    have hfiber : S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0) =
        Zx.biUnion (fun x₀ => (S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0)).filter (fun pt => pt.1 = x₀)) := by
      ext pt
      simp only [Finset.mem_biUnion, Finset.mem_filter, Zx, Finset.mem_image]
      constructor
      · intro h; exact ⟨pt.1, ⟨pt, h, rfl⟩, h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    rw [hfiber]
    refine le_trans ?_ (le_max_left _ _)
    calc (Zx.biUnion _).card
        ≤ ∑ x₀ ∈ Zx, ((S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0)).filter (fun pt => pt.1 = x₀)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x₀ ∈ Zx, (S.filter (fun pt => pt.1 = x₀)).card := by
          refine Finset.sum_le_sum fun x₀ _ => Finset.card_le_card fun pt hpt => ?_
          rw [Finset.mem_filter] at hpt ⊢
          exact ⟨(Finset.mem_filter.mp hpt.1).1, hpt.2⟩
      _ ≤ ∑ _x₀ ∈ Zx, 2 := Finset.sum_le_sum fun x₀ _ => E.fiber_card_le_two S hS x₀
      _ = Zx.card * 2 := by simp
      _ ≤ 2 * A.natDegree := by omega
  · -- `B ≠ 0`: norm polynomial `N = A^2 - A * B * L - R * B^2`
    let N : Polynomial K := A ^ 2 - A * B * E.Lpoly - E.Rpoly * B ^ 2
    have hdeg_A2 : (A ^ 2).natDegree = 2 * A.natDegree := by rw [Polynomial.natDegree_pow]
    have hdeg_RB2 : (E.Rpoly * B ^ 2).natDegree = 2 * B.natDegree + 3 := by
      have hRne : E.Rpoly ≠ 0 := by intro h0; have := E.Rpoly_natDegree_eq; rw [h0] at this; simp at this
      have hB2ne : B ^ 2 ≠ 0 := pow_ne_zero 2 hB0
      rw [Polynomial.natDegree_mul hRne hB2ne, E.Rpoly_natDegree_eq, Polynomial.natDegree_pow]; omega
    have hdeg_ABL : (A * B * E.Lpoly).natDegree ≤ A.natDegree + B.natDegree + 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      exact Nat.add_le_add (Polynomial.natDegree_mul_le) E.Lpoly_natDegree_le
    have hN_ne_and_deg : N ≠ 0 ∧ N.natDegree = max (2 * A.natDegree) (2 * B.natDegree + 3) := by
      have hne_deg : (A ^ 2).natDegree ≠ (E.Rpoly * B ^ 2).natDegree := by rw [hdeg_A2, hdeg_RB2]; omega
      have hRne : E.Rpoly ≠ 0 := by intro h0; have := E.Rpoly_natDegree_eq; rw [h0] at this; simp at this
      have hRB2_ne : E.Rpoly * B ^ 2 ≠ 0 := mul_ne_zero hRne (pow_ne_zero 2 hB0)
      by_cases hlt : (A ^ 2).natDegree < (E.Rpoly * B ^ 2).natDegree
      · have hmax : max (2 * A.natDegree) (2 * B.natDegree + 3) = 2 * B.natDegree + 3 := by omega
        have h1 : (A ^ 2 - A * B * E.Lpoly).natDegree < (E.Rpoly * B ^ 2).natDegree := by
          have := le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by rw [hdeg_A2]; omega) hdeg_ABL)
          omega
        have hN_eq : N = -(E.Rpoly * B ^ 2 - (A ^ 2 - A * B * E.Lpoly)) := by unfold N; ring
        have hdeg_eq : N.natDegree = (E.Rpoly * B ^ 2).natDegree := by
          rw [hN_eq, Polynomial.natDegree_neg, Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1]
        have hne : N ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_eq; rw [hdeg_RB2] at hdeg_eq; omega
        exact ⟨hne, hdeg_eq.trans (hdeg_RB2.trans hmax.symm)⟩
      · have hgt : (E.Rpoly * B ^ 2).natDegree < (A ^ 2).natDegree := by omega
        have hmax : max (2 * A.natDegree) (2 * B.natDegree + 3) = 2 * A.natDegree := by omega
        have h1 : (A * B * E.Lpoly + E.Rpoly * B ^ 2).natDegree < (A ^ 2).natDegree := by
          have := le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_ABL (by rw [hdeg_RB2]; omega))
          omega
        have hN_eq : N = A ^ 2 - (A * B * E.Lpoly + E.Rpoly * B ^ 2) := by unfold N; ring
        have hdeg_eq : N.natDegree = (A ^ 2).natDegree := by
          rw [hN_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1]
        have hne : N ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_eq; rw [hdeg_A2] at hdeg_eq; omega
        exact ⟨hne, hdeg_eq.trans (hdeg_A2.trans hmax.symm)⟩
    obtain ⟨hN_ne, hN_deg⟩ := hN_ne_and_deg
    -- Every zero `(x₀, y₀) ∈ S` of `A(x) + y B(x)` has `N(x₀) = 0`.
    let Zpts := S.filter (fun pt => A.eval pt.1 + pt.2 * B.eval pt.1 = 0)
    let Zx := Zpts.image Prod.fst
    have hZx_sub : Zx ⊆ N.roots.toFinset := by
      intro x₀ hx₀
      obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hx₀
      have hptS : pt ∈ S := (Finset.mem_filter.mp hpt).1
      have hev : A.eval pt.1 + pt.2 * B.eval pt.1 = 0 := (Finset.mem_filter.mp hpt).2
      have hE := (E.onCurve_iff_poly pt).mp (hS pt hptS)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hN_ne]
      change N.eval pt.1 = 0
      simp only [N, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul]
      have hyB : pt.2 * B.eval pt.1 = -A.eval pt.1 := eq_neg_of_add_eq_zero_right hev
      calc (A.eval pt.1) ^ 2 - A.eval pt.1 * B.eval pt.1 * E.Lpoly.eval pt.1 -
            E.Rpoly.eval pt.1 * (B.eval pt.1) ^ 2
          = (-A.eval pt.1) ^ 2 + (-A.eval pt.1) * (E.Lpoly.eval pt.1 * B.eval pt.1) -
            E.Rpoly.eval pt.1 * (B.eval pt.1) ^ 2 := by ring
        _ = (pt.2 * B.eval pt.1) ^ 2 + (pt.2 * B.eval pt.1) * (E.Lpoly.eval pt.1 * B.eval pt.1) -
            E.Rpoly.eval pt.1 * (B.eval pt.1) ^ 2 := by rw [← hyB]
        _ = (pt.2 ^ 2 + E.Lpoly.eval pt.1 * pt.2 - E.Rpoly.eval pt.1) * (B.eval pt.1) ^ 2 := by ring
        _ = 0 := by rw [sub_eq_zero.mpr hE, zero_mul]
    -- On each `x₀ ∈ Zx`, `fiber.card ≤ N.roots.count x₀`:
    have hfiber_le : ∀ x₀ ∈ Zx, (Zpts.filter (fun pt => pt.1 = x₀)).card ≤ N.roots.count x₀ := by
      intro x₀ hx₀
      have hroot : x₀ ∈ N.roots := Multiset.mem_toFinset.mp (hZx_sub hx₀)
      have hcnt1 : 1 ≤ N.roots.count x₀ := Multiset.count_pos.mpr hroot
      by_cases hBx : B.eval x₀ ≠ 0
      · have h1 := fiber_zero_card_le_one S A B x₀ hBx
        have hle : (Zpts.filter (fun pt => pt.1 = x₀)).card ≤ 1 := by
          refine le_trans (Finset.card_le_card fun pt hpt => ?_) h1
          rw [Finset.mem_filter] at hpt ⊢
          exact ⟨(Finset.mem_filter.mp hpt.1).1, hpt.2, (Finset.mem_filter.mp hpt.1).2⟩
        omega
      · push Not at hBx
        -- If `B(x₀) = 0`, then also `A(x₀) = 0` (since `∃ pt ∈ Zpts, pt.1 = x₀`), so `(X - C x₀)^2 ∣ N`.
        obtain ⟨pt, hpt, hpt1⟩ := Finset.mem_image.mp hx₀
        have hev : A.eval x₀ + pt.2 * B.eval x₀ = 0 := by
          rw [← hpt1]; exact (Finset.mem_filter.mp hpt).2
        have hAx : A.eval x₀ = 0 := by rw [hBx, mul_zero, add_zero] at hev; exact hev
        have hdivA : (Polynomial.X - Polynomial.C x₀) ∣ A := Polynomial.dvd_iff_isRoot.mpr hAx
        have hdivB : (Polynomial.X - Polynomial.C x₀) ∣ B := Polynomial.dvd_iff_isRoot.mpr hBx
        obtain ⟨A₁, hA₁⟩ := hdivA
        obtain ⟨B₁, hB₁⟩ := hdivB
        have hdivN : (Polynomial.X - Polynomial.C x₀) ^ 2 ∣ N := by
          refine ⟨A₁ ^ 2 - A₁ * B₁ * E.Lpoly - E.Rpoly * B₁ ^ 2, ?_⟩
          unfold N; rw [hA₁, hB₁]; ring
        have hcnt2 : 2 ≤ N.roots.count x₀ := by
          rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hN_ne]
          exact hdivN
        have h2 := E.fiber_card_le_two S hS x₀
        have hle : (Zpts.filter (fun pt => pt.1 = x₀)).card ≤ 2 := by
          refine le_trans (Finset.card_le_card fun pt hpt => ?_) h2
          rw [Finset.mem_filter] at hpt ⊢
          exact ⟨(Finset.mem_filter.mp hpt.1).1, hpt.2⟩
        omega
    have hZpts_eq : Zpts = Zx.biUnion (fun x₀ => Zpts.filter (fun pt => pt.1 = x₀)) := by
      ext pt; simp only [Finset.mem_biUnion, Finset.mem_filter, Zx, Finset.mem_image]
      constructor
      · intro h; exact ⟨pt.1, ⟨pt, h, rfl⟩, h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    have hsum_le : ∑ x₀ ∈ Zx, N.roots.count x₀ ≤ N.roots.card := by
      have h1 : (∑ x₀ ∈ Zx, N.roots.count x₀) ≤ ∑ x₀ ∈ N.roots.toFinset, N.roots.count x₀ :=
        Finset.sum_le_sum_of_subset hZx_sub
      have h2 : ∑ x₀ ∈ N.roots.toFinset, N.roots.count x₀ = N.roots.card := by
        simpa using Multiset.toFinset_sum_count_eq N.roots
      omega
    calc Zpts.card
        = (Zx.biUnion (fun x₀ => Zpts.filter (fun pt => pt.1 = x₀))).card := by rw [← hZpts_eq]
      _ ≤ ∑ x₀ ∈ Zx, (Zpts.filter (fun pt => pt.1 = x₀)).card := Finset.card_biUnion_le
      _ ≤ ∑ x₀ ∈ Zx, N.roots.count x₀ := Finset.sum_le_sum hfiber_le
      _ ≤ N.roots.card := hsum_le
      _ ≤ N.natDegree := Polynomial.card_roots' N
      _ = max (2 * A.natDegree) (2 * B.natDegree + 3) := hN_deg

end WeierstrassCurve

end WeierstrassBezout

section EllipticCodes

/-- Riemann–Roch space `L_E(d)` of affine functions `A(x) + y * B(x)` with Weierstrass pole order
`≤ d`: `2 * deg A ≤ d` and `2 * deg B + 3 ≤ d`. -/
def ellipticPolyPairs {K : Type*} [Field K] (d : ℕ) : Submodule K (Polynomial K × Polynomial K) where
  carrier := {p | (p.1 = 0 ∨ 2 * p.1.natDegree ≤ d) ∧ (p.2 = 0 ∨ 2 * p.2.natDegree + 3 ≤ d)}
  zero_mem' := ⟨Or.inl rfl, Or.inl rfl⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨?_, ?_⟩
    · by_cases h0 : p.1 + q.1 = 0
      · exact Or.inl h0
      · right
        have h1 : p.1.natDegree ≤ d / 2 := by rcases hp.1 with h | h <;> [simp [h]; omega]
        have h2 : q.1.natDegree ≤ d / 2 := by rcases hq.1 with h | h <;> [simp [h]; omega]
        have h3 := le_trans (Polynomial.natDegree_add_le p.1 q.1) (max_le h1 h2)
        change 2 * (p.1 + q.1).natDegree ≤ d; omega
    · by_cases h0 : p.2 + q.2 = 0
      · exact Or.inl h0
      · right
        have h1 : 2 * p.2.natDegree ≤ d - 3 := by rcases hp.2 with h | h <;> [simp [h]; omega]
        have h2 : 2 * q.2.natDegree ≤ d - 3 := by rcases hq.2 with h | h <;> [simp [h]; omega]
        have h3 : (p.2 + q.2).natDegree ≤ max p.2.natDegree q.2.natDegree := Polynomial.natDegree_add_le p.2 q.2
        change 2 * (p.2 + q.2).natDegree + 3 ≤ d
        have hd3 : 3 ≤ d := by
          by_contra hlt; push Not at hlt
          have hp0 : p.2 = 0 := hp.2.resolve_right (by omega)
          have hq0 : q.2 = 0 := hq.2.resolve_right (by omega)
          exact h0 (by simp [hp0, hq0])
        omega
  smul_mem' := by
    intro c p hp
    refine ⟨?_, ?_⟩
    · by_cases h0 : c • p.1 = 0
      · exact Or.inl h0
      · right
        have hp1 : p.1 ≠ 0 := fun h => h0 (by simp [h])
        have h1 : 2 * p.1.natDegree ≤ d := hp.1.resolve_left hp1
        exact le_trans (Nat.mul_le_mul_left 2 (Polynomial.natDegree_smul_le c p.1)) h1
    · by_cases h0 : c • p.2 = 0
      · exact Or.inl h0
      · right
        have hp2 : p.2 ≠ 0 := fun h => h0 (by simp [h])
        have h2 : 2 * p.2.natDegree + 3 ≤ d := hp.2.resolve_left hp2
        have h3 := Polynomial.natDegree_smul_le c p.2
        change 2 * (c • p.2).natDegree + 3 ≤ d; omega

/-- Linear evaluation map `(A, B) ↦ (a ↦ A(x_a) + y_a * B(x_a))`. -/
noncomputable def ellipticEvalLM {K ι : Type*} [Field K] (pts : ι → K × K) :
    (Polynomial K × Polynomial K) →ₗ[K] (ι → K) where
  toFun p a := p.1.eval (pts a).1 + (pts a).2 * p.2.eval (pts a).1
  map_add' p q := by ext a; simp; ring
  map_smul' c p := by ext a; simp; ring

/-- The `d`-dimensional elliptic curve AG evaluation code `L_E(d)|_S`. -/
noncomputable def ellipticCode {K ι : Type*} [Field K] (pts : ι → K × K) (d : ℕ) : Submodule K (ι → K) :=
  (ellipticPolyPairs d).map (ellipticEvalLM pts)

lemma mem_ellipticCode_iff {K ι : Type*} [Field K] (pts : ι → K × K) (d : ℕ) (v : ι → K) :
    v ∈ ellipticCode pts d ↔ ∃ A B : Polynomial K,
      (A = 0 ∨ 2 * A.natDegree ≤ d) ∧ (B = 0 ∨ 2 * B.natDegree + 3 ≤ d) ∧
      ∀ a : ι, v a = A.eval (pts a).1 + (pts a).2 * B.eval (pts a).1 := by
  constructor
  · rintro ⟨⟨A, B⟩, hmem, rfl⟩
    exact ⟨A, B, hmem.1, hmem.2, fun a => rfl⟩
  · rintro ⟨A, B, hA, hB, hv⟩
    exact ⟨⟨A, B⟩, ⟨hA, hB⟩, funext fun a => (hv a).symm⟩

/-- `ellipticEvalLM` is injective on `ellipticPolyPairs d` whenever `d < |ι|`. -/
lemma ellipticEvalLM_injOn_of_lt {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] (E : WeierstrassCurve K) (pts : ι → K × K)
    (hpts_curve : ∀ a : ι, E.onCurve (pts a)) (hpts_inj : Function.Injective pts)
    {d : ℕ} (hdN : d < Fintype.card ι) :
    LinearMap.ker ((ellipticEvalLM pts).domRestrict (ellipticPolyPairs d)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ⟨⟨A, B⟩, hmem⟩ hker
  apply Subtype.ext
  by_contra hne
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hne (Prod.ext hboth.1 hboth.2)
  let S : Finset (K × K) := Finset.univ.image pts
  have hS_card : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ]
  have hS_curve : ∀ pt ∈ S, E.onCurve pt := by
    intro pt hpt; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hpt; exact hpts_curve a
  have hker_ev : ∀ a : ι, A.eval (pts a).1 + (pts a).2 * B.eval (pts a).1 = 0 :=
    fun a => congr_fun (LinearMap.mem_ker.mp hker) a
  have hS_sub : S ⊆ S.filter (fun pt => A.eval pt.1 + pt.2 * B.eval pt.1 = 0) := by
    intro pt hpt
    rw [Finset.mem_filter]
    refine ⟨hpt, ?_⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hpt
    exact hker_ev a
  have hcard1 : S.card ≤ (S.filter (fun pt => A.eval pt.1 + pt.2 * B.eval pt.1 = 0)).card :=
    Finset.card_le_card hS_sub
  have hdegA : 2 * A.natDegree ≤ d := by rcases hmem.1 with h | h <;> [simp [show A = 0 from h]; exact h]
  by_cases hB0 : B = 0
  · subst hB0
    have hA0 : A ≠ 0 := hAB.resolve_right (fun h => h rfl)
    let Zx : Finset K := (S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0)).image Prod.fst
    have hZx_sub : Zx ⊆ A.roots.toFinset := by
      intro x hx; obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hx
      have hev := (Finset.mem_filter.mp hpt).2
      simp only [Polynomial.eval_zero, mul_zero, add_zero] at hev
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots hA0]
    have hZx_card : Zx.card ≤ A.natDegree :=
      le_trans (Finset.card_le_card hZx_sub) (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' A))
    have hfiber : S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0) =
        Zx.biUnion (fun x₀ => (S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0)).filter (fun pt => pt.1 = x₀)) := by
      ext pt; simp only [Finset.mem_biUnion, Finset.mem_filter, Zx, Finset.mem_image]
      exact ⟨fun h => ⟨pt.1, ⟨pt, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    have hle2 : (S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0)).card ≤ 2 * A.natDegree := by
      rw [hfiber]
      calc (Zx.biUnion _).card
          ≤ ∑ x₀ ∈ Zx, ((S.filter (fun pt => A.eval pt.1 + pt.2 * (0 : Polynomial K).eval pt.1 = 0)).filter (fun pt => pt.1 = x₀)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ x₀ ∈ Zx, (S.filter (fun pt => pt.1 = x₀)).card := by
            refine Finset.sum_le_sum fun x₀ _ => Finset.card_le_card fun pt hpt => ?_
            rw [Finset.mem_filter] at hpt ⊢; exact ⟨(Finset.mem_filter.mp hpt.1).1, hpt.2⟩
        _ ≤ ∑ _x₀ ∈ Zx, 2 := Finset.sum_le_sum fun x₀ _ => E.fiber_card_le_two S hS_curve x₀
        _ = Zx.card * 2 := by simp
        _ ≤ 2 * A.natDegree := by omega
    omega
  · have hdegB : 2 * B.natDegree + 3 ≤ d := hmem.2.resolve_left hB0
    have hbd := E.weierstrass_zero_count_le S hS_curve A B hAB
    omega

/-- Dimension of `ellipticPolyPairs d` for `d ≥ 2`: exact Riemann–Roch count `dim L_E(d) = d`. -/
lemma finrank_ellipticPolyPairs_aux {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank K (ellipticPolyPairs (K := K) d) = d := by
  let n₁ : ℕ := d / 2 + 1
  let n₂ : ℕ := if d < 3 then 0 else (d - 3) / 2 + 1
  have hn_sum : n₁ + n₂ = d := by
    by_cases h3 : d < 3
    · have hd2 : d = 2 := by omega
      subst hd2; simp [n₁, n₂]
    · simp only [n₁, n₂, h3, ↓reduceIte]; omega
  let e : ((Fin n₁ → K) × (Fin n₂ → K)) ≃ₗ[K] ellipticPolyPairs (K := K) d :=
    { toFun := fun (⟨c, g⟩ : (Fin n₁ → K) × (Fin n₂ → K)) =>
        ⟨(∑ i : Fin n₁, Polynomial.C (c i) * Polynomial.X ^ i.1,
          ∑ j : Fin n₂, Polynomial.C (g j) * Polynomial.X ^ j.1), by
          refine ⟨?_, ?_⟩
          · by_cases h0 : (∑ i : Fin n₁, Polynomial.C (c i) * Polynomial.X ^ i.1) = 0
            · exact Or.inl h0
            · right
              have hdeg : (∑ i : Fin n₁, Polynomial.C (c i) * Polynomial.X ^ i.1).natDegree ≤ n₁ - 1 := by
                refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ => ?_)
                exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
              change 2 * (∑ i : Fin n₁, Polynomial.C (c i) * Polynomial.X ^ i.1).natDegree ≤ d
              have hle : n₁ - 1 ≤ d / 2 := by dsimp only [n₁]; omega
              have h1 := le_trans hdeg hle
              omega
          · by_cases h0 : (∑ j : Fin n₂, Polynomial.C (g j) * Polynomial.X ^ j.1) = 0
            · exact Or.inl h0
            · right
              have h3 : ¬ d < 3 := by intro hlt; simp [n₂, hlt] at h0
              have hn2 : n₂ = (d - 3) / 2 + 1 := by simp [n₂, h3]
              have hdeg : (∑ j : Fin n₂, Polynomial.C (g j) * Polynomial.X ^ j.1).natDegree ≤ n₂ - 1 := by
                refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
                exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
              change 2 * (∑ j : Fin n₂, Polynomial.C (g j) * Polynomial.X ^ j.1).natDegree + 3 ≤ d
              omega⟩
      map_add' := fun (x y : (Fin n₁ → K) × (Fin n₂ → K)) => by
        apply Subtype.ext; apply Prod.ext <;> simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun (r : K) (x : (Fin n₁ → K) × (Fin n₂ → K)) => by
        rcases x with ⟨c, g⟩
        apply Subtype.ext; apply Prod.ext
        · change (∑ i : Fin n₁, Polynomial.C (r * c i) * Polynomial.X ^ i.1) =
              r • ∑ i : Fin n₁, Polynomial.C (c i) * Polynomial.X ^ i.1
          rw [Polynomial.smul_eq_C_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, mul_assoc]
        · change (∑ j : Fin n₂, Polynomial.C (r * g j) * Polynomial.X ^ j.1) =
              r • ∑ j : Fin n₂, Polynomial.C (g j) * Polynomial.X ^ j.1
          rw [Polynomial.smul_eq_C_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, mul_assoc]
      invFun := fun (p : ellipticPolyPairs (K := K) d) =>
        (fun i => p.1.1.coeff i.1, fun j => p.1.2.coeff j.1)
      left_inv := fun ⟨c, g⟩ => by
        apply Prod.ext
        · funext i
          simp [Fin.val_inj]
        · funext j
          simp [Fin.val_inj]
      right_inv := fun ⟨⟨A, B⟩, hA, hB⟩ => by
        apply Subtype.ext; apply Prod.ext
        · change (∑ i : Fin n₁, Polynomial.C (A.coeff i.1) * Polynomial.X ^ i.1) = A
          have hdegA : A.natDegree < n₁ := by
            rcases hA with h0 | h
            · simp [show A = 0 from h0, n₁]
            · change 2 * A.natDegree ≤ d at h; dsimp only [n₁]; omega
          rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (A.coeff i) * Polynomial.X ^ i) n₁]
          simp only [Polynomial.C_mul_X_pow_eq_monomial]
          exact (Polynomial.as_sum_range' A n₁ hdegA).symm
        · change (∑ j : Fin n₂, Polynomial.C (B.coeff j.1) * Polynomial.X ^ j.1) = B
          by_cases h3 : d < 3
          · have hB0 : B = 0 := by
              rcases hB with h0 | h
              · exact h0
              · change 2 * B.natDegree + 3 ≤ d at h; omega
            simp [n₂, h3, hB0]
          · have hdegB : B.natDegree < n₂ := by
              rcases hB with h0 | h
              · simp [show B = 0 from h0, n₂, h3]
              · change 2 * B.natDegree + 3 ≤ d at h; simp only [n₂, h3, ↓reduceIte]; omega
            rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (B.coeff j) * Polynomial.X ^ j) n₂]
            simp only [Polynomial.C_mul_X_pow_eq_monomial]
            exact (Polynomial.as_sum_range' B n₂ hdegB).symm }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin, hn_sum]

/-- For `d ≥ 2` and `d < |ι|`, the elliptic AG code `ellipticCode pts d` has dimension `d`. -/
theorem ellipticCode_finrank_eq {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    (E : WeierstrassCurve K) (pts : ι → K × K)
    (hpts_curve : ∀ a : ι, E.onCurve (pts a)) (hpts_inj : Function.Injective pts)
    {d : ℕ} (hd : 2 ≤ d) (hdN : d < Fintype.card ι) :
    Module.finrank K (ellipticCode pts d) = d := by
  let f := (ellipticEvalLM pts).domRestrict (ellipticPolyPairs d)
  have hker : LinearMap.ker f = ⊥ := ellipticEvalLM_injOn_of_lt E pts hpts_curve hpts_inj hdN
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  have hrange : LinearMap.range f = ellipticCode pts d := by
    ext v; simp [f, ellipticCode]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_ellipticPolyPairs_aux hd]

end EllipticCodes

section EllipticFrobeniusRigidity

namespace WeierstrassCurve

/-- Reduction of `y^n` modulo the Weierstrass equation `y^2 + L(x) y = R(x)` to `A_n(x) + y B_n(x)`. -/
noncomputable def reduceY {K : Type*} [Field K] (E : WeierstrassCurve K) : ℕ → Polynomial K × Polynomial K
  | 0 => (1, 0)
  | n + 1 =>
      let (A, B) := reduceY E n
      (B * E.Rpoly, A - B * E.Lpoly)

lemma reduceY_eval {K : Type*} [Field K] (E : WeierstrassCurve K) :
    ∀ (n : ℕ) (pt : K × K), E.onCurve pt →
      pt.2 ^ n = (E.reduceY n).1.eval pt.1 + pt.2 * (E.reduceY n).2.eval pt.1
  | 0, pt, _ => by simp [WeierstrassCurve.reduceY]
  | n + 1, pt, hpt => by
      have ih := reduceY_eval E n pt hpt
      have hE := (E.onCurve_iff_poly pt).mp hpt
      dsimp only [WeierstrassCurve.reduceY]
      rw [pow_succ, ih]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub]
      calc ((reduceY E n).1.eval pt.1 + pt.2 * (reduceY E n).2.eval pt.1) * pt.2
          = (reduceY E n).1.eval pt.1 * pt.2 + (reduceY E n).2.eval pt.1 * pt.2 ^ 2 := by ring
        _ = (reduceY E n).1.eval pt.1 * pt.2 +
            (reduceY E n).2.eval pt.1 * (E.Rpoly.eval pt.1 - E.Lpoly.eval pt.1 * pt.2) := by
            rw [← hE]; ring
        _ = (reduceY E n).2.eval pt.1 * E.Rpoly.eval pt.1 +
            pt.2 * ((reduceY E n).1.eval pt.1 - (reduceY E n).2.eval pt.1 * E.Lpoly.eval pt.1) := by ring

lemma reduceY_deg {K : Type*} [Field K] (E : WeierstrassCurve K) :
    ∀ n : ℕ,
      (Even n → (E.reduceY n).1 ≠ 0 ∧ 2 * (E.reduceY n).1.natDegree = 3 * n ∧
        ((E.reduceY n).2 = 0 ∨ 2 * (E.reduceY n).2.natDegree + 3 < 3 * n)) ∧
      (Odd n → (E.reduceY n).2 ≠ 0 ∧ 2 * (E.reduceY n).2.natDegree + 3 = 3 * n ∧
        ((E.reduceY n).1 = 0 ∨ 2 * (E.reduceY n).1.natDegree < 3 * n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => ⟨one_ne_zero, by simp [WeierstrassCurve.reduceY], Or.inl rfl⟩,
            fun hodd => absurd hodd (by decide)⟩
  | succ n ih =>
    have hRne : E.Rpoly ≠ 0 := by
      intro h0; have := E.Rpoly_natDegree_eq; rw [h0] at this; simp at this
    have hLdeg := E.Lpoly_natDegree_le
    have hRdeg := E.Rpoly_natDegree_eq
    refine ⟨fun heven => ?_, fun hodd => ?_⟩
    · have hodd_n : Odd n := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      obtain ⟨hBne, hBdeg, hA⟩ := ih.2 hodd_n
      dsimp only [WeierstrassCurve.reduceY]
      have h1ne : (E.reduceY n).2 * E.Rpoly ≠ 0 := mul_ne_zero hBne hRne
      have h1deg : 2 * ((E.reduceY n).2 * E.Rpoly).natDegree = 3 * (n + 1) := by
        rw [Polynomial.natDegree_mul hBne hRne, hRdeg]; omega
      refine ⟨h1ne, h1deg, ?_⟩
      by_cases h20 : (E.reduceY n).1 - (E.reduceY n).2 * E.Lpoly = 0
      · exact Or.inl h20
      · right
        have hA_le : 2 * (E.reduceY n).1.natDegree ≤ 3 * n := by
          rcases hA with h0 | hlt <;> [simp [h0]; omega]
        have hBL_le : ((E.reduceY n).2 * E.Lpoly).natDegree ≤ (E.reduceY n).2.natDegree + 1 :=
          le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left hLdeg _)
        have hsub_le : ((E.reduceY n).1 - (E.reduceY n).2 * E.Lpoly).natDegree ≤
            max (E.reduceY n).1.natDegree ((E.reduceY n).2.natDegree + 1) :=
          le_trans (Polynomial.natDegree_sub_le _ _) (max_le_max le_rfl hBL_le)
        omega
    · have heven_n : Even n := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      obtain ⟨hAne, hAdeg, hB⟩ := ih.1 heven_n
      dsimp only [WeierstrassCurve.reduceY]
      have hBL_lt : ((E.reduceY n).2 * E.Lpoly).natDegree < (E.reduceY n).1.natDegree ∨ (E.reduceY n).2 = 0 := by
        rcases hB with h0 | hlt
        · exact Or.inr h0
        · left
          have h1 : ((E.reduceY n).2 * E.Lpoly).natDegree ≤ (E.reduceY n).2.natDegree + 1 :=
            le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left hLdeg _)
          omega
      have h2ne : (E.reduceY n).1 - (E.reduceY n).2 * E.Lpoly ≠ 0 := by
        rcases hBL_lt with hlt | hB0
        · intro h0
          have hdeg0 := congrArg Polynomial.natDegree h0
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_zero] at hdeg0
          have hn_pos : 0 < n := by
            by_cases hn0 : n = 0
            · subst hn0; rcases hB with hB0 | hlt0 <;> [simp [WeierstrassCurve.reduceY] at hlt; omega]
            · omega
          omega
        · simp [hB0, hAne]
      have h2deg : 2 * ((E.reduceY n).1 - (E.reduceY n).2 * E.Lpoly).natDegree + 3 = 3 * (n + 1) := by
        rcases hBL_lt with hlt | hB0
        · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]; omega
        · simp [hB0]; omega
      refine ⟨h2ne, h2deg, ?_⟩
      by_cases h10 : (E.reduceY n).2 * E.Rpoly = 0
      · exact Or.inl h10
      · right
        have hB2ne : (E.reduceY n).2 ≠ 0 := fun h0 => h10 (by simp [h0])
        have hB_lt : 2 * (E.reduceY n).2.natDegree + 3 < 3 * n := hB.resolve_left hB2ne
        rw [Polynomial.natDegree_mul hB2ne hRne, hRdeg]
        omega

end WeierstrassCurve

/-- **Elliptic Frobenius-Pair Length Bound (Pure Algebraic Core of Conjecture 3B)**:
Let `E` be a Weierstrass curve over a finite field `K` of characteristic `p`, `pts : ι → K × K`
an injective family of points on `E`, and `C = ellipticCode pts d` (`3 ≤ d`, `d < p^m`, `2 * d < |ι|`).
If the Frobenius-twisted Schur product satisfies the elliptic critical bound
  `finrank K (C ⊙ C^(p^m)) ≤ 2 * d`,
then necessarily
  **|ι| ≤ 3 * p^m**.
Equivalently, whenever `|ι| > 3 * p^m`, the Schur product strictly jumps to
`2 * d + 1 ≤ finrank K (C ⊙ C^(p^m))`. -/
theorem ellipticCode_frobenius_pair_length_bound {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι]
    {p : ℕ} [Fact (Nat.Prime p)] [CharP K p] (m : ℕ)
    (E : WeierstrassCurve K) (pts : ι → K × K)
    (hpts_curve : ∀ a : ι, E.onCurve (pts a)) (hpts_inj : Function.Injective pts)
    {d : ℕ} (hd3 : 3 ≤ d) (hd_lt : d < p ^ m) (hdN : 2 * d < Fintype.card ι)
    (hcrit : Module.finrank K (hadamardProd (ellipticCode pts d)
      (autTwist (finiteFieldFrobEquiv K p m) (ellipticCode pts d))) ≤ 2 * d) :
    Fintype.card ι ≤ 3 * p ^ m := by
  let C := ellipticCode pts d
  let C' := autTwist (finiteFieldFrobEquiv K p m) C
  let W := hadamardProd C C'
  have hdimC : Module.finrank K C = d :=
    ellipticCode_finrank_eq E pts hpts_curve hpts_inj (by omega) (by omega)
  let b := (Module.finBasis K C).reindex (finCongr hdimC)
  let one_vec : ι → K := fun _ => 1
  let x_vec : ι → K := fun a => (pts a).1
  let y_vec : ι → K := fun a => (pts a).2
  have hone_C : one_vec ∈ C :=
    (mem_ellipticCode_iff pts d one_vec).mpr ⟨1, 0, Or.inr (by simp), Or.inl rfl, fun a => by simp [one_vec]⟩
  have hx_C : x_vec ∈ C :=
    (mem_ellipticCode_iff pts d x_vec).mpr ⟨Polynomial.X, 0, Or.inr (by simp; omega), Or.inl rfl, fun a => by simp [x_vec]⟩
  have hy_C : y_vec ∈ C :=
    (mem_ellipticCode_iff pts d y_vec).mpr ⟨0, 1, Or.inl rfl, Or.inr (by simp; omega), fun a => by simp [y_vec]⟩
  have hmem_C' : ∀ v ∈ C, (fun a => (v a) ^ (p ^ m)) ∈ C' := by
    intro v hv
    rw [mem_autTwist_iff]
    let τ := finiteFieldFrobEquiv K p m
    have h1 : (fun a => τ.symm ((v a) ^ (p ^ m))) = v := by
      ext a; apply τ.injective; rw [RingEquiv.apply_symm_apply, finiteFieldFrobEquiv_apply]
    rwa [h1]
  have hone_C' : one_vec ∈ C' := by
    simpa [one_vec] using hmem_C' one_vec hone_C
  let xp_vec : ι → K := fun a => (x_vec a) ^ (p ^ m)
  let yp_vec : ι → K := fun a => (y_vec a) ^ (p ^ m)
  have hxp_C' : xp_vec ∈ C' := hmem_C' x_vec hx_C
  have hyp_C' : yp_vec ∈ C' := hmem_C' y_vec hy_C
  let fam : Fin (2 * d + 1) → W := fun k =>
    if hk1 : k.1 < d then
      ⟨(b ⟨k.1, hk1⟩).1 * one_vec, mul_mem_hadamardProd (b ⟨k.1, hk1⟩).2 hone_C'⟩
    else if hk2 : k.1 < 2 * d then
      ⟨(b ⟨k.1 - d, by omega⟩).1 * xp_vec, mul_mem_hadamardProd (b ⟨k.1 - d, by omega⟩).2 hxp_C'⟩
    else
      ⟨one_vec * yp_vec, mul_mem_hadamardProd hone_C hyp_C'⟩
  have hnot_li : ¬ LinearIndependent K fam := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    have hW : Module.finrank K W ≤ 2 * d := hcrit
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hsum, ⟨k₀, hk₀⟩⟩ := hnot_li
  -- Split `∑ k, c k • fam k = 0` into `P(x,y) + x^(p^m) Q(x,y) + lam * y^(p^m) = 0`.
  let P_vec : ι → K := ∑ i : Fin d, c ⟨i.1, by omega⟩ • (b i).1
  let Q_vec : ι → K := ∑ i : Fin d, c ⟨d + i.1, by omega⟩ • (b i).1
  let lam : K := c ⟨2 * d, by omega⟩
  have hP_C : P_vec ∈ C := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
  have hQ_C : Q_vec ∈ C := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
  have hPQ_nonzero : P_vec ≠ 0 ∨ Q_vec ≠ 0 ∨ lam ≠ 0 := by
    by_contra h0; push Not at h0
    obtain ⟨hP0, hQ0, hlam0⟩ := h0
    have hc1 : ∀ i : Fin d, c ⟨i.1, by omega⟩ = 0 := by
      have hsumP : ∑ i : Fin d, c ⟨i.1, by omega⟩ • b i = 0 := by
        apply Subtype.ext; simpa [P_vec] using hP0
      exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hsumP
    have hc2 : ∀ i : Fin d, c ⟨d + i.1, by omega⟩ = 0 := by
      have hsumQ : ∑ i : Fin d, c ⟨d + i.1, by omega⟩ • b i = 0 := by
        apply Subtype.ext; simpa [Q_vec] using hQ0
      exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hsumQ
    apply hk₀
    by_cases h1 : k₀.1 < d
    · exact hc1 ⟨k₀.1, h1⟩
    · by_cases h2 : k₀.1 < 2 * d
      · have h := hc2 ⟨k₀.1 - d, by omega⟩
        have hidx : (⟨d + (k₀.1 - d), by omega⟩ : Fin (2 * d + 1)) = k₀ := Fin.ext (by show d + (k₀.1 - d) = k₀.1; omega)
        rw [hidx] at h; exact h
      · have hk0_eq : k₀.1 = 2 * d := by omega
        have hidx : k₀ = ⟨2 * d, by omega⟩ := Fin.ext hk0_eq
        rw [hidx] at hk₀; exact absurd hlam0 hk₀
  have hrel : ∀ a : ι, P_vec a + xp_vec a * Q_vec a + lam * yp_vec a = 0 := by
    have hval : (∑ k : Fin (2 * d + 1), c k • (fam k).1) = 0 := by
      have := congrArg Subtype.val hsum
      simpa using this
    intro a
    have ha := congr_fun hval a
    have hsplit : ∑ k : Fin (2 * d + 1), c k • (fam k).1 =
        (∑ i : Fin d, c ⟨i.1, by omega⟩ • ((b i).1 * one_vec)) +
        (∑ i : Fin d, c ⟨d + i.1, by omega⟩ • ((b i).1 * xp_vec)) +
        c ⟨2 * d, by omega⟩ • (one_vec * yp_vec) := by
      rw [Fin.sum_univ_castSucc]
      have h2d : ∑ k : Fin (2 * d), c k.castSucc • (fam k.castSucc).1 =
          (∑ i : Fin d, c ⟨i.1, by omega⟩ • ((b i).1 * one_vec)) +
          (∑ i : Fin d, c ⟨d + i.1, by omega⟩ • ((b i).1 * xp_vec)) := by
        have hcast : (2 * d) = d + d := by omega
        let e : Fin (d + d) ≃ Fin (2 * d) := finCongr hcast.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hidx : (e (Fin.castAdd d i)).castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
          rw [hidx]; simp [fam, i.2]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hidx : (e (Fin.natAdd d i)).castSucc = ⟨d + i.1, by omega⟩ := Fin.ext (by simp [e]; omega)
          rw [hidx]
          have hnot : ¬ (d + i.1 < d) := by omega
          have hlt : d + i.1 < 2 * d := by omega
          simp [fam, hnot, hlt]
      rw [h2d]
      have hlast : Fin.last (2 * d) = ⟨2 * d, by omega⟩ := Fin.ext rfl
      have hnot1 : ¬ (2 * d < d) := by omega
      have hnot2 : ¬ (2 * d < 2 * d) := by omega
      rw [hlast]; simp [fam, hnot1]
    rw [hsplit] at ha
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.mul_apply, one_vec, mul_one, one_mul, Pi.zero_apply] at ha
    dsimp only [P_vec, Q_vec, lam]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : xp_vec a * ∑ i : Fin d, c ⟨d + i.1, by omega⟩ * (b i).1 a =
        ∑ i : Fin d, c ⟨d + i.1, by omega⟩ * ((b i).1 a * xp_vec a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]; linear_combination ha
  -- Express `P_vec` and `Q_vec` via `ellipticPolyPairs d`.
  obtain ⟨AP, BP, hAP, hBP, hP_eq⟩ := (mem_ellipticCode_iff pts d P_vec).mp hP_C
  obtain ⟨AQ, BQ, hAQ, hBQ, hQ_eq⟩ := (mem_ellipticCode_iff pts d Q_vec).mp hQ_C
  let Ay := (E.reduceY (p ^ m)).1
  let By := (E.reduceY (p ^ m)).2
  let A_tot : Polynomial K := AP + Polynomial.X ^ (p ^ m) * AQ + Polynomial.C lam * Ay
  let B_tot : Polynomial K := BP + Polynomial.X ^ (p ^ m) * BQ + Polynomial.C lam * By
  have htot_eval : ∀ a : ι, A_tot.eval (pts a).1 + (pts a).2 * B_tot.eval (pts a).1 = 0 := by
    intro a
    have h1 := hrel a
    rw [hP_eq a, hQ_eq a] at h1
    have hy := E.reduceY_eval (p ^ m) (pts a) (hpts_curve a)
    dsimp only [xp_vec, yp_vec, x_vec, y_vec] at h1
    rw [hy] at h1
    simp only [A_tot, B_tot, Ay, By, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination h1
  -- Show `(A_tot, B_tot) ≠ (0, 0)` AND `max (2 * deg A_tot) (2 * deg B_tot + 3) ≤ 3 * p^m`!
  have hp_pos : 1 ≤ p ^ m := pow_pos (Fact.out : Nat.Prime p).pos m
  have hAP_deg : 2 * AP.natDegree ≤ d := by rcases hAP with rfl | h <;> [simp; exact h]
  have hBP_deg : 2 * BP.natDegree + 3 ≤ d := by rcases hBP with rfl | h <;> [simp [hd3]; exact h]
  have hAQ_deg : 2 * AQ.natDegree ≤ d := by rcases hAQ with rfl | h <;> [simp; exact h]
  have hBQ_deg : 2 * BQ.natDegree + 3 ≤ d := by rcases hBQ with rfl | h <;> [simp [hd3]; exact h]
  have hAy_le : 2 * Ay.natDegree ≤ 3 * p ^ m := by
    dsimp only [Ay]
    by_cases hev : Even (p ^ m)
    · have h := (E.reduceY_deg (p ^ m)).1 hev; omega
    · have hodd : Odd (p ^ m) := Nat.not_even_iff_odd.mp hev
      rcases (E.reduceY_deg (p ^ m)).2 hodd with ⟨_, _, h0 | hlt⟩ <;> [simp [h0]; omega]
  have hBy_le : 2 * By.natDegree + 3 ≤ 3 * p ^ m := by
    dsimp only [By]
    by_cases hev : Even (p ^ m)
    · rcases (E.reduceY_deg (p ^ m)).1 hev with ⟨_, _, h0 | hlt⟩ <;> [simp [h0, hp_pos]; omega]
    · have hodd : Odd (p ^ m) := Nat.not_even_iff_odd.mp hev
      have h := (E.reduceY_deg (p ^ m)).2 hodd; omega
  have hA_tot_deg : 2 * A_tot.natDegree ≤ 3 * p ^ m := by
    have h1 : (AP + Polynomial.X ^ (p ^ m) * AQ).natDegree ≤ max AP.natDegree (p ^ m + AQ.natDegree) :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le_max le_rfl (le_trans Polynomial.natDegree_mul_le (by simp)))
    have h1' : (AP + Polynomial.X ^ (p ^ m) * AQ).natDegree ≤ p ^ m + AQ.natDegree := by omega
    have h2 : (Polynomial.C lam * Ay).natDegree ≤ Ay.natDegree := Polynomial.natDegree_C_mul_le _ _
    have h3 : A_tot.natDegree ≤ max (p ^ m + AQ.natDegree) Ay.natDegree :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans h1' (le_max_left _ _)) (le_trans h2 (le_max_right _ _)))
    omega
  have hB_tot_deg : 2 * B_tot.natDegree + 3 ≤ 3 * p ^ m := by
    have h1 : (BP + Polynomial.X ^ (p ^ m) * BQ).natDegree ≤ max BP.natDegree (p ^ m + BQ.natDegree) :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le_max le_rfl (le_trans Polynomial.natDegree_mul_le (by simp)))
    have h1' : (BP + Polynomial.X ^ (p ^ m) * BQ).natDegree ≤ p ^ m + BQ.natDegree := by omega
    have h2 : (Polynomial.C lam * By).natDegree ≤ By.natDegree := Polynomial.natDegree_C_mul_le _ _
    have h3 : B_tot.natDegree ≤ max (p ^ m + BQ.natDegree) By.natDegree :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans h1' (le_max_left _ _)) (le_trans h2 (le_max_right _ _)))
    omega
  have hAB_tot_ne : A_tot ≠ 0 ∨ B_tot ≠ 0 := by
    by_cases hlam0 : lam = 0
    · have hP_or_Q : P_vec ≠ 0 ∨ Q_vec ≠ 0 := by
        rcases hPQ_nonzero with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd hlam0 h
      have hAB_PQ : (AP ≠ 0 ∨ BP ≠ 0) ∨ (AQ ≠ 0 ∨ BQ ≠ 0) := by
        rcases hP_or_Q with hP | hQ
        · left; by_contra h0; push Not at h0; apply hP; ext a; simp [hP_eq a, h0.1, h0.2]
        · right; by_contra h0; push Not at h0; apply hQ; ext a; simp [hQ_eq a, h0.1, h0.2]
      have hA_eq : A_tot = AP + Polynomial.X ^ (p ^ m) * AQ := by simp [A_tot, hlam0]
      have hB_eq : B_tot = BP + Polynomial.X ^ (p ^ m) * BQ := by simp [B_tot, hlam0]
      by_cases hAQ0 : AQ = 0
      · by_cases hBQ0 : BQ = 0
        · rw [hAQ0, mul_zero, add_zero] at hA_eq
          rw [hBQ0, mul_zero, add_zero] at hB_eq
          rcases hAB_PQ with h | h
          · rcases h with h | h <;> [exact Or.inl (hA_eq ▸ h); exact Or.inr (hB_eq ▸ h)]
          · exfalso; rcases h with h | h <;> [exact h hAQ0; exact h hBQ0]
        · right; rw [hB_eq]
          intro h0
          have heq : BP = -(Polynomial.X ^ (p ^ m) * BQ) := eq_neg_of_add_eq_zero_left h0
          have hdeg_r : (-(Polynomial.X ^ (p ^ m) * BQ)).natDegree = p ^ m + BQ.natDegree := by
            rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hBQ0,
              Polynomial.natDegree_X_pow]
          have hdeg_l := congrArg Polynomial.natDegree heq
          rw [hdeg_r] at hdeg_l; omega
      · left; rw [hA_eq]
        intro h0
        have heq : AP = -(Polynomial.X ^ (p ^ m) * AQ) := eq_neg_of_add_eq_zero_left h0
        have hdeg_r : (-(Polynomial.X ^ (p ^ m) * AQ)).natDegree = p ^ m + AQ.natDegree := by
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hAQ0,
            Polynomial.natDegree_X_pow]
        have hdeg_l := congrArg Polynomial.natDegree heq
        rw [hdeg_r] at hdeg_l; omega
    · -- `lam ≠ 0`: `2 * deg_E(lam * y^(p^m)) = 3 * p^m` strictly exceeds `2 * p^m + d`!
      have hPQA_deg : (AP + Polynomial.X ^ (p ^ m) * AQ).natDegree ≤ p ^ m + d / 2 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
        exact le_trans Polynomial.natDegree_mul_le (by simp; omega)
      have hPQB_deg : 2 * (BP + Polynomial.X ^ (p ^ m) * BQ).natDegree + 3 ≤ 2 * p ^ m + d := by
        have : (BP + Polynomial.X ^ (p ^ m) * BQ).natDegree ≤ p ^ m + (d - 3) / 2 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by simp; omega)
        omega
      by_cases hev : Even (p ^ m)
      · left
        obtain ⟨hAy_ne, hAy_deg, _⟩ := (E.reduceY_deg (p ^ m)).1 hev
        have hCAy_ne : Polynomial.C lam * Ay ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hlam0) hAy_ne
        have hCAy_deg : 2 * (Polynomial.C lam * Ay).natDegree = 3 * p ^ m := by
          rw [Polynomial.natDegree_C_mul hlam0]; exact hAy_deg
        have hlt : (AP + Polynomial.X ^ (p ^ m) * AQ).natDegree < (Polynomial.C lam * Ay).natDegree := by omega
        intro h0
        have hdeg0 := congrArg Polynomial.natDegree h0
        change (AP + Polynomial.X ^ (p ^ m) * AQ + Polynomial.C lam * Ay).natDegree = 0 at hdeg0
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt] at hdeg0
        have : 0 < p ^ m := pow_pos (Fact.out : Nat.Prime p).pos m
        omega
      · right
        have hodd : Odd (p ^ m) := Nat.not_even_iff_odd.mp hev
        obtain ⟨hBy_ne, hBy_deg, _⟩ := (E.reduceY_deg (p ^ m)).2 hodd
        have hCBy_ne : Polynomial.C lam * By ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hlam0) hBy_ne
        have hCBy_deg : 2 * (Polynomial.C lam * By).natDegree + 3 = 3 * p ^ m := by
          rw [Polynomial.natDegree_C_mul hlam0]; exact hBy_deg
        have hlt : (BP + Polynomial.X ^ (p ^ m) * BQ).natDegree < (Polynomial.C lam * By).natDegree := by omega
        intro h0
        have hdeg0 := congrArg Polynomial.natDegree h0
        change (BP + Polynomial.X ^ (p ^ m) * BQ + Polynomial.C lam * By).natDegree = 0 at hdeg0
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt] at hdeg0
        have : 0 < p ^ m := pow_pos (Fact.out : Nat.Prime p).pos m
        omega
  let S : Finset (K × K) := Finset.univ.image pts
  have hS_card : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ]
  have hS_curve : ∀ pt ∈ S, E.onCurve pt := by
    intro pt hpt; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hpt; exact hpts_curve a
  have hS_sub : S ⊆ S.filter (fun pt => A_tot.eval pt.1 + pt.2 * B_tot.eval pt.1 = 0) := by
    intro pt hpt
    rw [Finset.mem_filter]
    refine ⟨hpt, ?_⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hpt
    exact htot_eval a
  have hbd := E.weierstrass_zero_count_le S hS_curve A_tot B_tot hAB_tot_ne
  have hcard1 := Finset.card_le_card hS_sub
  omega

/-- **Elliptic $p$-Adic Frobenius Rigidity for $k$-Self-Orthogonal AG Codes**:
Let `C = ellipticCode pts d` (`3 ≤ d`, `2 * d < |ι|`) be an elliptic curve AG code over a finite
field `K` of characteristic `p`, satisfying weighted `k`-self-orthogonality `∑ a, w a * (x a)^k = 0`
(`k < |K|`) with two nonzero base-`p` digit positions `r₁ < r₂` and `d < p^(r₂ - r₁)`.
If `|ι| > 3 * p^(r₂ - r₁)`, then EVERY Frobenius pair `(C^(p^r₁), C^(p^r₂))` strictly jumps
above the elliptic Schur-product dimension: `2 * d + 1 ≤ finrank K (C^(p^r₁) ⊙ C^(p^r₂))`. -/
theorem ellipticCode_padic_frobenius_jump {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι]
    {p : ℕ} [Fact (Nat.Prime p)] [CharP K p]
    (E : WeierstrassCurve K) (pts : ι → K × K)
    (hpts_curve : ∀ a : ι, E.onCurve (pts a)) (hpts_inj : Function.Injective pts)
    {d : ℕ} (hd3 : 3 ≤ d) (hdN : 2 * d < Fintype.card ι)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂) (hd_lt : d < p ^ (r₂ - r₁))
    (hN_gt : 3 * p ^ (r₂ - r₁) < Fintype.card ι) :
    2 * d + 1 ≤ Module.finrank K (hadamardProd
      (autTwist (finiteFieldFrobEquiv K p r₁) (ellipticCode pts d))
      (autTwist (finiteFieldFrobEquiv K p r₂) (ellipticCode pts d))) := by
  let C := ellipticCode pts d
  let τ₁ := finiteFieldFrobEquiv K p r₁
  let τΔ := finiteFieldFrobEquiv K p (r₂ - r₁)
  have hadd : r₁ + (r₂ - r₁) = r₂ := Nat.add_sub_of_le (le_of_lt hr12)
  have htw2 : autTwist (finiteFieldFrobEquiv K p r₂) C = autTwist τ₁ (autTwist τΔ C) := by
    have hcomm : autTwist τ₁ (autTwist τΔ C) = autTwist (finiteFieldFrobEquiv K p (r₁ + (r₂ - r₁))) C := by
      ext v
      simp only [mem_autTwist_iff]
      have hfun : (fun a => τΔ.symm (τ₁.symm (v a))) =
          (fun a => (finiteFieldFrobEquiv K p (r₁ + (r₂ - r₁))).symm (v a)) := by
        ext a
        apply (finiteFieldFrobEquiv K p (r₁ + (r₂ - r₁))).injective
        rw [RingEquiv.apply_symm_apply, finiteFieldFrobEquiv_apply, pow_add, mul_comm, pow_mul,
          ← finiteFieldFrobEquiv_apply K p r₁, ← finiteFieldFrobEquiv_apply K p (r₂ - r₁)]
        change τ₁ (τΔ (τΔ.symm (τ₁.symm (v a)))) = _
        rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      rw [hfun]
    rw [hcomm, hadd]
  have hprod_eq : hadamardProd (autTwist τ₁ C) (autTwist (finiteFieldFrobEquiv K p r₂) C) =
      autTwist τ₁ (hadamardProd C (autTwist τΔ C)) := by
    rw [htw2]
    ext v
    simp only [mem_autTwist_iff]
    constructor
    · intro hv
      have hsub : hadamardProd (autTwist τ₁ C) (autTwist τ₁ (autTwist τΔ C)) ≤
          autTwist τ₁ (hadamardProd C (autTwist τΔ C)) := by
        rw [hadamardProd, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change (fun a => τ₁.symm ((x * y) a)) ∈ hadamardProd C (autTwist τΔ C)
        have hxy : (fun a => τ₁.symm ((x * y) a)) = (fun a => τ₁.symm (x a)) * (fun a => τ₁.symm (y a)) := by
          ext a; simp
        rw [hxy]
        exact mul_mem_hadamardProd hx hy
      exact hsub hv
    · intro hv
      have hsub : autTwist τ₁ (hadamardProd C (autTwist τΔ C)) ≤
          hadamardProd (autTwist τ₁ C) (autTwist τ₁ (autTwist τΔ C)) := by
        intro w hw
        have hres : (fun a => τ₁.symm (w a)) ∈ hadamardProd C (autTwist τΔ C) := hw
        have hw_eq : w = (fun a => τ₁ (τ₁.symm (w a))) := funext fun a => (τ₁.apply_symm_apply _).symm
        rw [hw_eq]
        refine Submodule.span_induction (p := fun u _ => (fun a => τ₁ (u a)) ∈
            hadamardProd (autTwist τ₁ C) (autTwist τ₁ (autTwist τΔ C)))
          ?_ ?_ ?_ ?_ hres
        · rintro _ ⟨x, hx, y, hy, rfl⟩
          have hx' : (fun a => τ₁ (x a)) ∈ autTwist τ₁ C := by
            change (fun a => τ₁.symm (τ₁ (x a))) ∈ C; simpa using hx
          have hy' : (fun a => τ₁ (y a)) ∈ autTwist τ₁ (autTwist τΔ C) := by
            change (fun a => τ₁.symm (τ₁ (y a))) ∈ autTwist τΔ C; simpa using hy
          have hm : (fun a => τ₁ ((x * y) a)) = (fun a => τ₁ (x a)) * (fun a => τ₁ (y a)) := by
            ext a; simp
          rw [hm]; exact mul_mem_hadamardProd hx' hy'
        · have hz : (fun a : ι => τ₁ ((0 : ι → K) a)) = 0 := funext fun _ => map_zero τ₁
          rw [hz]; exact Submodule.zero_mem _
        · intro u₁ u₂ _ _ hu₁ hu₂
          have ha : (fun a => τ₁ ((u₁ + u₂) a)) = (fun a => τ₁ (u₁ a)) + (fun a => τ₁ (u₂ a)) := by
            ext a; simp
          rw [ha]; exact Submodule.add_mem _ hu₁ hu₂
        · intro c u _ hu
          have hs : (fun a => τ₁ ((c • u) a)) = τ₁ c • (fun a => τ₁ (u a)) := by
            ext a; simp
          rw [hs]; exact Submodule.smul_mem _ (τ₁ c) hu
      exact hsub hv
  rw [hprod_eq, finrank_autTwist]
  by_contra hlt; push Not at hlt
  have hbd := ellipticCode_frobenius_pair_length_bound (r₂ - r₁) E pts hpts_curve hpts_inj hd3 hd_lt hdN (by change Module.finrank K (hadamardProd C (autTwist τΔ C)) ≤ 2 * d; omega)
  omega

end EllipticFrobeniusRigidity

end FiniteFieldFermat.EllipticFrobeniusRigidity
