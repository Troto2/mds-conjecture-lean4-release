import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic
import FiniteFieldFermat.ShorteningGluing

/-!
# `FiniteFieldFermat.GluingObstructions`: Arithmetic Genus-1 Obstructions & Unaligned Two-Shortening GRS Gluing

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Strengthens `FiniteFieldFermat.ShorteningGluing` in two directions along Route 1 toward Segre's
general finite-field MDS conjecture:

1. **Part 1 — General `2`-Torsion Subset-Sum Obstruction & Full-Range Non-Split Nodal Cubic Exclusion**:
   - Generalizes the `2`-torsion pigeonhole argument from `|G[2]| ≤ 4` to arbitrary `|G[2]| ≤ m`.
   - For any finite abelian group `G` with `|G[2]| ≤ 2` and `|G| ≥ 5` (in particular, the smooth
     locus `C_ns(𝔽_q) ≅ μ_{q+1}` of a non-split nodal cubic over `𝔽_q`, `q ≥ 4`), **every**
     `t ∈ G` is a sum of `d` pairwise distinct elements of `G` for **all** `2 ≤ d ≤ |G| - 2`
     (combining pigeonhole for `d ≤ |G|/2` with complementation for `d > |G|/2`).
   - Consequently, no `[q + 1, d]_q` MDS code can be supported on all `q + 1` smooth points of a
     non-split nodal cubic for any `2 ≤ d ≤ q - 1` (while split nodal and cuspidal cubics have at
     most `q` smooth points and cannot even support length `q + 1`).

2. **Part 2 — Automatic `PGL_2(K)` Alignment & Unaligned Two-Shortening GRS Gluing**:
   - Proves via polynomial `gcd` / coprimality (`p^m ∣ f_0`, `q^m ∣ f_m`) that if two `(k - 2)`-dim
     GRS codes agree on a set `S` of size `|S| ≥ 2 * (k - 3) + 1` (`k ≥ 5`), their evaluation maps
     on `S` are related by a `PGL_2(K)` Möbius transformation `α r = (a * β r + b) / (c * β r + d)`
     with `a * d - b * c ≠ 0`.
   - Proves Möbius invariance of `grsSpace` whenever `c * β r + d ≠ 0` on the support.
   - Deduces the **unaligned two-shortening GRS gluing theorem** over any field `K` (`k ≥ 5`,
     `|ι| ≥ 2 * k - 3`, `d(C) ≥ 3`): if `C_i` and `C_j` are arbitrary GRS codes (with **no**
     pre-alignment assumption on `α` and `β`), then `C` is either a global affine GRS code on `ι`
     (when `c * β i + d ≠ 0`) or a global extended GRS code on `ι` with `i` as the point at
     infinity (when `c * β i + d = 0`).
-/

namespace FiniteFieldFermat.GluingObstructions

open FiniteFieldFermat.ShorteningGluing

/-! ### Part 1: General `2`-Torsion Obstruction & Full-Range `|G[2]| ≤ 2` Theorem -/

/-- **General Two-Element Distinct Sum by `2`-Torsion Pigeonhole**:
    In any finite abelian group `G` with `|G[2]| ≤ m`, if `A' ⊆ G` satisfies
    `2 * |A'| ≥ |G| + m + 1`, then every `t ∈ G` is the sum of two distinct elements of `A'`. -/
theorem exists_distinct_pair_sum_general {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (h2tor : (Finset.univ.filter fun z : G => z + z = 0).card ≤ m)
    (A' : Finset G) (t : G) (hcard : Fintype.card G + m + 1 ≤ 2 * A'.card) :
    ∃ x ∈ A', ∃ y ∈ A', x ≠ y ∧ x + y = t := by
  let B' := A'.image (fun x => t - x)
  have hB'_card : B'.card = A'.card :=
    Finset.card_image_of_injective A' fun _ _ hab => sub_right_inj.mp hab
  let T := A' ∩ B'
  have hT_ge : m + 1 ≤ T.card := by
    have hunion : (A' ∪ B').card ≤ Fintype.card G := Finset.card_le_univ _
    have hiu := Finset.card_inter_add_card_union A' B'
    rw [hB'_card] at hiu
    change m + 1 ≤ (A' ∩ B').card
    omega
  let Teq := T.filter fun x => x + x = t
  have hTeq_le : Teq.card ≤ m := le_trans (card_double_eq_le_twoTorsion T t) h2tor
  have hdiff_pos : 0 < (T \ Teq).card := by
    have hsub : Teq ⊆ T := Finset.filter_subset _ _
    have hsd : (T \ Teq).card = T.card - Teq.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hx
  have hxT : x ∈ T := hx.1
  have hx_neq : x + x ≠ t := fun hxx => hx.2 (Finset.mem_filter.mpr ⟨hxT, hxx⟩)
  rw [Finset.mem_inter] at hxT
  obtain ⟨y, hyA, hy_eq⟩ := Finset.mem_image.mp hxT.2
  refine ⟨x, hxT.1, y, hyA, ?_, eq_sub_iff_add_eq.mp hy_eq.symm⟩
  intro hxy
  subst hxy
  exact hx_neq (eq_sub_iff_add_eq.mp hy_eq.symm)

/-- **General `k`-Subset Sum by `2`-Torsion Pigeonhole**:
    If `|G[2]| ≤ m`, `k ≥ 2`, `k - 2 ≤ |A|`, and `2 * (|A| - (k - 2)) ≥ |G| + m + 1`, then every
    `t ∈ G` is the sum of `k` pairwise distinct elements of `A`. -/
theorem abelian_group_2torsion_subset_sum_general {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G]
    (m : ℕ) (h2tor : (Finset.univ.filter fun z : G => z + z = 0).card ≤ m)
    (A : Finset G) (k : ℕ) (hk : 2 ≤ k) (hkn : k - 2 ≤ A.card)
    (hbound : Fintype.card G + m + 1 ≤ 2 * (A.card - (k - 2))) (t : G) :
    ∃ B ⊆ A, B.card = k ∧ (∑ b ∈ B, b) = t := by
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq hkn
  let A' := A \ B₀
  have hA'_card : A'.card = A.card - (k - 2) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₀_sub, hB₀_card]
  have hA'_bound : Fintype.card G + m + 1 ≤ 2 * A'.card := by
    rw [hA'_card]; exact hbound
  let t' := t - ∑ b ∈ B₀, b
  obtain ⟨x, hxA', y, hyA', hxy, hsum_xy⟩ :=
    exists_distinct_pair_sum_general m h2tor A' t' hA'_bound
  have hxA : x ∈ A := (Finset.mem_sdiff.mp hxA').1
  have hxB₀ : x ∉ B₀ := (Finset.mem_sdiff.mp hxA').2
  have hyA : y ∈ A := (Finset.mem_sdiff.mp hyA').1
  have hyB₀ : y ∉ B₀ := (Finset.mem_sdiff.mp hyA').2
  have hx_not : x ∉ insert y B₀ := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hxy, hxB₀⟩
  refine ⟨insert x (insert y B₀), ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hzB₀
    · exact hxA
    · exact hyA
    · exact hB₀_sub hzB₀
  · rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hyB₀, hB₀_card]
    omega
  · rw [Finset.sum_insert hx_not, Finset.sum_insert hyB₀]
    calc x + (y + ∑ b ∈ B₀, b) = (x + y) + ∑ b ∈ B₀, b := by abel
      _ = t' + ∑ b ∈ B₀, b := by rw [hsum_xy]
      _ = t := sub_add_cancel t _

/-- **Full-Range Non-Split Nodal Cubic Obstruction (`|G[2]| ≤ 2`)**:
    In any finite abelian group `G` with `|G[2]| ≤ 2` and `|G| ≥ 5` (in particular, the smooth
    point group `μ_{q+1}` of a non-split nodal cubic over `𝔽_q` for `q ≥ 4`), for **every**
    `2 ≤ d ≤ |G| - 2` and **every** `t ∈ G`, there exists a `d`-element subset `B ⊆ G` summing
    to `t`. This eliminates `[q + 1, d]_q` MDS codes on the full smooth locus across the entire
    nontrivial dimension range `2 ≤ d ≤ q - 1`. -/
theorem full_group_subset_sum_of_twoTorsion_le_two {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G]
    (h2tor : (Finset.univ.filter fun z : G => z + z = 0).card ≤ 2)
    (hG5 : 5 ≤ Fintype.card G) (d : ℕ) (hd_lo : 2 ≤ d) (hd_hi : d ≤ Fintype.card G - 2)
    (t : G) :
    ∃ B : Finset G, B.card = d ∧ (∑ b ∈ B, b) = t := by
  by_cases hhalf : 2 * d ≤ Fintype.card G + 1
  · obtain ⟨B, _, hB_card, hB_sum⟩ :=
      abelian_group_2torsion_subset_sum_general 2 h2tor Finset.univ d hd_lo
        (by rw [Finset.card_univ]; omega)
        (by rw [Finset.card_univ]; omega) t
    exact ⟨B, hB_card, hB_sum⟩
  · let d' : ℕ := Fintype.card G - d
    let S_all : G := ∑ g : G, g
    obtain ⟨B', _, hB'_card, hB'_sum⟩ :=
      abelian_group_2torsion_subset_sum_general 2 h2tor Finset.univ d' (by omega)
        (by rw [Finset.card_univ]; omega)
        (by rw [Finset.card_univ]; omega) (S_all - t)
    refine ⟨Finset.univ \ B', ?_, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
        hB'_card]
      omega
    · have hsum_split : (∑ b ∈ Finset.univ \ B', b) + (∑ b ∈ B', b) = S_all := by
        simp [S_all]
      rw [hB'_sum] at hsum_split
      have : (∑ b ∈ Finset.univ \ B', b) = S_all - (S_all - t) := eq_sub_of_add_eq hsum_split
      rw [this]
      abel

/-! ### Part 2: Automatic `PGL_2(K)` Alignment & Unaligned Two-Shortening GRS Gluing -/

/-- **Automatic `PGL_2(K)` Alignment on GRS Intersection**:
    If two `(m + 1)`-dimensional GRS spaces (`m ≥ 2`) with nowhere-zero scalings `U', W'` and
    injective evaluation maps `α, β` agree on a finite set `S` of size `|S| ≥ 2 * m + 1`, then
    there exist `a, b, c, d ∈ K` with `a * d - b * c ≠ 0` such that for all `r ∈ S`:
    `c * β r + d ≠ 0` and `α r = (a * β r + b) / (c * β r + d)`. -/
theorem grs_intersection_pgl2_alignment {K ι : Type*} [Field K] [DecidableEq K]
    (S : Finset ι) (m : ℕ) (hm : 2 ≤ m) (hS : 2 * m + 1 ≤ S.card)
    (U' α W' β : ι → K)
    (hU' : ∀ r ∈ S, U' r ≠ 0) (hW' : ∀ r ∈ S, W' r ≠ 0)
    (hα_inj : Set.InjOn α (S : Set ι)) (hβ_inj : Set.InjOn β (S : Set ι))
    (hrep : ∀ j : ℕ, j ≤ m →
      ∃ f : Polynomial K, (f = 0 ∨ f.natDegree ≤ m) ∧
        ∀ r ∈ S, U' r * (α r) ^ j = W' r * f.eval (β r)) :
    ∃ a b c d : K, a * d - b * c ≠ 0 ∧
      (∀ r ∈ S, c * β r + d ≠ 0 ∧ α r = (a * β r + b) / (c * β r + d)) := by
  classical
  choose f hf_deg hf_eq using hrep
  let f₀ : Polynomial K := f 0 (Nat.zero_le m)
  let f₁ : Polynomial K := f 1 (by omega)
  let fm : Polynomial K := f m le_rfl
  have hf₀_deg : f₀.natDegree ≤ m := by
    rcases hf_deg 0 (Nat.zero_le m) with h0 | hle
    · simp [f₀, h0]
    · exact hle
  have hf₁_deg : f₁.natDegree ≤ m := by
    rcases hf_deg 1 (by omega) with h0 | hle
    · simp [f₁, h0]
    · exact hle
  have hfm_deg : fm.natDegree ≤ m := by
    rcases hf_deg m le_rfl with h0 | hle
    · simp [fm, h0]
    · exact hle

  have hf₀_ev_ne : ∀ r ∈ S, f₀.eval (β r) ≠ 0 := by
    intro r hr h0
    have h := hf_eq 0 (Nat.zero_le m) r hr
    simp only [pow_zero, mul_one] at h
    rw [show f 0 (Nat.zero_le m) = f₀ from rfl, h0, mul_zero] at h
    exact hU' r hr h
  have hf₀_ne : f₀ ≠ 0 := by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    intro h0
    exact hf₀_ev_ne r hr (by simp [h0])

  have hfm_ne : fm ≠ 0 := by
    have hcard2 : 1 < S.card := by omega
    obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp hcard2
    have hα_ne : α r₁ ≠ 0 ∨ α r₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hr12 (hα_inj hr₁ hr₂ (hboth.1.trans hboth.2.symm))
    intro h0
    rcases hα_ne with hne | hne
    · have h := hf_eq m le_rfl r₁ hr₁
      rw [show f m le_rfl = fm from rfl, h0, Polynomial.eval_zero, mul_zero] at h
      exact mul_ne_zero (hU' r₁ hr₁) (pow_ne_zero m hne) h
    · have h := hf_eq m le_rfl r₂ hr₂
      rw [show f m le_rfl = fm from rfl, h0, Polynomial.eval_zero, mul_zero] at h
      exact mul_ne_zero (hU' r₂ hr₂) (pow_ne_zero m hne) h

  have hrec : ∀ (j : ℕ) (hj : j + 1 ≤ m),
      f₀ * f (j + 1) hj = f₁ * f j (by omega) := by
    intro j hj
    have hdiff_ev : ∀ r ∈ S, (f₀ * f (j + 1) hj - f₁ * f j (by omega)).eval (β r) = 0 := by
      intro r hr
      have h0 := hf_eq 0 (Nat.zero_le m) r hr
      have h1 := hf_eq 1 (by omega) r hr
      have hj0 := hf_eq j (by omega) r hr
      have hj1 := hf_eq (j + 1) hj r hr
      simp only [pow_zero, mul_one, pow_one] at h0 h1
      have hW2 : W' r * W' r ≠ 0 := mul_ne_zero (hW' r hr) (hW' r hr)
      have hmul : (W' r * W' r) * (f₀.eval (β r) * (f (j + 1) hj).eval (β r) -
          f₁.eval (β r) * (f j (by omega)).eval (β r)) = 0 := by
        calc (W' r * W' r) * (f₀.eval (β r) * (f (j + 1) hj).eval (β r) -
              f₁.eval (β r) * (f j (by omega)).eval (β r))
            = (W' r * f₀.eval (β r)) * (W' r * (f (j + 1) hj).eval (β r)) -
              (W' r * f₁.eval (β r)) * (W' r * (f j (by omega)).eval (β r)) := by ring
          _ = U' r * (U' r * (α r) ^ (j + 1)) - (U' r * α r) * (U' r * (α r) ^ j) := by
              rw [← h0, ← h1, ← hj0, ← hj1]
          _ = 0 := by rw [pow_succ]; ring
      have heq := (mul_eq_zero.mp hmul).resolve_left hW2
      simpa [Polynomial.eval_sub, Polynomial.eval_mul] using heq
    have hdiff_deg : (f₀ * f (j + 1) hj - f₁ * f j (by omega)).natDegree < S.card := by
      have hd1 : (f (j + 1) hj).natDegree ≤ m := by
        rcases hf_deg (j + 1) hj with h0 | hle; simp [h0]; exact hle
      have hd0 : (f j (by omega)).natDegree ≤ m := by
        rcases hf_deg j (by omega) with h0 | hle; simp [h0]; exact hle
      have hmul1 : (f₀ * f (j + 1) hj).natDegree ≤ 2 * m := by
        calc (f₀ * f (j + 1) hj).natDegree
            ≤ f₀.natDegree + (f (j + 1) hj).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 2 * m := by omega
      have hmul2 : (f₁ * f j (by omega)).natDegree ≤ 2 * m := by
        calc (f₁ * f j (by omega)).natDegree
            ≤ f₁.natDegree + (f j (by omega)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 2 * m := by omega
      calc (f₀ * f (j + 1) hj - f₁ * f j (by omega)).natDegree
          ≤ max (f₀ * f (j + 1) hj).natDegree (f₁ * f j (by omega)).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 2 * m := max_le hmul1 hmul2
        _ < S.card := by omega
    exact sub_eq_zero.mp (poly_eq_zero_of_eval_zero_on_finset S β hβ_inj _ hdiff_deg hdiff_ev)

  have hpow_eq : ∀ (j : ℕ) (hj : j ≤ m), f₀ ^ j * f j hj = f₁ ^ j * f₀ := by
    intro j
    induction j with
    | zero => intro _; simp [f₀]
    | succ j ih =>
      intro hj
      have hj_le : j ≤ m := by omega
      have hstep := hrec j hj
      calc f₀ ^ (j + 1) * f (j + 1) hj
          = f₀ ^ j * (f₀ * f (j + 1) hj) := by rw [pow_succ]; ring
        _ = f₀ ^ j * (f₁ * f j hj_le) := by rw [hstep]
        _ = f₁ * (f₀ ^ j * f j hj_le) := by ring
        _ = f₁ * (f₁ ^ j * f₀) := by rw [ih hj_le]
        _ = f₁ ^ (j + 1) * f₀ := by rw [pow_succ]; ring

  have hpow_m : f₀ ^ m * fm = f₁ ^ m * f₀ := hpow_eq m le_rfl

  let g : Polynomial K := EuclideanDomain.gcd f₀ f₁
  have hg_dvd0 : g ∣ f₀ := EuclideanDomain.gcd_dvd_left f₀ f₁
  have hg_dvd1 : g ∣ f₁ := EuclideanDomain.gcd_dvd_right f₀ f₁
  rcases hg_dvd0 with ⟨p, hp⟩
  rcases hg_dvd1 with ⟨q, hq⟩
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hp; exact hf₀_ne hp
  have hcop : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA f₀ f₁, EuclideanDomain.gcdB f₀ f₁, ?_⟩
    have hbez : g = f₀ * EuclideanDomain.gcdA f₀ f₁ + f₁ * EuclideanDomain.gcdB f₀ f₁ :=
      EuclideanDomain.gcd_eq_gcd_ab f₀ f₁
    have hmul : g * (EuclideanDomain.gcdA f₀ f₁ * p + EuclideanDomain.gcdB f₀ f₁ * q) = g * 1 := by
      calc g * (EuclideanDomain.gcdA f₀ f₁ * p + EuclideanDomain.gcdB f₀ f₁ * q)
          = (g * p) * EuclideanDomain.gcdA f₀ f₁ + (g * q) * EuclideanDomain.gcdB f₀ f₁ := by ring
        _ = f₀ * EuclideanDomain.gcdA f₀ f₁ + f₁ * EuclideanDomain.gcdB f₀ f₁ := by rw [← hp, ← hq]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul

  have hpq_pow : p ^ m * fm = q ^ m * f₀ := by
    have hgm_ne : g ^ m ≠ 0 := pow_ne_zero m hg_ne
    apply mul_left_cancel₀ hgm_ne
    calc g ^ m * (p ^ m * fm) = (g * p) ^ m * fm := by rw [mul_pow, mul_assoc]
      _ = f₀ ^ m * fm := by rw [← hp]
      _ = f₁ ^ m * f₀ := hpow_m
      _ = (g * q) ^ m * f₀ := by rw [hq]
      _ = g ^ m * (q ^ m * f₀) := by rw [mul_pow, mul_assoc]

  have hcop_pow : IsCoprime (p ^ m) (q ^ m) := (hcop.pow_left).pow_right
  have hp_dvd : p ^ m ∣ f₀ :=
    hcop_pow.dvd_of_dvd_mul_left ⟨fm, by rw [hpq_pow]⟩
  have hq_dvd : q ^ m ∣ fm :=
    hcop_pow.symm.dvd_of_dvd_mul_left ⟨f₀, by rw [← hpq_pow]⟩

  have hp_deg1 : p.natDegree ≤ 1 := by
    have hle : (p ^ m).natDegree ≤ f₀.natDegree := Polynomial.natDegree_le_of_dvd hp_dvd hf₀_ne
    rw [Polynomial.natDegree_pow] at hle
    nlinarith
  have hq_deg1 : q.natDegree ≤ 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hle : (q ^ m).natDegree ≤ fm.natDegree := Polynomial.natDegree_le_of_dvd hq_dvd hfm_ne
      rw [Polynomial.natDegree_pow] at hle
      nlinarith

  let a : K := q.coeff 1
  let b : K := q.coeff 0
  let c : K := p.coeff 1
  let d : K := p.coeff 0
  have hp_eval : ∀ x : K, p.eval x = c * x + d := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (show p.natDegree < 2 by omega)]
    simp [Finset.sum_range_succ, c, d, add_comm, mul_comm]
  have hq_eval : ∀ x : K, q.eval x = a * x + b := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (show q.natDegree < 2 by omega)]
    simp [Finset.sum_range_succ, a, b, add_comm, mul_comm]

  have hmob : ∀ r ∈ S, c * β r + d ≠ 0 ∧ α r = (a * β r + b) / (c * β r + d) := by
    intro r hr
    have hf0_ne_r : f₀.eval (β r) ≠ 0 := hf₀_ev_ne r hr
    have hgp : g.eval (β r) * p.eval (β r) = f₀.eval (β r) := by
      rw [hp, Polynomial.eval_mul]
    have hg_r_ne : g.eval (β r) ≠ 0 := fun h0 => hf0_ne_r (by rw [← hgp, h0, zero_mul])
    have hp_r_ne : p.eval (β r) ≠ 0 := fun h0 => hf0_ne_r (by rw [← hgp, h0, mul_zero])
    have hcd_ne : c * β r + d ≠ 0 := by rwa [← hp_eval (β r)]
    refine ⟨hcd_ne, ?_⟩
    have h0 := hf_eq 0 (Nat.zero_le m) r hr
    have h1 := hf_eq 1 (by omega) r hr
    simp only [pow_zero, mul_one, pow_one] at h0 h1
    have hW_eq : W' r * (f₁.eval (β r) - α r * f₀.eval (β r)) = 0 := by
      calc W' r * (f₁.eval (β r) - α r * f₀.eval (β r))
          = W' r * f₁.eval (β r) - α r * (W' r * f₀.eval (β r)) := by ring
        _ = U' r * α r - α r * U' r := by rw [← h0, ← h1]
        _ = 0 := by ring
    have hf1_eq : f₁.eval (β r) = α r * f₀.eval (β r) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hW_eq).resolve_left (hW' r hr))
    have hq_eq : g.eval (β r) * q.eval (β r) = g.eval (β r) * (α r * p.eval (β r)) := by
      calc g.eval (β r) * q.eval (β r) = f₁.eval (β r) := by rw [hq, Polynomial.eval_mul]
        _ = α r * f₀.eval (β r) := hf1_eq
        _ = α r * (g.eval (β r) * p.eval (β r)) := by rw [hgp]
        _ = g.eval (β r) * (α r * p.eval (β r)) := by ring
    have hαp : q.eval (β r) = α r * p.eval (β r) := mul_left_cancel₀ hg_r_ne hq_eq
    rw [hq_eval (β r), hp_eval (β r)] at hαp
    exact (eq_div_iff hcd_ne).mpr hαp.symm

  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    obtain ⟨hd1, hα1⟩ := hmob r₁ hr₁
    obtain ⟨hd2, hα2⟩ := hmob r₂ hr₂
    have hα_eq : α r₁ = α r₂ := by
      rw [hα1, hα2, div_eq_div_iff hd1 hd2]
      have : (a * β r₁ + b) * (c * β r₂ + d) - (a * β r₂ + b) * (c * β r₁ + d) =
          (a * d - b * c) * (β r₁ - β r₂) := by ring
      rw [h0, zero_mul] at this
      exact sub_eq_zero.mp this
    exact hr12 (hα_inj hr₁ hr₂ hα_eq)

  exact ⟨a, b, c, d, hdet, hmob⟩

/-- **Möbius Invariance of `grsSpace`**:
    If `a * d - b * c ≠ 0` and `c * β r + d ≠ 0` for every `r` where `W r ≠ 0`, then transforming
    `β r ↦ (a * β r + b) / (c * β r + d)` and `W r ↦ W r * (c * β r + d) ^ (dim - 1)` leaves
    `grsSpace dim W β` strictly unchanged. -/
theorem grsSpace_mobius_equiv {K ι : Type*} [Field K]
    (dim : ℕ) (hdim : 1 ≤ dim) (W β : ι → K) (a b c d : K)
    (hdet : a * d - b * c ≠ 0)
    (hden : ∀ r, W r ≠ 0 → c * β r + d ≠ 0) :
    let β' : ι → K := fun r => (a * β r + b) / (c * β r + d)
    let W' : ι → K := fun r => W r * (c * β r + d) ^ (dim - 1)
    grsSpace dim W β = grsSpace dim W' β' := by
  intro β' W'
  ext v
  rw [mem_grsSpace_iff, mem_grsSpace_iff]
  constructor
  · rintro ⟨f, hf_deg, hvf⟩
    rcases hf_deg with rfl | hfd
    · refine ⟨0, Or.inl rfl, fun r => by simp [hvf r]⟩
    · let Δ : K := a * d - b * c
      let L1 : Polynomial K := Polynomial.C d * Polynomial.X - Polynomial.C b
      let L2 : Polynomial K := Polynomial.C (-c) * Polynomial.X + Polynomial.C a
      let g : Polynomial K :=
        Polynomial.C (Δ ^ (dim - 1))⁻¹ *
          ∑ t ∈ Finset.range dim, Polynomial.C (f.coeff t) * L1 ^ t * L2 ^ (dim - 1 - t)
      have hL1_deg : L1.natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hL2_deg : L2.natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hg_deg : g = 0 ∨ g.natDegree < dim := by
        by_cases hg0 : g = 0
        · exact Or.inl hg0
        · right
          have hsum_le : (∑ t ∈ Finset.range dim,
              Polynomial.C (f.coeff t) * L1 ^ t * L2 ^ (dim - 1 - t)).natDegree ≤ dim - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
            have ht_lt : t < dim := Finset.mem_range.mp ht
            calc (Polynomial.C (f.coeff t) * L1 ^ t * L2 ^ (dim - 1 - t)).natDegree
                ≤ (Polynomial.C (f.coeff t) * L1 ^ t).natDegree +
                    (L2 ^ (dim - 1 - t)).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (L1 ^ t).natDegree + (L2 ^ (dim - 1 - t)).natDegree :=
                  Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
              _ ≤ t * L1.natDegree + (dim - 1 - t) * L2.natDegree :=
                  Nat.add_le_add (Polynomial.natDegree_pow_le) (Polynomial.natDegree_pow_le)
              _ ≤ t * 1 + (dim - 1 - t) * 1 :=
                  Nat.add_le_add (Nat.mul_le_mul_left _ hL1_deg) (Nat.mul_le_mul_left _ hL2_deg)
              _ = dim - 1 := by omega
          have hle : g.natDegree ≤ dim - 1 :=
            le_trans (Polynomial.natDegree_C_mul_le _ _) hsum_le
          omega
      refine ⟨g, hg_deg, fun r => ?_⟩
      rw [hvf r]
      by_cases hWr : W r = 0
      · simp [W', hWr]
      · have hcd : c * β r + d ≠ 0 := hden r hWr
        have hL1_ev : L1.eval (β' r) = Δ * β r / (c * β r + d) := by
          simp only [L1, β', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          rw [mul_div_assoc', div_sub' hcd]
          congr 1
          simp only [Δ]; ring
        have hL2_ev : L2.eval (β' r) = Δ / (c * β r + d) := by
          simp only [L2, β', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          field_simp [hcd]
          simp only [Δ]; ring
        have hgev : g.eval (β' r) = (Δ ^ (dim - 1))⁻¹ *
            ∑ t ∈ Finset.range dim, f.coeff t * (Δ * β r / (c * β r + d)) ^ t *
              (Δ / (c * β r + d)) ^ (dim - 1 - t) := by
          simp only [g, Polynomial.eval_mul, Polynomial.eval_C]
          congr 1
          rw [show Polynomial.eval (β' r) (∑ t ∈ Finset.range dim,
              Polynomial.C (f.coeff t) * L1 ^ t * L2 ^ (dim - 1 - t)) =
              Polynomial.evalRingHom (β' r) (∑ t ∈ Finset.range dim,
              Polynomial.C (f.coeff t) * L1 ^ t * L2 ^ (dim - 1 - t)) from rfl, map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, hL1_ev, hL2_ev]
        rw [hgev, Polynomial.eval_eq_sum_range' hfd]
        simp only [W']
        have hterm : ∀ t ∈ Finset.range dim,
            (c * β r + d) ^ (dim - 1) * ((Δ ^ (dim - 1))⁻¹ *
              (f.coeff t * (Δ * β r / (c * β r + d)) ^ t *
                (Δ / (c * β r + d)) ^ (dim - 1 - t))) = f.coeff t * (β r) ^ t := by
          intro t ht
          have ht_lt : t < dim := Finset.mem_range.mp ht
          have hexp : t + (dim - 1 - t) = dim - 1 := by omega
          rw [div_pow, div_pow, mul_pow]
          have hden_pow : (c * β r + d) ^ t * (c * β r + d) ^ (dim - 1 - t) =
              (c * β r + d) ^ (dim - 1) := by rw [← pow_add, hexp]
          have hΔ_pow : Δ ^ t * Δ ^ (dim - 1 - t) = Δ ^ (dim - 1) := by rw [← pow_add, hexp]
          have hΔ_ne : Δ ≠ 0 := hdet
          have hΔ_pow_ne : Δ ^ (dim - 1) ≠ 0 := pow_ne_zero _ hΔ_ne
          have hcd_pow_ne : (c * β r + d) ^ (dim - 1) ≠ 0 := pow_ne_zero _ hcd
          field_simp [hcd, hΔ_ne, hΔ_pow_ne, hcd_pow_ne]
          rw [← hΔ_pow, ← hden_pow]
          ring
        calc W r * ∑ t ∈ Finset.range dim, f.coeff t * β r ^ t
            = W r * ∑ t ∈ Finset.range dim,
                (c * β r + d) ^ (dim - 1) * ((Δ ^ (dim - 1))⁻¹ *
                  (f.coeff t * (Δ * β r / (c * β r + d)) ^ t *
                    (Δ / (c * β r + d)) ^ (dim - 1 - t))) := by
              congr 1; exact Finset.sum_congr rfl fun t ht => (hterm t ht).symm
          _ = W r * (c * β r + d) ^ (dim - 1) * ((Δ ^ (dim - 1))⁻¹ *
                ∑ t ∈ Finset.range dim, f.coeff t * (Δ * β r / (c * β r + d)) ^ t *
                  (Δ / (c * β r + d)) ^ (dim - 1 - t)) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  · rintro ⟨g, hg_deg, hvg⟩
    rcases hg_deg with rfl | hgd
    · refine ⟨0, Or.inl rfl, fun r => by simp [hvg r]⟩
    · let M1 : Polynomial K := Polynomial.C a * Polynomial.X + Polynomial.C b
      let M2 : Polynomial K := Polynomial.C c * Polynomial.X + Polynomial.C d
      let f : Polynomial K :=
        ∑ t ∈ Finset.range dim, Polynomial.C (g.coeff t) * M1 ^ t * M2 ^ (dim - 1 - t)
      have hM1_deg : M1.natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hM2_deg : M2.natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hf_deg : f = 0 ∨ f.natDegree < dim := by
        by_cases hf0 : f = 0
        · exact Or.inl hf0
        · right
          have hsum_le : f.natDegree ≤ dim - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
            have ht_lt : t < dim := Finset.mem_range.mp ht
            calc (Polynomial.C (g.coeff t) * M1 ^ t * M2 ^ (dim - 1 - t)).natDegree
                ≤ (Polynomial.C (g.coeff t) * M1 ^ t).natDegree +
                    (M2 ^ (dim - 1 - t)).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (M1 ^ t).natDegree + (M2 ^ (dim - 1 - t)).natDegree :=
                  Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
              _ ≤ t * M1.natDegree + (dim - 1 - t) * M2.natDegree :=
                  Nat.add_le_add (Polynomial.natDegree_pow_le) (Polynomial.natDegree_pow_le)
              _ ≤ t * 1 + (dim - 1 - t) * 1 :=
                  Nat.add_le_add (Nat.mul_le_mul_left _ hM1_deg) (Nat.mul_le_mul_left _ hM2_deg)
              _ = dim - 1 := by omega
          omega
      refine ⟨f, hf_deg, fun r => ?_⟩
      rw [hvg r]
      by_cases hWr : W r = 0
      · simp [W', hWr]
      · have hcd : c * β r + d ≠ 0 := hden r hWr
        have hfev : f.eval (β r) = ∑ t ∈ Finset.range dim,
            g.coeff t * (a * β r + b) ^ t * (c * β r + d) ^ (dim - 1 - t) := by
          rw [show f.eval (β r) = Polynomial.evalRingHom (β r) f from rfl, map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [M1, M2, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
        rw [hfev, Polynomial.eval_eq_sum_range' hgd]
        simp only [W', β']
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_lt : t < dim := Finset.mem_range.mp ht
        have hexp : t + (dim - 1 - t) = dim - 1 := by omega
        rw [div_pow]
        have hpow : (c * β r + d) ^ (dim - 1) =
            (c * β r + d) ^ t * (c * β r + d) ^ (dim - 1 - t) := by rw [← pow_add, hexp]
        have hcd_t_ne : (c * β r + d) ^ t ≠ 0 := pow_ne_zero _ hcd
        rw [hpow]
        field_simp [hcd_t_ne]

/-- **Extended GRS Space with Infinity at Coordinate `i`**:
    A `k`-dimensional GRS code on `ι` where `i` is the point at infinity `∞ ∈ ℙ¹(K)`:
    spanned by `m ↦ (r ↦ if r = i then (if m = k - 1 then u i else 0) else u r * (α r)^m)`. -/
def extendedGrsSpace {K ι : Type*} [Field K] [DecidableEq ι]
    (k : ℕ) (u α : ι → K) (i : ι) : Submodule K (ι → K) :=
  Submodule.span K (Set.range fun m : Fin k => fun r =>
    if r = i then (if m.1 = k - 1 then u i else 0) else u r * (α r) ^ m.1)

/-- Polynomial membership criterion for `extendedGrsSpace k u α i`. -/
lemma mem_extendedGrsSpace_of_poly {K ι : Type*} [Field K] [DecidableEq ι]
    (k : ℕ) (hk : 1 ≤ k) (u α : ι → K) (i : ι) (v : ι → K)
    (f : Polynomial K) (hf : f = 0 ∨ f.natDegree < k)
    (hv_ne : ∀ r, r ≠ i → v r = u r * f.eval (α r))
    (hv_i : v i = u i * f.coeff (k - 1)) :
    v ∈ extendedGrsSpace k u α i := by
  have hsum : v = ∑ m : Fin k, f.coeff m.1 • (fun r =>
      if r = i then (if m.1 = k - 1 then u i else 0) else u r * (α r) ^ m.1) := by
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hri : r = i
    · subst hri
      simp only [↓reduceIte]
      rw [hv_i]
      let mtop : Fin k := ⟨k - 1, by omega⟩
      rw [Finset.sum_eq_single mtop]
      · simp [mtop, mul_comm]
      · intro m _ hm
        have hne : m.1 ≠ k - 1 := fun h => hm (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ mtop) h
    · simp only [hri, ↓reduceIte]
      rw [hv_ne r hri]
      rcases hf with rfl | hfd
      · simp
      · rw [Polynomial.eval_eq_sum_range' hfd, Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun j => f.coeff j * (u r * (α r) ^ j)) k]
        refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨m, rfl⟩

/-- **Unaligned Two-Shortening GRS Gluing Theorem (Arbitrary Field `K`)**:
    Over any field `K`, let `C ≤ (ι → K)` be a `k`-dimensional code (`k ≥ 5`, `|ι| ≥ 2 * k - 3`)
    with minimum Hamming weight `≥ 3`. Suppose `i ≠ j ∈ ι` and the two 1-point shortenings
    `C_i = {v ∈ C | v i = 0}` and `C_j = {v ∈ C | v j = 0}` are **arbitrary** `(k - 1)`-dim GRS
    codes (with **no** pre-alignment hypothesis between `α` and `β`). Then `C` is a global GRS
    code on all of `ι`:
    - either an **affine GRS code** `C = grsSpace k u_ext α_ext` with injective `α_ext : ι ↪ K`,
    - or an **extended GRS code** `C = extendedGrsSpace k u_ext α i` with `i` at `∞ ∈ ℙ¹(K)`. -/
theorem two_shortening_grs_gluing_unaligned {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 5 ≤ k)
    (hn : 2 * k - 3 ≤ Fintype.card ι)
    (hC_dim : Module.finrank K C = k)
    (hd3 : ∀ v ∈ C, v ≠ 0 → 3 ≤ (Finset.univ.filter fun a : ι => v a ≠ 0).card)
    (i j : ι) (hij : i ≠ j)
    (U α : ι → K)
    (hUi : U i = 0) (hUnz : ∀ r, r ≠ i → U r ≠ 0)
    (hα_inj : Set.InjOn α {r : ι | r ≠ i})
    (hCi_eq : {v ∈ C | v i = 0} = (grsSpace (k - 1) U α : Set (ι → K)))
    (W β : ι → K)
    (hWj : W j = 0) (hWnz : ∀ r, r ≠ j → W r ≠ 0)
    (hβ_inj : Set.InjOn β {r : ι | r ≠ j})
    (hCj_eq : {v ∈ C | v j = 0} = (grsSpace (k - 1) W β : Set (ι → K))) :
    (∃ (α_ext u_ext : ι → K), Function.Injective α_ext ∧ (∀ r, u_ext r ≠ 0) ∧
        C = grsSpace k u_ext α_ext) ∨
    (∃ u_ext : ι → K, (∀ r, u_ext r ≠ 0) ∧ C = extendedGrsSpace k u_ext α i) := by
  let S : Finset ι := (Finset.univ.erase i).erase j
  have hS_mem : ∀ r, r ∈ S ↔ r ≠ i ∧ r ≠ j := by
    intro r; simp [S, and_comm]
  have hS_card : S.card = Fintype.card ι - 2 := by
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  have hS_ge : 2 * (k - 3) + 1 ≤ S.card := by omega
  have hα_S : Set.InjOn α (S : Set ι) := fun a ha b hb hab =>
    hα_inj (hS_mem a |>.mp ha).1 (hS_mem b |>.mp hb).1 hab
  have hβ_S : Set.InjOn β (S : Set ι) := fun a ha b hb hab =>
    hβ_inj (hS_mem a |>.mp ha).2 (hS_mem b |>.mp hb).2 hab

  have mem_Ci : ∀ v, (v ∈ C ∧ v i = 0) ↔ v ∈ grsSpace (k - 1) U α := by
    intro v; simpa using Set.ext_iff.mp hCi_eq v
  have mem_Cj : ∀ v, (v ∈ C ∧ v j = 0) ↔ v ∈ grsSpace (k - 1) W β := by
    intro v; simpa using Set.ext_iff.mp hCj_eq v

  let U' : ι → K := fun r => U r * (α r - α j)
  let W' : ι → K := fun r => W r * (β r - β i)
  have hU'_nz : ∀ r ∈ S, U' r ≠ 0 := by
    intro r hr
    obtain ⟨hri, hrj⟩ := (hS_mem r).mp hr
    exact mul_ne_zero (hUnz r hri) (sub_ne_zero.mpr fun h => hrj (hα_inj hri hij.symm h))
  have hW'_nz : ∀ r ∈ S, W' r ≠ 0 := by
    intro r hr
    obtain ⟨hri, hrj⟩ := (hS_mem r).mp hr
    exact mul_ne_zero (hWnz r hrj) (sub_ne_zero.mpr fun h => hri (hβ_inj hrj hij h))

  have hrep : ∀ t : ℕ, t ≤ k - 3 →
      ∃ f : Polynomial K, (f = 0 ∨ f.natDegree ≤ k - 3) ∧
        ∀ r ∈ S, U' r * (α r) ^ t = W' r * f.eval (β r) := by
    intro t ht
    let v : ι → K := fun r => U r * ((α r - α j) * (α r) ^ t)
    have hv_Ci : v ∈ grsSpace (k - 1) U α := by
      rw [mem_grsSpace_iff]
      refine ⟨(Polynomial.X - Polynomial.C (α j)) * Polynomial.X ^ t, Or.inr ?_, fun r => by simp [v]⟩
      calc ((Polynomial.X - Polynomial.C (α j)) * Polynomial.X ^ t).natDegree
          ≤ (Polynomial.X - Polynomial.C (α j)).natDegree + (Polynomial.X ^ t).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 1 + t := by rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]
        _ < k - 1 := by omega
    have hv_Cj : v ∈ grsSpace (k - 1) W β :=
      (mem_Cj v).mp ⟨((mem_Ci v).mpr hv_Ci).1, by simp [v]⟩
    obtain ⟨g, hg_deg, hvg⟩ := (mem_grsSpace_iff (k - 1) W β v).mp hv_Cj
    have hg_root : g.eval (β i) = 0 := by
      have hvi : v i = 0 := by simp [v, hUi]
      have h := hvg i
      rw [hvi] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (hWnz i hij)
    rcases Polynomial.dvd_iff_isRoot.mpr hg_root with ⟨f, hf_eq⟩
    refine ⟨f, ?_, fun r hr => ?_⟩
    · by_cases hf0 : f = 0
      · exact Or.inl hf0
      · right
        have hg_ne : g ≠ 0 := by
          rw [hf_eq]; exact mul_ne_zero (Polynomial.X_sub_C_ne_zero (β i)) hf0
        have hg_lt : g.natDegree < k - 1 := by
          rcases hg_deg with h0 | hlt
          · exact absurd h0 hg_ne
          · exact hlt
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (β i)) hf0
        rw [← hf_eq, Polynomial.natDegree_X_sub_C] at hmul
        omega
    · have h := hvg r
      rw [hf_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      calc U' r * (α r) ^ t = v r := by simp [U', v]; ring
        _ = W r * ((β r - β i) * f.eval (β r)) := h
        _ = W' r * f.eval (β r) := by simp [W']; ring

  obtain ⟨a, b, c, d, hdet, hmob⟩ :=
    grs_intersection_pgl2_alignment S (k - 3) (by omega) hS_ge U' α W' β hU'_nz hW'_nz hα_S hβ_S hrep

  by_cases hpole : c * β i + d ≠ 0
  · -- Case 1 (Non-pole): apply Möbius invariance + aligned gluing
    left
    have hden_all : ∀ r, W r ≠ 0 → c * β r + d ≠ 0 := by
      intro r hWr
      have hrj : r ≠ j := fun h => hWr (h ▸ hWj)
      by_cases hri : r = i
      · rwa [hri]
      · exact (hmob r ((hS_mem r).mpr ⟨hri, hrj⟩)).1
    let β' : ι → K := fun r => (a * β r + b) / (c * β r + d)
    let W_mob : ι → K := fun r => W r * (c * β r + d) ^ (k - 1 - 1)
    have hgrs_eq : grsSpace (k - 1) W β = grsSpace (k - 1) W_mob β' :=
      grsSpace_mobius_equiv (k - 1) (by omega) W β a b c d hdet hden_all
    have hCj_eq' : {v ∈ C | v j = 0} = (grsSpace (k - 1) W_mob β' : Set (ι → K)) := by
      rw [hCj_eq, hgrs_eq]
    have hW_mob_j : W_mob j = 0 := by simp [W_mob, hWj]
    have hW_mob_nz : ∀ r, r ≠ j → W_mob r ≠ 0 := by
      intro r hrj
      exact mul_ne_zero (hWnz r hrj) (pow_ne_zero _ (hden_all r (hWnz r hrj)))
    have hβ'_inj : Set.InjOn β' {r : ι | r ≠ j} := by
      intro r₁ hr₁ r₂ hr₂ hEq
      have hd1 : c * β r₁ + d ≠ 0 := hden_all r₁ (hWnz r₁ hr₁)
      have hd2 : c * β r₂ + d ≠ 0 := hden_all r₂ (hWnz r₂ hr₂)
      have hcross := (div_eq_div_iff hd1 hd2).mp hEq
      have hsub : (a * d - b * c) * (β r₁ - β r₂) = 0 := by
        calc (a * d - b * c) * (β r₁ - β r₂)
            = (a * β r₁ + b) * (c * β r₂ + d) - (a * β r₂ + b) * (c * β r₁ + d) := by ring
          _ = 0 := sub_eq_zero.mpr hcross
      exact hβ_inj hr₁ hr₂ (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hdet))
    have halign' : ∀ r, r ≠ i → r ≠ j → β' r = α r := by
      intro r hri hrj
      exact (hmob r ((hS_mem r).mpr ⟨hri, hrj⟩)).2.symm
    obtain ⟨_, hα_ext_inj, u_ext, hu_ext_nz, hC_eq⟩ :=
      two_shortening_grs_gluing_aligned C k (by omega) (by omega) hC_dim hd3 i j hij
        U α hUi hUnz hα_inj hCi_eq W_mob β' hW_mob_j hW_mob_nz hβ'_inj hCj_eq' halign'
    exact ⟨Function.update α i (β' i), u_ext, hα_ext_inj, hu_ext_nz, hC_eq⟩
  · -- Case 2 (Pole at `i`): `c * β i + d = 0`, so `i` sits at `∞ ∈ ℙ¹(K)` -> `extendedGrsSpace`!
    right
    push Not at hpole
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_mul, zero_add] at hpole
      exact hdet (by simp [hc0, hpole])
    have hab_i_ne : a * β i + b ≠ 0 := by
      intro h0
      have h1 : a * (c * β i + d) - c * (a * β i + b) = a * d - b * c := by ring
      rw [hpole, h0] at h1
      exact hdet (by simpa using h1.symm)
    have hcd_eq : ∀ r, c * β r + d = c * (β r - β i) := by
      intro r
      have : c * β r + d - c * (β r - β i) = c * β i + d := by ring
      rw [hpole] at this
      exact sub_eq_zero.mp this

    -- Extract `f₀` and `fm` from `hrep` (already divided by `X - β i`, so degree `≤ m = k - 3`!)
    let m : ℕ := k - 3
    obtain ⟨f₀, hf₀_deg, hf₀_eq⟩ := hrep 0 (Nat.zero_le m)
    obtain ⟨fm, hfm_deg, hfm_eq⟩ := hrep m le_rfl
    have hf₀_ne : f₀ ≠ 0 := by
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      intro h0
      have h := hf₀_eq r hr
      simp only [pow_zero, mul_one, h0, Polynomial.eval_zero, mul_zero] at h
      exact hU'_nz r hr h
    have hf₀_le : f₀.natDegree ≤ m := by
      rcases hf₀_deg with h0 | hle; exact absurd h0 hf₀_ne; exact hle
    have hfm_le : fm.natDegree ≤ m := by
      rcases hfm_deg with rfl | hle; simp; exact hle

    let L_num : Polynomial K := Polynomial.C a * Polynomial.X + Polynomial.C b
    let L_den : Polynomial K := Polynomial.C c * Polynomial.X + Polynomial.C d
    have hLnum_deg : L_num.natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
    have hLden_deg : L_den.natDegree = 1 := by
      have h1 : (Polynomial.C c * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_X]
      have h2 : (Polynomial.C d).natDegree < (Polynomial.C c * Polynomial.X).natDegree := by
        rw [h1, Polynomial.natDegree_C]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

    -- Polynomial identity `fm * L_den^m = f₀ * L_num^m` (degree `≤ 2 * m < S.card`)!
    have hpoly_eq : fm * L_den ^ m = f₀ * L_num ^ m := by
      have hev : ∀ r ∈ S, (fm * L_den ^ m - f₀ * L_num ^ m).eval (β r) = 0 := by
        intro r hr
        obtain ⟨hcd_ne, hα_eq⟩ := hmob r hr
        have h0 := hf₀_eq r hr
        have hm' := hfm_eq r hr
        simp only [pow_zero, mul_one] at h0
        have hmul : W' r * (fm.eval (β r) * (c * β r + d) ^ m -
            f₀.eval (β r) * (a * β r + b) ^ m) = 0 := by
          calc W' r * (fm.eval (β r) * (c * β r + d) ^ m - f₀.eval (β r) * (a * β r + b) ^ m)
              = (W' r * fm.eval (β r)) * (c * β r + d) ^ m -
                (W' r * f₀.eval (β r)) * (a * β r + b) ^ m := by ring
            _ = U' r * (α r) ^ m * (c * β r + d) ^ m - U' r * (a * β r + b) ^ m := by
                rw [← hm', ← h0]
            _ = U' r * (((a * β r + b) / (c * β r + d)) ^ m * (c * β r + d) ^ m -
                  (a * β r + b) ^ m) := by rw [hα_eq]; ring
            _ = U' r * ((a * β r + b) ^ m - (a * β r + b) ^ m) := by
                rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hcd_ne)]
            _ = 0 := by ring
        have hres := (mul_eq_zero.mp hmul).resolve_left (hW'_nz r hr)
        simpa [L_den, L_num, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X] using hres
      have hdeg : (fm * L_den ^ m - f₀ * L_num ^ m).natDegree < S.card := by
        have h1 : (fm * L_den ^ m).natDegree ≤ 2 * m := by
          calc (fm * L_den ^ m).natDegree
              ≤ fm.natDegree + (L_den ^ m).natDegree := Polynomial.natDegree_mul_le
            _ ≤ m + m * L_den.natDegree := Nat.add_le_add hfm_le Polynomial.natDegree_pow_le
            _ = 2 * m := by rw [hLden_deg]; ring
        have h2 : (f₀ * L_num ^ m).natDegree ≤ 2 * m := by
          calc (f₀ * L_num ^ m).natDegree
              ≤ f₀.natDegree + (L_num ^ m).natDegree := Polynomial.natDegree_mul_le
            _ ≤ m + m * L_num.natDegree := Nat.add_le_add hf₀_le Polynomial.natDegree_pow_le
            _ ≤ m + m * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left _ hLnum_deg) _
            _ = 2 * m := by ring
        calc (fm * L_den ^ m - f₀ * L_num ^ m).natDegree
            ≤ max (fm * L_den ^ m).natDegree (f₀ * L_num ^ m).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 2 * m := max_le h1 h2
          _ < S.card := by omega
      exact sub_eq_zero.mp (poly_eq_zero_of_eval_zero_on_finset S β hβ_S _ hdeg hev)

    -- `L_den` and `L_num` are coprime since `a * L_den - c * L_num = C (a * d - b * c)`!
    have hcop_L : IsCoprime L_den L_num := by
      refine ⟨Polynomial.C (a * (a * d - b * c)⁻¹), Polynomial.C (-(c * (a * d - b * c)⁻¹)), ?_⟩
      have hlin : Polynomial.C a * L_den + Polynomial.C (-c) * L_num =
          Polynomial.C (a * d - b * c) := by
        simp only [L_den, L_num, map_neg, map_sub, map_mul]
        ring
      calc Polynomial.C (a * (a * d - b * c)⁻¹) * L_den +
            Polynomial.C (-(c * (a * d - b * c)⁻¹)) * L_num
          = Polynomial.C (a * d - b * c)⁻¹ * (Polynomial.C a * L_den + Polynomial.C (-c) * L_num) := by
            simp only [map_neg, map_mul]; ring
        _ = Polynomial.C (a * d - b * c)⁻¹ * Polynomial.C (a * d - b * c) := by rw [hlin]
        _ = Polynomial.C ((a * d - b * c)⁻¹ * (a * d - b * c)) := (map_mul _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ hdet, map_one]
    have hcop_Lm : IsCoprime (L_den ^ m) (L_num ^ m) := (hcop_L.pow_left).pow_right
    have hLden_dvd : L_den ^ m ∣ f₀ :=
      hcop_Lm.dvd_of_dvd_mul_right ⟨fm, by rw [← hpoly_eq, mul_comm]⟩
    rcases hLden_dvd with ⟨q₀, hq₀⟩
    have hq₀_ne : q₀ ≠ 0 := by intro h0; rw [h0, mul_zero] at hq₀; exact hf₀_ne hq₀
    have hLden_ne : L_den ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hLden_deg; omega
    have hq₀_deg : q₀.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul (pow_ne_zero m hLden_ne) hq₀_ne
      rw [← hq₀, Polynomial.natDegree_pow, hLden_deg] at hmul
      omega
    let γ : K := q₀.coeff 0
    have hq₀_eq : q₀ = Polynomial.C γ := Polynomial.eq_C_of_natDegree_eq_zero hq₀_deg
    have hγ_ne : γ ≠ 0 := by intro h0; rw [h0, map_zero] at hq₀_eq; exact hq₀_ne hq₀_eq

    -- Exact scaling relation on `S`: `U r * (α r - α j) = μ * W r * (β r - β i)^(k - 2)`!
    let μ : K := γ * c ^ m
    have hμ_ne : μ ≠ 0 := mul_ne_zero hγ_ne (pow_ne_zero m hc_ne)
    have hscale_pole : ∀ r ∈ S, U r * (α r - α j) = μ * W r * (β r - β i) ^ (k - 2) := by
      intro r hr
      have h0 := hf₀_eq r hr
      simp only [pow_zero, mul_one, U', W'] at h0
      rw [hq₀, hq₀_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at h0
      have hLden_ev : L_den.eval (β r) = c * (β r - β i) := by
        simp only [L_den, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact hcd_eq r
      rw [hLden_ev, mul_pow] at h0
      have hexp : k - 2 = m + 1 := by omega
      rw [h0, hexp, pow_succ]
      simp only [μ]; ring

    -- Define `κ := (a * β i + b) / c ≠ 0` and `u_ext`:
    --   `u_ext r := U r` for `r ≠ i`, `u_ext i := μ * κ ^ (k - 2) * W i`!
    let κ : K := (a * β i + b) / c
    have hκ_ne : κ ≠ 0 := div_ne_zero hab_i_ne hc_ne
    have hα_shift : ∀ r ∈ S, α r - a / c = κ / (β r - β i) := by
      intro r hr
      obtain ⟨hcd_ne, hα_eq⟩ := hmob r hr
      have hbi_ne : β r - β i ≠ 0 := by
        intro h0; exact hcd_ne (by rw [hcd_eq r, h0, mul_zero])
      rw [hα_eq, hcd_eq r]
      simp only [κ]
      field_simp [hc_ne, hbi_ne]
      ring
    let u_ext : ι → K := fun r => if r = i then μ * κ ^ (k - 2) * W i else U r
    have hu_ext_nz : ∀ r, u_ext r ≠ 0 := by
      intro r
      by_cases hri : r = i
      · rw [hri]; simp only [u_ext, ↓reduceIte]
        exact mul_ne_zero (mul_ne_zero hμ_ne (pow_ne_zero _ hκ_ne)) (hWnz i hij)
      · simp only [u_ext, hri, ↓reduceIte]; exact hUnz r hri

    -- Show `C_i ≤ extendedGrsSpace k u_ext α i` and `C_j ≤ extendedGrsSpace k u_ext α i`
    let Ci_sub : Submodule K (ι → K) := grsSpace (k - 1) U α
    let Cj_sub : Submodule K (ι → K) := grsSpace (k - 1) W β
    have hCi_le_C : Ci_sub ≤ C := fun v hv => ((mem_Ci v).mpr hv).1
    have hCj_le_C : Cj_sub ≤ C := fun v hv => ((mem_Cj v).mpr hv).1

    have hCi_le_ext : Ci_sub ≤ extendedGrsSpace k u_ext α i := by
      intro v hv
      obtain ⟨f, hf_deg, hvf⟩ := (mem_grsSpace_iff (k - 1) U α v).mp hv
      refine mem_extendedGrsSpace_of_poly k (by omega) u_ext α i v f ?_ ?_ ?_
      · rcases hf_deg with rfl | hfd; exact Or.inl rfl; exact Or.inr (by omega)
      · intro r hri; simp only [u_ext, hri, ↓reduceIte]; exact hvf r
      · have hcoeff0 : f.coeff (k - 1) = 0 := by
          rcases hf_deg with rfl | hfd
          · simp
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hvf i, hUi, zero_mul, hcoeff0, mul_zero]

    have hCj_le_ext : Cj_sub ≤ extendedGrsSpace k u_ext α i := by
      intro v hv
      obtain ⟨g, hg_deg, hvg⟩ := (mem_grsSpace_iff (k - 1) W β v).mp hv
      rcases hg_deg with rfl | hgd
      · have hv0 : v = 0 := by ext r; simp [hvg r]
        rw [hv0]; exact Submodule.zero_mem _
      · -- Shift `g` around `β i`: `g_shift(T) = g(T + β i)` has deg `< k - 1`
        let g_shift : Polynomial K := g.comp (Polynomial.X + Polynomial.C (β i))
        have hgs_deg : g_shift.natDegree < k - 1 := by
          calc g_shift.natDegree
              ≤ g.natDegree * (Polynomial.X + Polynomial.C (β i)).natDegree :=
                Polynomial.natDegree_comp_le
            _ = g.natDegree * 1 := by rw [Polynomial.natDegree_X_add_C]
            _ < k - 1 := by omega
        -- Build `F(Y) = C μ⁻¹ * (Y - C (α j)) * ∑ t < k-1, C (g_shift.coeff t * κ^(t - (k-2))) * (Y - C (a/c))^(k-2-t)`
        let Yshift : Polynomial K := Polynomial.X - Polynomial.C (a / c)
        have hYshift_deg : Yshift.natDegree = 1 := Polynomial.natDegree_X_sub_C (a / c)
        let inner : Polynomial K :=
          ∑ t ∈ Finset.range (k - 1),
            Polynomial.C (g_shift.coeff t * (κ ^ (k - 2 - t))⁻¹) * Yshift ^ (k - 2 - t)
        let F : Polynomial K := Polynomial.C μ⁻¹ * (Polynomial.X - Polynomial.C (α j)) * inner
        have hinner_deg : inner.natDegree ≤ k - 2 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
          have ht_lt : t < k - 1 := Finset.mem_range.mp ht
          calc (Polynomial.C (g_shift.coeff t * (κ ^ (k - 2 - t))⁻¹) * Yshift ^ (k - 2 - t)).natDegree
              ≤ (Yshift ^ (k - 2 - t)).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ = k - 2 - t := by rw [Polynomial.natDegree_pow, hYshift_deg, mul_one]
            _ ≤ k - 2 := by omega
        have hF_deg : F = 0 ∨ F.natDegree < k := by
          by_cases hF0 : F = 0
          · exact Or.inl hF0
          · right
            calc F.natDegree
                ≤ (Polynomial.C μ⁻¹ * (Polynomial.X - Polynomial.C (α j))).natDegree +
                    inner.natDegree := Polynomial.natDegree_mul_le
              _ ≤ (Polynomial.X - Polynomial.C (α j)).natDegree + inner.natDegree :=
                  Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
              _ = 1 + inner.natDegree := by rw [Polynomial.natDegree_X_sub_C]
              _ < k := by omega
        -- Compute `F.coeff (k - 1) = μ⁻¹ * g_shift.coeff 0 * (κ^(k-2))⁻¹ = μ⁻¹ * (κ^(k-2))⁻¹ * g.eval (β i)`!
        have hinner_top : inner.coeff (k - 2) = g.eval (β i) * (κ ^ (k - 2))⁻¹ := by
          have hsum_c : inner.coeff (k - 2) = ∑ t ∈ Finset.range (k - 1),
              (Polynomial.C (g_shift.coeff t * (κ ^ (k - 2 - t))⁻¹) * Yshift ^ (k - 2 - t)).coeff (k - 2) := by
            change (Polynomial.lcoeff K (k - 2)) inner = _; rw [map_sum]; rfl
          rw [hsum_c, Finset.sum_eq_single 0]
          · simp only [Nat.sub_zero, Polynomial.coeff_C_mul]
            have hmonic : (Yshift ^ (k - 2)).coeff (k - 2) = 1 := by
              have hdeg_p : (Yshift ^ (k - 2)).natDegree = k - 2 := by
                rw [Polynomial.natDegree_pow, hYshift_deg, mul_one]
              have hlc : (Yshift ^ (k - 2)).leadingCoeff = 1 :=
                ((Polynomial.monic_X_sub_C (a / c)).pow (k - 2)).leadingCoeff
              rwa [Polynomial.leadingCoeff, hdeg_p] at hlc
            rw [hmonic, mul_one]
            have hgs0 : g_shift.coeff 0 = g.eval (β i) := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              simp [g_shift, Polynomial.eval_comp]
            rw [hgs0]
          · intro t ht ht0
            have ht_lt : t < k - 1 := Finset.mem_range.mp ht
            have hdeg_lt : (Polynomial.C (g_shift.coeff t * (κ ^ (k - 2 - t))⁻¹) *
                Yshift ^ (k - 2 - t)).natDegree < k - 2 := by
              calc (Polynomial.C (g_shift.coeff t * (κ ^ (k - 2 - t))⁻¹) *
                      Yshift ^ (k - 2 - t)).natDegree
                  ≤ (Yshift ^ (k - 2 - t)).natDegree := Polynomial.natDegree_C_mul_le _ _
                _ = k - 2 - t := by rw [Polynomial.natDegree_pow, hYshift_deg, mul_one]
                _ < k - 2 := by omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
          · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
        have hF_top : F.coeff (k - 1) = μ⁻¹ * (g.eval (β i) * (κ ^ (k - 2))⁻¹) := by
          have hF_rw : F = Polynomial.C μ⁻¹ * (Polynomial.X * inner - Polynomial.C (α j) * inner) := by
            simp only [F]; ring
          rw [hF_rw, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hX_c : (Polynomial.X * inner).coeff (k - 1) = inner.coeff (k - 2) := by
            have hk1 : k - 1 = (k - 2) + 1 := by omega
            rw [hk1, Polynomial.coeff_X_mul]
          have hc0 : inner.coeff (k - 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hX_c, hc0, mul_zero, sub_zero, hinner_top]
        refine mem_extendedGrsSpace_of_poly k (by omega) u_ext α i v F hF_deg ?_ ?_
        · intro r hri
          simp only [u_ext, hri, ↓reduceIte]
          by_cases hrj : r = j
          · rw [hrj, hvg j, hWj, zero_mul]
            simp [F]
          · have hrS : r ∈ S := (hS_mem r).mpr ⟨hri, hrj⟩
            have hbi_ne : β r - β i ≠ 0 := by
              intro h0; exact hri (hβ_inj hrj hij (sub_eq_zero.mp h0))
            have hgs_ev : g_shift.eval (β r - β i) = g.eval (β r) := by
              simp [g_shift, Polynomial.eval_comp]
            have hinner_ev : inner.eval (α r) = g.eval (β r) / (β r - β i) ^ (k - 2) := by
              rw [show inner.eval (α r) = Polynomial.evalRingHom (α r) inner from rfl, map_sum]
              rw [← hgs_ev, Polynomial.eval_eq_sum_range' hgs_deg, Finset.sum_div]
              refine Finset.sum_congr rfl fun t ht => ?_
              have ht_lt : t < k - 1 := Finset.mem_range.mp ht
              simp only [Yshift, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
              have hdiv : (κ / (β r - β i)) ^ (k - 2 - t) =
                  κ ^ (k - 2 - t) / (β r - β i) ^ (k - 2 - t) := div_pow _ _ _
              rw [hα_shift r hrS, hdiv]
              have hexp : t + (k - 2 - t) = k - 2 := by omega
              have hpow_bi : (β r - β i) ^ (k - 2) =
                  (β r - β i) ^ t * (β r - β i) ^ (k - 2 - t) := by rw [← pow_add, hexp]
              have hκp : κ ^ (k - 2 - t) ≠ 0 := pow_ne_zero _ hκ_ne
              have hbip : (β r - β i) ^ (k - 2 - t) ≠ 0 := pow_ne_zero _ hbi_ne
              have hbit : (β r - β i) ^ t ≠ 0 := pow_ne_zero _ hbi_ne
              calc g_shift.coeff t * (κ ^ (k - 2 - t))⁻¹ * (κ ^ (k - 2 - t) / (β r - β i) ^ (k - 2 - t))
                  = g_shift.coeff t * ((κ ^ (k - 2 - t))⁻¹ * κ ^ (k - 2 - t)) / (β r - β i) ^ (k - 2 - t) := by ring
                _ = g_shift.coeff t / (β r - β i) ^ (k - 2 - t) := by rw [inv_mul_cancel₀ hκp, mul_one]
                _ = g_shift.coeff t * (β r - β i) ^ t / ((β r - β i) ^ (k - 2 - t) * (β r - β i) ^ t) := by
                    rw [mul_div_mul_right _ _ hbit]
                _ = g_shift.coeff t * (β r - β i) ^ t / (β r - β i) ^ (k - 2) := by
                    rw [mul_comm ((β r - β i) ^ (k - 2 - t)), ← hpow_bi]
            rw [hvg r]
            simp only [F, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
              Polynomial.eval_X, hinner_ev]
            have hsc := hscale_pole r hrS
            have hbip : (β r - β i) ^ (k - 2) ≠ 0 := pow_ne_zero _ hbi_ne
            calc W r * g.eval (β r)
                = (μ * W r * (β r - β i) ^ (k - 2)) * (μ⁻¹ * (g.eval (β r) / (β r - β i) ^ (k - 2))) := by
                  field_simp [hμ_ne, hbip]
              _ = U r * (α r - α j) * (μ⁻¹ * (g.eval (β r) / (β r - β i) ^ (k - 2))) := by
                  rw [← hsc]
              _ = U r * (μ⁻¹ * (α r - α j) * (g.eval (β r) / (β r - β i) ^ (k - 2))) := by ring
        · simp only [u_ext, ↓reduceIte]
          rw [hvg i, hF_top]
          have hκp : κ ^ (k - 2) ≠ 0 := pow_ne_zero _ hκ_ne
          field_simp [hμ_ne, hκp]

    -- Dimension count: `Ci_sub ⊔ Cj_sub = C`, `C ≤ extendedGrsSpace`, `finrank extendedGrsSpace ≤ k`!
    have hCi_dim : Module.finrank K Ci_sub = k - 1 := by
      have hli : LinearIndependent K (fun t : Fin (k - 1) => fun r => U r * (α r) ^ t.1) := by
        rw [Fintype.linearIndependent_iff]
        intro coef hcoef
        let f : Polynomial K := ∑ t : Fin (k - 1), Polynomial.C (coef t) * Polynomial.X ^ t.1
        have hf_deg : f.natDegree < S.card := by
          have hle : f.natDegree ≤ k - 2 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
          omega
        have hf_ev : ∀ r ∈ S, f.eval (α r) = 0 := by
          intro r hr
          have hri := (hS_mem r).mp hr |>.1
          have hcr := congr_fun hcoef r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcr
          have hmul : U r * f.eval (α r) = 0 := by
            have hev_f : f.eval (α r) = ∑ t : Fin (k - 1), coef t * (α r) ^ t.1 := by
              rw [show f.eval (α r) = Polynomial.evalRingHom (α r) f from rfl, map_sum]
              refine Finset.sum_congr rfl fun t _ => by simp
            rw [hev_f, Finset.mul_sum, ← hcr]
            refine Finset.sum_congr rfl fun t _ => by ring
          exact (mul_eq_zero.mp hmul).resolve_left (hUnz r hri)
        have hf0 := poly_eq_zero_of_eval_zero_on_finset S α hα_S f hf_deg hf_ev
        intro t
        have hc0 : f.coeff t.1 = 0 := by rw [hf0, Polynomial.coeff_zero]
        have hcs : f.coeff t.1 = ∑ x : Fin (k - 1), (Polynomial.C (coef x) * Polynomial.X ^ x.1).coeff t.1 := by
          change (Polynomial.lcoeff K t.1) f = _; rw [map_sum]; rfl
        rw [hcs] at hc0
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc0
        have hval : (∑ x : Fin (k - 1), coef x * if t.1 = x.1 then (1 : K) else 0) = coef t := by
          rw [Finset.sum_eq_single t]
          · simp
          · intro x _ hxt; have hne : t.1 ≠ x.1 := fun h => hxt (Fin.ext h).symm; simp [hne]
          · intro ht; exact absurd (Finset.mem_univ t) ht
        rwa [hval] at hc0
      rw [show Module.finrank K Ci_sub = Fintype.card (Fin (k - 1)) from
        finrank_span_eq_card hli, Fintype.card_fin]
    have hCj_not_le : ¬ (Cj_sub ≤ Ci_sub) := by
      intro hle
      have hW_Cj : W ∈ Cj_sub := (mem_grsSpace_iff (k - 1) W β W).mpr
        ⟨1, Or.inr (by simp; omega), fun r => by simp⟩
      exact hWnz i hij (((mem_Ci W).mpr (hle hW_Cj)).2)
    have hsup_eq_C : Ci_sub ⊔ Cj_sub = C := by
      have hle : Ci_sub ⊔ Cj_sub ≤ C := sup_le hCi_le_C hCj_le_C
      have hlt : Ci_sub < Ci_sub ⊔ Cj_sub := lt_of_le_of_ne le_sup_left fun heq =>
        hCj_not_le (heq ▸ le_sup_right)
      have hdim_gt : k - 1 < Module.finrank K ↥(Ci_sub ⊔ Cj_sub) := by
        rw [← hCi_dim]; exact Submodule.finrank_lt_finrank_of_lt hlt
      have hdim_le : Module.finrank K ↥(Ci_sub ⊔ Cj_sub) ≤ k := by
        rw [← hC_dim]; exact Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hC_le_ext : C ≤ extendedGrsSpace k u_ext α i := by
      rw [← hsup_eq_C]; exact sup_le hCi_le_ext hCj_le_ext
    have hext_dim_le : Module.finrank K (extendedGrsSpace k u_ext α i) ≤ k := by
      unfold extendedGrsSpace
      let basis_fn : Fin k → (ι → K) := fun m r =>
        if r = i then (if m.1 = k - 1 then u_ext i else 0) else u_ext r * (α r) ^ m.1
      have h1 : Module.finrank K (Submodule.span K (Set.range basis_fn)) ≤
          (Set.range basis_fn).toFinset.card := by
        simpa using finrank_span_le_card (Set.range basis_fn)
      have h2 : (Set.range basis_fn).toFinset.card ≤ k := by
        rw [Set.toFinset_range]
        exact le_trans Finset.card_image_le (by simp)
      exact le_trans h1 h2
    have hC_eq_ext : C = extendedGrsSpace k u_ext α i :=
      Submodule.eq_of_le_of_finrank_eq hC_le_ext (by
        have := Submodule.finrank_mono hC_le_ext
        omega)
    exact ⟨u_ext, hu_ext_nz, hC_eq_ext⟩

end FiniteFieldFermat.GluingObstructions
