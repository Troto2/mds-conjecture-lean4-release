import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import FiniteFieldFermat.SegreTangents
import FiniteFieldFermat.GluingObstructions

/-!
# `FiniteFieldFermat.SegreConicMDS`: Segre's 1955 Conic Theorem & Odd-`q` MDS Conjecture for `k = 3, 4`

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Completes the Route 2 + Route 1 bridge in odd characteristic (`(2 : K) ≠ 0`):

1. **Odd-`q` `t = 0` Exclusion (`no_mds_q_plus_k_minus_1_odd_q`)**:
   In any finite field `K` with `(2 : K) ≠ 0`, no `[q + k - 1, k]_q` MDS code (`k ≥ 3`) exists
   (one-line corollary of `segre_lemma_of_tangents`: `T_x = T_y = T_z = ∅` gives `1 = -1`).
   At `k = 3`, this immediately proves the **odd-`q`, `k = 3` MDS conjecture** (`no_mds_q_plus_2_dim_3_odd_q`).

2. **Segre's Conic Theorem (1955) (`segre_conic_theorem_odd_q`)**:
   In any finite field `K` with `(2 : K) ≠ 0`, every `[q + 1, 3]_q` MDS code `C ≤ (ι → K)`
   satisfies the exact quadratic conic equation
     `λ_x * λ_y * e_y(r) * e_z(r) + e_z(r) * e_x(r) - λ_x * e_x(r) * e_y(r) = 0`
   on **all** `q + 1` coordinates, and therefore equals a global `3`-dimensional extended GRS code
   `extendedGrsSpace 3 u α z` with any prescribed coordinate `z ∈ ι` as the point at infinity `∞`
   (and `α` bijective between `ι \ {z}` and `K`).

3. **Odd-`q`, `k = 4` MDS Conjecture (`no_mds_q_plus_2_dim_4_odd_q`)**:
   In any finite field `K` with `(2 : K) ≠ 0` and `5 ≤ |K|`, no `[q + 2, 4]_q` MDS code exists!
   Proof: apply `segre_conic_theorem_odd_q` to two `1`-point shortenings `C_i` (with `∞` at `j`)
   and `C_j` (with `∞` at `i`), deduce affine alignment on `S = ι \ {i, j}` from bijectivity onto
   `K`, and produce a nonzero codeword of weight `≤ 2` in `C`, contradicting `d(C) = q - 1 ≥ 4`.
-/

noncomputable section

namespace FiniteFieldFermat.SegreConicMDS

open PermSlices.WeightedFermatBounds
open FiniteFieldFermat
open FiniteFieldFermat.ShorteningGluing
open FiniteFieldFermat.GluingObstructions
open FiniteFieldFermat.SegreTangents

/-! ### Part 1: Odd-`q` `t = 0` Exclusion & `k = 3` MDS Conjecture -/

/-- **Odd-`q` `t = 0` Exclusion**:
    Over any finite field `K` with `(2 : K) ≠ 0`, there is no `[q + k - 1, k]_q` MDS code
    for any `k ≥ 3`. -/
theorem no_mds_q_plus_k_minus_1_odd_q {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0)
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + k - 1) : False := by
  have hq3 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hF_le : k - 3 ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
  obtain ⟨F, _, hF_card⟩ := Finset.exists_subset_card_eq hF_le
  have hcomp_card : (Finset.univ \ F).card ≥ 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ F), Finset.card_univ, hF_card]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ F).card by omega)
  have hxF : x ∉ F := (Finset.mem_sdiff.mp hx).2
  have hcomp2 : ((Finset.univ \ F).erase x).card ≥ 2 := by
    rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ \ F).erase x).card by omega)
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hyF : y ∉ F := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).2
  have hcomp3 : (((Finset.univ \ F).erase x).erase y).card ≥ 1 := by
    rw [Finset.card_erase_of_mem hy]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (((Finset.univ \ F).erase x).erase y).card by omega)
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hzF : z ∉ F := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
  obtain ⟨e_x, e_y, e_z, hexC, heyC, hezC, hF0, hexx, hexy, hexz, heyx, heyy, heyz,
    hezx, hezy, hezz, hRnz⟩ :=
    exists_mds_three_point_basis C k hk hC_dim hmds F hF_card x y z hxF hyF hzF
      hyx.symm hzx.symm hzy.symm
  obtain ⟨hTx, hTy, hTz, hsegre⟩ :=
    segre_lemma_of_tangents C k hk hC_dim hmds F hF_card x y z hxF hyF hzF
      hyx.symm hzx.symm hzy.symm e_x e_y e_z hexC heyC hezC hF0
      hexx hexy hexz heyx heyy heyz hezx hezy hezz hRnz
  have hTx0 : ((Finset.univ.erase (0 : K)) \
      (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_z r / e_y r)) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have hTy0 : ((Finset.univ.erase (0 : K)) \
      (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_x r / e_z r)) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have hTz0 : ((Finset.univ.erase (0 : K)) \
      (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_y r / e_x r)) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  rw [hTx0, hTy0, hTz0, Finset.prod_empty, mul_one, mul_one] at hsegre
  have h2eq : (2 : K) = 0 := by
    calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = (-1 : K) + 1 := by rw [← hsegre]
      _ = 0 := neg_add_cancel 1
  exact h2 h2eq

/-- **Odd-`q`, `k = 3` MDS Conjecture**: No `[q + 2, 3]_q` MDS code exists for odd `q`. -/
theorem no_mds_q_plus_2_dim_3_odd_q {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 3) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False :=
  no_mds_q_plus_k_minus_1_odd_q h2 C 3 le_rfl hC_dim hmds (by omega)

/-! ### Part 2: Segre's 1955 Conic Theorem for `[q + 1, 3]_q` MDS Codes (Odd `q`) -/

/-- Helper: in any finite field `K` with `2 ≠ 0`, `|K| ≥ 3`. -/
lemma card_ge_three_of_two_ne_zero (K : Type*) [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) :
    3 ≤ Fintype.card K := by
  classical
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h0n : (0 : K) ≠ -1 := neg_ne_zero.mpr one_ne_zero |>.symm
  have h1n : (1 : K) ≠ -1 := by
    intro h
    apply h2
    calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := add_neg_cancel 1
  have hcard : ({0, 1, -1} : Finset K).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h0n]),
      Finset.card_insert_of_notMem (by simp [h1n]), Finset.card_singleton]
  rw [← hcard]
  exact Finset.card_le_univ _

/-- **Segre's Conic Equation (1955)**:
    For any `[q + 1, 3]_q` MDS code `C ≤ (ι → K)` over an odd-order finite field `K` (`2 ≠ 0`),
    with normalized basis `e_x, e_y, e_z` at three distinct coordinates `x, y, z` and unique
    tangent slopes `λ_x, λ_y, λ_z`, **every** coordinate `r : ι` satisfies the conic equation
      `λ_x * λ_y * e_y r * e_z r + e_z r * e_x r - λ_x * e_x r * e_y r = 0`. -/
theorem segre_conic_equation_odd_q {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 3) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 1)
    (x y z : ι) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e_x e_y e_z : ι → K)
    (hexC : e_x ∈ C) (heyC : e_y ∈ C) (hezC : e_z ∈ C)
    (hexx : e_x x = 1) (hexy : e_x y = 0) (hexz : e_x z = 0)
    (heyx : e_y x = 0) (heyy : e_y y = 1) (heyz : e_y z = 0)
    (hezx : e_z x = 0) (hezy : e_z y = 0) (hezz : e_z z = 1)
    (hRnz : ∀ r, r ≠ x → r ≠ y → r ≠ z → e_x r ≠ 0 ∧ e_y r ≠ 0 ∧ e_z r ≠ 0) :
    ∃ lam_x lam_y : K, lam_x ≠ 0 ∧ lam_y ≠ 0 ∧
      (∀ r, r ≠ x → r ≠ y → r ≠ z → e_z r / e_y r ≠ lam_x) ∧
      (∀ r : ι, lam_x * lam_y * e_y r * e_z r + e_z r * e_x r - lam_x * e_x r * e_y r = 0) := by
  let R : Finset ι := Finset.univ \ insert x (insert y (insert z ∅))
  let T_x : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_z r / e_y r)
  let T_y : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_x r / e_z r)
  let T_z : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_y r / e_x r)
  obtain ⟨hTx1, hTy1, hTz1, hsegre0⟩ :=
    segre_lemma_of_tangents C 3 le_rfl hC_dim hmds ∅ rfl x y z
      (Finset.notMem_empty _) (Finset.notMem_empty _) (Finset.notMem_empty _)
      hxy hxz hyz e_x e_y e_z hexC heyC hezC (fun _ h => absurd h (Finset.notMem_empty _))
      hexx hexy hexz heyx heyy heyz hezx hezy hezz (fun r _ => hRnz r)
  have hTx_card1 : T_x.card = 1 := by change T_x.card = _ at hTx1; omega
  have hTy_card1 : T_y.card = 1 := by change T_y.card = _ at hTy1; omega
  have hTz_card1 : T_z.card = 1 := by change T_z.card = _ at hTz1; omega
  obtain ⟨lam_x, hTx_eq⟩ := Finset.card_eq_one.mp hTx_card1
  obtain ⟨lam_y, hTy_eq⟩ := Finset.card_eq_one.mp hTy_card1
  obtain ⟨lam_z, hTz_eq⟩ := Finset.card_eq_one.mp hTz_card1
  have hsegre : lam_x * lam_y * lam_z = -1 := by
    have h := hsegre0
    change (∏ l ∈ T_x, l) * (∏ m ∈ T_y, m) * (∏ n ∈ T_z, n) = -1 at h
    rw [hTx_eq, hTy_eq, hTz_eq] at h
    simpa using h
  have hlx_mem : lam_x ∈ T_x := by rw [hTx_eq]; simp
  have hly_mem : lam_y ∈ T_y := by rw [hTy_eq]; simp
  have hlz_mem : lam_z ∈ T_z := by rw [hTz_eq]; simp
  have hlx_ne : lam_x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hlx_mem).1).1
  have hly_ne : lam_y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hly_mem).1).1
  have hlz_ne : lam_z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hlz_mem).1).1
  have hlx_not : ∀ r, r ≠ x → r ≠ y → r ≠ z → e_z r / e_y r ≠ lam_x := by
    intro r hrx hry hrz heq
    have hrR : r ∈ R := by simp [R, hrx, hry, hrz]
    exact (Finset.mem_sdiff.mp hlx_mem).2 (Finset.mem_image.mpr ⟨r, hrR, heq⟩)
  have hly_not : ∀ r, r ≠ x → r ≠ y → r ≠ z → e_x r / e_z r ≠ lam_y := by
    intro r hrx hry hrz heq
    have hrR : r ∈ R := by simp [R, hrx, hry, hrz]
    exact (Finset.mem_sdiff.mp hly_mem).2 (Finset.mem_image.mpr ⟨r, hrR, heq⟩)
  have hlz_not : ∀ r, r ≠ x → r ≠ y → r ≠ z → e_y r / e_x r ≠ lam_z := by
    intro r hrx hry hrz heq
    have hrR : r ∈ R := by simp [R, hrx, hry, hrz]
    exact (Finset.mem_sdiff.mp hlz_mem).2 (Finset.mem_image.mpr ⟨r, hrR, heq⟩)

  refine ⟨lam_x, lam_y, hlx_ne, hly_ne, hlx_not, fun w => ?_⟩
  by_cases hwx : w = x
  · rw [hwx, hexx, heyx, hezx]; ring
  by_cases hwy : w = y
  · rw [hwy, hexy, heyy, hezy]; ring
  by_cases hwz : w = z
  · rw [hwz, hexz, heyz, hezz]; ring

  -- `w ∈ R`: all three coordinates `Xw = e_x w`, `Yw = e_y w`, `Zw = e_z w` are nonzero!
  obtain ⟨hXw, hYw, hZw⟩ := hRnz w hwx hwy hwz
  let Xw : K := e_x w
  let Yw : K := e_y w
  let Zw : K := e_z w
  have hXw' : Xw ≠ 0 := hXw
  have hZw' : Zw ≠ 0 := hZw
  have hden_x : Zw - lam_x * Yw ≠ 0 := by
    intro h0
    apply hlx_not w hwx hwy hwz
    exact (div_eq_iff hYw).mpr (sub_eq_zero.mp h0)
  have hden_y : Xw - lam_y * Zw ≠ 0 := by
    intro h0
    apply hly_not w hwx hwy hwz
    exact (div_eq_iff hZw).mpr (sub_eq_zero.mp h0)
  have hden_z : Yw - lam_z * Xw ≠ 0 := by
    intro h0
    apply hlz_not w hwx hwy hwz
    exact (div_eq_iff hXw).mpr (sub_eq_zero.mp h0)

  -- Helper: given a normalized basis `(u₁, u₂, u₃)` at `(p₁, p₂, p₃)`, extract the unique tangent slope product `-1`
  -- Step A: Apply `segre_lemma_of_tangents` to triangle `(x, y, w)`!
  let e1_w : ι → K := Zw⁻¹ • e_z
  let e1_x : ι → K := e_x - Xw • e1_w
  let e1_y : ι → K := e_y - Yw • e1_w
  have he1_xC : e1_x ∈ C := C.sub_mem hexC (C.smul_mem _ (C.smul_mem _ hezC))
  have he1_yC : e1_y ∈ C := C.sub_mem heyC (C.smul_mem _ (C.smul_mem _ hezC))
  have he1_wC : e1_w ∈ C := C.smul_mem _ hezC
  have he1_nz : ∀ r, r ≠ x → r ≠ y → r ≠ w → e1_x r ≠ 0 ∧ e1_y r ≠ 0 ∧ e1_w r ≠ 0 := by
    intro r hrx hry hrw
    -- Every nonzero codeword in `C` has at most `2` zeros; `e1_x` vanishes at `y, w`, etc.
    have hzero2 : ∀ v ∈ C, v ≠ 0 → ∀ a b : ι, a ≠ b → v a = 0 → v b = 0 →
        ∀ t, t ≠ a → t ≠ b → v t ≠ 0 := by
      intro v hvC hvne a b hab hva hvb t hta htb hvt
      have hsub : ({t, a, b} : Finset ι) ⊆ Finset.univ.filter (fun s : ι => v s = 0) := by
        intro s hs
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl; exact hvt; exact hva; exact hvb
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hta, htb]),
        Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton] at hle1
      have hle2 := hmds v hvC hvne; rw [hC_dim] at hle2; omega
    refine ⟨?_, ?_, ?_⟩
    · refine hzero2 e1_x he1_xC (fun h => (one_ne_zero : (1 : K) ≠ 0) (by
        have := congr_fun h x; simp [e1_x, e1_w, hexx, hezx] at this)) y w (Ne.symm hwy)
        (by simp [e1_x, e1_w, hexy, hezy])
        (by simp [e1_x, e1_w, Xw, Zw, inv_mul_cancel₀ hZw]) r hry hrw
    · refine hzero2 e1_y he1_yC (fun h => (one_ne_zero : (1 : K) ≠ 0) (by
        have := congr_fun h y; simp [e1_y, e1_w, heyy, hezy] at this)) x w (Ne.symm hwx)
        (by simp [e1_y, e1_w, heyx, hezx])
        (by simp [e1_y, e1_w, Yw, Zw, inv_mul_cancel₀ hZw]) r hrx hrw
    · refine hzero2 e1_w he1_wC (fun h => (one_ne_zero : (1 : K) ≠ 0) (by
        have := congr_fun h w; simp [e1_w, Zw, inv_mul_cancel₀ hZw] at this)) x y hxy
        (by simp [e1_w, hezx]) (by simp [e1_w, hezy]) r hrx hry
  let R1 : Finset ι := Finset.univ \ insert x (insert y (insert w ∅))
  let T1_x : Finset K := (Finset.univ.erase 0) \ R1.image (fun r => e1_w r / e1_y r)
  let T1_y : Finset K := (Finset.univ.erase 0) \ R1.image (fun r => e1_x r / e1_w r)
  let T1_w : Finset K := (Finset.univ.erase 0) \ R1.image (fun r => e1_y r / e1_x r)
  obtain ⟨hT1x1, hT1y1, hT1w1, hseg1⟩ :=
    segre_lemma_of_tangents C 3 le_rfl hC_dim hmds ∅ rfl x y w
      (Finset.notMem_empty _) (Finset.notMem_empty _) (Finset.notMem_empty _)
      hxy (Ne.symm hwx) (Ne.symm hwy) e1_x e1_y e1_w he1_xC he1_yC he1_wC
      (fun _ h => absurd h (Finset.notMem_empty _))
      (by simp [e1_x, e1_w, hexx, hezx]) (by simp [e1_x, e1_w, hexy, hezy])
      (by simp [e1_x, e1_w, Xw, Zw, inv_mul_cancel₀ hZw])
      (by simp [e1_y, e1_w, heyx, hezx]) (by simp [e1_y, e1_w, heyy, hezy])
      (by simp [e1_y, e1_w, Yw, Zw, inv_mul_cancel₀ hZw])
      (by simp [e1_w, hezx]) (by simp [e1_w, hezy]) (by simp [e1_w, Zw, inv_mul_cancel₀ hZw])
      (fun r _ => he1_nz r)
  -- Identify the unique elements of `T1_x` and `T1_y`:
  have h1x_mem : lam_x / (Zw - lam_x * Yw) ∈ T1_x := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_erase.mpr ⟨div_ne_zero hlx_ne hden_x, Finset.mem_univ _⟩, ?_⟩
    intro himg
    obtain ⟨r, hr1, heq⟩ := Finset.mem_image.mp himg
    simp only [R1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or] at hr1
    obtain ⟨hrx, hry, hrw⟩ := hr1
    have hnz1 := he1_nz r hrx hry hrw
    have hcross := (div_eq_div_iff hnz1.2.1 hden_x).mp heq
    have hez_eq : e_z r - lam_x * e_y r = 0 := by
      simp only [e1_w, e1_y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcross
      have hmul : e_z r - lam_x * e_y r = 0 := by
        have h1 : Zw⁻¹ * e_z r * (Zw - lam_x * Yw) - lam_x * (e_y r - Yw * (Zw⁻¹ * e_z r)) = 0 :=
          sub_eq_zero.mpr hcross
        have h2 : Zw⁻¹ * e_z r * (Zw - lam_x * Yw) - lam_x * (e_y r - Yw * (Zw⁻¹ * e_z r)) =
            e_z r - lam_x * e_y r := by field_simp [hZw']; ring
        rwa [h2] at h1
      exact hmul
    by_cases hrz : r = z
    · rw [hrz, hezz, heyz, mul_zero, sub_zero] at hez_eq; exact one_ne_zero hez_eq
    · exact hlx_not r hrx hry hrz ((div_eq_iff (hRnz r hrx hry hrz).2.1).mpr (sub_eq_zero.mp hez_eq))
  have h1y_mem : -(Xw - lam_y * Zw) ∈ T1_y := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hden_y, Finset.mem_univ _⟩, ?_⟩
    intro himg
    obtain ⟨r, hr1, heq⟩ := Finset.mem_image.mp himg
    simp only [R1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or] at hr1
    obtain ⟨hrx, hry, hrw⟩ := hr1
    have hnz1 := he1_nz r hrx hry hrw
    have hcross := (div_eq_iff hnz1.2.2).mp heq
    have hex_eq : e_x r - lam_y * e_z r = 0 := by
      simp only [e1_x, e1_w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcross
      have h1 : e_x r - lam_y * e_z r =
          (e_x r - Xw * (Zw⁻¹ * e_z r)) - -(Xw - lam_y * Zw) * (Zw⁻¹ * e_z r) := by
        field_simp [hZw']; ring
      rw [h1, hcross, sub_self]
    by_cases hrz : r = z
    · rw [hrz, hexz, hezz, mul_one, zero_sub, neg_eq_zero] at hex_eq; exact hly_ne hex_eq
    · exact hly_not r hrx hry hrz ((div_eq_iff (hRnz r hrx hry hrz).2.2).mpr (sub_eq_zero.mp hex_eq))

  obtain ⟨lam1_w, hT1w_eq⟩ := Finset.card_eq_one.mp (show T1_w.card = 1 by change T1_w.card = _ at hT1w1; omega)
  have hT1x_eq : T1_x = {lam_x / (Zw - lam_x * Yw)} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show T1_x.card = 1 by change T1_x.card = _ at hT1x1; omega)
    rw [hu] at h1x_mem ⊢; simp only [Finset.mem_singleton] at h1x_mem; rw [h1x_mem]
  have hT1y_eq : T1_y = {-(Xw - lam_y * Zw)} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show T1_y.card = 1 by change T1_y.card = _ at hT1y1; omega)
    rw [hu] at h1y_mem ⊢; simp only [Finset.mem_singleton] at h1y_mem; rw [h1y_mem]
  have hseg1_eq : (lam_x / (Zw - lam_x * Yw)) * (-(Xw - lam_y * Zw)) * lam1_w = -1 := by
    have h := hseg1
    change (∏ l ∈ T1_x, l) * (∏ m ∈ T1_y, m) * (∏ n ∈ T1_w, n) = -1 at h
    rw [hT1x_eq, hT1y_eq, hT1w_eq] at h; simpa using h

  -- Define the unique tangent codeword `hw = e1_y - lam1_w • e1_x = Aw e_x + Bw e_y + Cw e_z` at `w`!
  let Aw : K := -lam1_w
  let Bw : K := 1
  let Cw : K := (lam1_w * Xw - Yw) / Zw
  have hhw_eq : ∀ r, (e1_y - lam1_w • e1_x) r = Aw * e_x r + Bw * e_y r + Cw * e_z r := by
    intro r
    simp only [e1_y, e1_x, e1_w, Aw, Bw, Cw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hZw]; ring
  have hABC_zero : Aw * Xw + Bw * Yw + Cw * Zw = 0 := by
    simp only [Aw, Bw, Cw]; field_simp [hZw']; ring
  have hlam1_mem : lam1_w ∈ T1_w := by rw [hT1w_eq]; simp
  have hAw_ne : Aw ≠ 0 := neg_ne_zero.mpr (Finset.mem_erase.mp (Finset.mem_sdiff.mp hlam1_mem).1).1
  have hhw_nz : ∀ r, r ≠ w → Aw * e_x r + Bw * e_y r + Cw * e_z r ≠ 0 := by
    intro r hrw h0
    by_cases hrx : r = x
    · rw [hrx, hexx, heyx, hezx] at h0; simp [hAw_ne] at h0
    by_cases hry : r = y
    · rw [hry, hexy, heyy, hezy] at h0; simp [Bw] at h0
    have hr1 : r ∈ R1 := by simp [R1, hrx, hry, hrw]
    have hnz1 := he1_nz r hrx hry hrw
    have hsub0 : e1_y r - lam1_w * e1_x r = 0 := by
      have := hhw_eq r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this, h0]
    have hdiv : e1_y r / e1_x r = lam1_w := (div_eq_iff hnz1.1).mpr (sub_eq_zero.mp hsub0)
    exact (Finset.mem_sdiff.mp hlam1_mem).2 (Finset.mem_image.mpr ⟨r, hr1, hdiv⟩)
  have hCw_ne : Cw ≠ 0 := by
    have := hhw_nz z (Ne.symm hwz)
    rw [hexz, heyz, hezz] at this; simpa using this

  -- Equation 1: `Aw / Bw = (Zw - lam_x * Yw) / (lam_x * (lam_y * Zw - Xw))`
  have hEq1 : Aw * (lam_x * (lam_y * Zw - Xw)) = Bw * (Zw - lam_x * Yw) := by
    simp only [Aw, Bw]
    have h1 := hseg1_eq
    field_simp [hden_x] at h1
    linear_combination -h1

  -- Step B: Apply `segre_lemma_of_tangents` to triangle `(y, z, w)` to get Equation 2!
  let e2_w : ι → K := Xw⁻¹ • e_x
  let e2_y : ι → K := e_y - Yw • e2_w
  let e2_z : ι → K := e_z - Zw • e2_w
  have he2_yC : e2_y ∈ C := C.sub_mem heyC (C.smul_mem _ (C.smul_mem _ hexC))
  have he2_zC : e2_z ∈ C := C.sub_mem hezC (C.smul_mem _ (C.smul_mem _ hexC))
  have he2_wC : e2_w ∈ C := C.smul_mem _ hexC
  have he2_nz : ∀ r, r ≠ y → r ≠ z → r ≠ w → e2_y r ≠ 0 ∧ e2_z r ≠ 0 ∧ e2_w r ≠ 0 := by
    intro r hry hrz hrw
    have hzero2 : ∀ v ∈ C, v ≠ 0 → ∀ a b : ι, a ≠ b → v a = 0 → v b = 0 →
        ∀ t, t ≠ a → t ≠ b → v t ≠ 0 := by
      intro v hvC hvne a b hab hva hvb t hta htb hvt
      have hsub : ({t, a, b} : Finset ι) ⊆ Finset.univ.filter (fun s : ι => v s = 0) := by
        intro s hs
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl; exact hvt; exact hva; exact hvb
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hta, htb]),
        Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton] at hle1
      have hle2 := hmds v hvC hvne; rw [hC_dim] at hle2; omega
    refine ⟨?_, ?_, ?_⟩
    · refine hzero2 e2_y he2_yC (fun h => (one_ne_zero : (1 : K) ≠ 0) (by
        have := congr_fun h y; simp [e2_y, e2_w, heyy, hexy] at this)) z w (Ne.symm hwz)
        (by simp [e2_y, e2_w, heyz, hexz])
        (by simp [e2_y, e2_w, Yw, Xw, inv_mul_cancel₀ hXw]) r hrz hrw
    · refine hzero2 e2_z he2_zC (fun h => (one_ne_zero : (1 : K) ≠ 0) (by
        have := congr_fun h z; simp [e2_z, e2_w, hezz, hexz] at this)) y w (Ne.symm hwy)
        (by simp [e2_z, e2_w, hezy, hexy])
        (by simp [e2_z, e2_w, Zw, Xw, inv_mul_cancel₀ hXw]) r hry hrw
    · refine hzero2 e2_w he2_wC (fun h => (one_ne_zero : (1 : K) ≠ 0) (by
        have := congr_fun h w; simp [e2_w, Xw, inv_mul_cancel₀ hXw] at this)) y z hyz
        (by simp [e2_w, hexy]) (by simp [e2_w, hexz]) r hry hrz
  let R2 : Finset ι := Finset.univ \ insert y (insert z (insert w ∅))
  let T2_y : Finset K := (Finset.univ.erase 0) \ R2.image (fun r => e2_w r / e2_z r)
  let T2_z : Finset K := (Finset.univ.erase 0) \ R2.image (fun r => e2_y r / e2_w r)
  let T2_w : Finset K := (Finset.univ.erase 0) \ R2.image (fun r => e2_z r / e2_y r)
  obtain ⟨hT2y1, hT2z1, hT2w1, hseg2⟩ :=
    segre_lemma_of_tangents C 3 le_rfl hC_dim hmds ∅ rfl y z w
      (Finset.notMem_empty _) (Finset.notMem_empty _) (Finset.notMem_empty _)
      hyz (Ne.symm hwy) (Ne.symm hwz) e2_y e2_z e2_w he2_yC he2_zC he2_wC
      (fun _ h => absurd h (Finset.notMem_empty _))
      (by simp [e2_y, e2_w, heyy, hexy]) (by simp [e2_y, e2_w, heyz, hexz])
      (by simp [e2_y, e2_w, Yw, Xw, inv_mul_cancel₀ hXw])
      (by simp [e2_z, e2_w, hezy, hexy]) (by simp [e2_z, e2_w, hezz, hexz])
      (by simp [e2_z, e2_w, Zw, Xw, inv_mul_cancel₀ hXw])
      (by simp [e2_w, hexy]) (by simp [e2_w, hexz]) (by simp [e2_w, Xw, inv_mul_cancel₀ hXw])
      (fun r _ => he2_nz r)
  have h2y_mem : lam_y / (Xw - lam_y * Zw) ∈ T2_y := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_erase.mpr ⟨div_ne_zero hly_ne hden_y, Finset.mem_univ _⟩, ?_⟩
    intro himg
    obtain ⟨r, hr2, heq⟩ := Finset.mem_image.mp himg
    simp only [R2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or] at hr2
    obtain ⟨hry, hrz, hrw⟩ := hr2
    have hnz2 := he2_nz r hry hrz hrw
    have hcross := (div_eq_div_iff hnz2.2.1 hden_y).mp heq
    have hex_eq : e_x r - lam_y * e_z r = 0 := by
      simp only [e2_w, e2_z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcross
      have h1 : Xw⁻¹ * e_x r * (Xw - lam_y * Zw) - lam_y * (e_z r - Zw * (Xw⁻¹ * e_x r)) = 0 :=
        sub_eq_zero.mpr hcross
      have h2 : Xw⁻¹ * e_x r * (Xw - lam_y * Zw) - lam_y * (e_z r - Zw * (Xw⁻¹ * e_x r)) =
          e_x r - lam_y * e_z r := by field_simp [hXw']; ring
      rwa [h2] at h1
    by_cases hrx : r = x
    · rw [hrx, hexx, hezx, mul_zero, sub_zero] at hex_eq; exact one_ne_zero hex_eq
    · exact hly_not r hrx hry hrz ((div_eq_iff (hRnz r hrx hry hrz).2.2).mpr (sub_eq_zero.mp hex_eq))
  have h2z_mem : -(Yw - lam_z * Xw) ∈ T2_z := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hden_z, Finset.mem_univ _⟩, ?_⟩
    intro himg
    obtain ⟨r, hr2, heq⟩ := Finset.mem_image.mp himg
    simp only [R2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or] at hr2
    obtain ⟨hry, hrz, hrw⟩ := hr2
    have hnz2 := he2_nz r hry hrz hrw
    have hcross := (div_eq_iff hnz2.2.2).mp heq
    have hey_eq : e_y r - lam_z * e_x r = 0 := by
      simp only [e2_y, e2_w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcross
      have h1 : e_y r - lam_z * e_x r =
          (e_y r - Yw * (Xw⁻¹ * e_x r)) - -(Yw - lam_z * Xw) * (Xw⁻¹ * e_x r) := by
        field_simp [hXw']; ring
      rw [h1, hcross, sub_self]
    by_cases hrx : r = x
    · rw [hrx, heyx, hexx, mul_one, zero_sub, neg_eq_zero] at hey_eq; exact hlz_ne hey_eq
    · exact hlz_not r hrx hry hrz ((div_eq_iff (hRnz r hrx hry hrz).1).mpr (sub_eq_zero.mp hey_eq))
  have h2w_mem : -(Bw / Cw) ∈ T2_w := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (div_ne_zero one_ne_zero hCw_ne), Finset.mem_univ _⟩, ?_⟩
    intro himg
    obtain ⟨r, hr2, heq⟩ := Finset.mem_image.mp himg
    simp only [R2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or] at hr2
    obtain ⟨hry, hrz, hrw⟩ := hr2
    have hnz2 := he2_nz r hry hrz hrw
    have hcross := (div_eq_iff hnz2.1).mp heq
    have h0 : Aw * e_x r + Bw * e_y r + Cw * e_z r = 0 := by
      simp only [e2_z, e2_y, e2_w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcross
      have hlin : Cw * (e_z r - Zw * (Xw⁻¹ * e_x r)) + Bw * (e_y r - Yw * (Xw⁻¹ * e_x r)) = 0 := by
        rw [hcross]; field_simp [hCw_ne]; ring
      have hid : Aw * e_x r + Bw * e_y r + Cw * e_z r =
          (Cw * (e_z r - Zw * (Xw⁻¹ * e_x r)) + Bw * (e_y r - Yw * (Xw⁻¹ * e_x r))) +
          (Aw * Xw + Bw * Yw + Cw * Zw) * (Xw⁻¹ * e_x r) := by
        field_simp [hXw']; ring
      rw [hid, hlin, hABC_zero, zero_mul, add_zero]
    exact hhw_nz r hrw h0
  have hT2y_eq : T2_y = {lam_y / (Xw - lam_y * Zw)} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show T2_y.card = 1 by change T2_y.card = _ at hT2y1; omega)
    rw [hu] at h2y_mem ⊢; simp only [Finset.mem_singleton] at h2y_mem; rw [h2y_mem]
  have hT2z_eq : T2_z = {-(Yw - lam_z * Xw)} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show T2_z.card = 1 by change T2_z.card = _ at hT2z1; omega)
    rw [hu] at h2z_mem ⊢; simp only [Finset.mem_singleton] at h2z_mem; rw [h2z_mem]
  have hT2w_eq : T2_w = {-(Bw / Cw)} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show T2_w.card = 1 by change T2_w.card = _ at hT2w1; omega)
    rw [hu] at h2w_mem ⊢; simp only [Finset.mem_singleton] at h2w_mem; rw [h2w_mem]
  have hseg2_eq : (lam_y / (Xw - lam_y * Zw)) * (-(Yw - lam_z * Xw)) * (-(Bw / Cw)) = -1 := by
    have h := hseg2
    change (∏ l ∈ T2_y, l) * (∏ m ∈ T2_z, m) * (∏ n ∈ T2_w, n) = -1 at h
    rw [hT2y_eq, hT2z_eq, hT2w_eq] at h; simpa using h

  -- Equation 2: `Cw * (Xw - lam_y * Zw) = -Bw * lam_y * (Yw - lam_z * Xw)`
  have hEq2 : Cw * (Xw - lam_y * Zw) = -(Bw * lam_y * (Yw - lam_z * Xw)) := by
    have h := hseg2_eq
    field_simp [hden_y, hCw_ne] at h
    linear_combination h

  -- Combine `hEq1`, `hEq2`, `hABC_zero`, `hsegre` to get `2 * (lam_x * lam_y * Yw * Zw + Zw * Xw - lam_x * Xw * Yw) = 0`!
  have h2conic : (2 : K) * (lam_x * lam_y * Yw * Zw + Zw * Xw - lam_x * Xw * Yw) = 0 := by
    have hmul : (lam_x * (Xw - lam_y * Zw)) * (Aw * Xw + Bw * Yw + Cw * Zw) = 0 := by
      rw [hABC_zero, mul_zero]
    -- Substitute `Aw * (lam_x * (Xw - lam_y * Zw)) = -Bw * (Zw - lam_x * Yw)` and
    -- `Cw * (Xw - lam_y * Zw) = -Bw * lam_y * (Yw - lam_z * Xw)` (`Bw = 1`)!
    have hA_sub : Aw * (lam_x * (Xw - lam_y * Zw)) = -(Zw - lam_x * Yw) := by
      have : Aw * (lam_x * (Xw - lam_y * Zw)) = -(Aw * (lam_x * (lam_y * Zw - Xw))) := by ring
      rw [this, hEq1]; simp [Bw]
    have hC_sub : Cw * (Xw - lam_y * Zw) = -(lam_y * (Yw - lam_z * Xw)) := by
      rw [hEq2]; simp [Bw]
    have hcomb : -(Zw - lam_x * Yw) * Xw + lam_x * (Xw - lam_y * Zw) * Yw +
        lam_x * (-(lam_y * (Yw - lam_z * Xw))) * Zw = 0 := by
      calc -(Zw - lam_x * Yw) * Xw + lam_x * (Xw - lam_y * Zw) * Yw +
              lam_x * (-(lam_y * (Yw - lam_z * Xw))) * Zw
          = (Aw * (lam_x * (Xw - lam_y * Zw))) * Xw + lam_x * (Xw - lam_y * Zw) * (Bw * Yw) +
              lam_x * (Cw * (Xw - lam_y * Zw)) * Zw := by rw [hA_sub, hC_sub]; simp [Bw]
        _ = (lam_x * (Xw - lam_y * Zw)) * (Aw * Xw + Bw * Yw + Cw * Zw) := by ring
        _ = 0 := hmul
    -- Expand `hcomb` using `lam_x * lam_y * lam_z = -1`:
    have hexpand : -(Zw - lam_x * Yw) * Xw + lam_x * (Xw - lam_y * Zw) * Yw +
        lam_x * (-(lam_y * (Yw - lam_z * Xw))) * Zw =
        -(2 : K) * (lam_x * lam_y * Yw * Zw + Zw * Xw - lam_x * Xw * Yw) := by
      linear_combination (Xw * Zw) * hsegre
    rw [hexpand] at hcomb
    exact neg_eq_zero.mp (by simpa [neg_mul] using hcomb)
  exact (mul_eq_zero.mp h2conic).resolve_left h2

/-- **Segre's Conic Theorem (1955) in Extended-GRS Form**:
    Over any odd-order finite field `K` (`2 ≠ 0`), every `[q + 1, 3]_q` MDS code `C ≤ (ι → K)`
    with any prescribed coordinate `z : ι` equals `extendedGrsSpace 3 u α z` for a nowhere-zero
    scaling `u : ι → K` and an evaluation map `α : ι → K` that is bijective from `ι \ {z}` onto `K`. -/
theorem segre_conic_theorem_odd_q {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 3) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 1) (z : ι) :
    ∃ (u α : ι → K), (∀ r, u r ≠ 0) ∧
      Set.InjOn α {r : ι | r ≠ z} ∧
      (∀ t : K, ∃ r : ι, r ≠ z ∧ α r = t) ∧
      C = extendedGrsSpace 3 u α z := by
  have hq3 : 3 ≤ Fintype.card K := card_ge_three_of_two_ne_zero K h2
  -- Pick two distinct points `x, y ∈ ι \ {z}`
  have hcard_er : 2 ≤ (Finset.univ.erase z).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase z).card by omega)
  have hxz : x ≠ z := (Finset.mem_erase.mp hx).1
  have hcard_er2 : 1 ≤ ((Finset.univ.erase z).erase x).card := by
    rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ.erase z).erase x).card by omega)
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hyz : y ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
  obtain ⟨e_x, e_y, e_z, hexC, heyC, hezC, _, hexx, hexy, hexz, heyx, heyy, heyz,
    hezx, hezy, hezz, hRnz⟩ :=
    exists_mds_three_point_basis C 3 le_rfl hC_dim hmds ∅ rfl x y z
      (Finset.notMem_empty _) (Finset.notMem_empty _) (Finset.notMem_empty _)
      hyx.symm hxz hyz
  obtain ⟨lam_x, lam_y, hlx_ne, hly_ne, hlx_not, hconic⟩ :=
    segre_conic_equation_odd_q h2 C hC_dim hmds hN x y z hyx.symm hxz hyz
      e_x e_y e_z hexC heyC hezC hexx hexy hexz heyx heyy heyz hezx hezy hezz
      (fun r hrx hry hrz => hRnz r (Finset.notMem_empty _) hrx hry hrz)

  -- Define `α` on `ι \ {z}`: `α x = lam_x`, `α y = 0`, `α r = e_z r / e_y r` for `r ∉ {x, y, z}`!
  let α : ι → K := fun r => if r = x then lam_x else if r = y then 0 else e_z r / e_y r
  -- Define nowhere-zero scaling `u`:
  --   `u x = (lam_x * lam_x * lam_y)⁻¹`
  --   `u y = lam_x⁻¹`
  --   `u z = -1`
  --   `u r = e_y r / (lam_x - α r)` for `r ∉ {x, y, z}`
  let u : ι → K := fun r =>
    if r = x then (lam_x * lam_x * lam_y)⁻¹
    else if r = y then lam_x⁻¹
    else if r = z then -1
    else e_y r / (lam_x - e_z r / e_y r)
  have hu_nz : ∀ r, u r ≠ 0 := by
    intro r
    by_cases hrx : r = x
    · rw [hrx]; simp only [u, ↓reduceIte]; exact inv_ne_zero (mul_ne_zero (mul_ne_zero hlx_ne hlx_ne) hly_ne)
    by_cases hry : r = y
    · rw [hry]; simp only [u, hyx, ↓reduceIte]; exact inv_ne_zero hlx_ne
    by_cases hrz : r = z
    · rw [hrz]; simp only [u, hxz.symm, hyz.symm, ↓reduceIte]; exact neg_ne_zero.mpr one_ne_zero
    simp only [u, hrx, hry, hrz, ↓reduceIte]
    have hnz := hRnz r (Finset.notMem_empty _) hrx hry hrz
    exact div_ne_zero hnz.2.1 (sub_ne_zero.mpr (hlx_not r hrx hry hrz).symm)

  -- Injectivity of `α` on `ι \ {z}`:
  have hα_inj : Set.InjOn α {r : ι | r ≠ z} := by
    intro a ha b hb hab
    change a ≠ z at ha; change b ≠ z at hb
    by_cases hax : a = x
    · by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · by_cases hby : b = y
        · rw [hax, hby] at hab; simp only [α, hyx, ↓reduceIte] at hab; exact absurd hab hlx_ne
        · rw [hax] at hab; simp only [α, hbx, hby, ↓reduceIte] at hab
          exact absurd hab.symm (hlx_not b hbx hby hb)
    · by_cases hbx : b = x
      · by_cases hay : a = y
        · rw [hay, hbx] at hab; simp only [α, hyx, ↓reduceIte] at hab; exact absurd hab.symm hlx_ne
        · rw [hbx] at hab; simp only [α, hax, hay, ↓reduceIte] at hab
          exact absurd hab (hlx_not a hax hay ha)
      · by_cases hay : a = y
        · by_cases hby : b = y
          · exact hay.trans hby.symm
          · rw [hay] at hab; simp only [α, hyx, hbx, hby, ↓reduceIte] at hab
            have hnz := hRnz b (Finset.notMem_empty _) hbx hby hb
            exact absurd hab.symm (div_ne_zero hnz.2.2 hnz.2.1)
        · by_cases hby : b = y
          · rw [hby] at hab; simp only [α, hyx, hax, hay, ↓reduceIte] at hab
            have hnz := hRnz a (Finset.notMem_empty _) hax hay ha
            exact absurd hab (div_ne_zero hnz.2.2 hnz.2.1)
          · simp only [α, hax, hay, hbx, hby, ↓reduceIte] at hab
            -- `e_z a / e_y a = e_z b / e_y b` -> `e_z - lam * e_y` vanishes at `x, a, b` -> `a = b`!
            by_contra hne
            let lam : K := e_z a / e_y a
            let v : ι → K := e_z - lam • e_y
            have hvC : v ∈ C := C.sub_mem hezC (C.smul_mem lam heyC)
            have hvne : v ≠ 0 := fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by
              have := congr_fun h0 z; simp [v, hezz, heyz] at this)
            have hnza := hRnz a (Finset.notMem_empty _) hax hay ha
            have hnzb := hRnz b (Finset.notMem_empty _) hbx hby hb
            have hva : v a = 0 := by simp [v, lam, div_mul_cancel₀ _ hnza.2.1]
            have hvb : v b = 0 := by simp [v, lam, hab, div_mul_cancel₀ _ hnzb.2.1]
            have hsub : ({x, a, b} : Finset ι) ⊆ Finset.univ.filter (fun s : ι => v s = 0) := by
              intro s hs; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl | rfl
              · simp [v, hezx, heyx]
              · exact hva
              · exact hvb
            have hle1 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm hax, Ne.symm hbx]),
              Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle1
            have hle2 := hmds v hvC hvne; rw [hC_dim] at hle2; omega

  -- Surjectivity of `α` from `ι \ {z}` onto `K` (since `|(univ.erase z).image α| = |K|`):
  have hα_surj : ∀ t : K, ∃ r : ι, r ≠ z ∧ α r = t := by
    have himg_card : ((Finset.univ.erase z).image α).card = Fintype.card K := by
      rw [Finset.card_image_of_injOn (fun a ha b hb h =>
        hα_inj (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 h),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    have himg_eq : (Finset.univ.erase z).image α = Finset.univ :=
      Finset.eq_univ_of_card _ himg_card
    intro t
    have ht : t ∈ (Finset.univ.erase z).image α := by rw [himg_eq]; exact Finset.mem_univ t
    obtain ⟨r, hr, hrt⟩ := Finset.mem_image.mp ht
    exact ⟨r, (Finset.mem_erase.mp hr).1, hrt⟩

  -- Show `e_x, e_y, e_z ∈ extendedGrsSpace 3 u α z` via polynomials:
  --   `P_x(T) = lam_x * lam_y * T`, `P_y(T) = lam_x - T`, `P_z(T) = T * (lam_x - T)`!
  have hex_mem : e_x ∈ extendedGrsSpace 3 u α z := by
    refine mem_extendedGrsSpace_of_poly 3 (by omega) u α z e_x
      (Polynomial.C (lam_x * lam_y) * Polynomial.X)
      (Or.inr (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp))) ?_ ?_
    · intro r hrz
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      by_cases hrx : r = x
      · rw [hrx, hexx]; simp only [u, α, ↓reduceIte]; field_simp [hlx_ne, hly_ne]
      by_cases hry : r = y
      · rw [hry, hexy]; simp [α, hyx]
      simp only [u, α, hrx, hry, hrz, ↓reduceIte]
      have hnz := hRnz r (Finset.notMem_empty _) hrx hry hrz
      have hden : lam_x - e_z r / e_y r ≠ 0 := sub_ne_zero.mpr (hlx_not r hrx hry hrz).symm
      have hden2 : lam_x * e_y r - e_z r ≠ 0 := by
        intro h0; apply hden; rw [sub_eq_zero]
        exact ((div_eq_iff hnz.2.1).mpr (sub_eq_zero.mp h0).symm).symm
      have hrew : lam_x - e_z r / e_y r = (lam_x * e_y r - e_z r) / e_y r := by
        field_simp [hnz.2.1]
      rw [hrew, div_div_eq_mul_div]
      have hcon := hconic r
      rw [eq_comm, mul_div_assoc', div_mul_div_comm, div_eq_iff (mul_ne_zero hden2 hnz.2.1)]
      linear_combination (e_y r) * hcon
    · rw [hexz]; simp

  have hey_mem : e_y ∈ extendedGrsSpace 3 u α z := by
    refine mem_extendedGrsSpace_of_poly 3 (by omega) u α z e_y
      (Polynomial.C lam_x - Polynomial.X)
      (Or.inr (lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (by simp))) ?_ ?_
    · intro r hrz
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      by_cases hrx : r = x
      · rw [hrx, heyx]; simp [α]
      by_cases hry : r = y
      · rw [hry, heyy]; simp [u, α, hyx, inv_mul_cancel₀ hlx_ne]
      simp only [u, α, hrx, hry, hrz, ↓reduceIte]
      have hden : lam_x - e_z r / e_y r ≠ 0 := sub_ne_zero.mpr (hlx_not r hrx hry hrz).symm
      rw [div_mul_cancel₀ _ hden]
    · rw [heyz]; simp [Polynomial.coeff_X]

  have hez_mem : e_z ∈ extendedGrsSpace 3 u α z := by
    let Pz : Polynomial K := Polynomial.X * (Polynomial.C lam_x - Polynomial.X)
    have hPz_deg : Pz.natDegree < 3 := by
      have h1 : (Polynomial.C lam_x - Polynomial.X).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      calc Pz.natDegree ≤ Polynomial.X.natDegree + (Polynomial.C lam_x - Polynomial.X).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 1 := by rw [Polynomial.natDegree_X]; omega
        _ < 3 := by omega
    refine mem_extendedGrsSpace_of_poly 3 (by omega) u α z e_z Pz (Or.inr hPz_deg) ?_ ?_
    · intro r hrz
      simp only [Pz, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      by_cases hrx : r = x
      · rw [hrx, hezx]; simp [α]
      by_cases hry : r = y
      · rw [hry, hezy]; simp [α, hyx]
      simp only [u, α, hrx, hry, hrz, ↓reduceIte]
      have hnz := hRnz r (Finset.notMem_empty _) hrx hry hrz
      have hden : lam_x - e_z r / e_y r ≠ 0 := sub_ne_zero.mpr (hlx_not r hrx hry hrz).symm
      have hden2 : lam_x * e_y r - e_z r ≠ 0 := by
        intro h0; apply hden; rw [sub_eq_zero]
        exact ((div_eq_iff hnz.2.1).mpr (sub_eq_zero.mp h0).symm).symm
      have hrew : lam_x - e_z r / e_y r = (lam_x * e_y r - e_z r) / e_y r := by
        field_simp [hnz.2.1]
      rw [hrew]
      have hden3 : e_y r * lam_x - e_z r ≠ 0 := by rwa [mul_comm]
      field_simp [hnz.2.1, hden2, hden3]
    · rw [hezz]
      have hcoeff : Pz.coeff 2 = -1 := by
        have hrew : Pz = Polynomial.C lam_x * Polynomial.X - Polynomial.X ^ 2 := by
          simp only [Pz]; ring
        rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        simp
      simp [u, hxz.symm, hyz.symm, hcoeff]

  -- `span {e_x, e_y, e_z} = C` (linearly independent on `{x, y, z}`, dim 3), hence `C = extendedGrsSpace 3 u α z`!
  let B3 : Fin 3 → (ι → K) := fun idx => match idx with | 0 => e_x | 1 => e_y | 2 => e_z
  have hli : LinearIndependent K B3 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hx0 := congr_fun hc x
    have hy0 := congr_fun hc y
    have hz0 := congr_fun hc z
    simp only [Fin.sum_univ_three, B3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hexx, hexy, hexz, heyx, heyy, heyz, hezx, hezy, hezz, mul_one, mul_zero,
      add_zero, zero_add] at hx0 hy0 hz0
    intro idx; fin_cases idx; exact hx0; exact hy0; exact hz0
  have hspan_le_C : Submodule.span K (Set.range B3) ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    fin_cases idx; exact hexC; exact heyC; exact hezC
  have hspan_eq_C : Submodule.span K (Set.range B3) = C :=
    Submodule.eq_of_le_of_finrank_eq hspan_le_C (by rw [finrank_span_eq_card hli, Fintype.card_fin, hC_dim])
  have hC_le_ext : C ≤ extendedGrsSpace 3 u α z := by
    rw [← hspan_eq_C, Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    fin_cases idx; exact hex_mem; exact hey_mem; exact hez_mem
  have hext_le3 : Module.finrank K (extendedGrsSpace 3 u α z) ≤ 3 := by
    unfold extendedGrsSpace
    let bfn : Fin 3 → (ι → K) := fun m r =>
      if r = z then (if m.1 = 3 - 1 then u z else 0) else u r * (α r) ^ m.1
    have h1 : Module.finrank K (Submodule.span K (Set.range bfn)) ≤
        (Set.range bfn).toFinset.card := by simpa using finrank_span_le_card (Set.range bfn)
    have h2 : (Set.range bfn).toFinset.card ≤ 3 := by
      rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)
    exact le_trans h1 h2
  have hC_eq_ext : C = extendedGrsSpace 3 u α z :=
    Submodule.eq_of_le_of_finrank_eq hC_le_ext (by
      have := Submodule.finrank_mono hC_le_ext; omega)
  exact ⟨u, α, hu_nz, hα_inj, hα_surj, hC_eq_ext⟩

/-! ### Part 3: Odd-`q`, `k = 4` MDS Conjecture (`no_mds_q_plus_2_dim_4_odd_q`) -/

/-- Helper: 1-point shortening of an `[n, k]` MDS code (`k ≥ 2`) is an `[n - 1, k - 1]` MDS code. -/
lemma isMDS_one_point_shortening {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 2 ≤ k) (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C) (i : ι) (hkN : k ≤ Fintype.card ι) :
    let E : Finset ι := Finset.univ.erase i
    let Ci : Submodule K (E → K) :=
      (C ⊓ LinearMap.ker (LinearMap.proj i)).map (restrictLM (Subtype.val : E → ι))
    Module.finrank K Ci = k - 1 ∧ IsMDS Ci := by
  intro E Ci
  let K_i : Submodule K (ι → K) := C ⊓ LinearMap.ker (LinearMap.proj i)
  let ev_i : C →ₗ[K] K := (LinearMap.proj i).comp C.subtype
  have hker_eq : (LinearMap.ker ev_i).map C.subtype = K_i := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, ev_i, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.proj_apply, K_i, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨u, hu⟩, h0, rfl⟩; exact ⟨hu, h0⟩
    · rintro ⟨hvC, hv0⟩; exact ⟨⟨v, hvC⟩, hv0, rfl⟩
  have hKi_dim : Module.finrank K K_i = k - 1 := by
    have hsurj : LinearMap.range ev_i = ⊤ := by
      rw [Submodule.eq_top_iff']
      -- Pick a codeword nonzero at `i` via `exists_mds_minWeight_normalized`!
      have hcard_er : k - 1 ≤ (Finset.univ.erase i).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_er
      have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl
      obtain ⟨e, heC, _, hei, _⟩ := exists_mds_minWeight_normalized C k (by omega) hC_dim hmds S hS_card i hiS
      intro c
      refine ⟨c • ⟨e, heC⟩, ?_⟩
      simp [ev_i, hei]
    have hrn := LinearMap.finrank_range_add_finrank_ker ev_i
    rw [hsurj, finrank_top, Module.finrank_self, hC_dim] at hrn
    rw [← hker_eq, Submodule.finrank_map_subtype_eq]
    omega
  have hres_inj : Function.Injective ((restrictLM (Subtype.val : E → ι)).domRestrict K_i) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ h0
    apply Subtype.ext
    ext a
    by_cases hai : a = i
    · rw [hai]; exact hv.2
    · exact congr_fun h0 ⟨a, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩⟩
  have hCi_dim : Module.finrank K Ci = k - 1 := by
    have hmap : Ci = LinearMap.range ((restrictLM (Subtype.val : E → ι)).domRestrict K_i) := by
      ext w; simp only [Ci, K_i, Submodule.mem_map, LinearMap.mem_range, LinearMap.domRestrict_apply,
        Subtype.exists, exists_prop]
    rw [hmap, LinearMap.finrank_range_of_inj hres_inj, hKi_dim]
  refine ⟨hCi_dim, ?_⟩
  intro w hw hwne
  rw [hCi_dim]
  obtain ⟨v, hvKi, rfl⟩ := Submodule.mem_map.mp hw
  have hvne : v ≠ 0 := fun h => hwne (by rw [h, map_zero])
  have hsub : insert i ((Finset.univ.filter fun a : E => v a.1 = 0).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆
      Finset.univ.filter fun a : ι => v a = 0 := by
    intro a ha
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact hvKi.2
    · obtain ⟨⟨b, hb⟩, hbf, rfl⟩ := Finset.mem_map.mp hmem
      exact (Finset.mem_filter.mp hbf).2
  have hi_not : i ∉ (Finset.univ.filter fun a : E => v a.1 = 0).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro h
    obtain ⟨⟨b, hb⟩, _, hbi⟩ := Finset.mem_map.mp h
    exact (Finset.mem_erase.mp hb).1 hbi
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi_not, Finset.card_map] at hle1
  have hle2 := hmds v hvKi.1 hvne
  rw [hC_dim] at hle2
  change (Finset.univ.filter fun a : E => v a.1 = 0).card ≤ k - 1 - 1
  omega

/-- **Odd-`q`, `k = 4` MDS Conjecture (`q ≥ 5`)**:
    Over any odd-order finite field `K` with `5 ≤ |K|`, there is no `[q + 2, 4]_q` MDS code! -/
theorem no_mds_q_plus_2_dim_4_odd_q {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0) (hq5 : 5 ≤ Fintype.card K)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 4) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False := by
  -- Pick two distinct coordinates `i ≠ j`
  obtain ⟨i, _⟩ := Finset.card_pos.mp (show 0 < (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase i).card by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hij : i ≠ j := hji.symm

  -- Shorten `C` at `i` -> `[q + 1, 3]_q` MDS code `Ci` on `Ei = univ.erase i`
  let Ei : Finset ι := Finset.univ.erase i
  let Ci : Submodule K (Ei → K) :=
    (C ⊓ LinearMap.ker (LinearMap.proj i)).map (restrictLM (Subtype.val : Ei → ι))
  obtain ⟨hCi_dim, hCi_mds⟩ := isMDS_one_point_shortening C 4 (by omega) hC_dim hmds i (by omega)
  have hEi_card : Fintype.card Ei = Fintype.card K + 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  let j_in_Ei : Ei := ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
  obtain ⟨ui, α, hui_nz, hα_inj, hα_surj, hCi_ext⟩ :=
    segre_conic_theorem_odd_q h2 Ci (by omega) hCi_mds hEi_card j_in_Ei

  -- Shorten `C` at `j` -> `[q + 1, 3]_q` MDS code `Cj` on `Ej = univ.erase j`
  let Ej : Finset ι := Finset.univ.erase j
  let Cj : Submodule K (Ej → K) :=
    (C ⊓ LinearMap.ker (LinearMap.proj j)).map (restrictLM (Subtype.val : Ej → ι))
  obtain ⟨hCj_dim, hCj_mds⟩ := isMDS_one_point_shortening C 4 (by omega) hC_dim hmds j (by omega)
  have hEj_card : Fintype.card Ej = Fintype.card K + 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  let i_in_Ej : Ej := ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
  obtain ⟨uj, β, huj_nz, hβ_inj, hβ_surj, hCj_ext⟩ :=
    segre_conic_theorem_odd_q h2 Cj (by omega) hCj_mds hEj_card i_in_Ej

  -- Lift codewords from `extendedGrsSpace 3 ui α j_in_Ei` back to `C` (vanishing at `i`):
  have lift_Ci : ∀ f : Polynomial K, (f = 0 ∨ f.natDegree < 3) →
      ∃ v ∈ C, v i = 0 ∧ v j = ui j_in_Ei * f.coeff 2 ∧
        ∀ (r : Ei), r ≠ j_in_Ei → v r.1 = ui r * f.eval (α r) := by
    intro f hf
    let w : Ei → K := fun r => if r = j_in_Ei then ui j_in_Ei * f.coeff 2 else ui r * f.eval (α r)
    have hw_ext : w ∈ extendedGrsSpace 3 ui α j_in_Ei :=
      mem_extendedGrsSpace_of_poly 3 (by omega) ui α j_in_Ei w f hf
        (fun r hr => by simp [w, hr]) (by simp [w])
    rw [← hCi_ext] at hw_ext
    obtain ⟨v, ⟨hvC, hvi⟩, hv_eq⟩ := Submodule.mem_map.mp hw_ext
    refine ⟨v, hvC, hvi, ?_, ?_⟩
    · have h := congr_fun hv_eq j_in_Ei; simpa [w, restrictLM, j_in_Ei] using h
    · intro r hr; have h := congr_fun hv_eq r; simpa [w, restrictLM, hr] using h

  -- Lift codewords from `extendedGrsSpace 3 uj β i_in_Ej` back to `C` (vanishing at `j`):
  have lift_Cj : ∀ g : Polynomial K, (g = 0 ∨ g.natDegree < 3) →
      ∃ v ∈ C, v j = 0 ∧ v i = uj i_in_Ej * g.coeff 2 ∧
        ∀ (r : Ej), r ≠ i_in_Ej → v r.1 = uj r * g.eval (β r) := by
    intro g hg
    let w : Ej → K := fun r => if r = i_in_Ej then uj i_in_Ej * g.coeff 2 else uj r * g.eval (β r)
    have hw_ext : w ∈ extendedGrsSpace 3 uj β i_in_Ej :=
      mem_extendedGrsSpace_of_poly 3 (by omega) uj β i_in_Ej w g hg
        (fun r hr => by simp [w, hr]) (by simp [w])
    rw [← hCj_ext] at hw_ext
    obtain ⟨v, ⟨hvC, hvj⟩, hv_eq⟩ := Submodule.mem_map.mp hw_ext
    refine ⟨v, hvC, hvj, ?_, ?_⟩
    · have h := congr_fun hv_eq i_in_Ej; simpa [w, restrictLM, i_in_Ej] using h
    · intro r hr; have h := congr_fun hv_eq r; simpa [w, restrictLM, hr] using h

  -- Helper: any codeword `v ∈ C` vanishing at `i` and `j` has `v|_{Ej} ∈ Cj` represented by deg `< 2` in `β`!
  have repr_in_Cj : ∀ v ∈ C, v i = 0 → v j = 0 →
      ∃ c0 c1 : K, ∀ (r : Ej), r ≠ i_in_Ej → v r.1 = uj r * (c0 + c1 * β r) := by
    intro v hvC hvi hvj
    have hw : restrictLM (Subtype.val : Ej → ι) v ∈ extendedGrsSpace 3 uj β i_in_Ej := by
      rw [← hCj_ext]
      exact Submodule.mem_map.mpr ⟨v, ⟨hvC, hvj⟩, rfl⟩
    -- Express `w` as a linear combination of the 3 generators of `extendedGrsSpace 3 uj β i_in_Ej`!
    unfold extendedGrsSpace at hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, hc⟩ := hw
    have hc2 : c 2 = 0 := by
      have hi_val := congr_fun hc i_in_Ej
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ↓reduceIte, restrictLM, LinearMap.coe_mk, AddHom.coe_mk, i_in_Ej] at hi_val
      have h0 : c 2 * uj i_in_Ej = 0 := by simpa [hvi] using hi_val
      exact (mul_eq_zero.mp h0).resolve_right (huj_nz i_in_Ej)
    refine ⟨c 0, c 1, fun r hr => ?_⟩
    have hr_val := congr_fun hc r
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr, ↓reduceIte,
      hc2, zero_mul, add_zero, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one,
      restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at hr_val
    rw [← hr_val]; ring

  -- Step 1: Lift `f = 1` from `Ci` -> lies in `C_i ∩ C_j`, so `ui r = uj r * (c0 + c1 * β r)` on `S`!
  obtain ⟨v0, hv0C, hv0i, hv0j, hv0S⟩ := lift_Ci 1 (Or.inr (by simp))
  simp only [Polynomial.coeff_one, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero] at hv0j
  obtain ⟨c0, c1, hv0_β⟩ := repr_in_Cj v0 hv0C hv0i hv0j
  -- Because `β` is surjective onto `K` on `Ej \ {i_in_Ej}` and `ui` is nowhere-zero, `c1 = 0` and `c0 ≠ 0`!
  have hc1_zero : c1 = 0 := by
    by_contra hc1_ne
    obtain ⟨r_ej, hr_ne, hβ_eq⟩ := hβ_surj (-(c0 / c1))
    have hr_i : r_ej.1 ≠ i := fun h => hr_ne (Subtype.ext h)
    let r_ei : Ei := ⟨r_ej.1, Finset.mem_erase.mpr ⟨hr_i, Finset.mem_univ _⟩⟩
    have hr_j : r_ei ≠ j_in_Ei := fun h => (Finset.mem_erase.mp r_ej.2).1 (congr_arg Subtype.val h)
    have h1 := hv0S r_ei hr_j
    have h2 := hv0_β r_ej hr_ne
    simp only [Polynomial.eval_one, mul_one] at h1
    rw [hβ_eq] at h2
    have hzero : c0 + c1 * -(c0 / c1) = 0 := by field_simp [hc1_ne]; ring
    rw [hzero, mul_zero] at h2
    exact hui_nz r_ei (h1.symm.trans h2)
  have hc0_ne : c0 ≠ 0 := by
    obtain ⟨r_ej, hr_ne, _⟩ := hβ_surj 0
    have hr_i : r_ej.1 ≠ i := fun h => hr_ne (Subtype.ext h)
    let r_ei : Ei := ⟨r_ej.1, Finset.mem_erase.mpr ⟨hr_i, Finset.mem_univ _⟩⟩
    have hr_j : r_ei ≠ j_in_Ei := fun h => (Finset.mem_erase.mp r_ej.2).1 (congr_arg Subtype.val h)
    have h1 := hv0S r_ei hr_j
    have h2 := hv0_β r_ej hr_ne
    simp only [Polynomial.eval_one, mul_one, hc1_zero, zero_mul, add_zero] at h1 h2
    intro h0; rw [h0, mul_zero] at h2; exact hui_nz r_ei (h1.symm.trans h2)

  -- Step 2: Lift `f = X` from `Ci` -> lies in `C_i ∩ C_j`, giving `α r = a * β r + b` on `S`!
  obtain ⟨v1, hv1C, hv1i, hv1j, hv1S⟩ := lift_Ci Polynomial.X (Or.inr (by simp))
  simp only [Polynomial.coeff_X, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero] at hv1j
  obtain ⟨d0, d1, hv1_β⟩ := repr_in_Cj v1 hv1C hv1i hv1j
  let a : K := d1 / c0
  let b : K := d0 / c0
  have hrel : ∀ (r_ei : Ei) (r_ej : Ej), r_ei.1 = r_ej.1 →
      r_ei ≠ j_in_Ei → r_ej ≠ i_in_Ej →
      ui r_ei = c0 * uj r_ej ∧ α r_ei = a * β r_ej + b := by
    intro r_ei r_ej heq hrej hrei
    have h0a := hv0S r_ei hrej
    have h0b := hv0_β r_ej hrei
    simp only [Polynomial.eval_one, mul_one, hc1_zero, zero_mul, add_zero] at h0a h0b
    rw [heq] at h0a
    have hui_eq : ui r_ei = c0 * uj r_ej := by rw [← h0a, h0b]; ring
    have h1a := hv1S r_ei hrej
    have h1b := hv1_β r_ej hrei
    simp only [Polynomial.eval_X] at h1a
    rw [heq] at h1a
    have hα_eq : α r_ei = a * β r_ej + b := by
      have hmul : (c0 * uj r_ej) * α r_ei = uj r_ej * (d0 + d1 * β r_ej) := by
        rw [← hui_eq, ← h1a, h1b]
      have hcancel : c0 * α r_ei = d0 + d1 * β r_ej := by
        apply mul_left_cancel₀ (huj_nz r_ej)
        calc uj r_ej * (c0 * α r_ei) = (c0 * uj r_ej) * α r_ei := by ring
          _ = uj r_ej * (d0 + d1 * β r_ej) := hmul
      simp only [a, b]; field_simp [hc0_ne]; linear_combination hcancel
    exact ⟨hui_eq, hα_eq⟩

  -- Step 3: Lift `X^2` from `Ci` and `c0 * (a X + b)^2` from `Cj`; their difference vanishes on ALL of `S` (`|S| = q ≥ 5`),
  -- yet is nonzero at `j` -> contradicts `IsMDS C` (at most `3` zeros)!
  obtain ⟨wi, hwiC, hwii, hwij, hwiS⟩ := lift_Ci (Polynomial.X ^ 2) (Or.inr (by simp))
  let g_quad : Polynomial K := Polynomial.C c0 * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ 2
  have hg_deg : g_quad = 0 ∨ g_quad.natDegree < 3 := by
    by_cases h0 : g_quad = 0
    · exact Or.inl h0
    · right
      have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
      calc g_quad.natDegree
          ≤ ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ 2).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ 2 * (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hlin
        _ < 3 := by omega
  obtain ⟨wj, hwjC, hwjj, _, hwjS⟩ := lift_Cj g_quad hg_deg
  let w : ι → K := wi - wj
  have hwC : w ∈ C := C.sub_mem hwiC hwjC
  have hwne : w ≠ 0 := by
    intro h0
    have hj0 : w j = 0 := by rw [h0]; rfl
    simp only [w, Pi.sub_apply, hwjj, sub_zero] at hj0
    rw [hwij, Polynomial.coeff_X_pow] at hj0
    simp only [↓reduceIte, mul_one] at hj0
    exact hui_nz j_in_Ei hj0
  let S : Finset ι := (Finset.univ.erase i).erase j
  have hS_sub : S ⊆ Finset.univ.filter (fun r : ι => w r = 0) := by
    intro r hr
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    let r_ei : Ei := ⟨r, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩
    let r_ej : Ej := ⟨r, Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩⟩
    have hrej : r_ei ≠ j_in_Ei := fun h => hrj (congr_arg Subtype.val h)
    have hrei : r_ej ≠ i_in_Ej := fun h => hri (congr_arg Subtype.val h)
    obtain ⟨hui_eq, hα_eq⟩ := hrel r_ei r_ej rfl hrej hrei
    have h1 := hwiS r_ei hrej
    have h2 := hwjS r_ej hrei
    simp only [w, Pi.sub_apply]
    change wi r_ei.1 - wj r_ej.1 = 0
    rw [h1, h2]
    simp only [g_quad, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, hui_eq, hα_eq]
    ring
  have hS_card : S.card = Fintype.card K := by
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]; omega
  have hle1 := Finset.card_le_card hS_sub
  rw [hS_card] at hle1
  have hle2 := hmds w hwC hwne
  rw [hC_dim] at hle2
  omega

end FiniteFieldFermat.SegreConicMDS
