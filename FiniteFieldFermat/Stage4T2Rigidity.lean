import FiniteFieldFermat.Stage4CremonaCastelnuovo
import FiniteFieldFermat.Stage4StarTensorReduction

/-!
# Stage 4 Link 2 (T2 + Global RNC Gluing & MDS Bound)

Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Global RNC Gluing & MDS Bound (ALL `r ≥ 2`, ANY finite field `F`)**:
   - `local_rnc_implies_global_rnc`: If an MDS arc `S ⊆ P^r(F)` (`|S| ≥ r + 4`) has every
     `(r + 4)`-subset lying on a rational normal curve (`OnRNCOn T v`), then the ENTIRE arc `S`
     lies on a single rational normal curve (`OnRNCOn S v`).
   - `onRNCOn_card_le_add_one`: Any MDS arc `S` (`r + 1 ≤ |S|`) on an RNC over a finite field `F`
     satisfies `|S| ≤ |F| + 1` (the MDS conjecture upper bound `n ≤ q + 1`).
   - `local_rnc_implies_mds_bound`: Combining the two, local `(r + 4)`-subset RNC membership
     implies `|S| ≤ |F| + 1`.

2. **Theorem T2 for `r = 2`, `N = 6` (ANY field `F` with `char(F) ≠ 2`, including ALL char 3 fields)**:
   - `simplex_S2_P2_six_conic_of_nonzero`: In simplex coordinates `e_0, e_1, e_2, p_0 = (1,1,1),
     p_1 = (1,a,b), p_2 = (1,c,d)`, cross-term elimination reduces `S_2(6 pts)` directly (without
     division) to a `3 × 3` system `M_3` on `(x_{p_0,p_1}, x_{p_0,p_2}, x_{p_1,p_2})` whose exact
     determinant is
       `8 * (a*d - a - b*c + b + c - d)^2 * (a*b*c - a*b*d - a*c*d + a*d + b*c*d - b*c)`.
     Thus any nonzero solution forces the Cremona collinearity / conic condition.
   - `char_ne_two_S2_P2_six_implies_onRNCOn`: Coordinate-free Theorem T2 for `r = 2, N = 6` over
     any field with `(2 : F) ≠ 0` and arbitrary nonzero annihilating linear forms `α`.
   - `char_ne_two_local_S2_P2_implies_mds_bound`: End-to-end MDS bound `|S| ≤ |F| + 1` in `P^2(F)`
     from local 6-subset `S_2` nonvanishing.
-/

open Finset BigOperators FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.Stage4FanBoundary FiniteFieldFermat.Stage4CastelnuovoGluing
  FiniteFieldFermat.Stage4CremonaCastelnuovo FiniteFieldFermat.Stage4StarTensorReduction

namespace FiniteFieldFermat.Stage4T2Rigidity

/-! ### Section 1: Global RNC Gluing and MDS Upper Bound `|S| ≤ q + 1` (ALL `r ≥ 2`) -/

section GlobalGluingAndMDSBound

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Global RNC Gluing Theorem (ALL `r ≥ 2`, Arbitrary Field `F`)**:
    If `v : S → F^(r+1)` is an MDS arc with `r + 4 ≤ S.card`, and EVERY `(r + 4)`-subset
    `T ⊆ S` lies on a rational normal curve (`OnRNCOn T v`), then the ENTIRE arc `S` lies on
    a single rational normal curve (`OnRNCOn S v`). -/
theorem local_rnc_implies_global_rnc {r : ℕ} (hr2 : 2 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (hScard : r + 4 ≤ S.card)
    (hlocal : ∀ T : Finset X, T ⊆ S → T.card = r + 4 → OnRNCOn T v) :
    OnRNCOn S v := by
  obtain ⟨R, hRS, hRcard⟩ := Finset.exists_subset_card_eq (by omega : r + 3 ≤ S.card)
  let eqR : Fin (r + 3) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
  let e : Fin (r + 1) → X := fun k => (eqR ⟨k.val, by omega⟩).val
  let p₀ : X := (eqR ⟨r + 1, by omega⟩).val
  let p₁ : X := (eqR ⟨r + 2, by omega⟩).val
  have he_inj : Function.Injective e := by
    intro k₁ k₂ h
    have hval := eqR.injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val hval)
  have he_mem : ∀ k, e k ∈ S := fun k => hRS (eqR ⟨k.val, by omega⟩).property
  have hp₀_mem : p₀ ∈ S := hRS (eqR ⟨r + 1, by omega⟩).property
  have hp₁_mem : p₁ ∈ S := hRS (eqR ⟨r + 2, by omega⟩).property
  have hp₀_ne : ∀ k, p₀ ≠ e k := by
    intro k h
    have hval := congrArg Fin.val (eqR.injective (Subtype.ext h))
    dsimp only at hval; omega
  have hp₁_ne : ∀ k, p₁ ≠ e k := by
    intro k h
    have hval := congrArg Fin.val (eqR.injective (Subtype.ext h))
    dsimp only at hval; omega
  have hp₁_ne_p₀ : p₁ ≠ p₀ := by
    intro h
    have hval := congrArg Fin.val (eqR.injective (Subtype.ext h))
    dsimp only at hval; omega
  obtain ⟨A, hA_unit, he_std, hp₀_ones, hnz, hinj⟩ :=
    exists_simplex_normalization_of_isArc hv e he_inj he_mem p₀ hp₀_mem hp₀_ne
  let w : X → (Fin (r + 1) → F) := fun x => A.mulVec (v x)
  have hEqS := cremona_castelnuovo_simplex_equiv hr2 (S := S) (v := w) e p₀ p₁
    he_mem hp₀_mem hp₁_mem he_std ⟨1, one_ne_zero, by simp [w, hp₀_ones]⟩
    (hnz p₁ hp₁_mem hp₁_ne) (hinj p₁ hp₁_mem hp₁_ne hp₁_ne_p₀)
    (fun x hx he _ => hnz x hx he)
  rw [← onRNCOn_mulVec_iff hA_unit]
  refine hEqS.1.mpr fun x hx hxe hxp₀ => ?_
  by_cases hxp₁ : x = p₁
  · subst hxp₁
    exact ⟨0, 1, fun k => by simp⟩
  · have hxR : x ∉ R := by
      intro hxR_mem
      let j : Fin (r + 3) := eqR.symm ⟨x, hxR_mem⟩
      have hj : (eqR j).val = x := by simp [j]
      by_cases hj1 : j.val < r + 1
      · exact hxe ⟨j.val, hj1⟩ (by simpa [e] using hj.symm)
      · by_cases hj2 : j.val = r + 1
        · have : j = ⟨r + 1, by omega⟩ := Fin.ext hj2
          rw [this] at hj; exact hxp₀ hj.symm
        · have hj_eq : j.val = r + 2 := by have := j.isLt; omega
          have : j = ⟨r + 2, by omega⟩ := Fin.ext hj_eq
          rw [this] at hj; exact hxp₁ hj.symm
    let T : Finset X := insert x R
    have hTS : T ⊆ S := insert_subset hx hRS
    have hTcard : T.card = r + 4 := by rw [card_insert_of_notMem hxR, hRcard]
    have hT_rnc : OnRNCOn T w := (onRNCOn_mulVec_iff hA_unit).mpr (hlocal T hTS hTcard)
    have he_memT : ∀ k, e k ∈ T := fun k => mem_insert_of_mem (eqR ⟨k.val, by omega⟩).property
    have hp₀_memT : p₀ ∈ T := mem_insert_of_mem (eqR ⟨r + 1, by omega⟩).property
    have hp₁_memT : p₁ ∈ T := mem_insert_of_mem (eqR ⟨r + 2, by omega⟩).property
    have hEqT := cremona_castelnuovo_simplex_equiv hr2 (S := T) (v := w) e p₀ p₁
      he_memT hp₀_memT hp₁_memT he_std ⟨1, one_ne_zero, by simp [w, hp₀_ones]⟩
      (hnz p₁ hp₁_mem hp₁_ne) (hinj p₁ hp₁_mem hp₁_ne hp₁_ne_p₀)
      (fun y hy hy_e _ => hnz y (hTS hy) hy_e)
    exact hEqT.1.mp hT_rnc x (mem_insert_self x R) hxe hxp₀

/-- **MDS Bound for Rational Normal Curve Arcs (`|S| ≤ q + 1`, ALL `r ≥ 1`, Any Finite Field `F`)**:
    Any MDS arc `S` (`r + 1 ≤ S.card`) in `P^r(F)` (`F` finite) that lies on a rational normal
    curve (`OnRNCOn S v`) has size at most `|F| + 1`. -/
theorem onRNCOn_card_le_add_one [Fintype F] {r : ℕ} (hr1 : 1 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (hScard : r + 1 ≤ S.card) (hRNC : OnRNCOn S v) :
    S.card ≤ Fintype.card F + 1 := by
  classical
  rcases hRNC with ⟨M, _hM, hpt⟩
  -- For each x ∈ S, choose (p_x, c_x) with p_x ≠ (0,0), c_x ≠ 0, v x = c_x • M.mulVec (veroneseVec r p_x)
  let param : S → F × F := fun x => Classical.choose (hpt x.1 x.2)
  let scale : S → F := fun x => Classical.choose (Classical.choose_spec (hpt x.1 x.2))
  have hspec : ∀ x : S,
      param x ≠ (0, 0) ∧ scale x ≠ 0 ∧ v x.1 = scale x • M.mulVec (veroneseVec r (param x)) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hpt x.1 x.2))
  -- Map x ∈ S to P^1(F) ≃ Option F via (a, b) ↦ if b = 0 then none else some (a / b)
  let φ : S → Option F := fun x =>
    if (param x).2 = 0 then none else some ((param x).1 / (param x).2)
  have hφ_inj : Function.Injective φ := by
    intro x y hEq
    by_contra hne
    have hxy : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    obtain ⟨hpx_ne, hcx_ne, hvx⟩ := hspec x
    obtain ⟨hpy_ne, hcy_ne, hvy⟩ := hspec y
    have hsmul_p : ∃ μ : F, μ ≠ 0 ∧ param x = (μ * (param y).1, μ * (param y).2) := by
      dsimp only [φ] at hEq
      by_cases hbx : (param x).2 = 0 <;> by_cases hby : (param y).2 = 0
      · have hax : (param x).1 ≠ 0 := fun h => hpx_ne (Prod.ext h hbx)
        have hay : (param y).1 ≠ 0 := fun h => hpy_ne (Prod.ext h hby)
        refine ⟨(param x).1 / (param y).1, div_ne_zero hax hay, ?_⟩
        exact Prod.ext (by field_simp) (by simp [hbx, hby])
      · simp [hbx, hby] at hEq
      · simp [hbx, hby] at hEq
      · simp only [hbx, hby, ↓reduceIte, Option.some.injEq] at hEq
        refine ⟨(param x).2 / (param y).2, div_ne_zero hbx hby, ?_⟩
        refine Prod.ext ?_ (by field_simp)
        calc (param x).1 = ((param x).1 / (param x).2) * (param x).2 := by field_simp
          _ = ((param y).1 / (param y).2) * (param x).2 := by rw [hEq]
          _ = (param x).2 / (param y).2 * (param y).1 := by ring
    rcases hsmul_p with ⟨μ, hμ, hpEq⟩
    have hv_rel : v x.1 = (scale x * μ ^ r * (scale y)⁻¹) • v y.1 := by
      rw [hvx, hvy, hpEq, veroneseVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
      congr 1
      field_simp [hcy_ne]
    exact arc_pairwise_not_smul hr1 hv hScard x.2 y.2 hxy _ hv_rel
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Option F) := Fintype.card_le_of_injective φ hφ_inj
    _ = Fintype.card F + 1 := Fintype.card_option

/-- **Local-RNC to MDS Conjecture Bound (`|S| ≤ q + 1`, ALL `r ≥ 2`, Any Finite Field `F`)**:
    If an MDS arc `S` (`r + 4 ≤ S.card`) in `P^r(F)` (`F` finite) has every `(r + 4)`-subset
    lying on an RNC, then `S.card ≤ Fintype.card F + 1`. -/
theorem local_rnc_implies_mds_bound [Fintype F] {r : ℕ} (hr2 : 2 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (hScard : r + 4 ≤ S.card)
    (hlocal : ∀ T : Finset X, T ⊆ S → T.card = r + 4 → OnRNCOn T v) :
    S.card ≤ Fintype.card F + 1 :=
  onRNCOn_card_le_add_one (by omega) hv (by omega) (local_rnc_implies_global_rnc hr2 hv hScard hlocal)

end GlobalGluingAndMDSBound

/-! ### Section 2: Theorem T2 for `r = 2, N = 6` (`char(F) ≠ 2`, Pure Simplex Elimination) -/

section TheoremT2P2Six

variable {F : Type*} [Field F]

/-- Canonical 2-point cofactor linear form `cofForm u w (z) = det [u, w, z]` on `F^3`. -/
def cofForm (u w : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F where
  toFun z :=
    (u 1 * w 2 - u 2 * w 1) * z 0
    - (u 0 * w 2 - u 2 * w 0) * z 1
    + (u 0 * w 1 - u 1 * w 0) * z 2
  map_add' z₁ z₂ := by simp only [Pi.add_apply]; ring
  map_smul' c z := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma cofForm_self_left (u w : Fin 3 → F) : cofForm u w u = 0 := by
  simp only [cofForm, LinearMap.coe_mk, AddHom.coe_mk]; ring

lemma cofForm_self_right (u w : Fin 3 → F) : cofForm u w w = 0 := by
  simp only [cofForm, LinearMap.coe_mk, AddHom.coe_mk]; ring

lemma cofForm_swap (u w z : Fin 3 → F) : cofForm w u z = -cofForm u w z := by
  simp only [cofForm, LinearMap.coe_mk, AddHom.coe_mk]; ring

set_option maxHeartbeats 800000 in
/-- **Pure Algebraic Core of Theorem T2 (`r = 2, N = 6`, ANY field with `(2 : F) ≠ 0`)**:
    For the 6 simplex-normalized points in `P^2(F)`:
      `v 0 = (1,0,0), v 1 = (0,1,0), v 2 = (0,0,1), v 3 = (1,1,1), v 4 = (1,a,b), v 5 = (1,c,d)`
    forming an arc (`a, b, c, d ≠ 0` and `det(v_3, v_4, v_5) = a*d - a - b*c + b + c - d ≠ 0`),
    if symmetric weights `x : Fin 6 → Fin 6 → F` (`x i j = x j i`) satisfy the `S_2` quadratic
    star-tensor equations at all 6 points and `x i₀ j₀ ≠ 0` for some `i₀ ≠ j₀`, then the
    conic / Cremona collinearity polynomial vanishes:
      `a*b*c - a*b*d - a*c*d + a*d + b*c*d - b*c = 0`. -/
theorem simplex_S2_P2_six_conic_of_nonzero (h2 : (2 : F) ≠ 0)
    (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hdet345 : a * d - a - b * c + b + c - d ≠ 0)
    (x : Fin 6 → Fin 6 → F) (hsym : ∀ i j, x i j = x j i)
    (hS2 : ∀ i : Fin 6, ∀ u v : Fin 3,
      let pts : Fin 6 → (Fin 3 → F) := ![
        ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c, d]]
      ∑ j ∈ (univ : Finset (Fin 6)).erase i,
        x i j * cofForm (pts i) (pts j) (Pi.single u 1) * cofForm (pts i) (pts j) (Pi.single v 1) = 0)
    (h_nz : ∃ i j : Fin 6, i ≠ j ∧ x i j ≠ 0) :
    a * b * c - a * b * d - a * c * d + a * d + b * c * d - b * c = 0 := by
  -- Extract the 12 key cross-term equations and 3 diagonal equations explicitly via Fin.sum_univ_six
  have h_eval : ∀ (i : Fin 6) (u v : Fin 3),
      let pts : Fin 6 → (Fin 3 → F) := ![
        ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c, d]]
      ∑ j ∈ (univ : Finset (Fin 6)).erase i,
        x i j * cofForm (pts i) (pts j) (Pi.single u 1) * cofForm (pts i) (pts j) (Pi.single v 1) = 0 := hS2
  -- Helper to expand a specific (i, u, v) equation into a polynomial in the 15 symmetric variables x_{ij} (i < j)
  have h_e0_12 : -x 0 3 - a * b * x 0 4 - c * d * x 0 5 = 0 := by
    have h := h_eval 0 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply] at h
    linear_combination h
  have h_e1_02 : -x 1 3 - b * x 1 4 - d * x 1 5 = 0 := by
    have h := h_eval 1 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply] at h
    linear_combination h
  have h_e2_01 : -x 2 3 - a * x 2 4 - c * x 2 5 = 0 := by
    have h := h_eval 2 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply] at h
    linear_combination h
  have h_p0_12 : -x 0 3 + (-a * b + a + b - 1) * x 3 4 + (-c * d + c + d - 1) * x 3 5 = 0 := by
    have h := h_eval 3 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 3 0, hsym 3 1, hsym 3 2] at h
    linear_combination h
  have h_p0_02 : -x 1 3 + (-a ^ 2 + a * b + a - b) * x 3 4 + (-c ^ 2 + c * d + c - d) * x 3 5 = 0 := by
    have h := h_eval 3 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 3 0, hsym 3 1, hsym 3 2] at h
    linear_combination h
  have h_p0_01 : -x 2 3 + (a * b - a - b ^ 2 + b) * x 3 4 + (c * d - c - d ^ 2 + d) * x 3 5 = 0 := by
    have h := h_eval 3 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 3 0, hsym 3 1, hsym 3 2] at h
    linear_combination h
  have h_p1_12 : -a * b * x 0 4 + (-a * b + a + b - 1) * x 3 4 + (-a * b + a * d + b * c - c * d) * x 4 5 = 0 := by
    have h := h_eval 4 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3] at h
    linear_combination h
  have h_p1_02 : -b * x 1 4 + (-a ^ 2 + a * b + a - b) * x 3 4 + (-a ^ 2 * d + a * b * c + a * c * d - b * c ^ 2) * x 4 5 = 0 := by
    have h := h_eval 4 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3] at h
    linear_combination h
  have h_p1_01 : -a * x 2 4 + (a * b - a - b ^ 2 + b) * x 3 4 + (a * b * d - a * d ^ 2 - b ^ 2 * c + b * c * d) * x 4 5 = 0 := by
    have h := h_eval 4 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3] at h
    linear_combination h
  have h_p2_12 : -c * d * x 0 5 + (-c * d + c + d - 1) * x 3 5 + (-a * b + a * d + b * c - c * d) * x 4 5 = 0 := by
    have h := h_eval 5 1 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 5 0, hsym 5 1, hsym 5 2, hsym 5 3, hsym 5 4] at h
    linear_combination h
  have h_p2_02 : -d * x 1 5 + (-c ^ 2 + c * d + c - d) * x 3 5 + (-a ^ 2 * d + a * b * c + a * c * d - b * c ^ 2) * x 4 5 = 0 := by
    have h := h_eval 5 0 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 5 0, hsym 5 1, hsym 5 2, hsym 5 3, hsym 5 4] at h
    linear_combination h
  have h_p2_01 : -c * x 2 5 + (c * d - c - d ^ 2 + d) * x 3 5 + (a * b * d - a * d ^ 2 - b ^ 2 * c + b * c * d) * x 4 5 = 0 := by
    have h := h_eval 5 0 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hsym 5 0, hsym 5 1, hsym 5 2, hsym 5 3, hsym 5 4] at h
    linear_combination h
  -- Eliminate all 9 mixed variables in 3 lines to obtain the exact 3x3 system M_3 * (x34, x35, x45)^T = 0!
  have hM1 : 2 * (a - 1) * (b - 1) * x 3 4 + 2 * (c - 1) * (d - 1) * x 3 5 +
      2 * (a - c) * (b - d) * x 4 5 = 0 := by
    linear_combination h_e0_12 - h_p0_12 - h_p1_12 - h_p2_12
  have hM2 : 2 * (a - 1) * (a - b) * x 3 4 + 2 * (c - 1) * (c - d) * x 3 5 +
      2 * (a - c) * (a * d - b * c) * x 4 5 = 0 := by
    linear_combination h_e1_02 - h_p0_02 - h_p1_02 - h_p2_02
  have hM3 : -2 * (a - b) * (b - 1) * x 3 4 - 2 * (c - d) * (d - 1) * x 3 5 -
      2 * (b - d) * (a * d - b * c) * x 4 5 = 0 := by
    linear_combination h_e2_01 - h_p0_01 - h_p1_01 - h_p2_01
  -- Apply 3x3 Cramer's rule directly to M_3:
  let D : F := 8 * (a * d - a - b * c + b + c - d) ^ 2 *
    (a * b * c - a * b * d - a * c * d + a * d + b * c * d - b * c)
  -- Cofactor rows of M_3:
  let m11 := 2 * (a - 1) * (b - 1); let m12 := 2 * (c - 1) * (d - 1); let m13 := 2 * (a - c) * (b - d)
  let m21 := 2 * (a - 1) * (a - b); let m22 := 2 * (c - 1) * (c - d); let m23 := 2 * (a - c) * (a * d - b * c)
  let m31 := -2 * (a - b) * (b - 1); let m32 := -2 * (c - d) * (d - 1); let m33 := -2 * (b - d) * (a * d - b * c)
  have hDx34 : D * x 3 4 = 0 := by
    linear_combination
      (m22 * m33 - m23 * m32) * hM1 + (m13 * m32 - m12 * m33) * hM2 + (m12 * m23 - m13 * m22) * hM3
  have hDx35 : D * x 3 5 = 0 := by
    linear_combination
      (m23 * m31 - m21 * m33) * hM1 + (m11 * m33 - m13 * m31) * hM2 + (m13 * m21 - m11 * m23) * hM3
  have hDx45 : D * x 4 5 = 0 := by
    linear_combination
      (m21 * m32 - m22 * m31) * hM1 + (m12 * m31 - m11 * m32) * hM2 + (m11 * m22 - m12 * m21) * hM3
  by_contra hconic
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 2 * 2 := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hdet345)) hconic
  have hx34 : x 3 4 = 0 := (mul_eq_zero.mp hDx34).resolve_left hD_ne
  have hx35 : x 3 5 = 0 := (mul_eq_zero.mp hDx35).resolve_left hD_ne
  have hx45 : x 4 5 = 0 := (mul_eq_zero.mp hDx45).resolve_left hD_ne
  -- Back-substitute into the 9 mixed equations:
  have hx03 : x 0 3 = 0 := by linear_combination -h_p0_12 + (-a * b + a + b - 1) * hx34 + (-c * d + c + d - 1) * hx35
  have hx13 : x 1 3 = 0 := by linear_combination -h_p0_02 + (-a ^ 2 + a * b + a - b) * hx34 + (-c ^ 2 + c * d + c - d) * hx35
  have hx23 : x 2 3 = 0 := by linear_combination -h_p0_01 + (a * b - a - b ^ 2 + b) * hx34 + (c * d - c - d ^ 2 + d) * hx35
  have hx04 : x 0 4 = 0 := by
    have h0 : a * b * x 0 4 = 0 := by
      linear_combination -h_p1_12 + (-a * b + a + b - 1) * hx34 + (-a * b + a * d + b * c - c * d) * hx45
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero ha hb)
  have hx14 : x 1 4 = 0 := by
    have h0 : b * x 1 4 = 0 := by
      linear_combination -h_p1_02 + (-a ^ 2 + a * b + a - b) * hx34 + (-a ^ 2 * d + a * b * c + a * c * d - b * c ^ 2) * hx45
    exact (mul_eq_zero.mp h0).resolve_left hb
  have hx24 : x 2 4 = 0 := by
    have h0 : a * x 2 4 = 0 := by
      linear_combination -h_p1_01 + (a * b - a - b ^ 2 + b) * hx34 + (a * b * d - a * d ^ 2 - b ^ 2 * c + b * c * d) * hx45
    exact (mul_eq_zero.mp h0).resolve_left ha
  have hx05 : x 0 5 = 0 := by
    have h0 : c * d * x 0 5 = 0 := by
      linear_combination -h_p2_12 + (-c * d + c + d - 1) * hx35 + (-a * b + a * d + b * c - c * d) * hx45
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hc hd)
  have hx15 : x 1 5 = 0 := by
    have h0 : d * x 1 5 = 0 := by
      linear_combination -h_p2_02 + (-c ^ 2 + c * d + c - d) * hx35 + (-a ^ 2 * d + a * b * c + a * c * d - b * c ^ 2) * hx45
    exact (mul_eq_zero.mp h0).resolve_left hd
  have hx25 : x 2 5 = 0 := by
    have h0 : c * x 2 5 = 0 := by
      linear_combination -h_p2_01 + (c * d - c - d ^ 2 + d) * hx35 + (a * b * d - a * d ^ 2 - b ^ 2 * c + b * c * d) * hx45
    exact (mul_eq_zero.mp h0).resolve_left hc
  -- Finally, the 3 diagonal equations at e0, e1 give x01 = x02 = x12 = 0!
  have hx01 : x 0 1 = 0 := by
    have h := h_eval 0 2 2
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hx03, hx04, hx05] at h
    linear_combination h
  have hx02 : x 0 2 = 0 := by
    have h := h_eval 0 1 1
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hx03, hx04, hx05] at h
    linear_combination h
  have hx12 : x 1 2 = 0 := by
    have h := h_eval 1 0 0
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, cofForm, Pi.single_apply, hx13, hx14, hx15] at h
    linear_combination h
  -- Every off-diagonal x i j = 0, contradicting h_nz!
  rcases h_nz with ⟨i, j, hij, hne⟩
  have hzero_all : ∀ a' b' : Fin 6, a' ≠ b' → x a' b' = 0 := by
    intro a' b' hab'
    fin_cases a' <;> fin_cases b' <;> dsimp only [Fin.isValue] at hab' ⊢
    all_goals first
      | exact absurd rfl hab'
      | exact hx01 | exact (hsym 1 0).trans hx01
      | exact hx02 | exact (hsym 2 0).trans hx02
      | exact hx12 | exact (hsym 2 1).trans hx12
      | exact hx03 | exact (hsym 3 0).trans hx03
      | exact hx04 | exact (hsym 4 0).trans hx04
      | exact hx05 | exact (hsym 5 0).trans hx05
      | exact hx13 | exact (hsym 3 1).trans hx13
      | exact hx14 | exact (hsym 4 1).trans hx14
      | exact hx15 | exact (hsym 5 1).trans hx15
      | exact hx23 | exact (hsym 3 2).trans hx23
      | exact hx24 | exact (hsym 4 2).trans hx24
      | exact hx25 | exact (hsym 5 2).trans hx25
      | exact hx34 | exact (hsym 4 3).trans hx34
      | exact hx35 | exact (hsym 5 3).trans hx35
      | exact hx45 | exact (hsym 5 4).trans hx45
  exact hne (hzero_all i j hij)

/-! ### Coordinate-Free Theorem T2 for `r = 2, N = 6` (`char(F) ≠ 2`) -/

/-- Any linear form `L : F^3 →ₗ[F] F` vanishing on two linearly independent vectors `u, w ∈ F^3`
    is a scalar multiple of `cofForm u w`. -/
lemma linearForm_eq_smul_cofForm_of_vanish {u w : Fin 3 → F}
    (hli : LinearIndependent F ![u, w])
    (L : (Fin 3 → F) →ₗ[F] F) (hu : L u = 0) (hw : L w = 0) :
    ∃ μ : F, L = μ • cofForm u w := by
  -- Since u, w are linearly independent in F^3, cofForm u w ≠ 0 (at least one 2x2 minor is nonzero)
  have hcof_ne : ∃ z : Fin 3 → F, cofForm u w z ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hall (Pi.single 0 1)
    have h1 := hall (Pi.single 1 1)
    have h2 := hall (Pi.single 2 1)
    simp [cofForm, Pi.single_apply] at h0 h1 h2
    have hm0 : u 1 * w 2 - u 2 * w 1 = 0 := by linear_combination h0
    have hm1 : u 0 * w 2 - u 2 * w 0 = 0 := by linear_combination -h1
    have hm2 : u 0 * w 1 - u 1 * w 0 = 0 := by linear_combination h2
    -- If all 2x2 minors vanish, then u and w are linearly dependent!
    have hdep : ∃ c₀ c₁ : F, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ • u + c₁ • w = 0 := by
      by_cases hu0 : u 0 ≠ 0
      · refine ⟨w 0, -u 0, Or.inr (neg_ne_zero.mpr hu0), ?_⟩
        ext k; fin_cases k <;> simp
        · ring
        · linear_combination -hm2
        · linear_combination -hm1
      · push Not at hu0
        by_cases hu1 : u 1 ≠ 0
        · refine ⟨w 1, -u 1, Or.inr (neg_ne_zero.mpr hu1), ?_⟩
          ext k; fin_cases k <;> simp [hu0]
          · have : u 1 * w 0 = 0 := by linear_combination -hm2 + hu0 * w 1
            have hw0 : w 0 = 0 := (mul_eq_zero.mp this).resolve_left hu1
            simp [hw0]
          · ring
          · linear_combination -hm0
        · push Not at hu1
          by_cases hu2 : u 2 ≠ 0
          · refine ⟨w 2, -u 2, Or.inr (neg_ne_zero.mpr hu2), ?_⟩
            ext k; fin_cases k <;> simp [hu0, hu1]
            · have : u 2 * w 0 = 0 := by linear_combination -hm1 + hu0 * w 2
              have hw0 : w 0 = 0 := (mul_eq_zero.mp this).resolve_left hu2
              simp [hw0]
            · have : u 2 * w 1 = 0 := by linear_combination -hm0 + hu1 * w 2
              have hw1 : w 1 = 0 := (mul_eq_zero.mp this).resolve_left hu2
              simp [hw1]
            · ring
          · push Not at hu2
            refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
            ext k; fin_cases k <;> simp [hu0, hu1, hu2]
    rcases hdep with ⟨c₀, c₁, hnz, hcomb⟩
    have h0' := Fintype.linearIndependent_iff.mp hli ![c₀, c₁] (by
      simpa [Fin.sum_univ_two] using hcomb)
    rcases hnz with h | h
    · exact h (h0' 0)
    · exact h (h0' 1)
  rcases hcof_ne with ⟨z₀, hz₀⟩
  refine ⟨L z₀ / cofForm u w z₀, ?_⟩
  -- Check that L - μ • cofForm u w vanishes on the basis ![u, w, z₀] of F^3!
  have hli3 : LinearIndependent F ![u, w, z₀] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoeff2 : g 2 * cofForm u w z₀ = 0 := by
      have hEval := congrArg (cofForm u w) hg
      rw [map_zero, map_sum, Fin.sum_univ_three] at hEval
      simpa [map_smul, cofForm_self_left, cofForm_self_right] using hEval
    have hg2 : g 2 = 0 := (mul_eq_zero.mp hcoeff2).resolve_right hz₀
    have hg01 : ∑ i : Fin 2, g i.castSucc • ![u, w] i = 0 := by
      rw [Fin.sum_univ_three] at hg
      rw [hg2, zero_smul, add_zero] at hg
      simpa [Fin.sum_univ_two] using hg
    have h01 := Fintype.linearIndependent_iff.mp hli (fun i : Fin 2 => g i.castSucc) hg01
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hg2
  have hspan : Submodule.span F (Set.range ![u, w, z₀]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli3, Fintype.card_fin, Module.finrank_fin_fun]
  apply LinearMap.ext
  intro z
  have hz_mem : z ∈ Submodule.span F (Set.range ![u, w, z₀]) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hz_mem
  rcases hz_mem with ⟨c, rfl⟩
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hu, hw,
    cofForm_self_left, cofForm_self_right, mul_zero, zero_add]
  field_simp [hz₀]

private lemma isArcOn_linearIndependent' {X : Type*} [LinearOrder X] {r : ℕ}
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (f : Fin (r + 1) → X) (hf_inj : Function.Injective f)
    (hf_mem : ∀ k, f k ∈ S) : LinearIndependent F (fun k => v (f k)) := by
  let T : Finset X := univ.image f
  have hTsub : T ⊆ S := image_subset_iff.mpr fun k _ => hf_mem k
  have hTcard : T.card = r + 1 := by
    rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  have hdet : IsUnit (arcCols v T hTcard).transpose.det := by
    rw [Matrix.det_transpose]; exact hv T hTcard hTsub
  have hli_ord : LinearIndependent F (fun j => v ((T.orderEmbOfFin hTcard) j)) := by
    have hunit : IsUnit (arcCols v T hTcard).transpose := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    exact Matrix.linearIndependent_row_iff_isUnit.mpr hunit
  have hbij : ∀ k, ∃ j, (T.orderEmbOfFin hTcard) j = f k := fun k => by
    have hk : f k ∈ T := mem_image_of_mem f (mem_univ k)
    have hrange : Set.range (T.orderEmbOfFin hTcard) = (T : Set X) := T.range_orderEmbOfFin hTcard
    have hk' : f k ∈ (T : Set X) := hk; rw [← hrange] at hk'; exact hk'
  choose g hg using hbij
  have hg_inj : Function.Injective g := fun k₁ k₂ h => hf_inj (by rw [← hg k₁, ← hg k₂, h])
  have hfun : (fun k => v (f k)) = (fun j => v ((T.orderEmbOfFin hTcard) j)) ∘ g := by
    ext k i; simp [hg k]
  rw [hfun]
  exact hli_ord.comp g hg_inj

/-- **Coordinate-Free Theorem T2 for `r = 2, N = 6` (ANY field `F` with `char(F) ≠ 2`)**:
    Let `Y` be a 6-point MDS arc in `P^2(F)` (`(2 : F) ≠ 0`), and `α` any family of linear forms
    vanishing on each 2-subset `C ⊆ Y` and nonzero on `Y \ C`. If `StarTensorSystem 2 Y α x`
    admits a nonzero solution `x` (i.e., `∃ C ⊆ Y, C.card = 2 ∧ x C ≠ 0`), then all 6 points of
    `Y` lie on a conic (`OnRNCOn Y v`). -/
theorem char_ne_two_S2_P2_six_implies_onRNCOn {X : Type*} [LinearOrder X]
    (h2 : (2 : F) ≠ 0)
    {Y : Finset X} (hYcard : Y.card = 6)
    {v : X → (Fin 3 → F)} (hv : IsArcOn Y v)
    (α : Finset X → (Fin 3 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 2 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ Y → C.card = 2 → ∀ u ∈ Y \ C, α C (v u) ≠ 0)
    {x : Finset X → F} (hS2 : StarTensorSystem 2 Y α x)
    (h_nz : ∃ C, C ⊆ Y ∧ C.card = 2 ∧ x C ≠ 0) :
    OnRNCOn Y v := by
  -- Enumerate the 6 points of Y via eqY : Fin 6 ≃ Y
  let eqY : Fin 6 ≃ Y := (Fintype.equivFinOfCardEq (by simp [hYcard])).symm
  let pt : Fin 6 → X := fun i => (eqY i).val
  have hpt_inj : Function.Injective pt := fun i j h => eqY.injective (Subtype.ext h)
  have hpt_mem : ∀ i, pt i ∈ Y := fun i => (eqY i).property
  let e : Fin 3 → X := fun k => pt ⟨k.val, by omega⟩
  let p₀ : X := pt 3
  let p₁ : X := pt 4
  let p₂ : X := pt 5
  have he_inj : Function.Injective e := fun k₁ k₂ h =>
    Fin.ext (by simpa using congrArg Fin.val (hpt_inj h))
  have he_mem : ∀ k, e k ∈ Y := fun k => hpt_mem _
  have hp₀_ne : ∀ k, p₀ ≠ e k := fun k h => by
    have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
  have hp₁_ne : ∀ k, p₁ ≠ e k := fun k h => by
    have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
  have hp₂_ne : ∀ k, p₂ ≠ e k := fun k h => by
    have := congrArg Fin.val (hpt_inj h); dsimp only at this; omega
  have hp₁_ne_p₀ : p₁ ≠ p₀ := fun h => by
    have := congrArg Fin.val (hpt_inj h); omega
  -- Apply GL_3(F) simplex normalization to (e_0, e_1, e_2, p_0)
  obtain ⟨A, hA_unit, he_std, hp₀_ones, hnz, hinj⟩ :=
    exists_simplex_normalization_of_isArc hv e he_inj he_mem p₀ (hpt_mem 3) hp₀_ne
  let w : X → (Fin 3 → F) := fun y => A.mulVec (v y)
  have hw_p1_0 : w p₁ 0 ≠ 0 := hnz p₁ (hpt_mem 4) hp₁_ne 0
  have hw_p2_0 : w p₂ 0 ≠ 0 := hnz p₂ (hpt_mem 5) hp₂_ne 0
  let a : F := w p₁ 1 / w p₁ 0
  let b : F := w p₁ 2 / w p₁ 0
  let c : F := w p₂ 1 / w p₂ 0
  let d : F := w p₂ 2 / w p₂ 0
  have ha : a ≠ 0 := div_ne_zero (hnz p₁ (hpt_mem 4) hp₁_ne 1) hw_p1_0
  have hb : b ≠ 0 := div_ne_zero (hnz p₁ (hpt_mem 4) hp₁_ne 2) hw_p1_0
  have hc : c ≠ 0 := div_ne_zero (hnz p₂ (hpt_mem 5) hp₂_ne 1) hw_p2_0
  have hd : d ≠ 0 := div_ne_zero (hnz p₂ (hpt_mem 5) hp₂_ne 2) hw_p2_0
  -- Canonical simplex coordinates pts : Fin 6 → (Fin 3 → F)
  let pts : Fin 6 → (Fin 3 → F) := ![
    ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c, d]]
  -- Each w (pt i) is a nonzero scalar multiple of pts i!
  have hw_scale : ∀ i : Fin 6, ∃ σ : F, σ ≠ 0 ∧ w (pt i) = σ • pts i := by
    intro i; fin_cases i <;> dsimp only [Fin.isValue]
    · rcases he_std 0 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩
      have hEq' : w (pt 0) = σ • stdBasisVec 2 0 := hEq
      change w (pt 0) = σ • pts 0
      rw [hEq']; ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · rcases he_std 1 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩
      have hEq' : w (pt 1) = σ • stdBasisVec 2 1 := hEq
      change w (pt 1) = σ • pts 1
      rw [hEq']; ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · rcases he_std 2 with ⟨σ, hσ, hEq⟩
      refine ⟨σ, hσ, ?_⟩
      have hEq' : w (pt 2) = σ • stdBasisVec 2 2 := hEq
      change w (pt 2) = σ • pts 2
      rw [hEq']; ext k; fin_cases k <;> simp [pts, stdBasisVec]
    · refine ⟨1, one_ne_zero, ?_⟩
      have hEq' : w (pt 3) = allOnesVec 2 := hp₀_ones
      change w (pt 3) = 1 • pts 3
      rw [hEq']; ext k; fin_cases k <;> simp [pts, allOnesVec]
    · refine ⟨w p₁ 0, hw_p1_0, ?_⟩
      change w p₁ = w p₁ 0 • pts 4
      ext k; fin_cases k
      · simp [pts]
      · change w p₁ 1 = w p₁ 0 * a; dsimp only [a]; field_simp [hw_p1_0]
      · change w p₁ 2 = w p₁ 0 * b; dsimp only [b]; field_simp [hw_p1_0]
    · refine ⟨w p₂ 0, hw_p2_0, ?_⟩
      change w p₂ = w p₂ 0 • pts 5
      ext k; fin_cases k
      · simp [pts]
      · change w p₂ 1 = w p₂ 0 * c; dsimp only [c]; field_simp [hw_p2_0]
      · change w p₂ 2 = w p₂ 0 * d; dsimp only [d]; field_simp [hw_p2_0]
  -- det(p_0, p_1, p_2) = a*d - a - b*c + b + c - d ≠ 0 by IsArcOn Y v!
  have hdet345 : a * d - a - b * c + b + c - d ≠ 0 := by
    intro h0
    have hli_345 : LinearIndependent F (fun k : Fin 3 => v (pt ⟨k.val + 3, by omega⟩)) :=
      isArcOn_linearIndependent' hv (fun k : Fin 3 => pt ⟨k.val + 3, by omega⟩)
        (fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val (hpt_inj h); dsimp at this; omega))
        (fun k => hpt_mem _)
    -- Linear relation on pts 3, pts 4, pts 5 with coefficients (ad - bc, c - d, b - a):
    have hrel_pts : (a * d - b * c) • pts 3 + (c - d) • pts 4 + (b - a) • pts 5 = 0 := by
      ext k; fin_cases k <;> simp [pts]
      · linear_combination h0
      · ring
      · ring
    obtain ⟨σ₃, hσ₃, h3⟩ := hw_scale 3
    obtain ⟨σ₄, hσ₄, h4⟩ := hw_scale 4
    obtain ⟨σ₅, hσ₅, h5⟩ := hw_scale 5
    let g : Fin 3 → F := ![(a * d - b * c) * σ₃⁻¹, (c - d) * σ₄⁻¹, (b - a) * σ₅⁻¹]
    have hAcomb : A.mulVec (∑ k : Fin 3, g k • v (pt ⟨k.val + 3, by omega⟩)) = 0 := by
      rw [Matrix.mulVec_sum, Fin.sum_univ_three]
      simp only [Matrix.mulVec_smul, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change ((a * d - b * c) * σ₃⁻¹) • w (pt 3) + ((c - d) * σ₄⁻¹) • w (pt 4) +
        ((b - a) * σ₅⁻¹) • w (pt 5) = 0
      rw [h3, h4, h5, smul_smul, smul_smul, smul_smul]
      have s3 : (a * d - b * c) * σ₃⁻¹ * σ₃ = a * d - b * c := by field_simp [hσ₃]
      have s4 : (c - d) * σ₄⁻¹ * σ₄ = c - d := by field_simp [hσ₄]
      have s5 : (b - a) * σ₅⁻¹ * σ₅ = b - a := by field_simp [hσ₅]
      rw [s3, s4, s5]; exact hrel_pts
    have hcomb : ∑ k : Fin 3, g k • v (pt ⟨k.val + 3, by omega⟩) = 0 := by
      calc ∑ k : Fin 3, g k • v (pt ⟨k.val + 3, by omega⟩)
          = (A⁻¹ * A).mulVec (∑ k : Fin 3, g k • v (pt ⟨k.val + 3, by omega⟩)) := by
              rw [Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
        _ = A⁻¹.mulVec (A.mulVec (∑ k : Fin 3, g k • v (pt ⟨k.val + 3, by omega⟩))) := by
              rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hAcomb, Matrix.mulVec_zero]
    have hg2 := Fintype.linearIndependent_iff.mp hli_345 g hcomb 2
    simp only [g, Matrix.cons_val] at hg2
    have hba : b - a = 0 := (mul_eq_zero.mp hg2).resolve_right (inv_ne_zero hσ₅)
    have hab : a = b := by linear_combination -hba
    have h12 : w p₁ 1 = w p₁ 2 := (div_left_inj' hw_p1_0).mp hab
    have hEq12 : (1 : Fin 3) = 2 := hinj p₁ (hpt_mem 4) hp₁_ne hp₁_ne_p₀ h12
    exact absurd hEq12 (by decide)
  -- For each ordered pair (i, j) with i ≠ j, α {pt i, pt j} ∘ A⁻¹ = μ_{ij} • cofForm (pts i) (pts j)
  let Ainv_lm : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := Matrix.mulVecLin A⁻¹
  have hscale_α : ∀ (i j : Fin 6), i ≠ j →
      ∃ μ : F, μ ≠ 0 ∧ (α {pt i, pt j}).comp Ainv_lm = μ • cofForm (pts i) (pts j) := by
    intro i j hij
    have hpair_sub : ({pt i, pt j} : Finset X) ⊆ Y := insert_subset (hpt_mem i) (singleton_subset_iff.mpr (hpt_mem j))
    have hpair_card : ({pt i, pt j} : Finset X).card = 2 := card_pair (fun h => hij (hpt_inj h))
    -- pts i and pts j are linearly independent
    obtain ⟨σᵢ, hσᵢ, hi_eq⟩ := hw_scale i
    obtain ⟨σⱼ, hσⱼ, hj_eq⟩ := hw_scale j
    have hli_ij : LinearIndependent F ![pts i, pts j] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      have hli_v : LinearIndependent F ![v (pt i), v (pt j)] := by
        -- Embed into a 3-subset of Y
        obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
          have hcard2 : ({i, j} : Finset (Fin 6)).card ≤ 2 := card_le_two
          have hlt : ({i, j} : Finset (Fin 6)).card < (univ : Finset (Fin 6)).card := by simp; omega
          obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
          exact ⟨k, fun h => hk (by simp [h]), fun h => hk (by simp [h])⟩
        have hli3 := isArcOn_linearIndependent' hv ![pt i, pt j, pt k]
          (by intro a₁ a₂ h; fin_cases a₁ <;> fin_cases a₂ <;> simp_all [hpt_inj.eq_iff])
          (by intro a; fin_cases a <;> exact hpt_mem _)
        rw [Fintype.linearIndependent_iff]
        intro f hf
        have h3 := Fintype.linearIndependent_iff.mp hli3 ![f 0, f 1, 0] (by
          rw [Fin.sum_univ_three]; rw [Fin.sum_univ_two] at hf; simpa using hf)
        intro a; fin_cases a
        · exact h3 0
        · exact h3 1
      have hAcomb : A.mulVec ((g 0 * σᵢ⁻¹) • v (pt i) + (g 1 * σⱼ⁻¹) • v (pt j)) = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        change (g 0 * σᵢ⁻¹) • w (pt i) + (g 1 * σⱼ⁻¹) • w (pt j) = 0
        rw [hi_eq, hj_eq, smul_smul, smul_smul]
        have s1 : g 0 * σᵢ⁻¹ * σᵢ = g 0 := by field_simp [hσᵢ]
        have s2 : g 1 * σⱼ⁻¹ * σⱼ = g 1 := by field_simp [hσⱼ]
        rw [s1, s2]; exact hg
      have hcomb : (g 0 * σᵢ⁻¹) • v (pt i) + (g 1 * σⱼ⁻¹) • v (pt j) = 0 := by
        calc _ = (A⁻¹ * A).mulVec _ := by rw [Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
          _ = A⁻¹.mulVec (A.mulVec _) := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hAcomb, Matrix.mulVec_zero]
      have h01 := Fintype.linearIndependent_iff.mp hli_v ![g 0 * σᵢ⁻¹, g 1 * σⱼ⁻¹] (by
        simpa [Fin.sum_univ_two] using hcomb)
      intro a; fin_cases a
      · exact (mul_eq_zero.mp (h01 0)).resolve_right (inv_ne_zero hσᵢ)
      · exact (mul_eq_zero.mp (h01 1)).resolve_right (inv_ne_zero hσⱼ)
    have hvan_i : ((α {pt i, pt j}).comp Ainv_lm) (pts i) = 0 := by
      have h1 : A⁻¹.mulVec (pts i) = σᵢ⁻¹ • v (pt i) := by
        have h2 : A.mulVec (σᵢ⁻¹ • v (pt i)) = pts i := by
          rw [Matrix.mulVec_smul]; change σᵢ⁻¹ • w (pt i) = pts i
          rw [hi_eq, smul_smul, inv_mul_cancel₀ hσᵢ, one_smul]
        rw [← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
      simp only [LinearMap.comp_apply, Ainv_lm, Matrix.mulVecLin_apply, h1, map_smul]
      rw [hα_van _ hpair_sub hpair_card _ (mem_insert_self _ _), smul_zero]
    have hvan_j : ((α {pt i, pt j}).comp Ainv_lm) (pts j) = 0 := by
      have h1 : A⁻¹.mulVec (pts j) = σⱼ⁻¹ • v (pt j) := by
        have h2 : A.mulVec (σⱼ⁻¹ • v (pt j)) = pts j := by
          rw [Matrix.mulVec_smul]; change σⱼ⁻¹ • w (pt j) = pts j
          rw [hj_eq, smul_smul, inv_mul_cancel₀ hσⱼ, one_smul]
        rw [← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
      simp only [LinearMap.comp_apply, Ainv_lm, Matrix.mulVecLin_apply, h1, map_smul]
      rw [hα_van _ hpair_sub hpair_card _ (mem_insert_of_mem (mem_singleton_self _)), smul_zero]
    obtain ⟨μ, hμEq⟩ := linearForm_eq_smul_cofForm_of_vanish hli_ij _ hvan_i hvan_j
    refine ⟨μ, ?_, hμEq⟩
    intro hμ0
    rw [hμ0, zero_smul] at hμEq
    -- Pick k ≠ i, j so pt k ∈ Y \ {pt i, pt j}
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
      have hlt : ({i, j} : Finset (Fin 6)).card < (univ : Finset (Fin 6)).card := by
        calc ({i, j} : Finset (Fin 6)).card ≤ 2 := card_le_two
          _ < 6 := by omega
          _ = (univ : Finset (Fin 6)).card := by simp
      obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
      exact ⟨k, fun h => hk (by simp [h]), fun h => hk (by simp [h])⟩
    have hne0 := hα_ne {pt i, pt j} hpair_sub hpair_card (pt k) (mem_sdiff.mpr ⟨hpt_mem k, by
      simp [hpt_inj.eq_iff, hki, hkj]⟩)
    have hzero := congrArg (fun (L : (Fin 3 → F) →ₗ[F] F) => L (w (pt k))) hμEq
    simp only [LinearMap.comp_apply, Ainv_lm, Matrix.mulVecLin_apply, LinearMap.zero_apply, w,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec] at hzero
    exact hne0 hzero
  -- Define symmetric scaled weights xTilde i j = x {pt i, pt j} * μ_{ij}^2 (for i ≠ j, 0 for i = j)
  classical
  let μ_fn : Fin 6 → Fin 6 → F := fun i j =>
    if h : i ≠ j then Classical.choose (hscale_α i j h) else 0
  have hμ_ne : ∀ i j, i ≠ j → μ_fn i j ≠ 0 := fun i j h => by
    simp only [μ_fn, dif_pos h]; exact (Classical.choose_spec (hscale_α i j h)).1
  have hμ_eq : ∀ i j, i ≠ j →
      (α {pt i, pt j}).comp Ainv_lm = μ_fn i j • cofForm (pts i) (pts j) := fun i j h => by
    simp only [μ_fn, dif_pos h]; exact (Classical.choose_spec (hscale_α i j h)).2
  have hμ_sq_sym : ∀ i j, i ≠ j → (μ_fn i j) ^ 2 = (μ_fn j i) ^ 2 := by
    intro i j hij
    have h1 := hμ_eq i j hij
    have h2 := hμ_eq j i hij.symm
    have hpair : ({pt i, pt j} : Finset X) = {pt j, pt i} := Finset.pair_comm (pt i) (pt j)
    rw [hpair] at h1
    have hEq : μ_fn i j • cofForm (pts i) (pts j) = μ_fn j i • cofForm (pts j) (pts i) := h1.symm.trans h2
    -- Evaluate at some z where cofForm (pts i) (pts j) z ≠ 0 (e.g., pts k for k ≠ i, j)
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
      have hlt : ({i, j} : Finset (Fin 6)).card < (univ : Finset (Fin 6)).card := by
        calc ({i, j} : Finset (Fin 6)).card ≤ 2 := card_le_two
          _ < 6 := by omega
          _ = (univ : Finset (Fin 6)).card := by simp
      obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
      exact ⟨k, fun h => hk (by simp [h]), fun h => hk (by simp [h])⟩
    have hz_ne : cofForm (pts i) (pts j) (w (pt k)) ≠ 0 := by
      intro hz0
      have hne0 := hα_ne {pt i, pt j}
        (insert_subset (hpt_mem i) (singleton_subset_iff.mpr (hpt_mem j)))
        (card_pair (fun h => hij (hpt_inj h))) (pt k)
        (mem_sdiff.mpr ⟨hpt_mem k, by simp [hpt_inj.eq_iff, hki, hkj]⟩)
      have hval := congrArg (fun (L : (Fin 3 → F) →ₗ[F] F) => L (w (pt k))) (hμ_eq i j hij)
      simp only [LinearMap.comp_apply, Ainv_lm, Matrix.mulVecLin_apply, LinearMap.smul_apply,
        smul_eq_mul, w, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec,
        hz0, mul_zero] at hval
      exact hne0 hval
    have hval := congrArg (fun (L : (Fin 3 → F) →ₗ[F] F) => L (w (pt k))) hEq
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, cofForm_swap (pts i) (pts j)] at hval
    have hneg : μ_fn i j = -μ_fn j i := by
      have : (μ_fn i j + μ_fn j i) * cofForm (pts i) (pts j) (w (pt k)) = 0 := by linear_combination hval
      have hsum0 := (mul_eq_zero.mp this).resolve_right hz_ne
      linear_combination hsum0
    rw [hneg]; ring
  let xTilde : Fin 6 → Fin 6 → F := fun i j => x {pt i, pt j} * (μ_fn i j) ^ 2
  have hxTilde_sym : ∀ i j, xTilde i j = xTilde j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · dsimp only [xTilde]; rw [Finset.pair_comm (pt i) (pt j), hμ_sq_sym i j hij]
  have hxTilde_S2 : ∀ i : Fin 6, ∀ u v : Fin 3,
      ∑ j ∈ (univ : Finset (Fin 6)).erase i,
        xTilde i j * cofForm (pts i) (pts j) (Pi.single u 1) * cofForm (pts i) (pts j) (Pi.single v 1) = 0 := by
    intro i u v
    have hS2_i := hS2 {pt i} (singleton_subset_iff.mpr (hpt_mem i)) (card_singleton _)
      ![A⁻¹.mulVec (Pi.single u 1), A⁻¹.mulVec (Pi.single v 1)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hS2_i
    rw [← hS2_i]
    refine Finset.sum_bij (fun j _ => pt j) ?_ ?_ ?_ ?_
    · intro j hj
      have hji : j ≠ i := (mem_erase.mp hj).1
      exact mem_sdiff.mpr ⟨hpt_mem j, by simp [hpt_inj.eq_iff, hji]⟩
    · intro j₁ _ j₂ _ h; exact hpt_inj h
    · intro y hy
      rcases mem_sdiff.mp hy with ⟨hyY, hyi⟩
      refine ⟨eqY.symm ⟨y, hyY⟩, mem_erase.mpr ⟨fun h => hyi ?_, mem_univ _⟩, by simp [pt]⟩
      have : y = pt i := by
        have := congrArg (fun z : Y => z.val) (congrArg eqY h)
        simpa [pt] using this
      simp [this]
    · intro j hj
      have hij : i ≠ j := Ne.symm (mem_erase.mp hj).1
      have hpair : insert (pt j) {pt i} = {pt i, pt j} := Finset.pair_comm (pt j) (pt i)
      rw [hpair]
      have hu := congrArg (fun (L : (Fin 3 → F) →ₗ[F] F) => L (Pi.single u 1)) (hμ_eq i j hij)
      have hv' := congrArg (fun (L : (Fin 3 → F) →ₗ[F] F) => L (Pi.single v 1)) (hμ_eq i j hij)
      simp only [LinearMap.comp_apply, Ainv_lm, Matrix.mulVecLin_apply, LinearMap.smul_apply,
        smul_eq_mul] at hu hv'
      rw [hu, hv']
      simp only [xTilde]; ring
  have hxTilde_nz : ∃ i j : Fin 6, i ≠ j ∧ xTilde i j ≠ 0 := by
    rcases h_nz with ⟨C, hCY, hCcard, hxC⟩
    obtain ⟨y₁, y₂, hyne, rfl⟩ := card_eq_two.mp hCcard
    let i : Fin 6 := eqY.symm ⟨y₁, hCY (mem_insert_self _ _)⟩
    let j : Fin 6 := eqY.symm ⟨y₂, hCY (mem_insert_of_mem (mem_singleton_self _))⟩
    have hij : i ≠ j := fun h => hyne (by
      have := congrArg (fun z : Y => z.val) (congrArg eqY h); simpa [i, j] using this)
    have hpt_i : pt i = y₁ := by simp [pt, i]
    have hpt_j : pt j = y₂ := by simp [pt, j]
    refine ⟨i, j, hij, ?_⟩
    simp only [xTilde, hpt_i, hpt_j]
    exact mul_ne_zero hxC (pow_ne_zero 2 (hμ_ne i j hij))
  -- Apply the pure algebraic 3x3 determinant theorem!
  have hconic := simplex_S2_P2_six_conic_of_nonzero h2 a b c d ha hb hc hd hdet345 xTilde hxTilde_sym hxTilde_S2 hxTilde_nz
  -- Deduce OnRNCOn Y v via Theorem T4 (cremona_castelnuovo_simplex_equiv)!
  have hEqY := cremona_castelnuovo_simplex_equiv (by omega : 2 ≤ 2) (S := Y) (v := w) e p₀ p₁
    he_mem (hpt_mem 3) (hpt_mem 4) he_std ⟨1, one_ne_zero, by simp [w, hp₀_ones]⟩
    (hnz p₁ (hpt_mem 4) hp₁_ne) (hinj p₁ (hpt_mem 4) hp₁_ne hp₁_ne_p₀)
    (fun y hy hye _ => hnz y hy hye)
  rw [← onRNCOn_mulVec_iff hA_unit]
  refine hEqY.1.mpr fun y hy hye hyp₀ => ?_
  -- Every y ∈ Y \ {e_0, e_1, e_2, p_0} is either p_1 or p_2!
  have hy_cases : y = p₁ ∨ y = p₂ := by
    have hk_ex : ∃ k : Fin 6, pt k = y := ⟨eqY.symm ⟨y, hy⟩, by simp [pt]⟩
    rcases hk_ex with ⟨k, hk⟩
    fin_cases k
    · exact absurd hk.symm (hye 0)
    · exact absurd hk.symm (hye 1)
    · exact absurd hk.symm (hye 2)
    · exact absurd hk.symm hyp₀
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  rcases hy_cases with rfl | rfl
  · exact ⟨0, 1, fun k => by simp⟩
  · -- Show cremonaInv (w p₂) = s + t * cremonaInv (w p₁) using hconic!
    have ha1 : a - 1 ≠ 0 := by
      intro h0
      have ha_eq : a = 1 := by linear_combination h0
      have h10 : w p₁ 0 = w p₁ 1 := by
        have := congrArg (· * w p₁ 0) ha_eq
        dsimp only [a] at this; rw [div_mul_cancel₀ _ hw_p1_0, one_mul] at this
        exact this.symm
      have hEq01 : (0 : Fin 3) = 1 := hinj p₁ (hpt_mem 4) hp₁_ne hp₁_ne_p₀ h10
      exact absurd hEq01 (by decide)
    let t : F := (w p₁ 0 / w p₂ 0) * ((c⁻¹ - 1) / (a⁻¹ - 1))
    let s : F := (w p₂ 0)⁻¹ - t * (w p₁ 0)⁻¹
    have ha1_inv : a⁻¹ - 1 ≠ 0 := by
      intro h0; apply ha1
      have : a⁻¹ = 1 := by linear_combination h0
      have : a = 1 := by simpa using congrArg Inv.inv this
      rw [this, sub_self]
    refine ⟨s, t, fun k => ?_⟩
    fin_cases k
    · change (w p₂ 0)⁻¹ = s + t * (w p₁ 0)⁻¹
      dsimp only [s]; ring
    · change (w p₂ 1)⁻¹ = s + t * (w p₁ 1)⁻¹
      have hw11 : w p₁ 1 = a * w p₁ 0 := by dsimp only [a]; field_simp [hw_p1_0]
      have hw21 : w p₂ 1 = c * w p₂ 0 := by dsimp only [c]; field_simp [hw_p2_0]
      rw [hw11, hw21, mul_inv, mul_inv]
      have hc_eq : c⁻¹ = 1 + (c⁻¹ - 1) / (a⁻¹ - 1) * (a⁻¹ - 1) := by
        rw [div_mul_cancel₀ _ ha1_inv]; ring
      rw [hc_eq]
      dsimp only [s, t]
      field_simp [hw_p1_0, hw_p2_0]
      ring
    · change (w p₂ 2)⁻¹ = s + t * (w p₁ 2)⁻¹
      have hconic_inv : d⁻¹ - 1 = (c⁻¹ - 1) / (a⁻¹ - 1) * (b⁻¹ - 1) := by
        have h1 : (d⁻¹ - 1) * (a⁻¹ - 1) = (c⁻¹ - 1) * (b⁻¹ - 1) := by
          have hmul : a * b * c * d * ((d⁻¹ - 1) * (a⁻¹ - 1) - (c⁻¹ - 1) * (b⁻¹ - 1)) =
              -(a * b * c - a * b * d - a * c * d + a * d + b * c * d - b * c) := by
            field_simp [ha, hb, hc, hd]; ring
          rw [hconic, neg_zero] at hmul
          have hsub0 := (mul_eq_zero.mp hmul).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)
          linear_combination hsub0
        rw [div_mul_eq_mul_div, eq_div_iff ha1_inv]
        exact h1
      have hw12 : w p₁ 2 = b * w p₁ 0 := by dsimp only [b]; field_simp [hw_p1_0]
      have hw22 : w p₂ 2 = d * w p₂ 0 := by dsimp only [d]; field_simp [hw_p2_0]
      rw [hw12, hw22, mul_inv, mul_inv]
      have hd_eq : d⁻¹ = 1 + (c⁻¹ - 1) / (a⁻¹ - 1) * (b⁻¹ - 1) := by linear_combination hconic_inv
      rw [hd_eq]
      dsimp only [s, t]
      field_simp [hw_p1_0, hw_p2_0]
      ring

/-- **End-to-End MDS Bound in `P^2(F)` (`char(F) ≠ 2`)**:
    If an MDS arc `S` (`6 ≤ S.card`) in `P^2(F)` (`F` finite, `(2 : F) ≠ 0`) has the property
    that every 6-subset `T ⊆ S` admits a nonzero `StarTensorSystem 2 T α x`, then `S.card ≤ |F| + 1`. -/
theorem char_ne_two_local_S2_P2_implies_mds_bound [Fintype F] {X : Type*} [LinearOrder X]
    (h2 : (2 : F) ≠ 0)
    {S : Finset X} {v : X → (Fin 3 → F)}
    (hv : IsArcOn S v) (hScard : 6 ≤ S.card)
    (α : Finset X → (Fin 3 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ S → C.card = 2 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ S → C.card = 2 → ∀ u ∈ S \ C, α C (v u) ≠ 0)
    (hS2_local : ∀ T : Finset X, T ⊆ S → T.card = 6 →
      ∃ x : Finset X → F, StarTensorSystem 2 T α x ∧ ∃ C, C ⊆ T ∧ C.card = 2 ∧ x C ≠ 0) :
    S.card ≤ Fintype.card F + 1 := by
  refine local_rnc_implies_mds_bound (r := 2) (by omega) hv (by omega) fun T hTS hTcard => ?_
  obtain ⟨x, hxS2, hxnz⟩ := hS2_local T hTS hTcard
  have hvT : IsArcOn T v := fun U hUcard hU => hv U hUcard (hU.trans hTS)
  have hvanT : ∀ C, C ⊆ T → C.card = 2 → ∀ c ∈ C, α C (v c) = 0 :=
    fun C hC hCcard c hc => hα_van C (hC.trans hTS) hCcard c hc
  have hneT : ∀ C, C ⊆ T → C.card = 2 → ∀ u ∈ T \ C, α C (v u) ≠ 0 :=
    fun C hC hCcard u hu => hα_ne C (hC.trans hTS) hCcard u
      (mem_sdiff.mpr ⟨hTS (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩)
  exact char_ne_two_S2_P2_six_implies_onRNCOn h2 hTcard hvT α hvanT hneT hxS2 hxnz

end TheoremT2P2Six

end FiniteFieldFermat.Stage4T2Rigidity
