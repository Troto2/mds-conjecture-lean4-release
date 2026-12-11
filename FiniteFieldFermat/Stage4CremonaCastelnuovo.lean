import FiniteFieldFermat.Stage4CastelnuovoGluing

/-!
# Stage 4 Link 2 (T4): Cremona--Castelnuovo Characterization of Rational Normal Curves

Pure-kernel Lean 4 formalization of Theorem T4 (all `r ≥ 2`, ANY field `F` of arbitrary
characteristic, zero `sorry`, zero `native_decide`, standard axioms only):

Given an arc `X ⊂ P^r(F)` (`|X| ≥ r + 4`) normalized so that `r + 1` reference points
`e_0, ..., e_r` form the standard simplex basis and an `(r + 2)`-nd point `p_0` is `[1 : ... : 1]`,
every remaining point `x ∈ X \ {e_0, ..., e_r}` has all coordinates nonzero, so the Cremona
involution
  `J(x_0, ..., x_r) := (x_0⁻¹, ..., x_r⁻¹)`
is well-defined on `X \ {e_0, ..., e_r}`. We prove the complete three-way equivalence:
1. `X` lies on a rational normal curve `RNC_r` (`OnRNCOn S v`);
2. the Cremona image `J(X \ {e_0, ..., e_r})` is collinear with `1 = (1, ..., 1)` in `P^r(F)`;
3. for every `k : Fin (r + 1)`, the `(0, 1, k)`-projection of `X` lies on the unique conic
   through `[1:0:0], [0:1:0], [0:0:1], [1:1:1]` and the `(0, 1, k)`-projection of a fixed
   reference point `p_1 ∈ X \ {e_0, ..., e_r, p_0}`.

We also prove coordinate-free `GL_{r+1}(F)` normalization for arbitrary MDS arcs `v` on `S`,
reducing `OnRNCOn S v` directly to the simplex-normalized equivalence.
-/

open Finset BigOperators FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.Stage4FanBoundary FiniteFieldFermat.Stage4CastelnuovoGluing

namespace FiniteFieldFermat.Stage4CremonaCastelnuovo

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-! ### Section 1: Cremona Involution and Simplex-Normalized `RNC` via `lagrangeMat` -/

/-- The coordinatewise Cremona involution `J(x)_i = x_i⁻¹` on `F^(r+1)`. -/
def cremonaInv {r : ℕ} (x : Fin (r + 1) → F) : Fin (r + 1) → F :=
  fun i => (x i)⁻¹

/-- The all-ones vector `(1, ..., 1) ∈ F^(r+1)`. -/
def allOnesVec (r : ℕ) : Fin (r + 1) → F := fun _ => 1

/-- The `k`-th standard basis vector `e_k ∈ F^(r+1)`. -/
def stdBasisVec (r : ℕ) (k : Fin (r + 1)) : Fin (r + 1) → F := Pi.single k 1

/-- `PointOnRNC` is preserved under nonzero scalar multiplication. -/
lemma pointOnRNC_smul {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    {u : Fin (r + 1) → F} {μ : F} (hμ : μ ≠ 0) (hu : PointOnRNC M u) :
    PointOnRNC M (μ • u) := by
  rcases hu with ⟨p, c, hp, hc, rfl⟩
  exact ⟨p, μ * c, hp, mul_ne_zero hμ hc, by rw [smul_smul]⟩

omit [LinearOrder X] in
/-- `OnRNCOn` is invariant under left multiplication by any invertible matrix `A ∈ GL_{r+1}(F)`. -/
lemma onRNCOn_mulVec_iff {r : ℕ} {S : Finset X} {v : X → (Fin (r + 1) → F)}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) F} (hA : IsUnit A.det) :
    OnRNCOn S (fun x => A.mulVec (v x)) ↔ OnRNCOn S v := by
  constructor
  · rintro ⟨M, hM, hpt⟩
    refine ⟨A⁻¹ * M, ?_, fun x hx => ?_⟩
    · rw [Matrix.det_mul, Matrix.det_nonsing_inv]
      exact hA.ringInverse.mul hM
    · rcases hpt x hx with ⟨p, c, hp, hc, hEq⟩
      dsimp only at hEq
      refine ⟨p, c, hp, hc, ?_⟩
      have h1 : A⁻¹.mulVec (A.mulVec (v x)) = v x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
      rw [← h1, hEq, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  · rintro ⟨M, hM, hpt⟩
    refine ⟨A * M, ?_, fun x hx => ?_⟩
    · rw [Matrix.det_mul]; exact hA.mul hM
    · rcases hpt x hx with ⟨p, c, hp, hc, hEq⟩
      refine ⟨p, c, hp, hc, ?_⟩
      dsimp only
      rw [hEq, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- Every standard basis vector `e_k` lies on the RNC defined by `lagrangeMat a` (for injective `a`). -/
lemma stdBasisVec_on_lagrangeMat_RNC {r : ℕ} {a : Fin (r + 1) → F}
    (ha : Function.Injective a) (k : Fin (r + 1)) :
    PointOnRNC (lagrangeMat a) (stdBasisVec r k) := by
  let P : F := ∏ j ∈ univ.erase k, (a k - a j)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (ha h).symm)
  refine ⟨(a k, 1), P⁻¹, by simp, inv_ne_zero hP, ?_⟩
  ext i
  rw [lagrangeMat_mulVec_veroneseVec]
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, stdBasisVec, Pi.single_apply]
  by_cases hik : i = k
  · subst hik; simp [P, inv_mul_cancel₀ hP]
  · simp only [hik, ↓reduceIte]
    have hzero : ∏ j ∈ univ.erase i, (a k - a j) = 0 :=
      Finset.prod_eq_zero (mem_erase.mpr ⟨Ne.symm hik, mem_univ k⟩) (sub_self (a k))
    rw [hzero, mul_zero]

/-- The all-ones vector `(1, ..., 1)` lies on the RNC defined by `lagrangeMat a`. -/
lemma allOnesVec_on_lagrangeMat_RNC {r : ℕ} (a : Fin (r + 1) → F) :
    PointOnRNC (lagrangeMat a) (allOnesVec r) := by
  refine ⟨(1, 0), 1, by simp, one_ne_zero, ?_⟩
  ext i
  rw [lagrangeMat_mulVec_veroneseVec]
  simp [allOnesVec]

/-- **Cremona-to-RNC point lemma**: If `u ∈ F^(r+1)` has all coordinates nonzero and its
    Cremona inverse satisfies `u_i⁻¹ = s + t * a_i` for all `i`, then `u` lies on the RNC
    defined by `lagrangeMat a`. -/
lemma cremona_collinear_point_on_lagrangeMat_RNC {r : ℕ} {a u : Fin (r + 1) → F}
    (hu_nz : ∀ i, u i ≠ 0) {s t : F} (hcol : ∀ i, (u i)⁻¹ = s + t * a i) :
    PointOnRNC (lagrangeMat a) u := by
  have hst : (s, -t) ≠ (0, 0) := by
    intro h
    have hs : s = 0 := congrArg Prod.fst h
    have ht : t = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
    have h0 := hcol 0
    rw [hs, ht, zero_mul, add_zero] at h0
    exact inv_ne_zero (hu_nz 0) h0
  let P : F := ∏ j : Fin (r + 1), (s + t * a j)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
    rw [← hcol j]; exact inv_ne_zero (hu_nz j)
  refine ⟨(s, -t), P⁻¹, hst, inv_ne_zero hP, ?_⟩
  ext i
  rw [lagrangeMat_mulVec_veroneseVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  let R : F := ∏ j ∈ univ.erase i, (s + t * a j)
  have hR_ne : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
    rw [← hcol j]; exact inv_ne_zero (hu_nz j)
  have hfac : P = (s + t * a i) * R :=
    (Finset.mul_prod_erase univ (fun j => s + t * a j) (mem_univ i)).symm
  have hprod_eq : ∏ j ∈ univ.erase i, (s - a j * -t) = R :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [hprod_eq, hfac, ← hcol i]
  have hui : u i ≠ 0 := hu_nz i
  field_simp [hR_ne, hui]

omit [LinearOrder X] in
/-- **T4 Backward Direction (Collinear Cremona Image ⟹ RNC)**:
    In simplex coordinates (`e_0, ..., e_r` standard basis, `p_0` all-ones), if there exists
    an injective `a : Fin (r + 1) → F` such that every remaining point has all coordinates
    nonzero and Cremona image in `span {1, a}`, then `OnRNCOn S v` holds. -/
theorem cremona_collinear_implies_onRNC {r : ℕ} {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (e : Fin (r + 1) → X) (p₀ : X)
    (he_std : ∀ k, ∃ c : F, c ≠ 0 ∧ v (e k) = c • stdBasisVec r k)
    (hp₀_ones : ∃ c : F, c ≠ 0 ∧ v p₀ = c • allOnesVec r)
    {a : Fin (r + 1) → F} (ha : Function.Injective a)
    (hrem : ∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ →
      (∀ i, v x i ≠ 0) ∧ ∃ s t : F, ∀ i, cremonaInv (v x) i = s + t * a i) :
    OnRNCOn S v := by
  refine ⟨lagrangeMat a, (isUnit_det_lagrangeMat_and_veroneseCols ha).1, fun x hx => ?_⟩
  by_cases hex : ∃ k, x = e k
  · rcases hex with ⟨k, rfl⟩
    rcases he_std k with ⟨c, hc, hEq⟩
    rw [hEq]
    exact pointOnRNC_smul hc (stdBasisVec_on_lagrangeMat_RNC ha k)
  · push Not at hex
    by_cases hp : x = p₀
    · subst hp
      rcases hp₀_ones with ⟨c, hc, hEq⟩
      rw [hEq]
      exact pointOnRNC_smul hc (allOnesVec_on_lagrangeMat_RNC a)
    · rcases hrem x hx hex hp with ⟨hnz, s, t, hcol⟩
      exact cremona_collinear_point_on_lagrangeMat_RNC hnz hcol

/-! ### Section 2: T4 Forward Direction (RNC ⟹ Collinear Cremona Image) -/

omit [LinearOrder X] in
/-- **T4 Forward Direction (RNC ⟹ Collinear Cremona Image)**:
    If `OnRNCOn S v` holds in simplex coordinates (`e_0, ..., e_r` standard basis, `p_0` all-ones),
    then there exists an injective `a : Fin (r + 1) → F` such that for every `x ∈ S` whose
    coordinates are all nonzero, `cremonaInv (v x)` lies in `span {1, a}`. -/
theorem onRNC_implies_cremona_collinear {r : ℕ} (hr1 : 1 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (e : Fin (r + 1) → X) (p₀ : X)
    (he_mem : ∀ k, e k ∈ S) (hp₀_mem : p₀ ∈ S)
    (he_std : ∀ k, ∃ c : F, c ≠ 0 ∧ v (e k) = c • stdBasisVec r k)
    (hp₀_ones : ∃ c : F, c ≠ 0 ∧ v p₀ = c • allOnesVec r)
    (hrnc : OnRNCOn S v) :
    ∃ a : Fin (r + 1) → F, Function.Injective a ∧
      ∀ x ∈ S, (∀ i, v x i ≠ 0) → ∃ s t : F, ∀ i, cremonaInv (v x) i = s + t * a i := by
  rcases hrnc with ⟨M, _hM, hpt⟩
  rcases hpt p₀ hp₀_mem with ⟨q₀, c₀, hq₀_ne, hc₀_ne, hEq_p₀⟩
  have hex_q' : ∃ q' : F × F, q₀.1 * q'.2 - q₀.2 * q'.1 ≠ 0 := by
    by_cases h1 : q₀.1 = 0
    · have h2 : q₀.2 ≠ 0 := fun h2 => hq₀_ne (Prod.ext h1 h2)
      exact ⟨(1, 0), by rw [h1]; simp [h2]⟩
    · exact ⟨(0, 1), by simp [h1]⟩
  rcases hex_q' with ⟨q', hdet_q⟩
  let G := symPowMat r q₀.1 q'.1 q₀.2 q'.2
  let M₁ := M * G
  have hpt₁ : ∀ x ∈ S, PointOnRNC M₁ (v x) := by
    intro x hx
    rcases hpt x hx with ⟨p, c, hp, hc, hEq⟩
    let d := q₀.1 * q'.2 - q₀.2 * q'.1
    have hd : d ≠ 0 := hdet_q
    let p₁ : F × F := ((q'.2 * p.1 - q'.1 * p.2) / d, (-q₀.2 * p.1 + q₀.1 * p.2) / d)
    have hp₁_img : (q₀.1 * p₁.1 + q'.1 * p₁.2, q₀.2 * p₁.1 + q'.2 * p₁.2) = p := by
      ext
      · dsimp only [p₁]
        have hnum : q₀.1 * (q'.2 * p.1 - q'.1 * p.2) + q'.1 * (-q₀.2 * p.1 + q₀.1 * p.2) = d * p.1 := by
          dsimp only [d]; ring
        calc q₀.1 * ((q'.2 * p.1 - q'.1 * p.2) / d) + q'.1 * ((-q₀.2 * p.1 + q₀.1 * p.2) / d)
            = (q₀.1 * (q'.2 * p.1 - q'.1 * p.2) + q'.1 * (-q₀.2 * p.1 + q₀.1 * p.2)) / d := by ring
          _ = (d * p.1) / d := by rw [hnum]
          _ = p.1 := mul_div_cancel_left₀ p.1 hd
      · dsimp only [p₁]
        have hnum : q₀.2 * (q'.2 * p.1 - q'.1 * p.2) + q'.2 * (-q₀.2 * p.1 + q₀.1 * p.2) = d * p.2 := by
          dsimp only [d]; ring
        calc q₀.2 * ((q'.2 * p.1 - q'.1 * p.2) / d) + q'.2 * ((-q₀.2 * p.1 + q₀.1 * p.2) / d)
            = (q₀.2 * (q'.2 * p.1 - q'.1 * p.2) + q'.2 * (-q₀.2 * p.1 + q₀.1 * p.2)) / d := by ring
          _ = (d * p.2) / d := by rw [hnum]
          _ = p.2 := mul_div_cancel_left₀ p.2 hd
    have hp₁_ne : p₁ ≠ (0, 0) := by
      intro h0
      apply hp
      rw [← hp₁_img, h0]; simp
    refine ⟨p₁, c, hp₁_ne, hc, ?_⟩
    rw [hEq]
    dsimp only [M₁, G]
    rw [← Matrix.mulVec_mulVec, symPowMat_mulVec_veroneseVec, hp₁_img]
  have hp₀_M₁ : M₁.mulVec (veroneseVec r (1, 0)) = (c₀⁻¹) • v p₀ := by
    dsimp only [M₁, G]
    rw [← Matrix.mulVec_mulVec, symPowMat_mulVec_veroneseVec]
    have hq₀_eq : (q₀.1 * 1 + q'.1 * 0, q₀.2 * 1 + q'.2 * 0) = q₀ := by ext <;> simp
    rw [hq₀_eq, hEq_p₀, smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul]
  have he_param : ∀ k : Fin (r + 1), ∃ (a_k c_k : F), c_k ≠ 0 ∧
      stdBasisVec r k = c_k • M₁.mulVec (veroneseVec r (a_k, 1)) := by
    intro k
    rcases hpt₁ (e k) (he_mem k) with ⟨pk, ck, hpk_ne, hck_ne, hEq_k⟩
    rcases he_std k with ⟨dk, hdk_ne, hstd_k⟩
    have hpk2 : pk.2 ≠ 0 := by
      intro h0
      have hpk1 : pk.1 ≠ 0 := fun h1 => hpk_ne (Prod.ext h1 h0)
      have hv_eq : veroneseVec r pk = (pk.1 ^ r) • veroneseVec r (1, 0) := by
        have hpair : pk = (pk.1 * (1 : F), pk.1 * (0 : F)) := Prod.ext (by ring) (by rw [h0]; ring)
        conv_lhs => rw [hpair]
        exact veroneseVec_smul r pk.1 (1, 0)
      rw [hv_eq, Matrix.mulVec_smul, hp₀_M₁] at hEq_k
      rcases hp₀_ones with ⟨c1, hc1_ne, hones⟩
      rw [hstd_k, hones, smul_smul, smul_smul, smul_smul] at hEq_k
      have hex_j : ∃ j : Fin (r + 1), j ≠ k := by
        by_cases hk0 : k = 0
        · refine ⟨⟨1, by omega⟩, ?_⟩
          subst hk0
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_zero] at hv
          omega
        · exact ⟨0, Ne.symm hk0⟩
      rcases hex_j with ⟨j, hjk⟩
      have h_at_j := congrFun hEq_k j
      simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec, Pi.single_eq_of_ne hjk, mul_zero,
        allOnesVec, mul_one] at h_at_j
      have hne0 : ck * pk.1 ^ r * c₀⁻¹ * c1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hck_ne (pow_ne_zero r hpk1)) (inv_ne_zero hc₀_ne)) hc1_ne
      exact hne0 (by linear_combination -h_at_j)
    refine ⟨pk.1 / pk.2, dk⁻¹ * (ck * pk.2 ^ r),
      mul_ne_zero (inv_ne_zero hdk_ne) (mul_ne_zero hck_ne (pow_ne_zero r hpk2)), ?_⟩
    have hv_eq : veroneseVec r pk = (pk.2 ^ r) • veroneseVec r (pk.1 / pk.2, 1) := by
      have hpair : pk = (pk.2 * (pk.1 / pk.2), pk.2 * 1) :=
        Prod.ext (by field_simp [hpk2]) (by ring)
      conv_lhs => rw [hpair]
      exact veroneseVec_smul r pk.2 (pk.1 / pk.2, 1)
    rw [hv_eq, Matrix.mulVec_smul, smul_smul] at hEq_k
    rw [← smul_smul, ← hEq_k, hstd_k, smul_smul, inv_mul_cancel₀ hdk_ne, one_smul]
  choose a ca hca_ne hca_eq using he_param
  have ha_inj : Function.Injective a := by
    intro k₁ k₂ heq
    by_contra hne
    have h1 := hca_eq k₁
    have h2 := hca_eq k₂
    rw [heq] at h1
    have hscale : (stdBasisVec r k₁ : Fin (r + 1) → F) = (ca k₁ * (ca k₂)⁻¹) • stdBasisVec r k₂ := by
      have hmul : (ca k₁ * (ca k₂)⁻¹) * ca k₂ = ca k₁ := by field_simp [hca_ne k₂]
      rw [h1, h2, smul_smul, hmul]
    have h_at := congrFun hscale k₁
    simp only [stdBasisVec, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hne, mul_zero] at h_at
    exact one_ne_zero h_at
  have hM₁_mul_V : M₁ * veroneseCols a = Matrix.diagonal (fun k => (ca k)⁻¹) := by
    ext i k
    have hcol : (M₁ * veroneseCols a) i k = (M₁.mulVec (veroneseVec r (a k, 1))) i := rfl
    rw [hcol]
    have hv_eq : M₁.mulVec (veroneseVec r (a k, 1)) = (ca k)⁻¹ • stdBasisVec r k := by
      rw [hca_eq k, smul_smul, inv_mul_cancel₀ (hca_ne k), one_smul]
    rw [hv_eq]
    by_cases hik : i = k
    · subst hik; simp [stdBasisVec]
    · simp [stdBasisVec, hik]
  let L_diag : Fin (r + 1) → F := fun k => ∏ j ∈ univ.erase k, (a k - a j)
  have hL_ne : ∀ k, L_diag k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (ha_inj h).symm)
  let D_vec : Fin (r + 1) → F := fun k => (ca k)⁻¹ * (L_diag k)⁻¹
  have hM₁_eq : M₁ = Matrix.diagonal D_vec * lagrangeMat a := by
    have hV_unit := (isUnit_det_lagrangeMat_and_veroneseCols ha_inj).2
    have hmul : M₁ * veroneseCols a = (Matrix.diagonal D_vec * lagrangeMat a) * veroneseCols a := by
      rw [hM₁_mul_V, Matrix.mul_assoc, lagrangeMat_mul_veroneseCols, Matrix.diagonal_mul_diagonal]
      ext i k
      simp only [Matrix.diagonal_apply]
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        change (ca i)⁻¹ = ((ca i)⁻¹ * (L_diag i)⁻¹) * L_diag i
        rw [mul_assoc, inv_mul_cancel₀ (hL_ne i), mul_one]
      · simp [hik]
    calc M₁ = M₁ * (veroneseCols a * (veroneseCols a)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hV_unit, Matrix.mul_one]
      _ = (M₁ * veroneseCols a) * (veroneseCols a)⁻¹ := by
            rw [← Matrix.mul_assoc]
      _ = ((Matrix.diagonal D_vec * lagrangeMat a) * veroneseCols a) * (veroneseCols a)⁻¹ := by
            rw [hmul]
      _ = (Matrix.diagonal D_vec * lagrangeMat a) * (veroneseCols a * (veroneseCols a)⁻¹) := by
            rw [Matrix.mul_assoc]
      _ = Matrix.diagonal D_vec * lagrangeMat a := by
            rw [Matrix.mul_nonsing_inv _ hV_unit, Matrix.mul_one]
  rcases hp₀_ones with ⟨c1, hc1_ne, hones⟩
  have hD_const : ∀ i, D_vec i = c₀⁻¹ * c1 := by
    intro i
    have h1 := congrFun hp₀_M₁ i
    rw [hM₁_eq, ← Matrix.mulVec_mulVec, lagrangeMat_mulVec_veroneseVec, hones] at h1
    simp only [Matrix.mulVec_diagonal, mul_zero, sub_zero, Finset.prod_const, one_pow, mul_one,
      Pi.smul_apply, smul_eq_mul, allOnesVec] at h1
    exact h1
  let γ : F := c₀⁻¹ * c1
  refine ⟨a, ha_inj, fun x hx hnz => ?_⟩
  rcases hpt₁ x hx with ⟨p, c, _hp_ne, _hc_ne, hEq_x⟩
  have hcoord : ∀ i, v x i = (c * γ) * ∏ j ∈ univ.erase i, (p.1 - a j * p.2) := by
    intro i
    have h1 := congrFun hEq_x i
    rw [hM₁_eq, ← Matrix.mulVec_mulVec, lagrangeMat_mulVec_veroneseVec] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hD_const i] at h1
    rw [h1]; ring
  have hlin_ne : ∀ j, p.1 - a j * p.2 ≠ 0 := by
    intro j
    have hex_i : ∃ i : Fin (r + 1), i ≠ j := by
      by_cases hj0 : j = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        subst hj0
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_zero] at hv
        omega
      · exact ⟨0, Ne.symm hj0⟩
    rcases hex_i with ⟨i, hij⟩
    intro h0
    apply hnz i
    rw [hcoord i]
    have hprod0 : ∏ k ∈ univ.erase i, (p.1 - a k * p.2) = 0 :=
      Finset.prod_eq_zero (mem_erase.mpr ⟨hij.symm, mem_univ j⟩) h0
    rw [hprod0, mul_zero]
  let Q : F := ∏ j : Fin (r + 1), (p.1 - a j * p.2)
  refine ⟨(c * γ * Q)⁻¹ * p.1, -(c * γ * Q)⁻¹ * p.2, fun i => ?_⟩
  dsimp only [cremonaInv]
  let R : F := ∏ j ∈ univ.erase i, (p.1 - a j * p.2)
  have hfac : Q = (p.1 - a i * p.2) * R :=
    (Finset.mul_prod_erase univ (fun j => p.1 - a j * p.2) (mem_univ i)).symm
  have hne : p.1 - a i * p.2 ≠ 0 := hlin_ne i
  have hv_i : v x i = (c * γ * Q) * (p.1 - a i * p.2)⁻¹ := by
    rw [hcoord i, hfac]
    change c * γ * R = c * γ * ((p.1 - a i * p.2) * R) * (p.1 - a i * p.2)⁻¹
    field_simp [hne]
  rw [hv_i, mul_inv_rev, inv_inv]
  ring

/-! ### Section 3: Equivalence with `(0, 1, k)` Triple Conic Projections (All `r ≥ 2`) -/

/-- The unique conic equation through `[1:0:0], [0:1:0], [0:0:1], [1:1:1]` and the `(0, 1, k)`
    projection of `x'` evaluated at the `(0, 1, k)` projection of `x`:
    `((x'_1)⁻¹ - (x'_k)⁻¹) x_1 x_k + ((x'_k)⁻¹ - (x'_0)⁻¹) x_0 x_k + ((x'_0)⁻¹ - (x'_1)⁻¹) x_0 x_1 = 0`. -/
def tripleConicEq {r : ℕ} (hr2 : 2 ≤ r) (x' x : Fin (r + 1) → F) (k : Fin (r + 1)) : Prop :=
  let i0 : Fin (r + 1) := ⟨0, by omega⟩
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  ((x' i1)⁻¹ - (x' k)⁻¹) * (x i1 * x k) +
  ((x' k)⁻¹ - (x' i0)⁻¹) * (x i0 * x k) +
  ((x' i0)⁻¹ - (x' i1)⁻¹) * (x i0 * x i1) = 0

/-- **Pointwise Equivalence (2) ↔ (3)**:
    For any reference point `x'` with nonzero coordinates and `x'_0 ≠ x'_1`, and any point `x`
    with all coordinates nonzero: `cremonaInv x ∈ span {1, cremonaInv x'}` if and only if
    `tripleConicEq hr2 x' x k` holds for every `k : Fin (r + 1)`. -/
lemma cremona_collinear_iff_tripleConicEq {r : ℕ} (hr2 : 2 ≤ r)
    {x' x : Fin (r + 1) → F}
    (hx'_nz : ∀ i, x' i ≠ 0) (hx_nz : ∀ i, x i ≠ 0)
    (hx'_01 : x' ⟨0, by omega⟩ ≠ x' ⟨1, by omega⟩) :
    (∃ s t : F, ∀ k, cremonaInv x k = s + t * cremonaInv x' k) ↔
      (∀ k, tripleConicEq hr2 x' x k) := by
  let i0 : Fin (r + 1) := ⟨0, by omega⟩
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  have hinv_01 : (x' i0)⁻¹ - (x' i1)⁻¹ ≠ 0 := by
    intro h
    exact hx'_01 (inv_injective (sub_eq_zero.mp h))
  constructor
  · rintro ⟨s, t, hst⟩ k
    change ((x' i1)⁻¹ - (x' k)⁻¹) * (x i1 * x k) +
      ((x' k)⁻¹ - (x' i0)⁻¹) * (x i0 * x k) +
      ((x' i0)⁻¹ - (x' i1)⁻¹) * (x i0 * x i1) = 0
    have h0 : x i0 ≠ 0 := hx_nz i0
    have h1 : x i1 ≠ 0 := hx_nz i1
    have hk : x k ≠ 0 := hx_nz k
    have hdiv : ((x' i1)⁻¹ - (x' k)⁻¹) * (x i0)⁻¹ +
                ((x' k)⁻¹ - (x' i0)⁻¹) * (x i1)⁻¹ +
                ((x' i0)⁻¹ - (x' i1)⁻¹) * (x k)⁻¹ = 0 := by
      have e0 := hst i0; have e1 := hst i1; have ek := hst k
      dsimp only [cremonaInv] at e0 e1 ek
      rw [e0, e1, ek]; ring
    have hmul : (((x' i1)⁻¹ - (x' k)⁻¹) * (x i0)⁻¹ +
                 ((x' k)⁻¹ - (x' i0)⁻¹) * (x i1)⁻¹ +
                 ((x' i0)⁻¹ - (x' i1)⁻¹) * (x k)⁻¹) * (x i0 * x i1 * x k) = 0 := by
      rw [hdiv, zero_mul]
    rw [← hmul]
    field_simp [h0, h1, hk]
  · intro hconic
    let d := (x' i0)⁻¹ - (x' i1)⁻¹
    let t := ((x i0)⁻¹ - (x i1)⁻¹) / d
    let s := (x i0)⁻¹ - t * (x' i0)⁻¹
    refine ⟨s, t, fun k => ?_⟩
    dsimp only [cremonaInv]
    have hc : ((x' i1)⁻¹ - (x' k)⁻¹) * (x i1 * x k) +
        ((x' k)⁻¹ - (x' i0)⁻¹) * (x i0 * x k) +
        ((x' i0)⁻¹ - (x' i1)⁻¹) * (x i0 * x i1) = 0 := hconic k
    have h0 : x i0 ≠ 0 := hx_nz i0
    have h1 : x i1 ≠ 0 := hx_nz i1
    have hk : x k ≠ 0 := hx_nz k
    have hdiv : ((x' i1)⁻¹ - (x' k)⁻¹) * (x i0)⁻¹ +
                ((x' k)⁻¹ - (x' i0)⁻¹) * (x i1)⁻¹ +
                ((x' i0)⁻¹ - (x' i1)⁻¹) * (x k)⁻¹ = 0 := by
      have hmul : (((x' i1)⁻¹ - (x' k)⁻¹) * (x i0)⁻¹ +
                   ((x' k)⁻¹ - (x' i0)⁻¹) * (x i1)⁻¹ +
                   ((x' i0)⁻¹ - (x' i1)⁻¹) * (x k)⁻¹) * (x i0 * x i1 * x k) = 0 := by
        have hident : (((x' i1)⁻¹ - (x' k)⁻¹) * (x i0)⁻¹ +
                ((x' k)⁻¹ - (x' i0)⁻¹) * (x i1)⁻¹ +
                ((x' i0)⁻¹ - (x' i1)⁻¹) * (x k)⁻¹) * (x i0 * x i1 * x k) =
               ((x' i1)⁻¹ - (x' k)⁻¹) * (x i1 * x k) +
               ((x' k)⁻¹ - (x' i0)⁻¹) * (x i0 * x k) +
               ((x' i0)⁻¹ - (x' i1)⁻¹) * (x i0 * x i1) := by
          field_simp [h0, h1, hk]
        rw [hident]; exact hc
      exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (mul_ne_zero h0 h1) hk)
    dsimp only [s, t, d]
    have hd : (x' i0)⁻¹ - (x' i1)⁻¹ ≠ 0 := hinv_01
    have hstep : ((x' i0)⁻¹ - (x' i1)⁻¹) * (x k)⁻¹ =
        ((x' i0)⁻¹ - (x' i1)⁻¹) * ((x i0)⁻¹ - ((x i0)⁻¹ - (x i1)⁻¹) / ((x' i0)⁻¹ - (x' i1)⁻¹) * (x' i0)⁻¹ +
          ((x i0)⁻¹ - (x i1)⁻¹) / ((x' i0)⁻¹ - (x' i1)⁻¹) * (x' k)⁻¹) := by
      have hsimp : ((x' i0)⁻¹ - (x' i1)⁻¹) * ((x i0)⁻¹ - ((x i0)⁻¹ - (x i1)⁻¹) / ((x' i0)⁻¹ - (x' i1)⁻¹) * (x' i0)⁻¹ +
          ((x i0)⁻¹ - (x i1)⁻¹) / ((x' i0)⁻¹ - (x' i1)⁻¹) * (x' k)⁻¹) =
          ((x' i0)⁻¹ - (x' i1)⁻¹) * (x i0)⁻¹ - ((x i0)⁻¹ - (x i1)⁻¹) * (x' i0)⁻¹ +
          ((x i0)⁻¹ - (x i1)⁻¹) * (x' k)⁻¹ := by
        field_simp [hd]
      rw [hsimp]
      linear_combination hdiv
    exact mul_left_cancel₀ hd hstep

omit [LinearOrder X] in
/-- **Main Theorem T4 (Cremona--Castelnuovo Three-Way Equivalence, All `r ≥ 2`, Arbitrary Field `F`)**:
    In simplex coordinates (`e_0, ..., e_r` standard basis, `p_0` all-ones, `p_1` reference point
    with pairwise distinct nonzero coordinates), the following three statements are equivalent:
    1. `OnRNCOn S v`;
    2. `∀ x ∈ S_rem, ∃ s t, ∀ k, cremonaInv (v x) k = s + t * cremonaInv (v p_1) k`;
    3. `∀ x ∈ S_rem, ∀ k, tripleConicEq hr2 (v p_1) (v x) k`. -/
theorem cremona_castelnuovo_simplex_equiv {r : ℕ} (hr2 : 2 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (e : Fin (r + 1) → X) (p₀ p₁ : X)
    (he_mem : ∀ k, e k ∈ S) (hp₀_mem : p₀ ∈ S) (hp₁_mem : p₁ ∈ S)
    (he_std : ∀ k, ∃ c : F, c ≠ 0 ∧ v (e k) = c • stdBasisVec r k)
    (hp₀_ones : ∃ c : F, c ≠ 0 ∧ v p₀ = c • allOnesVec r)
    (hp₁_nz : ∀ i, v p₁ i ≠ 0) (hp₁_inj : Function.Injective (v p₁))
    (hrem_nz : ∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ → ∀ i, v x i ≠ 0) :
    (OnRNCOn S v ↔
      ∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ →
        ∃ s t : F, ∀ k, cremonaInv (v x) k = s + t * cremonaInv (v p₁) k) ∧
    ((∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ →
        ∃ s t : F, ∀ k, cremonaInv (v x) k = s + t * cremonaInv (v p₁) k) ↔
      ∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ → ∀ k, tripleConicEq hr2 (v p₁) (v x) k) := by
  have hr1 : 1 ≤ r := by omega
  have hp₁_01 : v p₁ ⟨0, by omega⟩ ≠ v p₁ ⟨1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val (hp₁_inj h)
    norm_num at hv
  have h23 :
      (∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ →
        ∃ s t : F, ∀ k, cremonaInv (v x) k = s + t * cremonaInv (v p₁) k) ↔
      (∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ → ∀ k, tripleConicEq hr2 (v p₁) (v x) k) := by
    constructor <;> intro h x hx he hp
    · exact (cremona_collinear_iff_tripleConicEq hr2 hp₁_nz (hrem_nz x hx he hp) hp₁_01).mp (h x hx he hp)
    · exact (cremona_collinear_iff_tripleConicEq hr2 hp₁_nz (hrem_nz x hx he hp) hp₁_01).mpr (h x hx he hp)
  refine ⟨?_, h23⟩
  constructor
  · intro hrnc
    obtain ⟨a, _ha_inj, hcol⟩ := onRNC_implies_cremona_collinear hr1 e p₀ he_mem hp₀_mem he_std hp₀_ones hrnc
    obtain ⟨s₁, t₁, hcol₁⟩ := hcol p₁ hp₁_mem hp₁_nz
    have ht₁ : t₁ ≠ 0 := by
      intro h0
      have e0 := hcol₁ ⟨0, by omega⟩
      have e1 := hcol₁ ⟨1, by omega⟩
      rw [h0, zero_mul, add_zero] at e0 e1
      exact hp₁_01 (inv_injective (e0.trans e1.symm))
    intro x hx he hp
    obtain ⟨sx, tx, hcolx⟩ := hcol x hx (hrem_nz x hx he hp)
    refine ⟨sx - (tx / t₁) * s₁, tx / t₁, fun k => ?_⟩
    rw [hcolx k, hcol₁ k]
    field_simp [ht₁]; ring
  · intro hcol
    have ha_inj : Function.Injective (cremonaInv (v p₁)) := fun i j h => hp₁_inj (inv_injective h)
    exact cremona_collinear_implies_onRNC e p₀ he_std hp₀_ones ha_inj
      (fun x hx he hp => ⟨hrem_nz x hx he hp, hcol x hx he hp⟩)

/-! ### Section 4: Coordinate-Free Simplex Normalization for Arbitrary MDS Arcs -/


private lemma isArcOn_linearIndependent {r : ℕ} {S : Finset X} {v : X → (Fin (r + 1) → F)}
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
    have : f k ∈ Set.range (T.orderEmbOfFin hTcard) := by rw [hrange]; exact hk
    exact this
  choose g hg using hbij
  have hg_inj : Function.Injective g := fun k₁ k₂ h => hf_inj (by rw [← hg k₁, ← hg k₂, h])
  have hfun : (fun k => v (f k)) = (fun j => v ((T.orderEmbOfFin hTcard) j)) ∘ g := by
    ext k i; simp [hg k]
  rw [hfun]
  exact hli_ord.comp g hg_inj

/-- Any MDS arc `v` on `S` with `r + 2` distinct points `e_0, ..., e_r, p_0 ∈ S` can be
    normalized by an explicit `A ∈ GL_{r+1}(F)` so that `A · v(e_k) = c_k • stdBasisVec r k`,
    `A · v(p_0) = allOnesVec r`, and every remaining point `x ∈ S \ {e_0, ..., e_r, p_0}`
    has all coordinates nonzero and pairwise distinct. -/
theorem exists_simplex_normalization_of_isArc {r : ℕ} {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (e : Fin (r + 1) → X) (he_inj : Function.Injective e)
    (he_mem : ∀ k, e k ∈ S) (p₀ : X) (hp₀_mem : p₀ ∈ S) (hp₀_ne : ∀ k, p₀ ≠ e k) :
    ∃ A : Matrix (Fin (r + 1)) (Fin (r + 1)) F, IsUnit A.det ∧
      (∀ k, ∃ c : F, c ≠ 0 ∧ A.mulVec (v (e k)) = c • stdBasisVec r k) ∧
      (A.mulVec (v p₀) = allOnesVec r) ∧
      (∀ x ∈ S, (∀ k, x ≠ e k) → ∀ i, A.mulVec (v x) i ≠ 0) ∧
      (∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ → Function.Injective (A.mulVec (v x))) := by
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of fun i k => v (e k) i
  have hB_li : LinearIndependent F (fun k => v (e k)) :=
    isArcOn_linearIndependent hv e he_inj he_mem
  have hB_unit : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    rw [← Matrix.det_transpose] at hdet0
    have hrows : LinearIndependent F (fun k => B.transpose k) := hB_li
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrows)).ne_zero hdet0
  let w₀ : Fin (r + 1) → F := B⁻¹.mulVec (v p₀)
  have hcoord_nz : ∀ x ∈ S, (∀ k, x ≠ e k) → ∀ i, B⁻¹.mulVec (v x) i ≠ 0 := by
    intro x hx hx_ne i h0
    have hsum : v x = ∑ k : Fin (r + 1), B⁻¹.mulVec (v x) k • v (e k) := by
      have h1 : B.mulVec (B⁻¹.mulVec (v x)) = v x := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB_unit, Matrix.one_mulVec]
      ext j
      conv_lhs => rw [← h1]
      simp [Matrix.mulVec, dotProduct, B, Finset.sum_apply, mul_comm]
    let f : Fin (r + 1) → X := fun k => if k = i then x else e k
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ h
      dsimp only [f] at h
      by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
      · exact h1.trans h2.symm
      · rw [if_pos h1, if_neg h2] at h; exact absurd h (hx_ne k₂)
      · rw [if_neg h1, if_pos h2] at h; exact absurd h.symm (hx_ne k₁)
      · rw [if_neg h1, if_neg h2] at h; exact he_inj h
    have hli_f : LinearIndependent F (fun k => v (f k)) :=
      isArcOn_linearIndependent hv f hf_inj fun k => by dsimp only [f]; split_ifs; exact hx; exact he_mem k
    let coeff : Fin (r + 1) → F := fun k => if k = i then -1 else B⁻¹.mulVec (v x) k
    have hcomb : ∑ k : Fin (r + 1), coeff k • v (f k) = 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      have hterm_i : coeff i • v (f i) = -(v x) := by simp [coeff, f]
      have hrest : ∑ k ∈ univ.erase i, coeff k • v (f k) = v x := by
        rw [hsum, ← Finset.add_sum_erase _ _ (mem_univ i), h0, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (mem_erase.mp hk).1
        simp [coeff, f, hki]
      rw [hterm_i, hrest, neg_add_cancel]
    have hci := Fintype.linearIndependent_iff.mp hli_f coeff hcomb i
    simp [coeff] at hci
  have hw₀_nz : ∀ i, w₀ i ≠ 0 := hcoord_nz p₀ hp₀_mem hp₀_ne
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.diagonal (fun i => (w₀ i)⁻¹)
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hw₀_nz i)
  let A := D * B⁻¹
  have hA_unit : IsUnit A.det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact hD_unit.mul hB_unit.ringInverse
  refine ⟨A, hA_unit, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨(w₀ k)⁻¹, inv_ne_zero (hw₀_nz k), ?_⟩
    have hBe : B⁻¹.mulVec (v (e k)) = stdBasisVec r k := by
      have h1 : B.mulVec (stdBasisVec r k) = v (e k) := by
        ext i; simp [Matrix.mulVec, dotProduct, B, stdBasisVec, Pi.single_apply]
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_unit, Matrix.one_mulVec]
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec, hBe]
    ext i
    simp only [D, Matrix.mulVec_diagonal, stdBasisVec, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k <;> simp [hik]
  · ext i
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec]
    simp [D, Matrix.mulVec_diagonal, w₀, allOnesVec, inv_mul_cancel₀ (hw₀_nz i)]
  · intro x hx hx_ne i
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec]
    simp only [D, Matrix.mulVec_diagonal]
    exact mul_ne_zero (inv_ne_zero (hw₀_nz i)) (hcoord_nz x hx hx_ne i)
  · intro x hx hx_ne hxp₀ i j hEq
    by_contra hij
    let μ : F := A.mulVec (v x) i
    have hAp₀ : ∀ m, A.mulVec (v p₀) m = 1 := by
      intro m
      dsimp only [A]
      rw [← Matrix.mulVec_mulVec]
      simp [D, Matrix.mulVec_diagonal, w₀, inv_mul_cancel₀ (hw₀_nz m)]
    have hdiff_i : A.mulVec (v x - μ • v p₀) i = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp [μ, hAp₀ i]
    have hdiff_j : A.mulVec (v x - μ • v p₀) j = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp [μ, hEq, hAp₀ j]
    let f : Fin (r + 1) → X := fun k => if k = i then x else if k = j then p₀ else e k
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ h
      dsimp only [f] at h
      by_cases h1i : k₁ = i <;> by_cases h2i : k₂ = i
      · exact h1i.trans h2i.symm
      · rw [if_pos h1i, if_neg h2i] at h
        split_ifs at h with h2j
        · exact absurd h hxp₀
        · exact absurd h (hx_ne k₂)
      · rw [if_neg h1i, if_pos h2i] at h
        split_ifs at h with h1j
        · exact absurd h.symm hxp₀
        · exact absurd h.symm (hx_ne k₁)
      · rw [if_neg h1i, if_neg h2i] at h
        by_cases h1j : k₁ = j <;> by_cases h2j : k₂ = j
        · exact h1j.trans h2j.symm
        · rw [if_pos h1j, if_neg h2j] at h; exact absurd h (hp₀_ne k₂)
        · rw [if_neg h1j, if_pos h2j] at h; exact absurd h.symm (hp₀_ne k₁)
        · rw [if_neg h1j, if_neg h2j] at h; exact he_inj h
    have hli_f : LinearIndependent F (fun k => v (f k)) :=
      isArcOn_linearIndependent hv f hf_inj fun k => by dsimp only [f]; split_ifs; exact hx; exact hp₀_mem; exact he_mem k
    let coeff : Fin (r + 1) → F := fun k =>
      if k = i then 1 else if k = j then -μ else -(A.mulVec (v x - μ • v p₀) k * w₀ k)
    have hA_comb : A.mulVec (∑ k : Fin (r + 1), coeff k • v (f k)) = 0 := by
      rw [Matrix.mulVec_sum]
      ext m
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (mem_univ i),
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
      have hterm_i : coeff i * A.mulVec (v (f i)) m = A.mulVec (v x) m := by simp [coeff, f]
      have hterm_j : coeff j * A.mulVec (v (f j)) m = -μ * A.mulVec (v p₀) m := by
        simp [coeff, f, Ne.symm hij]
      have hterm_rest : ∑ k ∈ (univ.erase i).erase j, coeff k * A.mulVec (v (f k)) m =
          if m = i ∨ m = j then 0 else -(A.mulVec (v x - μ • v p₀) m) := by
        have he_eval : ∀ k, A.mulVec (v (e k)) m = if m = k then (w₀ k)⁻¹ else 0 := by
          intro k
          have hBe : B⁻¹.mulVec (v (e k)) = stdBasisVec r k := by
            have h1 : B.mulVec (stdBasisVec r k) = v (e k) := by
              ext q; simp [Matrix.mulVec, dotProduct, B, stdBasisVec, Pi.single_apply]
            rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_unit, Matrix.one_mulVec]
          dsimp only [A]
          rw [← Matrix.mulVec_mulVec, hBe]
          simp only [D, Matrix.mulVec_diagonal, stdBasisVec, Pi.single_apply]
          by_cases hmk : m = k <;> simp [hmk]
        have hsum_eq : ∑ k ∈ (univ.erase i).erase j, coeff k * A.mulVec (v (f k)) m =
            ∑ k ∈ (univ.erase i).erase j, if m = k then -(A.mulVec (v x - μ • v p₀) k) else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (mem_erase.mp hk).1
          have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
          simp only [coeff, f, hki, hkj, ↓reduceIte, he_eval k]
          split_ifs with hmk
          · rw [neg_mul, mul_assoc, mul_inv_cancel₀ (hw₀_nz k), mul_one]
          · simp
        rw [hsum_eq]
        by_cases hmj : m = i ∨ m = j
        · rw [if_pos hmj]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkj : k ≠ j := (mem_erase.mp hk).1
          have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
          have hmk : m ≠ k := by rcases hmj with rfl | rfl; exact hki.symm; exact hkj.symm
          simp [hmk]
        · rw [if_neg hmj]
          push Not at hmj
          have hm_mem : m ∈ (univ.erase i).erase j :=
            mem_erase.mpr ⟨hmj.2, mem_erase.mpr ⟨hmj.1, mem_univ m⟩⟩
          rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; simp [Ne.symm hkm]
          · intro hm_not; exact absurd hm_mem hm_not
      rw [hterm_i, hterm_j, hterm_rest]
      have hdiff_m : A.mulVec (v x) m + -μ * A.mulVec (v p₀) m = A.mulVec (v x - μ • v p₀) m := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]; simp; ring
      rw [← add_assoc, hdiff_m]
      split_ifs with hm
      · rcases hm with rfl | rfl
        · rw [hdiff_i, add_zero]
        · rw [hdiff_j, add_zero]
      · exact add_neg_cancel _
    have hcomb : ∑ k : Fin (r + 1), coeff k • v (f k) = 0 := by
      calc ∑ k : Fin (r + 1), coeff k • v (f k)
          = (A⁻¹ * A).mulVec (∑ k : Fin (r + 1), coeff k • v (f k)) := by
              rw [Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
        _ = A⁻¹.mulVec (A.mulVec (∑ k : Fin (r + 1), coeff k • v (f k))) := by
              rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hA_comb, Matrix.mulVec_zero]
    have hci := Fintype.linearIndependent_iff.mp hli_f coeff hcomb i
    simp [coeff] at hci

/-- **Coordinate-Free Cremona--Castelnuovo Characterization (Theorem T4, General MDS Arcs)**:
    Given any MDS arc `v : X → (Fin (r + 1) → F)` on `S` (with `r ≥ 2`) and any `r + 3` distinct
    points `e_0, ..., e_r, p_0, p_1 ∈ S`, there exists `A ∈ GL_{r+1}(F)` normalizing the simplex
    `(e_0, ..., e_r, p_0)` such that `OnRNCOn S v` holds if and only if for every remaining point
    `x ∈ S \ {e_0, ..., e_r, p_0}` the Cremona image `cremonaInv (A · v x)` lies on the affine
    line through `1` and `cremonaInv (A · v p_1)`, equivalently `tripleConicEq hr2 (A · v p_1) (A · v x) k`
    holds for all `k`. -/
theorem cremona_castelnuovo_coord_free {r : ℕ} (hr2 : 2 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (e : Fin (r + 1) → X) (he_inj : Function.Injective e)
    (he_mem : ∀ k, e k ∈ S) (p₀ p₁ : X) (hp₀_mem : p₀ ∈ S) (hp₁_mem : p₁ ∈ S)
    (hp₀_ne : ∀ k, p₀ ≠ e k) (hp₁_ne : ∀ k, p₁ ≠ e k) (hp₁_ne_p₀ : p₁ ≠ p₀) :
    ∃ A : Matrix (Fin (r + 1)) (Fin (r + 1)) F, IsUnit A.det ∧
      (OnRNCOn S v ↔
        ∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ →
          ∃ s t : F, ∀ k, cremonaInv (A.mulVec (v x)) k = s + t * cremonaInv (A.mulVec (v p₁)) k) ∧
      ((∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ →
          ∃ s t : F, ∀ k, cremonaInv (A.mulVec (v x)) k = s + t * cremonaInv (A.mulVec (v p₁)) k) ↔
        ∀ x ∈ S, (∀ k, x ≠ e k) → x ≠ p₀ → ∀ k, tripleConicEq hr2 (A.mulVec (v p₁)) (A.mulVec (v x)) k) := by
  obtain ⟨A, hA_unit, he_std, hp₀_ones, hnz, hinj⟩ :=
    exists_simplex_normalization_of_isArc hv e he_inj he_mem p₀ hp₀_mem hp₀_ne
  let w : X → (Fin (r + 1) → F) := fun x => A.mulVec (v x)
  have hEq := cremona_castelnuovo_simplex_equiv hr2 (S := S) (v := w) e p₀ p₁
    he_mem hp₀_mem hp₁_mem he_std ⟨1, one_ne_zero, by simp [w, hp₀_ones]⟩
    (hnz p₁ hp₁_mem hp₁_ne) (hinj p₁ hp₁_mem hp₁_ne hp₁_ne_p₀)
    (fun x hx he _ => hnz x hx he)
  refine ⟨A, hA_unit, ?_, hEq.2⟩
  exact (onRNCOn_mulVec_iff hA_unit).symm.trans hEq.1

end FiniteFieldFermat.Stage4CremonaCastelnuovo
