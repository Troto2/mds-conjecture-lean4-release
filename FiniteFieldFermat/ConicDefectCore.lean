import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-
# ConicDefectCore: Shared Definitions for Conic-Defect Tangent Triples

Minimal shared core (`elemSymm`, `IsConicDefectTriple`, `conicDefect_top_triple_product`)
extracted from Stage 38 so Stage 40–41 no longer depend on the superseded `m = 2 ↔ p - 2`
special-case proofs.
-/

namespace FiniteFieldFermat.Stage38

open scoped BigOperators

variable {K : Type*} [Field K]


/-- The `m`-th elementary symmetric polynomial of a finite set `T : Finset K`. -/
def elemSymm [DecidableEq K] (m : ℕ) (T : Finset K) : K :=
  ∑ S ∈ T.powersetCard m, ∏ x ∈ S, x

/-- A triple of tangent slope sets `(Tx, Ty, Tz)` of common size `t` arising from a
nondegenerate conic with tangent slopes `(lam0, mu0, nu0)` (`lam0 * mu0 * nu0 = -1`)
minus `t - 1` distinct conic points parameterized by `S ⊆ K \ {0, 1}` via the order-3
Möbius orbit `u ↦ (1 - u)⁻¹, 1 - u⁻¹, u`. -/
structure IsConicDefectTriple [DecidableEq K] (t : ℕ)
    (Tx Ty Tz : Finset K) (lam0 mu0 nu0 : K) : Prop where
  ht_pos : 1 ≤ t
  hlam0 : lam0 ≠ 0
  hmu0 : mu0 ≠ 0
  hnu0 : nu0 ≠ 0
  hsegre0 : lam0 * mu0 * nu0 = -1
  exists_param : ∃ S : Finset K,
    S.card = t - 1 ∧
    (∀ u ∈ S, u ≠ 0 ∧ u ≠ 1) ∧
    Tx = insert lam0 (S.image (fun u => lam0 / (1 - u))) ∧
    Ty = insert mu0 (S.image (fun u => mu0 * (1 - u⁻¹))) ∧
    Tz = insert nu0 (S.image (fun u => nu0 * u))


private lemma elemSymm_top [DecidableEq K] (T : Finset K) :
    elemSymm T.card T = ∏ x ∈ T, x := by
  simp [elemSymm]


private lemma conicDefect_param_facts [DecidableEq K] {t : ℕ} {Tx Ty Tz : Finset K}
    {lam0 mu0 nu0 : K} (h : IsConicDefectTriple t Tx Ty Tz lam0 mu0 nu0) :
    ∃ S : Finset K,
      S.card = t - 1 ∧
      (∀ u ∈ S, u ≠ 0 ∧ u ≠ 1) ∧
      Tx = (insert (1 : K) (S.image (fun u => (1 - u)⁻¹))).image (fun x => lam0 * x) ∧
      Ty = (insert (1 : K) (S.image (fun u => 1 - u⁻¹))).image (fun x => mu0 * x) ∧
      Tz = (insert (1 : K) (S.image id)).image (fun x => nu0 * x) ∧
      (1 : K) ∉ S.image (fun u => (1 - u)⁻¹) ∧
      (1 : K) ∉ S.image (fun u => 1 - u⁻¹) ∧
      (1 : K) ∉ S ∧
      Tx.card = t ∧ Ty.card = t ∧ Tz.card = t ∧
      (∀ x ∈ Tx, x ≠ 0) ∧ (∀ y ∈ Ty, y ≠ 0) ∧ (∀ z ∈ Tz, z ≠ 0) := by
  rcases h.exists_param with ⟨S, hScard, hSprop, hTx, hTy, hTz⟩
  have h1S : (1 : K) ∉ S := fun h1 => (hSprop 1 h1).2 rfl
  have h1Sx : (1 : K) ∉ S.image (fun u => (1 - u)⁻¹) := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨u, hu, hu1⟩
    have h1u : 1 - u = 1 := by
      have := congr_arg Inv.inv hu1
      simpa using this
    exact (hSprop u hu).1 (by linear_combination -h1u)
  have h1Sy : (1 : K) ∉ S.image (fun u => 1 - u⁻¹) := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨u, hu, hu1⟩
    have : u⁻¹ = 0 := by linear_combination -hu1
    exact inv_ne_zero (hSprop u hu).1 this
  have hTx' : Tx = (insert (1 : K) (S.image (fun u => (1 - u)⁻¹))).image (fun x => lam0 * x) := by
    rw [hTx, Finset.image_insert, mul_one, Finset.image_image]
    congr 1
    refine Finset.image_congr fun u _ => ?_
    simp [div_eq_mul_inv]
  have hTy' : Ty = (insert (1 : K) (S.image (fun u => 1 - u⁻¹))).image (fun x => mu0 * x) := by
    rw [hTy, Finset.image_insert, mul_one, Finset.image_image]
    rfl
  have hTz' : Tz = (insert (1 : K) (S.image id)).image (fun x => nu0 * x) := by
    rw [hTz, Finset.image_insert, mul_one, Finset.image_id]
  have hfx_inj : Set.InjOn (fun u : K => (1 - u)⁻¹) S := by
    intro a _ b _ hab
    have h1 : 1 - a = 1 - b := inv_injective hab
    linear_combination -h1
  have hfy_inj : Set.InjOn (fun u : K => 1 - u⁻¹) S := by
    intro a _ b _ hab
    have h1 : a⁻¹ = b⁻¹ := by linear_combination -hab
    exact inv_injective h1
  have hTx_card : Tx.card = t := by
    rw [hTx', Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ h.hlam0 hab),
      Finset.card_insert_of_notMem h1Sx, Finset.card_image_of_injOn hfx_inj, hScard]
    have := h.ht_pos; omega
  have hTy_card : Ty.card = t := by
    rw [hTy', Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ h.hmu0 hab),
      Finset.card_insert_of_notMem h1Sy, Finset.card_image_of_injOn hfy_inj, hScard]
    have := h.ht_pos; omega
  have hTz_card : Tz.card = t := by
    rw [hTz', Finset.image_id,
      Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ h.hnu0 hab),
      Finset.card_insert_of_notMem h1S, hScard]
    have := h.ht_pos; omega
  have hTx_nz : ∀ x ∈ Tx, x ≠ 0 := by
    intro x hx
    rw [hTx] at hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact h.hlam0
    · rcases Finset.mem_image.1 hx' with ⟨u, hu, rfl⟩
      exact div_ne_zero h.hlam0 (sub_ne_zero.2 (hSprop u hu).2.symm)
  have hTy_nz : ∀ y ∈ Ty, y ≠ 0 := by
    intro y hy
    rw [hTy] at hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact h.hmu0
    · rcases Finset.mem_image.1 hy' with ⟨u, hu, rfl⟩
      refine mul_ne_zero h.hmu0 (sub_ne_zero.2 ?_)
      intro h1
      exact (hSprop u hu).2 (inv_injective (by simpa using h1.symm))
  have hTz_nz : ∀ z ∈ Tz, z ≠ 0 := by
    intro z hz
    rw [hTz] at hz
    rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact h.hnu0
    · rcases Finset.mem_image.1 hz' with ⟨u, hu, rfl⟩
      exact mul_ne_zero h.hnu0 (hSprop u hu).1
  exact ⟨S, hScard, hSprop, hTx', hTy', hTz', h1Sx, h1Sy, h1S,
    hTx_card, hTy_card, hTz_card, hTx_nz, hTy_nz, hTz_nz⟩

/-! ### Section 4: Top-Order Product, Cyclic Coupling, and All-`t` Cubic Identity -/

/-- **Top-Order Triple Product (`SegreTangents` Cross-Verification)**:
For any `IsConicDefectTriple`, `e_t(T_x) * e_t(T_y) * e_t(T_z) = -1`. -/
theorem conicDefect_top_triple_product [DecidableEq K] {t : ℕ} {Tx Ty Tz : Finset K}
    {lam0 mu0 nu0 : K} (h : IsConicDefectTriple t Tx Ty Tz lam0 mu0 nu0) :
    elemSymm t Tx * elemSymm t Ty * elemSymm t Tz = -1 := by
  rcases conicDefect_param_facts h with
    ⟨S, hScard, hSprop, hTx', hTy', hTz', h1Sx, h1Sy, h1S, hTx_c, hTy_c, hTz_c, _, _, _⟩
  have heTx : elemSymm t Tx = ∏ x ∈ Tx, x := by rw [← hTx_c, elemSymm_top]
  have heTy : elemSymm t Ty = ∏ y ∈ Ty, y := by rw [← hTy_c, elemSymm_top]
  have heTz : elemSymm t Tz = ∏ z ∈ Tz, z := by rw [← hTz_c, elemSymm_top]
  rw [heTx, heTy, heTz]
  rw [hTx', hTy', hTz', Finset.image_id]
  have hfx_inj : Set.InjOn (fun u : K => (1 - u)⁻¹) S := by
    intro a _ b _ hab; have h1 : 1 - a = 1 - b := inv_injective hab; linear_combination -h1
  have hfy_inj : Set.InjOn (fun u : K => 1 - u⁻¹) S := by
    intro a _ b _ hab; exact inv_injective (by linear_combination -hab)
  rw [Finset.prod_image (fun a _ b _ hab => mul_left_cancel₀ h.hlam0 hab),
      Finset.prod_image (fun a _ b _ hab => mul_left_cancel₀ h.hmu0 hab),
      Finset.prod_image (fun a _ b _ hab => mul_left_cancel₀ h.hnu0 hab),
      Finset.prod_insert h1Sx, Finset.prod_insert h1Sy, Finset.prod_insert h1S,
      mul_one, mul_one, mul_one,
      Finset.prod_image (fun a ha b hb hab => hfx_inj ha hb hab),
      Finset.prod_image (fun a ha b hb hab => hfy_inj ha hb hab)]
  have h3 : (∏ u ∈ S, lam0 * (1 - u)⁻¹) * (∏ u ∈ S, mu0 * (1 - u⁻¹)) * (∏ u ∈ S, nu0 * u) =
      (lam0 * mu0 * nu0) ^ S.card * ∏ u ∈ S, ((1 - u)⁻¹ * (1 - u⁻¹) * u) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hpoint : ∀ u ∈ S, lam0 * (1 - u)⁻¹ * (mu0 * (1 - u⁻¹)) * (nu0 * u) =
        (lam0 * mu0 * nu0) * ((1 - u)⁻¹ * (1 - u⁻¹) * u) := fun u _ => by ring
    rw [Finset.prod_congr rfl hpoint, Finset.prod_mul_distrib, Finset.prod_const]
  have hunit : ∏ u ∈ S, ((1 - u)⁻¹ * (1 - u⁻¹) * u) = (-1 : K) ^ S.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun u hu => ?_
    have hu0 := (hSprop u hu).1
    have h1u : 1 - u ≠ 0 := sub_ne_zero.2 (hSprop u hu).2.symm
    field_simp [hu0, h1u]
    ring
  calc
    (lam0 * ∏ u ∈ S, lam0 * (1 - u)⁻¹) * (mu0 * ∏ u ∈ S, mu0 * (1 - u⁻¹)) *
        (nu0 * ∏ u ∈ S, nu0 * u)
        = (lam0 * mu0 * nu0) *
            ((∏ u ∈ S, lam0 * (1 - u)⁻¹) * (∏ u ∈ S, mu0 * (1 - u⁻¹)) * (∏ u ∈ S, nu0 * u)) := by ring
    _ = (-1 : K) * ((-1 : K) ^ S.card * (-1 : K) ^ S.card) := by
          rw [h3, hunit, h.hsegre0]
    _ = -1 := by
          rw [← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

end FiniteFieldFermat.Stage38
