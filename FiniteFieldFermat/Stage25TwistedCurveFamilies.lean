import FiniteFieldFermat.Stage20RNCTwistedVeroneseRank

/-!
# Stage 25: General `σ`-Twisted Monomial Curves and the Infinite Glynn–Frobenius Family

This module generalizes the RNC Veronese rank analysis of Stage 20 and the `𝔽₉` Glynn witness
of Stage 23 to arbitrary fields, arbitrary exponent tuples, and every square finite field
`𝔽_{(r+1)²}` (`r ≥ 2`) with its order-2 Frobenius automorphism `σ : x ↦ x ^ (r + 1)`:

1. **General `σ`-Twisted Monomial Curves (`monomialArc`)**:
   - `twistedVeroneseMat_monomialArc_entry`: entry formula `t j ^ (e a + d * e b)` when `σ x = x ^ d`.
   - `finrank_range_twistedVeroneseMat_monomialArc_le` & `finrank_twistedVeroneseDep_monomialArc_ge`:
     universal rank upper bound and dependency lower bound via `monomialTwistedExpSet e d`.
   - `twistedVeroneseDep_monomialArc_ne_bot_of_card_lt`: guaranteed nontrivial `σ`-twisted Veronese
     dependency whenever `(monomialTwistedExpSet e d).card < N`.
   - `finrank_range_twistedVeroneseMat_monomialArc_eq_of_eq_range` &
     `finrank_twistedVeroneseDep_monomialArc_eq_of_eq_range`: exact Vandermonde rank and nullity
     whenever `monomialTwistedExpSet e d = Finset.range M` and `M ≤ N` (strictly generalizing
     Stage 20 from `e a = a` to arbitrary contiguous twisted sumsets).
2. **Finite-Field Modular Wrap-Around Bound (`modTwistedExpSet`)**:
   - For nonzero nodes `t j ≠ 0` in a finite field `F` of cardinality `q`, exponents reduce
     modulo `q - 1`, giving `finrank_range_twistedVeroneseMat_monomialArc_le_mod`,
     `finrank_twistedVeroneseDep_monomialArc_mod_ge`, and
     `twistedVeroneseDep_monomialArc_ne_bot_of_mod_card_lt`.
3. **Infinite Glynn–Frobenius Curve Family over `𝔽_{(r+1)²}` (`genGlynnAffine`)**:
   - Elementary finite-field power-sum identities (`sum_pow_eq_zero_of_not_dvd`,
     `sum_pow_eq_neg_one_of_dvd`).
   - For every finite field `F` with `Fintype.card F = (r + 1) ^ 2` (`2 ≤ r`), `σ x = x ^ (r + 1)`,
     and norm-`(-1)` parameter `1 + c * σ c = 0`:
     - `genGlynnAffine_uniform_mem_twistedVeroneseDep`: the uniform weight `fun _ => 1` lies in
       `twistedVeroneseDep σ (genGlynnAffine r σ c eF)`.
     - `genGlynnAffine_twistedVeroneseDep_ne_bot`: `twistedVeroneseDep σ ≠ ⊥`.
     - `genGlynnAffine_uniform_not_mem_id_twistedVeroneseDep`: in odd characteristic (`(2 : F) ≠ 0`)
       with `c ≠ 0`, the uniform weight strictly fails `RingEquiv.refl F` Veronese dependency,
       separating `σ` from `id` across the entire infinite family.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage25

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage20
open scoped Matrix

section MonomialCurves

variable {F : Type*} [Field F]

/-- General monomial curve `t ↦ (t ^ e 0, t ^ e 1, ..., t ^ e r)` evaluated at `N` nodes. -/
def monomialArc {r N : ℕ} (e : Fin (r + 1) → ℕ) (t : Fin N → F) : Fin N → Fin (r + 1) → F :=
  fun j a => t j ^ e a

/-- The `d`-twisted exponent sumset `{e a + d * e b | a, b ∈ Fin (r + 1)}`. -/
def monomialTwistedExpSet {r : ℕ} (e : Fin (r + 1) → ℕ) (d : ℕ) : Finset ℕ :=
  (Finset.univ ×ˢ Finset.univ).image fun ab : Fin (r + 1) × Fin (r + 1) => e ab.1 + d * e ab.2

/-- Entry formula for `twistedVeroneseMat σ (monomialArc e t)` when `σ x = x ^ d`. -/
theorem twistedVeroneseMat_monomialArc_entry (σ : F ≃+* F) {r N d : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) (a b : Fin (r + 1)) (j : Fin N) :
    twistedVeroneseMat σ (monomialArc e t) (a, b) j = t j ^ (e a + d * e b) := by
  simp only [twistedVeroneseMat, Matrix.of_apply, monomialArc, hσ]
  rw [← pow_mul, mul_comm (e b) d, ← pow_add]

/-- Every row of `twistedVeroneseMat σ (monomialArc e t)` lies in the span of the monomial vectors
indexed by `monomialTwistedExpSet e d`. -/
private lemma row_span_twistedVeroneseMat_monomialArc_le (σ : F ≃+* F) {r N d : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) :
    LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin ≤
      Submodule.span F (Set.range fun m : monomialTwistedExpSet e d => (fun j : Fin N => t j ^ m.1)) := by
  rintro _ ⟨v, rfl⟩
  have hrow : (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVec v =
      ∑ ab : Fin (r + 1) × Fin (r + 1),
        v ab • (fun j : Fin N => t j ^ (e ab.1 + d * e ab.2)) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, twistedVeroneseMat_monomialArc_entry σ hσ]
    exact Finset.sum_congr rfl fun ab _ => mul_comm _ _
  change (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVec v ∈ _
  rw [hrow]
  refine Submodule.sum_mem _ fun ab _ => Submodule.smul_mem _ _ ?_
  have hmem : e ab.1 + d * e ab.2 ∈ monomialTwistedExpSet e d :=
    Finset.mem_image.mpr ⟨ab, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨e ab.1 + d * e ab.2, hmem⟩, rfl⟩

/-- **Universal Rank Upper Bound**: The rank of `twistedVeroneseMat σ (monomialArc e t)` is at most
`(monomialTwistedExpSet e d).card`. -/
theorem finrank_range_twistedVeroneseMat_monomialArc_le (σ : F ≃+* F) {r N d : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) :
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t)).mulVecLin) ≤
      (monomialTwistedExpSet e d).card := by
  have htr : Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t)).mulVecLin) =
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin) := by
    exact (Matrix.rank_transpose (twistedVeroneseMat σ (monomialArc e t))).symm
  rw [htr]
  calc
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin)
      ≤ Module.finrank F
          (Submodule.span F
            (Set.range fun m : monomialTwistedExpSet e d => (fun j : Fin N => t j ^ m.1))) :=
        Submodule.finrank_mono (row_span_twistedVeroneseMat_monomialArc_le σ hσ e t)
    _ ≤ Fintype.card (monomialTwistedExpSet e d) := finrank_range_le_card _
    _ = (monomialTwistedExpSet e d).card := Fintype.card_coe _

/-- **Universal Dependency Lower Bound**: For any monomial curve `monomialArc e t`,
`N - (monomialTwistedExpSet e d).card ≤ finrank (twistedVeroneseDep σ (monomialArc e t))`. -/
theorem finrank_twistedVeroneseDep_monomialArc_ge (σ : F ≃+* F) {r N d : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) :
    N - (monomialTwistedExpSet e d).card ≤
      Module.finrank F (twistedVeroneseDep σ (monomialArc e t)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (twistedVeroneseMat σ (monomialArc e t)).mulVecLin
  have hdom : Module.finrank F (Fin N → F) = N := by simp
  have hker : LinearMap.ker (twistedVeroneseMat σ (monomialArc e t)).mulVecLin =
      twistedVeroneseDep σ (monomialArc e t) := rfl
  have hle := finrank_range_twistedVeroneseMat_monomialArc_le σ hσ e t
  rw [hdom, hker] at hrn
  omega

/-- **Guaranteed Nontrivial Twisted Veronese Dependency**: Whenever
`(monomialTwistedExpSet e d).card < N`, `twistedVeroneseDep σ (monomialArc e t) ≠ ⊥`. -/
theorem twistedVeroneseDep_monomialArc_ne_bot_of_card_lt (σ : F ≃+* F) {r N d : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F)
    (hlt : (monomialTwistedExpSet e d).card < N) :
    twistedVeroneseDep σ (monomialArc e t) ≠ ⊥ := by
  have hge := finrank_twistedVeroneseDep_monomialArc_ge σ hσ e t
  intro hbot
  rw [hbot, finrank_bot] at hge
  omega

/-- **Exact Vandermonde Rank for Contiguous Twisted Sumsets**:
If `t : Fin N → F` is injective and `monomialTwistedExpSet e d = Finset.range M` with `M ≤ N`,
then `twistedVeroneseMat σ (monomialArc e t)` has exact rank `M`. -/
theorem finrank_range_twistedVeroneseMat_monomialArc_eq_of_eq_range (σ : F ≃+* F) {r N d M : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) (ht : Function.Injective t)
    (hrange : monomialTwistedExpSet e d = Finset.range M) (hMN : M ≤ N) :
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t)).mulVecLin) = M := by
  have hupper :
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t)).mulVecLin) ≤ M := by
    have h := finrank_range_twistedVeroneseMat_monomialArc_le σ hσ e t
    rwa [hrange, Finset.card_range] at h
  have hrow_in : ∀ k : Fin M,
      (fun j : Fin N => t j ^ k.1) ∈
        LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin := by
    intro k
    have hk : k.1 ∈ monomialTwistedExpSet e d := by
      rw [hrange, Finset.mem_range]; exact k.2
    rcases Finset.mem_image.mp hk with ⟨ab, _, hab⟩
    refine ⟨Pi.single ab 1, ?_⟩
    ext j
    change ((twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVec (Pi.single ab 1)) j = t j ^ k.1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      twistedVeroneseMat_monomialArc_entry σ hσ, hab]
  have hind : LinearIndependent F (fun k : Fin M => (fun j : Fin N => t j ^ k.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let tSub : Fin M → F := fun i => t (Fin.castLE hMN i)
    have htSub : Function.Injective tSub := ht.comp (Fin.castLE_injective hMN)
    have hdet : (Matrix.vandermonde tSub).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr (fun h => hij (htSub h).symm)
    have hmul : (Matrix.vandermonde tSub).mulVec c = 0 := by
      ext i
      have hi := congr_fun hc (Fin.castLE hMN i)
      simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde, tSub, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hi
    have hc0 : c = 0 := by
      have hunit : IsUnit (Matrix.vandermonde tSub).det := isUnit_iff_ne_zero.mpr hdet
      have hinv := Matrix.nonsing_inv_mul _ hunit
      calc
        c = (1 : Matrix (Fin M) (Fin M) F).mulVec c := (Matrix.one_mulVec c).symm
        _ = ((Matrix.vandermonde tSub)⁻¹ * Matrix.vandermonde tSub).mulVec c := by rw [hinv]
        _ = (Matrix.vandermonde tSub)⁻¹.mulVec ((Matrix.vandermonde tSub).mulVec c) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = (Matrix.vandermonde tSub)⁻¹.mulVec 0 := by rw [hmul]
        _ = 0 := Matrix.mulVec_zero _
    intro k
    exact congr_fun hc0 k
  have hspan_le :
      Submodule.span F (Set.range fun k : Fin M => (fun j : Fin N => t j ^ k.1)) ≤
        LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hrow_in k
  have htr : Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t)).mulVecLin) =
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin) := by
    exact (Matrix.rank_transpose (twistedVeroneseMat σ (monomialArc e t))).symm
  have hlower : M ≤ Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t)).mulVecLin) := by
    rw [htr]
    calc
      M = Fintype.card (Fin M) := (Fintype.card_fin M).symm
      _ = Module.finrank F (Submodule.span F (Set.range fun k : Fin M => (fun j : Fin N => t j ^ k.1))) :=
        (finrank_span_eq_card hind).symm
      _ ≤ Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin) :=
        Submodule.finrank_mono hspan_le
  omega

/-- **Exact Twisted Veronese Nullity for Contiguous Twisted Sumsets**:
Under the hypotheses of `finrank_range_twistedVeroneseMat_monomialArc_eq_of_eq_range`,
`finrank (twistedVeroneseDep σ (monomialArc e t)) = N - M`. -/
theorem finrank_twistedVeroneseDep_monomialArc_eq_of_eq_range (σ : F ≃+* F) {r N d M : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) (ht : Function.Injective t)
    (hrange : monomialTwistedExpSet e d = Finset.range M) (hMN : M ≤ N) :
    Module.finrank F (twistedVeroneseDep σ (monomialArc e t)) = N - M := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (twistedVeroneseMat σ (monomialArc e t)).mulVecLin
  have hdom : Module.finrank F (Fin N → F) = N := by simp
  have hker : LinearMap.ker (twistedVeroneseMat σ (monomialArc e t)).mulVecLin =
      twistedVeroneseDep σ (monomialArc e t) := rfl
  have hrank := finrank_range_twistedVeroneseMat_monomialArc_eq_of_eq_range σ hσ e t ht hrange hMN
  rw [hdom, hker, hrank] at hrn
  omega

/-! ### Part 2: Finite-Field Modular Wrap-Around Bound (`modTwistedExpSet`) -/

/-- The `d`-twisted exponent sumset reduced modulo `q - 1` for nonzero nodes in `𝔽_q`. -/
def modTwistedExpSet (q : ℕ) {r : ℕ} (e : Fin (r + 1) → ℕ) (d : ℕ) : Finset ℕ :=
  (monomialTwistedExpSet e d).image fun m => m % (q - 1)

/-- In a finite field `F` of cardinality `q`, every nonzero element satisfies `x ^ m = x ^ (m % (q - 1))`. -/
private lemma pow_eq_pow_mod_card_sub_one [Fintype F] {x : F} (hx : x ≠ 0) (m : ℕ) :
    x ^ m = x ^ (m % (Fintype.card F - 1)) := by
  have hpow : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
  conv_lhs => rw [← Nat.div_add_mod m (Fintype.card F - 1)]
  rw [pow_add, pow_mul, hpow, one_pow, one_mul]

/-- **Modular Rank Upper Bound**: Over a finite field `F`, for nonzero nodes `t j ≠ 0`,
the rank of `twistedVeroneseMat σ (monomialArc e t)` is at most `(modTwistedExpSet (card F) e d).card`. -/
theorem finrank_range_twistedVeroneseMat_monomialArc_le_mod [Fintype F] (σ : F ≃+* F) {r N d : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) (ht0 : ∀ j : Fin N, t j ≠ 0) :
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t)).mulVecLin) ≤
      (modTwistedExpSet (Fintype.card F) e d).card := by
  have hle : LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin ≤
      Submodule.span F
        (Set.range fun m : modTwistedExpSet (Fintype.card F) e d => (fun j : Fin N => t j ^ m.1)) := by
    rintro _ ⟨v, rfl⟩
    have hrow : (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVec v =
        ∑ ab : Fin (r + 1) × Fin (r + 1),
          v ab • (fun j : Fin N => t j ^ ((e ab.1 + d * e ab.2) % (Fintype.card F - 1))) := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, twistedVeroneseMat_monomialArc_entry σ hσ]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [pow_eq_pow_mod_card_sub_one (ht0 j), mul_comm]
    change (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVec v ∈ _
    rw [hrow]
    refine Submodule.sum_mem _ fun ab _ => Submodule.smul_mem _ _ ?_
    have hmem0 : e ab.1 + d * e ab.2 ∈ monomialTwistedExpSet e d :=
      Finset.mem_image.mpr ⟨ab, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    have hmem : (e ab.1 + d * e ab.2) % (Fintype.card F - 1) ∈ modTwistedExpSet (Fintype.card F) e d :=
      Finset.mem_image.mpr ⟨e ab.1 + d * e ab.2, hmem0, rfl⟩
    exact Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩
  have htr : Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t)).mulVecLin) =
      Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin) := by
    exact (Matrix.rank_transpose (twistedVeroneseMat σ (monomialArc e t))).symm
  rw [htr]
  calc
    Module.finrank F (LinearMap.range (twistedVeroneseMat σ (monomialArc e t))ᵀ.mulVecLin)
      ≤ Module.finrank F
          (Submodule.span F
            (Set.range fun m : modTwistedExpSet (Fintype.card F) e d =>
              (fun j : Fin N => t j ^ m.1))) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (modTwistedExpSet (Fintype.card F) e d) := finrank_range_le_card _
    _ = (modTwistedExpSet (Fintype.card F) e d).card := Fintype.card_coe _

/-- **Modular Dependency Lower Bound**: Over a finite field `F` with nonzero nodes `t j ≠ 0`,
`N - (modTwistedExpSet (card F) e d).card ≤ finrank (twistedVeroneseDep σ (monomialArc e t))`. -/
theorem finrank_twistedVeroneseDep_monomialArc_mod_ge [Fintype F] (σ : F ≃+* F) {r N d : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) (ht0 : ∀ j : Fin N, t j ≠ 0) :
    N - (modTwistedExpSet (Fintype.card F) e d).card ≤
      Module.finrank F (twistedVeroneseDep σ (monomialArc e t)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (twistedVeroneseMat σ (monomialArc e t)).mulVecLin
  have hdom : Module.finrank F (Fin N → F) = N := by simp
  have hker : LinearMap.ker (twistedVeroneseMat σ (monomialArc e t)).mulVecLin =
      twistedVeroneseDep σ (monomialArc e t) := rfl
  have hle := finrank_range_twistedVeroneseMat_monomialArc_le_mod σ hσ e t ht0
  rw [hdom, hker] at hrn
  omega

/-- **Modular Nontrivial Dependency Criterion**: Whenever
`(modTwistedExpSet (card F) e d).card < N`, `twistedVeroneseDep σ (monomialArc e t) ≠ ⊥`. -/
theorem twistedVeroneseDep_monomialArc_ne_bot_of_mod_card_lt [Fintype F] (σ : F ≃+* F) {r N d : ℕ}
    (hσ : ∀ x : F, σ x = x ^ d)
    (e : Fin (r + 1) → ℕ) (t : Fin N → F) (ht0 : ∀ j : Fin N, t j ≠ 0)
    (hlt : (modTwistedExpSet (Fintype.card F) e d).card < N) :
    twistedVeroneseDep σ (monomialArc e t) ≠ ⊥ := by
  have hge := finrank_twistedVeroneseDep_monomialArc_mod_ge σ hσ e t ht0
  intro hbot
  rw [hbot, finrank_bot] at hge
  omega

end MonomialCurves

/-! ### Part 3: Infinite Glynn–Frobenius Curve Family over `𝔽_{(r+1)²}` (`r ≥ 2`) -/

section InfiniteGlynnFamily

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- In any finite field `F`, `(Fintype.card F : F) = 0`. -/
lemma natCast_card_eq_zero : (Fintype.card F : F) = 0 := by
  have h : Fintype.card F • (1 : F) = 0 := card_nsmul_eq_zero
  rw [nsmul_eq_mul, mul_one] at h
  exact h

/-- Elementary power-sum vanishing in a finite field: if `(card F - 1) ∤ m`, then
`∑ t : F, t ^ m = 0`. -/
theorem sum_pow_eq_zero_of_not_dvd {m : ℕ} (hndvd : ¬ (Fintype.card F - 1) ∣ m) :
    ∑ t : F, t ^ m = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hgm_ne : (g : F) ^ m ≠ 1 := by
    intro h1
    have hg1 : g ^ m = 1 := Units.ext (by simpa using h1)
    exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one hg1)
  have hshift : (g : F) ^ m * (∑ t : F, t ^ m) = ∑ t : F, t ^ m := by
    rw [Finset.mul_sum]
    have hbij : ∑ t : F, (g : F) ^ m * t ^ m = ∑ t : F, ((g : F) * t) ^ m :=
      Finset.sum_congr rfl fun t _ => (mul_pow (g : F) t m).symm
    rw [hbij]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : F) g.ne_zero) _ _ fun _ => rfl
  have hfac : ((g : F) ^ m - 1) * (∑ t : F, t ^ m) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgm_ne)

/-- Elementary power-sum evaluation in a finite field: if `m ≠ 0` and `(card F - 1) ∣ m`, then
`∑ t : F, t ^ m = -1`. -/
theorem sum_pow_eq_neg_one_of_dvd {m : ℕ} (hm0 : m ≠ 0) (hdvd : (Fintype.card F - 1) ∣ m) :
    ∑ t : F, t ^ m = -1 := by
  rcases hdvd with ⟨k, hk⟩
  have hterm : ∀ t : F, t ^ m = if t = 0 then 0 else 1 := by
    intro t
    split_ifs with ht
    · rw [ht, zero_pow hm0]
    · rw [hk, pow_mul, FiniteField.pow_card_sub_one_eq_one t ht, one_pow]
  have hsum : ∑ t : F, t ^ m = ∑ t ∈ Finset.univ.erase (0 : F), (1 : F) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    rw [zero_pow hm0, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    simp [hterm t, ht0]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Nat.cast_sub hpos, natCast_card_eq_zero, Nat.cast_one, zero_sub]

/-- Generalized Glynn–Frobenius affine curve over `𝔽_{(r+1)²}` in `ℙ^r(𝔽_{(r+1)²})`:
coordinate `a < r` is `t ^ a`, and the top coordinate `a = r` is `t ^ r + c * σ t ^ r`. -/
def genGlynnAffine (r : ℕ) (σ : F ≃+* F) (c : F) (eF : Fin ((r + 1) ^ 2) ≃ F) :
    Fin ((r + 1) ^ 2) → Fin (r + 1) → F :=
  fun j a =>
    let t := eF j
    if a.1 = r then t ^ r + c * σ t ^ r else t ^ a.1

private lemma not_dvd_of_lt_of_pos {d m : ℕ} (hm : 0 < m) (hlt : m < d) : ¬ d ∣ m :=
  fun h => absurd (Nat.le_of_dvd hm h) (not_le_of_gt hlt)

private lemma not_dvd_of_lt_two_mul {d m : ℕ} (hgt : d < m) (hlt : m < 2 * d) : ¬ d ∣ m := by
  rintro ⟨k, hk⟩
  have h1 : 1 < k := by nlinarith
  have h2 : k < 2 := by nlinarith
  omega

/-- **Infinite Glynn–Frobenius Uniform Dependency Theorem**:
Over ANY finite field `F` of cardinality `(r + 1)²` (`r ≥ 2`) with order-2 Frobenius
`σ x = x ^ (r + 1)` and norm-`(-1)` parameter `1 + c * σ c = 0`, the uniform weight
`fun _ => 1` lies in `twistedVeroneseDep σ (genGlynnAffine r σ c eF)`. -/
theorem genGlynnAffine_uniform_mem_twistedVeroneseDep {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc : 1 + c * σ c = 0)
    (eF : Fin ((r + 1) ^ 2) ≃ F) :
    (fun _ : Fin ((r + 1) ^ 2) => (1 : F)) ∈
      twistedVeroneseDep σ (genGlynnAffine r σ c eF) := by
  rw [mem_twistedVeroneseDep_iff]
  intro a b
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
  · -- Case `a = r, b = r`: `t^(r^2+2r)` vanishes because `1 + c * σ c = 0`.
    have hpt : ∀ t : F,
        (t ^ r + c * σ t ^ r) * σ (t ^ r + c * σ t ^ r) =
          c * t ^ (2 * r * (r + 1)) + σ c * t ^ (2 * r) := by
      intro t
      rw [map_add, map_mul, map_pow, map_pow, hσσ, hσ]
      rw [← pow_mul]
      have hmid :
          (t ^ r + c * t ^ ((r + 1) * r)) * (t ^ ((r + 1) * r) + σ c * t ^ r) =
            (1 + c * σ c) * t ^ (r + (r + 1) * r) +
              c * t ^ (2 * r * (r + 1)) + σ c * t ^ (2 * r) := by
        have hp1 : t ^ r * t ^ ((r + 1) * r) = t ^ (r + (r + 1) * r) := (pow_add t _ _).symm
        have hp2 : t ^ ((r + 1) * r) * t ^ r = t ^ (r + (r + 1) * r) := by
          rw [mul_comm, hp1]
        have hp3 : t ^ ((r + 1) * r) * t ^ ((r + 1) * r) = t ^ (2 * r * (r + 1)) := by
          rw [← pow_add]; congr 1; ring
        have hp4 : t ^ r * t ^ r = t ^ (2 * r) := by
          rw [← pow_add]; congr 1; ring
        linear_combination hp1 + c * σ c * hp2 + c * hp3 + σ c * hp4
      rw [hmid, hc, zero_mul, zero_add]
    have hsum_eq :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnAffine r σ c eF j a * σ (genGlynnAffine r σ c eF j b)) =
          c * (∑ t : F, t ^ (2 * r * (r + 1))) + σ c * (∑ t : F, t ^ (2 * r)) := by
      simp only [genGlynnAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => (t ^ r + c * σ t ^ r) * σ (t ^ r + c * σ t ^ r))]
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq]
    have h1 : ¬ (Fintype.card F - 1) ∣ 2 * r * (r + 1) := by
      rw [hq1]; exact not_dvd_of_lt_two_mul (by nlinarith) (by nlinarith)
    have h2 : ¬ (Fintype.card F - 1) ∣ 2 * r := by
      rw [hq1]; exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
    rw [sum_pow_eq_zero_of_not_dvd h1, sum_pow_eq_zero_of_not_dvd h2, mul_zero, mul_zero, add_zero]
  · -- Case `a = r, b < r`.
    have hb_lt : b.1 < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) hb
    have hpt : ∀ t : F,
        (t ^ r + c * σ t ^ r) * σ (t ^ b.1) =
          t ^ (r + (r + 1) * b.1) + c * t ^ ((r + 1) * (r + b.1)) := by
      intro t
      rw [map_pow, hσ, ← pow_mul, ← pow_mul, add_mul, mul_assoc, ← pow_add, ← pow_add]
      congr 2; ring
    have hsum_eq :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnAffine r σ c eF j a * σ (genGlynnAffine r σ c eF j b)) =
          (∑ t : F, t ^ (r + (r + 1) * b.1)) + c * (∑ t : F, t ^ ((r + 1) * (r + b.1))) := by
      simp only [genGlynnAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => (t ^ r + c * σ t ^ r) * σ (t ^ b.1))]
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq]
    have h1 : ¬ (Fintype.card F - 1) ∣ r + (r + 1) * b.1 := by
      rw [hq1]; exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
    have h2 : ¬ (Fintype.card F - 1) ∣ (r + 1) * (r + b.1) := by
      rw [hq1]
      by_cases hb0 : b.1 = 0
      · rw [hb0]; exact not_dvd_of_lt_of_pos (by nlinarith) (by nlinarith)
      · have hb1 : 1 ≤ b.1 := Nat.one_le_iff_ne_zero.mpr hb0
        exact not_dvd_of_lt_two_mul (by nlinarith) (by nlinarith)
    rw [sum_pow_eq_zero_of_not_dvd h1, sum_pow_eq_zero_of_not_dvd h2, mul_zero, add_zero]
  · -- Case `a < r, b = r`.
    have ha_lt : a.1 < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2) ha
    have hpt : ∀ t : F,
        t ^ a.1 * σ (t ^ r + c * σ t ^ r) =
          t ^ (a.1 + (r + 1) * r) + σ c * t ^ (a.1 + r) := by
      intro t
      rw [map_add, map_mul, map_pow, map_pow, hσσ, hσ, ← pow_mul, mul_add, ← pow_add]
      congr 1
      rw [← mul_assoc, mul_comm (t ^ a.1) (σ c), mul_assoc, ← pow_add]
    have hsum_eq :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnAffine r σ c eF j a * σ (genGlynnAffine r σ c eF j b)) =
          (∑ t : F, t ^ (a.1 + (r + 1) * r)) + σ c * (∑ t : F, t ^ (a.1 + r)) := by
      simp only [genGlynnAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => t ^ a.1 * σ (t ^ r + c * σ t ^ r))]
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq]
    have h1 : ¬ (Fintype.card F - 1) ∣ a.1 + (r + 1) * r := by
      rw [hq1]; exact not_dvd_of_lt_of_pos (by nlinarith) (by nlinarith)
    have h2 : ¬ (Fintype.card F - 1) ∣ a.1 + r := by
      rw [hq1]; exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
    rw [sum_pow_eq_zero_of_not_dvd h1, sum_pow_eq_zero_of_not_dvd h2, mul_zero, add_zero]
  · -- Case `a < r, b < r`.
    have ha_lt : a.1 < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2) ha
    have hb_lt : b.1 < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) hb
    have hsum_eq :
        ∑ j : Fin ((r + 1) ^ 2),
            1 * (genGlynnAffine r σ c eF j a * σ (genGlynnAffine r σ c eF j b)) =
          ∑ t : F, t ^ (a.1 + (r + 1) * b.1) := by
      simp only [genGlynnAffine, ha, hb, ↓reduceIte]
      rw [hreindex (fun t => t ^ a.1 * σ (t ^ b.1))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_pow, hσ, ← pow_mul, ← pow_add]
    rw [hsum_eq]
    by_cases h0 : a.1 + (r + 1) * b.1 = 0
    · simp only [h0, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact natCast_card_eq_zero
    · have hnd : ¬ (Fintype.card F - 1) ∣ a.1 + (r + 1) * b.1 := by
        rw [hq1]; exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
      exact sum_pow_eq_zero_of_not_dvd hnd

/-- **Nontriviality of `twistedVeroneseDep σ` for the Infinite Glynn–Frobenius Family**. -/
theorem genGlynnAffine_twistedVeroneseDep_ne_bot {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc : 1 + c * σ c = 0)
    (eF : Fin ((r + 1) ^ 2) ≃ F) :
    twistedVeroneseDep σ (genGlynnAffine r σ c eF) ≠ ⊥ := by
  intro hbot
  have hmem := genGlynnAffine_uniform_mem_twistedVeroneseDep hr hcard σ hσ c hc eF
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congr_fun hmem ⟨0, by positivity⟩)

/-- **Uniform-Weight Separation from `id` in Odd Characteristic**:
For every odd-characteristic square finite field `𝔽_{(r+1)²}` (`r ≥ 2`, `(2 : F) ≠ 0`) and
`c ≠ 0`, the uniform weight `fun _ => 1` strictly FAILS untwisted (`RingEquiv.refl F`) Veronese
dependency on `genGlynnAffine r σ c eF` (its `(r, r)` sum equals `-2 * c ≠ 0`). -/
theorem genGlynnAffine_uniform_not_mem_id_twistedVeroneseDep {r : ℕ} (hr : 2 ≤ r)
    (hcard : Fintype.card F = (r + 1) ^ 2)
    (σ : F ≃+* F) (hσ : ∀ x : F, σ x = x ^ (r + 1))
    (c : F) (hc0 : c ≠ 0) (h2 : (2 : F) ≠ 0)
    (eF : Fin ((r + 1) ^ 2) ≃ F) :
    (fun _ : Fin ((r + 1) ^ 2) => (1 : F)) ∉
      twistedVeroneseDep (RingEquiv.refl F) (genGlynnAffine r σ c eF) := by
  intro hmem
  rw [mem_twistedVeroneseDep_iff] at hmem
  have hrr := hmem (Fin.last r) (Fin.last r)
  have hq1 : Fintype.card F - 1 = r ^ 2 + 2 * r := by
    rw [hcard]
    have hsq : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hreindex : ∀ f : F → F, ∑ j : Fin ((r + 1) ^ 2), 1 * f (eF j) = ∑ t : F, f t := by
    intro f
    simp only [one_mul]
    exact Fintype.sum_equiv eF _ _ fun _ => rfl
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
  simp only [genGlynnAffine, Fin.val_last, ↓reduceIte, RingEquiv.refl_apply] at hrr
  rw [hreindex (fun t => (t ^ r + c * σ t ^ r) * (t ^ r + c * σ t ^ r))] at hrr
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum] at hrr
  have hnd1 : ¬ (Fintype.card F - 1) ∣ 2 * r := by
    rw [hq1]; exact not_dvd_of_lt_of_pos (by omega) (by nlinarith)
  have hnd2 : ¬ (Fintype.card F - 1) ∣ 2 * r * (r + 1) := by
    rw [hq1]; exact not_dvd_of_lt_two_mul (by nlinarith) (by nlinarith)
  have hdvd : (Fintype.card F - 1) ∣ r ^ 2 + 2 * r := by
    rw [hq1]
  rw [sum_pow_eq_zero_of_not_dvd hnd1, sum_pow_eq_zero_of_not_dvd hnd2,
    sum_pow_eq_neg_one_of_dvd (by nlinarith) hdvd] at hrr
  have hneg : -(2 * c) = 0 := by linear_combination hrr
  exact mul_ne_zero h2 hc0 (neg_eq_zero.mp hneg)

end InfiniteGlynnFamily

end FiniteFieldFermat.Stage25
