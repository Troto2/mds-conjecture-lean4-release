import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import FiniteFieldFermat.Stage16TwistedLiftObstruction
import FiniteFieldFermat.Stage17MultiDimTwistedLift

/-!
# Stage 32: Multi-Step Projection-to-Lift Reduction & Projection-Invariance of Twisted Veronese

This module deepens the **multi-step lift obstruction** framework (`Stage 16`, `Stage 17`, `Stage 30`)
for arbitrary dimension gap `d ≥ 1` (covering the open `r < (q - 1) / 2` regime):

1. `twistedVeroneseDep_comp_linearMap`: Any linear map `M : (Fin (m + 1) → F) →ₗ[F] (Fin (m + 1) → F)`
   preserves `twistedVeroneseDep σ` (and any `LinearEquiv` leaves it invariant).
2. `exists_arc_and_multiLift_and_twistedProj_of_add_arc`: **Unified Multi-Step Projection +
   Twisted Veronese Projection-Invariance + Dual-Target Annihilation Theorem**.
   Given ANY `(N + d)`-arc `Q` in `ℙ^{r+d}(F)` (with `d ≤ N + d`), projecting from its last `d`
   points via an explicit invertible linear map produces:
   - an `N`-arc `P` in `ℙ^r(F)`,
   - a `d`-step MDS lift `Z : Fin d → Fin N → F` (`multiLiftPoint P Z` is an `(r + d)`-arc),
   - for EVERY `lam ∈ twistedVeroneseDep σ Q`:
     (a) the restriction `lam|_N` belongs to `twistedVeroneseDep σ P`, and
     (b) every dual target point vanishes: `dualTargetPoint σ P (lam|_N) (Z t) = 0` for all `t : Fin d`.
3. `twistedVeroneseDep_proj_nowhere_zero_of_selfDual`: At the self-dual boundary
   `N + d = 2 * (r + d) + 2`, any nonzero `lam ∈ twistedVeroneseDep σ Q` restricts to a
   **nowhere-zero** element of `twistedVeroneseDep σ P` (formally explaining why all 10 projected
   9-arcs and all 45 projected 8-arcs of `glynnArc` inherit a nowhere-zero `frob3`-dependency).
4. `no_add_arc_of_twistedVeronese_and_secantCover`: **Multi-Step MDS Reduction (`r < (q - 1)/2`)**.
   Connecting `Stage 17`'s `no_multiLift_of_secant_hyperplane_cover` with multi-step projection:
   if every `N`-arc `P` in `ℙ^r(F)` admits a nowhere-zero `σ`-twisted Veronese dependency and a
   secant hyperplane cover of all `d`-tuples with incidence `≥ N - (r + 1 + d)`, then NO
   `(N + d)`-arc in `ℙ^{r+d}(F)` exists.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only).
-/

namespace FiniteFieldFermat.Stage32

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17

variable {F : Type*} [Field F]

/-! ### Part 1: Linear-Equivariance of `twistedVeroneseDep` -/

/-- Any linear endomorphism `M : (Fin (m + 1) → F) →ₗ[F] (Fin (m + 1) → F)` maps `twistedVeroneseDep σ Q`
into `twistedVeroneseDep σ (M ∘ Q)`. -/
theorem twistedVeroneseDep_le_comp_linearMap (σ : F ≃+* F) {m N : ℕ}
    (M : (Fin (m + 1) → F) →ₗ[F] (Fin (m + 1) → F)) (Q : Fin N → Fin (m + 1) → F) :
    twistedVeroneseDep σ Q ≤ twistedVeroneseDep σ (fun j => M (Q j)) := by
  intro lam hlam
  rw [mem_twistedVeroneseDep_iff] at hlam ⊢
  intro a b
  have hM : ∀ v : Fin (m + 1) → F, ∀ c : Fin (m + 1),
      M v c = ∑ k : Fin (m + 1), v k * M (Pi.single k 1) c := by
    intro v c
    have hv : v = ∑ k : Fin (m + 1), v k • Pi.single k (1 : F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => by
      simp [map_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ j : Fin N, lam j * (M (Q j) a * σ (M (Q j) b)) =
      ∑ j : Fin N, lam j * ((∑ k : Fin (m + 1), Q j k * M (Pi.single k 1) a) *
        σ (∑ l : Fin (m + 1), Q j l * M (Pi.single l 1) b)) := by
    refine Finset.sum_congr rfl fun j _ => by rw [hM (Q j) a, hM (Q j) b]
  rw [h1]
  have h2 : ∀ j : Fin N,
      lam j * ((∑ k : Fin (m + 1), Q j k * M (Pi.single k 1) a) *
        σ (∑ l : Fin (m + 1), Q j l * M (Pi.single l 1) b)) =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        (M (Pi.single k 1) a * σ (M (Pi.single l 1) b)) * (lam j * (Q j k * σ (Q j l))) := by
    intro j
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]
    ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.mul_sum, hlam k l, mul_zero]

/-- Invertible linear maps leave `twistedVeroneseDep σ` strictly invariant. -/
theorem twistedVeroneseDep_comp_linearEquiv (σ : F ≃+* F) {m N : ℕ}
    (M : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F)) (Q : Fin N → Fin (m + 1) → F) :
    twistedVeroneseDep σ (fun j => M (Q j)) = twistedVeroneseDep σ Q := by
  apply le_antisymm
  · have h := twistedVeroneseDep_le_comp_linearMap σ M.symm.toLinearMap (fun j => M (Q j))
    simpa using h
  · exact twistedVeroneseDep_le_comp_linearMap σ M.toLinearMap Q

/-! ### Part 2: Elementary `d`-Vector Standardization Linear Equivalence -/

/-- Given `d` linearly independent vectors `v : Fin d → (Fin ((r + 1) + d) → F)`, there exists
an invertible linear map `M` sending each `v t` to the standard basis vector
`Pi.single (Fin.natAdd (r + 1) t) 1`. -/
private lemma exists_linearEquiv_send_to_last_d {r d : ℕ}
    {v : Fin d → Fin ((r + 1) + d) → F} (hv : LinearIndependent F v) :
    ∃ M : (Fin ((r + 1) + d) → F) ≃ₗ[F] (Fin ((r + 1) + d) → F),
      ∀ t : Fin d, M (v t) = Pi.single (Fin.natAdd (r + 1) t) 1 := by
  classical
  let W : Submodule F (Fin ((r + 1) + d) → F) := Submodule.span F (Set.range v)
  obtain ⟨U, hUW⟩ := Submodule.exists_isCompl W
  have hW_rank : Module.finrank F W = d := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hsum := Submodule.finrank_add_eq_of_isCompl hUW
  rw [Module.finrank_fin_fun] at hsum
  have hU_rank : Module.finrank F U = r + 1 := by omega
  let bU : Module.Basis (Fin (r + 1)) F U := Module.finBasisOfFinrankEq F U hU_rank
  let bW : Module.Basis (Fin d) F W := Module.Basis.span hv
  have hbW_apply : ∀ t : Fin d, (bW t : Fin ((r + 1) + d) → F) = v t := fun t =>
    congr_arg Subtype.val (Module.Basis.span_apply hv t)
  -- Equivalence `(U × W) ≃ₗ[F] (Fin ((r + 1) + d) → F)` via `Fin.addCases`
  let eProd : (U × W) ≃ₗ[F] (Fin ((r + 1) + d) → F) :=
    (bU.equivFun.prodCongr bW.equivFun).trans
      { toFun := fun p => Fin.addCases p.1 p.2
        invFun := fun f => (fun a => f (Fin.castAdd d a), fun t => f (Fin.natAdd (r + 1) t))
        map_add' := fun p q => by
          ext i; refine Fin.addCases (fun a => by simp) (fun t => by simp) i
        map_smul' := fun c p => by
          ext i; refine Fin.addCases (fun a => by simp) (fun t => by simp) i
        left_inv := fun ⟨f1, f2⟩ => by
          ext a <;> simp
        right_inv := fun f => by
          ext i; refine Fin.addCases (fun a => by simp) (fun t => by simp) i }
  let eSplit : (Fin ((r + 1) + d) → F) ≃ₗ[F] (U × W) :=
    (Submodule.prodEquivOfIsCompl U W hUW.symm).symm
  let M : (Fin ((r + 1) + d) → F) ≃ₗ[F] (Fin ((r + 1) + d) → F) := eSplit.trans eProd
  refine ⟨M, fun t => ?_⟩
  have hsplit : eSplit (v t) = (0, bW t) := by
    apply (Submodule.prodEquivOfIsCompl U W hUW.symm).injective
    simp only [eSplit, LinearEquiv.apply_symm_apply]
    change v t = (0 : U).1 + (bW t).1
    simp [hbW_apply]
  simp only [M, LinearEquiv.trans_apply, hsplit]
  ext i
  refine Fin.addCases (fun a => ?_) (fun s => ?_) i
  · have hne : Fin.castAdd d a ≠ Fin.natAdd (r + 1) t := by
      intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp [eProd, Pi.single_eq_of_ne hne]
  · simp only [eProd, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right,
      Module.Basis.equivFun_self, Pi.single_apply]
    by_cases hst : s = t
    · subst hst; simp
    · have hne : Fin.natAdd (r + 1) s ≠ Fin.natAdd (r + 1) t := by
        intro h; exact hst (Fin.natAdd_injective d (r + 1) h)
      simp [hne, Ne.symm hst]

/-! ### Part 3: Multi-Step Projection, Twisted Veronese Invariance & Dual-Target Annihilation -/

/-- **Unified Multi-Step Projection + Twisted Veronese Invariance + Dual-Target Annihilation**:
Given any `(N + d)`-arc `Q` in `ℙ^{r+d}(F)`, projecting from the last `d` points yields:
- an `N`-arc `P` in `ℙ^r(F)`,
- a `d`-step MDS lift `Z : Fin d → Fin N → F` such that `multiLiftPoint P Z` is an `(r + d)`-arc,
- for EVERY `σ : F ≃+* F` and EVERY `lam ∈ twistedVeroneseDep σ Q`:
  1. the restricted weight `lam|_N` belongs to `twistedVeroneseDep σ P`, and
  2. every dual target point vanishes identically: `dualTargetPoint σ P (lam|_N) (Z t) = 0`. -/
theorem exists_arc_and_multiLift_and_twistedProj_of_add_arc {r d N : ℕ}
    {Q : Fin (N + d) → Fin (r + d + 1) → F}
    (hQ : ∀ S : Finset (Fin (N + d)), S.card ≤ (r + 1) + d →
      LinearIndependent F (fun j : S => Q j.1)) :
    ∃ (P : Fin N → Fin (r + 1) → F) (Z : Fin d → Fin N → F),
      (∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => P j.1)) ∧
      (∀ T : Finset (Fin N), T.card ≤ (r + 1) + d →
        LinearIndependent F (fun j : T => multiLiftPoint P Z j.1)) ∧
      (∀ (σ : F ≃+* F) (lam : Fin (N + d) → F), lam ∈ twistedVeroneseDep σ Q →
        (fun j : Fin N => lam (Fin.castAdd d j)) ∈ twistedVeroneseDep σ P ∧
        ∀ t : Fin d, dualTargetPoint σ P (fun j : Fin N => lam (Fin.castAdd d j)) (Z t) = 0) := by
  classical
  let eIdx : Fin ((r + 1) + d) ≃ Fin (r + d + 1) := finCongr (by omega)
  let eVec : (Fin (r + d + 1) → F) ≃ₗ[F] (Fin ((r + 1) + d) → F) :=
    LinearEquiv.funCongrLeft F F eIdx
  let Q0 : Fin (N + d) → Fin ((r + 1) + d) → F := fun j => eVec (Q j)
  have hQ0 : ∀ S : Finset (Fin (N + d)), S.card ≤ (r + 1) + d →
      LinearIndependent F (fun j : S => Q0 j.1) := fun S hS =>
    (hQ S hS).map' eVec.toLinearMap eVec.ker
  -- The last `d` points of `Q0` are linearly independent
  let D : Finset (Fin (N + d)) := (Finset.univ : Finset (Fin d)).image (Fin.natAdd N)
  have hD_card : D.card = d := by
    rw [Finset.card_image_of_injective _ (Fin.natAdd_injective d N), Finset.card_univ, Fintype.card_fin]
  have hD_li : LinearIndependent F (fun j : D => Q0 j.1) := hQ0 D (by omega)
  let eD : Fin d ≃ D :=
    { toFun := fun t => ⟨Fin.natAdd N t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
      invFun := fun x =>
        (Finset.mem_image.mp x.2).choose
      left_inv := fun t => by
        have h := (Finset.mem_image.mp (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩ :
          Fin.natAdd N t ∈ D)).choose_spec.2
        exact Fin.natAdd_injective d N h
      right_inv := fun x => by
        apply Subtype.ext
        exact (Finset.mem_image.mp x.2).choose_spec.2 }
  have hv_li : LinearIndependent F (fun t : Fin d => Q0 (Fin.natAdd N t)) := by
    have hcomp : (fun t : Fin d => Q0 (Fin.natAdd N t)) = (fun j : D => Q0 j.1) ∘ eD := rfl
    rw [hcomp]
    exact hD_li.comp eD eD.injective
  obtain ⟨M, hM⟩ := exists_linearEquiv_send_to_last_d hv_li
  let Q' : Fin (N + d) → Fin ((r + 1) + d) → F := fun j => M (Q0 j)
  have hQ'_arc : ∀ S : Finset (Fin (N + d)), S.card ≤ (r + 1) + d →
      LinearIndependent F (fun j : S => Q' j.1) := by
    intro S hS
    have hli := hQ0 S hS
    exact hli.map' M.toLinearMap M.ker
  let P : Fin N → Fin (r + 1) → F := fun j a => Q' (Fin.castAdd d j) (Fin.castAdd d a)
  let Z : Fin d → Fin N → F := fun t j => Q' (Fin.castAdd d j) (Fin.natAdd (r + 1) t)
  have hmulti : ∀ j : Fin N, multiLiftPoint P Z j = Q' (Fin.castAdd d j) := by
    intro j
    ext i
    refine Fin.addCases (fun a => ?_) (fun t => ?_) i
    · simp [multiLiftPoint, P]
    · simp [multiLiftPoint, Z]
  refine ⟨P, Z, ?_, ?_, ?_⟩
  · -- `P` is an `N`-arc in `ℙ^r(F)`
    intro S hS
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let S_left : Finset (Fin (N + d)) := S.image (Fin.castAdd d)
    let S' : Finset (Fin (N + d)) := S_left ∪ D
    have hdisj : Disjoint S_left D := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨t, _, h⟩
      have hv := congr_arg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    have hS'_card : S'.card ≤ (r + 1) + d := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castAdd_injective N d), hD_card]
      omega
    have hliS' := hQ'_arc S' hS'_card
    -- Build coefficients on `S'`: `c j` on `castAdd j`, `- ∑ j : S, c j * Z t j` on `natAdd t`
    let c' : S' → F := fun x =>
      if hx : x.1 ∈ S_left then
        let j := (Finset.mem_image.mp hx).choose
        have hjS : j ∈ S := (Finset.mem_image.mp hx).choose_spec.1
        c ⟨j, hjS⟩
      else
        have hxD : x.1 ∈ D := (Finset.mem_union.mp x.2).resolve_left hx
        let t := (Finset.mem_image.mp hxD).choose; -(∑ j : S, c j * Z t j.1)
    have hsum_zero : ∑ x : S', c' x • Q' x.1 = 0 := by
      have hsplit : ∑ x : S', c' x • Q' x.1 =
          (∑ j : S, c j • Q' (Fin.castAdd d j.1)) +
            ∑ t : Fin d, (-(∑ j : S, c j * Z t j.1)) • Q' (Fin.natAdd N t) := by
        have h1 : ∑ x : S', c' x • Q' x.1 =
            ∑ x ∈ S', (if hx : x ∈ S' then c' ⟨x, hx⟩ • Q' x else 0) := by
          rw [← Finset.sum_coe_sort S' (fun x => if hx : x ∈ S' then c' ⟨x, hx⟩ • Q' x else 0)]
          refine Finset.sum_congr rfl fun x _ => by simp [x.2]
        rw [h1]
        dsimp only [S']
        rw [Finset.sum_union hdisj]
        congr 1
        · dsimp only [S_left]
          rw [Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective N d h),
            ← Finset.sum_coe_sort S (fun j =>
              if hx : Fin.castAdd d j ∈ S.image (Fin.castAdd d) ∪ D then
                c' ⟨Fin.castAdd d j, hx⟩ • Q' (Fin.castAdd d j)
              else 0)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmemL : Fin.castAdd d j.1 ∈ S_left := Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩
          have hmem : Fin.castAdd d j.1 ∈ S.image (Fin.castAdd d) ∪ D :=
            Finset.mem_union_left D hmemL
          simp only [hmem, ↓reduceDIte, c', hmemL]
          have hch : (Finset.mem_image.mp hmemL).choose = j.1 :=
            Fin.castAdd_injective N d (Finset.mem_image.mp hmemL).choose_spec.2
          congr 1
          exact congr_arg c (Subtype.ext hch)
        · dsimp only [D]
          rw [Finset.sum_image (fun _ _ _ _ h => Fin.natAdd_injective d N h)]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hmemD : Fin.natAdd N t ∈ D := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
          have hnotL : Fin.natAdd N t ∉ S_left := Finset.disjoint_right.mp hdisj hmemD
          have hmem : Fin.natAdd N t ∈ S_left ∪ Finset.univ.image (Fin.natAdd N) :=
            Finset.mem_union_right S_left hmemD
          simp only [hmem, ↓reduceDIte, c', hnotL]
          have hch : (Finset.mem_image.mp hmemD).choose = t :=
            Fin.natAdd_injective d N (Finset.mem_image.mp hmemD).choose_spec.2
          rw [hch]
      rw [hsplit]
      ext i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Fin.addCases (fun a => ?_) (fun t => ?_) i
      · have hzeroR : ∀ s : Fin d, Q' (Fin.natAdd N s) (Fin.castAdd d a) = 0 := fun s => by
          have hne : Fin.castAdd d a ≠ Fin.natAdd (r + 1) s := by
            intro h; have hv := congr_arg Fin.val h
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          simp only [Q', hM s, Pi.single_eq_of_ne hne]
        simp_rw [hzeroR, mul_zero, Finset.sum_const_zero, add_zero]
        have hhc := congr_fun hc a
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P] using hhc
      · have hR : ∀ s : Fin d,
            (-(∑ j : S, c j * Z s j.1)) * Q' (Fin.natAdd N s) (Fin.natAdd (r + 1) t) =
              if s = t then -(∑ j : S, c j * Z t j.1) else 0 := fun s => by
          simp only [Q', hM s, Pi.single_apply]
          by_cases hst : s = t
          · subst hst; simp
          · have hne : Fin.natAdd (r + 1) t ≠ Fin.natAdd (r + 1) s := by
              intro h; exact hst (Fin.natAdd_injective d (r + 1) h).symm
            simp [hst, hne]
        simp_rw [hR]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact add_neg_cancel (∑ j : S, c j * Z t j.1)
    have hc'_zero := Fintype.linearIndependent_iff.mp hliS' c' hsum_zero
    intro j
    have hmemL : Fin.castAdd d j.1 ∈ S_left := Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩
    have hmem : Fin.castAdd d j.1 ∈ S' := Finset.mem_union_left D hmemL
    have hj0 := hc'_zero ⟨Fin.castAdd d j.1, hmem⟩
    simp only [c', hmemL, ↓reduceDIte] at hj0
    have hch : (Finset.mem_image.mp hmemL).choose = j.1 :=
      Fin.castAdd_injective N d (Finset.mem_image.mp hmemL).choose_spec.2
    have hsub : (⟨(Finset.mem_image.mp hmemL).choose,
        (Finset.mem_image.mp hmemL).choose_spec.1⟩ : S) = j := Subtype.ext hch
    rw [hsub] at hj0
    exact hj0
  · -- `multiLiftPoint P Z` is an `(r + d)`-arc
    intro T hT
    have hcomp : (fun j : T => multiLiftPoint P Z j.1) =
        (fun j : T => Q' (Fin.castAdd d j.1)) := funext fun j => hmulti j.1
    rw [hcomp]
    let T' : Finset (Fin (N + d)) := T.image (Fin.castAdd d)
    have hT'_card : T'.card ≤ (r + 1) + d := by
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective N d)]
      exact hT
    have hliT' := hQ'_arc T' hT'_card
    let e : T ≃ T' :=
      { toFun := fun j => ⟨Fin.castAdd d j.1, Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩
        invFun := fun x =>
          ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
        left_inv := fun j => Subtype.ext
          (Fin.castAdd_injective N d (Finset.mem_image.mp (Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩)).choose_spec.2)
        right_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
    have hcomp2 : (fun j : T => Q' (Fin.castAdd d j.1)) = (fun x : T' => Q' x.1) ∘ e := rfl
    rw [hcomp2]
    exact hliT'.comp e e.injective
  · -- Projection-invariance of `twistedVeroneseDep σ` & dual-target annihilation
    intro σ lam hlam
    let M0 : (Fin (r + d + 1) → F) ≃ₗ[F] (Fin (r + d + 1) → F) :=
      (eVec.trans M).trans eVec.symm
    have hlam'0 : lam ∈ twistedVeroneseDep σ (fun j => M0 (Q j)) := by
      rw [twistedVeroneseDep_comp_linearEquiv σ M0 Q]
      exact hlam
    rw [mem_twistedVeroneseDep_iff] at hlam'0
    have hlam' : ∀ a b : Fin ((r + 1) + d),
        ∑ j : Fin (N + d), lam j * (Q' j a * σ (Q' j b)) = 0 := by
      intro a b
      have h0 := hlam'0 (eIdx a) (eIdx b)
      have hQ'eq : ∀ j : Fin (N + d), ∀ c : Fin ((r + 1) + d),
          M0 (Q j) (eIdx c) = Q' j c := fun j c => by
        change Q' j (eIdx.symm (eIdx c)) = Q' j c
        simp
      simpa [hQ'eq] using h0
    have hQ'_last_left : ∀ (t : Fin d) (a : Fin (r + 1)),
        Q' (Fin.natAdd N t) (Fin.castAdd d a) = 0 := fun t a => by
      have hne : Fin.castAdd d a ≠ Fin.natAdd (r + 1) t := by
        intro h; have hv := congr_arg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      simp only [Q', hM t, Pi.single_eq_of_ne hne]
    constructor
    · rw [mem_twistedVeroneseDep_iff]
      intro a b
      have htot := hlam' (Fin.castAdd d a) (Fin.castAdd d b)
      rw [Fin.sum_univ_add] at htot
      have hright : ∑ t : Fin d, lam (Fin.natAdd N t) *
          (Q' (Fin.natAdd N t) (Fin.castAdd d a) *
          σ (Q' (Fin.natAdd N t) (Fin.castAdd d b))) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [hQ'_last_left t a]
      rw [hright, add_zero] at htot
      exact htot
    · intro t
      ext a
      simp only [dualTargetPoint, Pi.zero_apply]
      have htot := hlam' (Fin.natAdd (r + 1) t) (Fin.castAdd d a)
      rw [Fin.sum_univ_add] at htot
      have hright : ∑ s : Fin d, lam (Fin.natAdd N s) *
          (Q' (Fin.natAdd N s) (Fin.natAdd (r + 1) t) *
          σ (Q' (Fin.natAdd N s) (Fin.castAdd d a))) = 0 :=
        Finset.sum_eq_zero fun s _ => by simp [hQ'_last_left s a]
      rw [hright, add_zero] at htot
      have hcomm : ∑ j : Fin N,
          lam (Fin.castAdd d j) * Z t j * σ (P j a) =
          ∑ j : Fin N, lam (Fin.castAdd d j) *
            (Q' (Fin.castAdd d j) (Fin.natAdd (r + 1) t) *
            σ (Q' (Fin.castAdd d j) (Fin.castAdd d a))) :=
        Finset.sum_congr rfl fun j _ => by simp only [P, Z]; ring
      rw [hcomm, htot, map_zero]

/-- **Self-Dual Projection Inheritance**:
At the self-dual boundary `N + d = 2 * (r + d) + 2` (for example `glynnArc` with `r + d = 4`,
`N + d = 10`, projecting to `r = 3, N = 9` or `r = 2, N = 8`), ANY nonzero
`lam ∈ twistedVeroneseDep σ Q` restricts to a **nowhere-zero** element of
`twistedVeroneseDep σ P` on the projected `N`-arc `P`. -/
theorem twistedVeroneseDep_proj_nowhere_zero_of_selfDual [DecidableEq F]
    (σ : F ≃+* F) {r d N : ℕ}
    (hself : N + d = 2 * (r + d) + 2)
    {Q : Fin (N + d) → Fin (r + d + 1) → F}
    (hQ : ∀ S : Finset (Fin (N + d)), S.card ≤ r + d + 1 →
      LinearIndependent F (fun j : S => Q j.1))
    {lam : Fin (N + d) → F} (hlam : lam ∈ twistedVeroneseDep σ Q) (hlam_ne : lam ≠ 0) :
    ∀ j : Fin N, lam (Fin.castAdd d j) ≠ 0 := by
  have hsupp := twistedVeroneseDep_support_card_ge_two_mul_add_two σ hQ hlam hlam_ne
  have hfull : (Finset.univ.filter (fun i : Fin (N + d) => lam i ≠ 0)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ (Finset.univ.filter (fun i : Fin (N + d) => lam i ≠ 0))
    rw [Fintype.card_fin] at hle ⊢
    omega
  intro j
  have hmem : Fin.castAdd d j ∈ Finset.univ.filter (fun i : Fin (N + d) => lam i ≠ 0) := by
    rw [hfull]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hmem).2

/-! ### Part 4: Multi-Step MDS Reduction (`r < (q - 1) / 2`) -/

/-- **Multi-Step MDS Reduction Theorem (`Stage 17` + `Stage 32`)**:
Fix `r, d, N` with `(r + 1) + d ≤ N`. Suppose every `N`-arc `P` in `ℙ^r(F)` admits:
1. some `σ ∈ Aut(F)` and a nowhere-zero `lam ∈ twistedVeroneseDep σ P`, and
2. a secant hyperplane cover: every `d`-tuple of points in `F^{r+1}` lies in a nonzero hyperplane
   meeting `P` in at least `N - (r + 1 + d)` points.
Then NO `(N + d)`-arc exists in `ℙ^{r+d}(F)`. -/
theorem no_add_arc_of_twistedVeronese_and_secantCover [DecidableEq F] {r d N : ℕ}
    (hN : (r + 1) + d ≤ N)
    (hhyp : ∀ P : Fin N → Fin (r + 1) → F,
      (∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => P j.1)) →
      ∃ (σ : F ≃+* F) (lam : Fin N → F),
        lam ∈ twistedVeroneseDep σ P ∧
        (∀ j : Fin N, lam j ≠ 0) ∧
        (∀ w : Fin d → Fin (r + 1) → F,
          ∃ α : Fin (r + 1) → F, α ≠ 0 ∧
            (∀ t : Fin d, ∑ a : Fin (r + 1), α a * w t a = 0) ∧
            N ≤ (Finset.univ.filter (fun j : Fin N =>
              ∑ a : Fin (r + 1), α a * P j a = 0)).card + ((r + 1) + d))) :
    ¬ ∃ Q : Fin (N + d) → Fin (r + d + 1) → F,
      ∀ S : Finset (Fin (N + d)), S.card ≤ r + d + 1 →
        LinearIndependent F (fun j : S => Q j.1) := by
  rintro ⟨Q, hQ⟩
  obtain ⟨P, Z, hP, hlift, _⟩ := exists_arc_and_multiLift_and_twistedProj_of_add_arc (fun S hS => hQ S (by omega))
  obtain ⟨σ, lam, hlam, hlam_nz, hcover⟩ := hhyp P hP
  exact no_multiLift_of_secant_hyperplane_cover σ hP hN hlam hlam_nz hcover Z
    (fun T hT => hlift T (le_of_eq hT))

end FiniteFieldFermat.Stage32
