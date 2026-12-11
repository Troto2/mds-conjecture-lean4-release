import FiniteFieldFermat.InclusionBallot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Concrete Exterior Powers, Support Subspaces, and Alternating Boundary Complex

Module 2 of the pure-kernel formalization of linear-in-`q` extension-field MDS bounds
(Sections 2.2 and 3 of Fan 2026):

1. **Concrete exterior power** `ExtPower D e F := {K : Finset (Fin D) // K.card = e} → F`,
   bilinear wedge product `wedgeVec`, anticommutativity `wedgeVec_anticomm`, alternation
   `wedgeVec_self_eq_zero`, and exact standard-basis support characterization
   `mem_extSupport_stdBasis_iff`.
2. **Simplicial boundary operator** `simpBdry` with `∂² = 0` (`simpBdry_simpBdry`),
   contracting homotopy `∂ h + h ∂ = id` (`simpBdry_homotopy_add`), and exactness (Lemma 3.1).
3. **Exterior functoriality** `extMap`, `extMap_wedgeVec`, `extMap_one`, Cauchy–Binet
   `extMap_mul`, basis-change equivalence `extEquiv`, and wedge subspaces `extWedgeSubspace`.
4. **Lemma 2.4** (`lemma_2_4_complement_matching`), **Support Repair** (Lemma 2.5 / 3.3:
   `support_repair_upOp_stdBasis`, `support_repair_incOp_stdBasis`), and **Lemma 2.6**
   (`supported_lower_decomp_stdBasis`).
-/

namespace FiniteFieldFermat.ExteriorMatchingDescent

open Finset BigOperators FiniteFieldFermat.InclusionBallot

private lemma dite_pos {p : Prop} [Decidable p] {α : Type*} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl
private lemma dite_neg {p : Prop} [Decidable p] {α : Type*} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl
private lemma ite_pos {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := by split_ifs; rfl
private lemma ite_neg {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by split_ifs; rfl

private lemma neg_one_pow_mul_self {F : Type*} [Field F] (n : ℕ) :
    ((-1 : F) ^ n) * ((-1 : F) ^ n) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma sum_offdiag_eq_zero_of_antisymm {α F : Type*} [LinearOrder α] [AddCommGroup F]
    (R : Finset α) (term : α → α → F)
    (hanti : ∀ x ∈ R, ∀ y ∈ R, x < y → term x y + term y x = 0) :
    (∑ x ∈ R, ∑ y ∈ R, if x ≠ y then term x y else 0) = 0 := by
  have hsplit : ∀ x ∈ R,
      (∑ y ∈ R, if x ≠ y then term x y else 0) =
      (∑ y ∈ R, if x < y then term x y else 0) + (∑ y ∈ R, if y < x then term x y else 0) := by
    intro x _; rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | rfl | h
    · simp [ne_of_lt h, h, not_lt.mpr (le_of_lt h)]
    · simp
    · simp [ne_of_gt h, h, not_lt.mpr (le_of_lt h)]
  rw [sum_congr rfl hsplit, sum_add_distrib,
    sum_comm (s := R) (t := R) (f := fun x y => if y < x then term x y else 0),
    ← sum_add_distrib]
  refine sum_eq_zero fun x hx => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun y hy => ?_
  by_cases hlt : x < y
  · simpa [hlt] using hanti x hx y hy hlt
  · simp [hlt]

/-! ### Part 1: Concrete Exterior Power `ExtPower D e F` and Wedge Product -/

section ExteriorPower

variable {D : ℕ} {F : Type*} [Field F]

/-- The `e`-th exterior power `Λ^e (F^D)` in standard-basis Plücker coordinates. -/
abbrev ExtPower (D e : ℕ) (F : Type*) := {K : Finset (Fin D) // K.card = e} → F

/-- Zero-extended evaluator on arbitrary `Finset (Fin D)`. -/
def extEval {e : ℕ} (ω : ExtPower D e F) (K : Finset (Fin D)) : F :=
  if h : K.card = e then ω ⟨K, h⟩ else 0

lemma extEval_eq {e : ℕ} (ω : ExtPower D e F) (K : Finset (Fin D)) (h : K.card = e) :
    extEval ω K = ω ⟨K, h⟩ := by simp [extEval, h]

lemma extEval_add {e : ℕ} (ω₁ ω₂ : ExtPower D e F) (K : Finset (Fin D)) :
    extEval (ω₁ + ω₂) K = extEval ω₁ K + extEval ω₂ K := by unfold extEval; split_ifs <;> simp

lemma extEval_smul {e : ℕ} (r : F) (ω : ExtPower D e F) (K : Finset (Fin D)) :
    extEval (r • ω) K = r * extEval ω K := by unfold extEval; split_ifs <;> simp

/-- Position (0-indexed rank) of `x` among elements of `K`: `|{y ∈ K : y < x}|`. -/
def posIn (K : Finset (Fin D)) (x : Fin D) : ℕ :=
  (K.filter (fun y => y < x)).card

/-- Sign `(-1)^{posIn K x} ∈ F`. -/
def posSign (K : Finset (Fin D)) (x : Fin D) : F :=
  (-1 : F) ^ posIn K x

lemma posIn_erase_of_lt {K : Finset (Fin D)} {x y : Fin D} (hx : x ∈ K) (hxy : x < y) :
    posIn (K.erase x) y + 1 = posIn K y := by
  unfold posIn
  have h1 : K.filter (fun z => z < y) = insert x ((K.erase x).filter (fun z => z < y)) := by
    ext z; simp only [mem_filter, mem_insert, mem_erase]
    exact ⟨fun ⟨hzK, hzy⟩ => by by_cases h : z = x; exact Or.inl h; exact Or.inr ⟨⟨h, hzK⟩, hzy⟩,
      by rintro (rfl | ⟨⟨_, hzK⟩, hzy⟩); exact ⟨hx, hxy⟩; exact ⟨hzK, hzy⟩⟩
  rw [h1, card_insert_of_notMem (by simp)]

lemma posIn_erase_of_gt {K : Finset (Fin D)} {x y : Fin D} (hyx : y < x) :
    posIn (K.erase x) y = posIn K y := by
  unfold posIn; congr 1; ext z; simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hzK⟩, hzy⟩ => ⟨hzK, hzy⟩, fun ⟨hzK, hzy⟩ => ⟨⟨ne_of_lt (lt_trans hzy hyx), hzK⟩, hzy⟩⟩

lemma posSign_swap {K : Finset (Fin D)} {x y : Fin D} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    posSign (F := F) K x * posSign (F := F) (K.erase x) y =
      - (posSign (F := F) K y * posSign (F := F) (K.erase y) x) := by
  unfold posSign
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [posIn_erase_of_gt hlt, ← posIn_erase_of_lt hx hlt, pow_succ]; ring
  · rw [posIn_erase_of_gt hgt, ← posIn_erase_of_lt hy hgt, pow_succ]; ring

/-- Exterior product `v ∧ ω ∈ Λ^{e+1}(F^D)` for `v ∈ F^D` and `ω ∈ Λ^e(F^D)`. -/
def wedgeVec {e : ℕ} (v : Fin D → F) (ω : ExtPower D e F) : ExtPower D (e + 1) F :=
  fun K => ∑ x ∈ K.1, posSign K.1 x * v x * extEval ω (K.1.erase x)

/-- `wedgeVec v` as an `F`-linear map `Λ^e(F^D) →ₗ[F] Λ^{e+1}(F^D)`. -/
def wedgeVecLin {e : ℕ} (v : Fin D → F) : ExtPower D e F →ₗ[F] ExtPower D (e + 1) F where
  toFun := wedgeVec v
  map_add' _ _ := by ext K; simp only [wedgeVec, Pi.add_apply, extEval_add, mul_add, sum_add_distrib]
  map_smul' r ω := by
    ext K; simp only [wedgeVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extEval_smul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma wedgeVec_add_left {e : ℕ} (u v : Fin D → F) (ω : ExtPower D e F) :
    wedgeVec (u + v) ω = wedgeVec u ω + wedgeVec v ω := by
  ext K; simp only [wedgeVec, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma wedgeVec_smul_left {e : ℕ} (r : F) (v : Fin D → F) (ω : ExtPower D e F) :
    wedgeVec (r • v) ω = r • wedgeVec v ω := by
  ext K; simp only [wedgeVec, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma wedgeVec_wedgeVec_apply {e : ℕ} (a b : Fin D → F) (ω : ExtPower D e F)
    (K : {S : Finset (Fin D) // S.card = e + 2}) :
    wedgeVec a (wedgeVec b ω) K =
      ∑ x ∈ K.1, ∑ y ∈ K.1,
        if x ≠ y then
          posSign (F := F) K.1 x * posSign (F := F) (K.1.erase x) y * a x * b y *
            extEval ω ((K.1.erase x).erase y)
        else 0 := by
  simp only [wedgeVec]
  refine sum_congr rfl fun x hx => ?_
  have hcard : (K.1.erase x).card = e + 1 := by rw [card_erase_of_mem hx, K.2]; omega
  rw [extEval_eq _ _ hcard]
  simp only [wedgeVec, mul_sum]
  have hflt : K.1.erase x = K.1.filter (fun y => x ≠ y) := by
    ext y; simp only [mem_erase, mem_filter, ne_comm, and_comm]
  rw [hflt, sum_filter]
  exact sum_congr rfl fun y _ => by split_ifs <;> ring

/-- **Anticommutativity of wedge product**: `u ∧ (v ∧ ω) = - (v ∧ (u ∧ ω))`. -/
theorem wedgeVec_anticomm {e : ℕ} (u v : Fin D → F) (ω : ExtPower D e F) :
    wedgeVec u (wedgeVec v ω) = - wedgeVec v (wedgeVec u ω) := by
  ext K
  rw [Pi.neg_apply, wedgeVec_wedgeVec_apply, wedgeVec_wedgeVec_apply,
    sum_comm (s := K.1) (t := K.1), ← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y hy => ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hxy, hyx, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [erase_right_comm, posSign_swap hx hy hxy]; ring

/-- **Alternation of wedge product**: `v ∧ (v ∧ ω) = 0` over any field `F` (even in char 2!). -/
theorem wedgeVec_self_eq_zero {e : ℕ} (v : Fin D → F) (ω : ExtPower D e F) :
    wedgeVec v (wedgeVec v ω) = 0 := by
  ext K
  rw [Pi.zero_apply, wedgeVec_wedgeVec_apply]
  exact sum_offdiag_eq_zero_of_antisymm K.1 _ fun x hx y hy hlt => by
    rw [erase_right_comm, posSign_swap hx hy (ne_of_lt hlt)]; ring

/-- Standard basis vector `e_i ∈ F^D`. -/
def stdBasis (D : ℕ) (F : Type*) [Field F] (i : Fin D) : Fin D → F := Pi.single i 1

lemma wedgeVec_stdBasis {e : ℕ} (i : Fin D) (ω : ExtPower D e F)
    (K : {S : Finset (Fin D) // S.card = e + 1}) :
    wedgeVec (stdBasis D F i) ω K =
      if i ∈ K.1 then posSign K.1 i * extEval ω (K.1.erase i) else 0 := by
  simp only [wedgeVec, stdBasis]
  by_cases hi : i ∈ K.1
  · simp only [hi, ↓reduceIte]
    rw [sum_eq_single i (fun x _ hxi => by simp [Pi.single_eq_of_ne hxi]) (fun h => absurd hi h)]
    simp [Pi.single_eq_same]
  · simp only [hi, ↓reduceIte]
    exact sum_eq_zero fun x hx => by simp [Pi.single_eq_of_ne (fun h : x = i => hi (h ▸ hx))]

/-- The support subspace `𝒢_I = span{w_i : i ∈ I} ∧ Λ^e(F^D) ⊆ Λ^{e+1}(F^D)`. -/
def extSupport {X : Type*} (w : X → (Fin D → F)) (I : Finset X) {e : ℕ} :
    Submodule F (ExtPower D (e + 1) F) :=
  ⨆ i ∈ I, LinearMap.range (wedgeVecLin (e := e) (w i))

/-- **Exact coordinate characterization of `extSupport` on the standard basis**:
    `ω ∈ extSupport (stdBasis D F) I ↔ ∀ K, Disjoint K.1 I → ω K = 0`. -/
theorem mem_extSupport_stdBasis_iff {e : ℕ} (I : Finset (Fin D)) (ω : ExtPower D (e + 1) F) :
    ω ∈ extSupport (stdBasis D F) I ↔ ∀ K : {S : Finset (Fin D) // S.card = e + 1},
      Disjoint K.1 I → ω K = 0 := by
  constructor
  · intro hω K hdisj
    have hle : extSupport (stdBasis D F) I ≤
        { carrier := {η | ∀ K : {S : Finset (Fin D) // S.card = e + 1}, Disjoint K.1 I → η K = 0}
          add_mem' := fun h1 h2 K hd => by simp [h1 K hd, h2 K hd]
          zero_mem' := fun _ _ => rfl
          smul_mem' := fun r _ h K hd => by simp [h K hd] } := by
      refine iSup₂_le fun i hi => ?_
      rintro _ ⟨η, rfl⟩ K' hdisj'
      simp only [wedgeVecLin, LinearMap.coe_mk, AddHom.coe_mk, wedgeVec_stdBasis,
        disjoint_right.mp hdisj' hi, ↓reduceIte]
    exact hle hω K hdisj
  · intro hzero
    classical
    let η : Fin D → ExtPower D e F := fun i J =>
      if hiJ : i ∉ J.1 then
        let K := insert i J.1
        if ∀ j ∈ K ∩ I, i ≤ j then posSign K i * extEval ω K else 0
      else 0
    have hsum : ω = ∑ i ∈ I, wedgeVecLin (stdBasis D F i) (η i) := by
      ext K; rw [Finset.sum_apply]
      by_cases hinter : (K.1 ∩ I).Nonempty
      · let i₀ := (K.1 ∩ I).min' hinter
        have hi₀_mem : i₀ ∈ K.1 ∩ I := min'_mem _ hinter
        have ⟨hi₀K, hi₀I⟩ := mem_inter.mp hi₀_mem
        have hi₀_min : ∀ j ∈ K.1 ∩ I, i₀ ≤ j := fun j hj => min'_le _ j hj
        rw [sum_eq_single i₀]
        · simp only [wedgeVecLin, LinearMap.coe_mk, AddHom.coe_mk, wedgeVec_stdBasis, hi₀K, ↓reduceIte]
          have hcard : (K.1.erase i₀).card = e := by rw [card_erase_of_mem hi₀K, K.2]; omega
          rw [extEval_eq _ _ hcard]
          dsimp only [η]
          rw [dite_pos (notMem_erase i₀ K.1),
            insert_erase hi₀K, ite_pos hi₀_min, extEval_eq ω K.1 K.2, ← mul_assoc]
          rw [posSign, neg_one_pow_mul_self, one_mul]
        · intro i hiI hne
          simp only [wedgeVecLin, LinearMap.coe_mk, AddHom.coe_mk, wedgeVec_stdBasis]
          by_cases hiK : i ∈ K.1
          · simp only [hiK, ↓reduceIte]
            have hcard : (K.1.erase i).card = e := by rw [card_erase_of_mem hiK, K.2]; omega
            rw [extEval_eq _ _ hcard]
            have hnotmin : ¬ ∀ j ∈ K.1 ∩ I, i ≤ j := fun hall =>
              hne (le_antisymm (hall i₀ hi₀_mem) (hi₀_min i (mem_inter.mpr ⟨hiK, hiI⟩)))
            dsimp only [η]
            rw [dite_pos (notMem_erase i K.1),
              insert_erase hiK, ite_neg hnotmin, mul_zero]
          · simp [hiK]
        · exact fun h => absurd hi₀I h
      · have hdisj : Disjoint K.1 I :=
          disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hinter)
        rw [hzero K hdisj]; symm
        exact sum_eq_zero fun i hiI => by
          simp [wedgeVecLin, wedgeVec_stdBasis, disjoint_right.mp hdisj hiI]
    rw [hsum]
    exact Submodule.sum_mem _ fun i hiI =>
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiI ⟨η i, rfl⟩)

end ExteriorPower

/-! ### Part 2: Simplicial Boundary Operator and Exactness (Lemma 3.1) -/

section SimplicialBoundary

variable {X : Type*} [DecidableEq X] [LinearOrder X] {F : Type*} [Field F]

/-- Simplicial alternating sign `(-1)^{|{x ∈ E : x < z}|}`. -/
def simpPosSign (E : Finset X) (z : X) : F :=
  (-1 : F) ^ (E.filter (fun x => x < z)).card

/-- Simplicial boundary `(∂ f)(E) = ∑_{z ∈ T \ E} (-1)^{pos(z, E)} f(insert z E)`. -/
def simpBdry (T : Finset X) (f : Finset X → F) (E : Finset X) : F :=
  ∑ z ∈ T \ E, simpPosSign (F := F) E z * f (insert z E)

lemma simpPosSign_swap {E : Finset X} {z w : X} (hzw : z ≠ w) (hz : z ∉ E) (hw : w ∉ E) :
    simpPosSign (F := F) E z * simpPosSign (F := F) (insert z E) w =
    - (simpPosSign (F := F) E w * simpPosSign (F := F) (insert w E) z) := by
  unfold simpPosSign
  rcases lt_or_gt_of_ne hzw with hlt | hgt
  · rw [filter_insert, ite_pos hlt, card_insert_of_notMem (by simp [hz]),
      filter_insert, ite_neg (not_lt.mpr (le_of_lt hlt)), pow_succ]; ring
  · rw [filter_insert, ite_neg (not_lt.mpr (le_of_lt hgt)),
      filter_insert, ite_pos hgt, card_insert_of_notMem (by simp [hw]), pow_succ]; ring

/-- **`∂² = 0`** for the simplicial boundary operator `simpBdry`. -/
theorem simpBdry_simpBdry (T : Finset X) (f : Finset X → F) (E : Finset X) :
    simpBdry T (simpBdry T f) E = 0 := by
  unfold simpBdry
  have h1 : ∀ z ∈ T \ E,
      simpPosSign (F := F) E z *
        (∑ w ∈ T \ insert z E, simpPosSign (F := F) (insert z E) w * f (insert w (insert z E))) =
      ∑ w ∈ T \ E, if z ≠ w then
          simpPosSign (F := F) E z * simpPosSign (F := F) (insert z E) w * f (insert w (insert z E))
        else 0 := by
    intro z _
    have hsdiff : T \ insert z E = (T \ E).filter (fun w => z ≠ w) := by
      ext w; simp [mem_sdiff, mem_insert, ne_comm]; tauto
    rw [mul_sum, hsdiff, sum_filter]
    exact sum_congr rfl fun w _ => by split_ifs <;> ring
  rw [sum_congr rfl h1]
  simpa only [mul_assoc] using sum_offdiag_eq_zero_of_antisymm (T \ E)
    (fun z w => simpPosSign (F := F) E z * simpPosSign (F := F) (insert z E) w * f (insert w (insert z E)))
    fun z hz w hw hlt => by
      rw [insert_comm w z E, simpPosSign_swap (ne_of_lt hlt) (mem_sdiff.mp hz).2 (mem_sdiff.mp hw).2]; ring

/-- Contracting homotopy `h_{t₀}` for Lemma 3.1. -/
def simpHomotopy (t₀ : X) (f : Finset X → F) (E : Finset X) : F :=
  if t₀ ∈ E then simpPosSign (F := F) (E.erase t₀) t₀ * f (E.erase t₀) else 0

/-- **Lemma 3.1 (Contracting Homotopy `∂ h + h ∂ = id`)**. -/
theorem simpBdry_homotopy_add (T : Finset X) {t₀ : X} (ht₀ : t₀ ∈ T)
    (f : Finset X → F) (E : Finset X) :
    simpBdry T (simpHomotopy t₀ f) E + simpHomotopy t₀ (simpBdry T f) E = f E := by
  by_cases hE : t₀ ∈ E
  · have ht₀_not : t₀ ∉ T \ E := by simp [hE]
    have h1 : simpBdry T (simpHomotopy t₀ f) E =
        ∑ z ∈ T \ E, simpPosSign (F := F) E z *
          simpPosSign (F := F) ((insert z E).erase t₀) t₀ * f ((insert z E).erase t₀) := by
      refine sum_congr rfl fun z _ => ?_
      simp only [simpHomotopy, mem_insert_of_mem hE, ↓reduceIte, mul_assoc]
    have hsdiff : T \ E.erase t₀ = insert t₀ (T \ E) := by
      ext z; simp only [mem_sdiff, mem_erase, mem_insert]
      exact ⟨fun ⟨hzT, hz⟩ => by by_cases h : z = t₀; exact Or.inl h; exact Or.inr ⟨hzT, fun h' => hz ⟨h, h'⟩⟩,
        by rintro (rfl | ⟨hzT, hzE⟩); exact ⟨ht₀, fun h => h.1 rfl⟩; exact ⟨hzT, fun h => hzE h.2⟩⟩
    simp only [simpHomotopy, hE, ↓reduceIte]
    rw [h1, simpBdry, hsdiff, sum_insert ht₀_not, mul_add, mul_sum]
    have hlead : simpPosSign (F := F) (E.erase t₀) t₀ *
        (simpPosSign (F := F) (E.erase t₀) t₀ * f (insert t₀ (E.erase t₀))) = f E := by
      rw [insert_erase hE, ← mul_assoc, simpPosSign, neg_one_pow_mul_self, one_mul]
    rw [hlead]
    have hcancel :
        (∑ z ∈ T \ E, simpPosSign (F := F) E z *
            simpPosSign (F := F) ((insert z E).erase t₀) t₀ * f ((insert z E).erase t₀)) +
        (∑ z ∈ T \ E, simpPosSign (F := F) (E.erase t₀) t₀ *
            (simpPosSign (F := F) (E.erase t₀) z * f (insert z (E.erase t₀)))) = 0 := by
      rw [← sum_add_distrib]
      refine sum_eq_zero fun z hz => ?_
      have hzE : z ∉ E := (mem_sdiff.mp hz).2
      have hzt : z ≠ t₀ := fun h => hzE (h ▸ hE)
      rw [erase_insert_of_ne hzt]
      have hsign := simpPosSign_swap (F := F) (E := E.erase t₀) hzt.symm
        (notMem_erase t₀ E) (fun h => hzE (Finset.mem_of_mem_erase h))
      rw [insert_erase hE] at hsign
      let s1 := simpPosSign (F := F) (E.erase t₀) t₀
      let s2 := simpPosSign (F := F) E z
      let s3 := simpPosSign (F := F) (E.erase t₀) z
      let s4 := simpPosSign (F := F) (insert z (E.erase t₀)) t₀
      have hsq1 : s1 * s1 = 1 := neg_one_pow_mul_self _
      have hsq4 : s4 * s4 = 1 := neg_one_pow_mul_self _
      have h0 : s1 * s2 + s3 * s4 = 0 := by change simpPosSign (F := F) (E.erase t₀) t₀ * _ + _ = 0; rw [hsign]; ring
      have hsign' : s2 * s4 + s1 * s3 = 0 := by
        calc s2 * s4 + s1 * s3 = (s1 * s1) * s2 * s4 + s1 * s3 * (s4 * s4) := by rw [hsq1, hsq4]; ring
          _ = s1 * s4 * (s1 * s2 + s3 * s4) := by ring
          _ = 0 := by rw [h0, mul_zero]
      change s2 * s4 * f (insert z (E.erase t₀)) + s1 * (s3 * f (insert z (E.erase t₀))) = 0
      calc _ = (s2 * s4 + s1 * s3) * f (insert z (E.erase t₀)) := by ring
        _ = 0 := by rw [hsign', zero_mul]
    rw [add_left_comm, hcancel, add_zero]
  · simp only [simpHomotopy, hE, ↓reduceIte, add_zero, simpBdry]
    rw [sum_eq_single t₀
      (fun z _ hzt => by simp [show t₀ ∉ insert z E by simp [hzt.symm, hE]])
      (fun h => absurd (mem_sdiff.mpr ⟨ht₀, hE⟩) h)]
    simp only [mem_insert_self, ↓reduceIte, erase_insert hE, ← mul_assoc]
    rw [simpPosSign, neg_one_pow_mul_self, one_mul]

/-- **Exactness Corollary (Lemma 3.1)**: closed implies exact on any nonempty `T`. -/
theorem simpBdry_exact_of_nonempty {T : Finset X} (hT : T.Nonempty)
    (f : Finset X → F) (hclosed : ∀ E, E ⊆ T → simpBdry T f E = 0) :
    ∃ g : Finset X → F, ∀ E, E ⊆ T → f E = simpBdry T g E := by
  obtain ⟨t₀, ht₀⟩ := hT
  refine ⟨simpHomotopy t₀ f, fun E hET => ?_⟩
  have h := simpBdry_homotopy_add T ht₀ f E
  have h0 : simpHomotopy t₀ (simpBdry T f) E = 0 := by
    unfold simpHomotopy; split_ifs with ht
    · rw [hclosed (E.erase t₀) ((erase_subset t₀ E).trans hET), mul_zero]
    · rfl
  rw [h0, add_zero] at h; exact h.symm

end SimplicialBoundary

/-! ### Part 3: Functoriality `extMap`, Basis-Change `extEquiv`, and Wedge Subspaces `A_E^{(e)}` -/

section ExteriorFunctoriality

variable {D D' D'' : ℕ} {F : Type*} [Field F]

/-- The `e × e` submatrix of `A` indexed by sorted `e`-subsets `K'` and `K`. -/
def extSubmatrix {e : ℕ} (A : Matrix (Fin D') (Fin D) F)
    (K' : {S : Finset (Fin D') // S.card = e})
    (K : {S : Finset (Fin D) // S.card = e}) : Matrix (Fin e) (Fin e) F :=
  A.submatrix (K'.1.orderEmbOfFin K'.2) (K.1.orderEmbOfFin K.2)

/-- Induced exterior power map `Λ^e A : Λ^e(F^D) →ₗ[F] Λ^e(F^{D'})` via Plücker minors. -/
def extMap {e : ℕ} (A : Matrix (Fin D') (Fin D) F) :
    ExtPower D e F →ₗ[F] ExtPower D' e F where
  toFun ω K' := ∑ K : {S : Finset (Fin D) // S.card = e}, (extSubmatrix A K' K).det * ω K
  map_add' _ _ := by ext K'; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    ext K'; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma posIn_orderEmbOfFin {e : ℕ} (K : Finset (Fin D)) (hK : K.card = e) (i : Fin e) :
    posIn K (K.orderEmbOfFin hK i) = i.1 := by
  unfold posIn
  let f := K.orderEmbOfFin hK
  have hflt : K.filter (fun z => z < f i) = (Iio i).image f := by
    ext z; simp only [mem_filter, mem_image, mem_Iio]
    refine ⟨fun ⟨hzK, hlt⟩ => ?_, by rintro ⟨j, hji, rfl⟩; exact ⟨orderEmbOfFin_mem K hK j, f.lt_iff_lt.mpr hji⟩⟩
    obtain ⟨j, rfl⟩ : z ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hzK
    exact ⟨j, f.lt_iff_lt.mp hlt, rfl⟩
  rw [hflt, card_image_of_injective _ f.injective, Fin.card_Iio]

lemma orderEmbOfFin_comp_succAbove {e : ℕ} (K : Finset (Fin D)) (hK : K.card = e + 1)
    (i : Fin (e + 1)) (hKe : (K.erase (K.orderEmbOfFin hK i)).card = e) :
    (fun j : Fin e => K.orderEmbOfFin hK (i.succAbove j)) =
      (K.erase (K.orderEmbOfFin hK i)).orderEmbOfFin hKe := by
  let f := K.orderEmbOfFin hK
  let g : Fin e ↪o Fin D :=
    ⟨⟨fun j => f (i.succAbove j), f.injective.comp Fin.succAbove_right_injective⟩,
      by intro a b; simp [f.le_iff_le, Fin.succAbove_le_succAbove_iff]⟩
  have heq : g = (K.erase (f i)).orderEmbOfFin hKe :=
    orderEmbOfFin_unique' hKe fun j =>
      mem_erase.mpr ⟨fun h => Fin.succAbove_ne i j (f.injective h), orderEmbOfFin_mem K hK _⟩
  exact congrArg (fun (e' : Fin e ↪o Fin D) => (e' : Fin e → Fin D)) heq

/-- **Laplace-expansion identity** along column `x`. -/
lemma laplace_col_insert {e : ℕ} (A : Matrix (Fin D') (Fin D) F)
    (K' : {S : Finset (Fin D') // S.card = e + 1})
    (J : {S : Finset (Fin D) // S.card = e}) (x : Fin D) :
    (∑ x' ∈ K'.1, posSign (F := F) K'.1 x' * A x' x *
        (if h : (K'.1.erase x').card = e then (extSubmatrix A ⟨K'.1.erase x', h⟩ J).det else 0)) =
      if hx : x ∉ J.1 then
        posSign (F := F) (insert x J.1) x *
          (extSubmatrix A K' ⟨insert x J.1, by rw [card_insert_of_notMem hx, J.2]⟩).det
      else 0 := by
  let f' := K'.1.orderEmbOfFin K'.2
  have hK'_img : univ.image f' = K'.1 := by
    ext z; simp only [mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact orderEmbOfFin_mem K'.1 K'.2 i,
      fun hz => by have h : z ∈ (K'.1 : Set (Fin D')) := hz; rwa [← range_orderEmbOfFin K'.1 K'.2] at h⟩
  have hsum_idx :
      (∑ x' ∈ K'.1, posSign (F := F) K'.1 x' * A x' x *
          (if h : (K'.1.erase x').card = e then (extSubmatrix A ⟨K'.1.erase x', h⟩ J).det else 0)) =
      ∑ i : Fin (e + 1), (-1 : F) ^ (i : ℕ) * A (f' i) x *
        (A.submatrix (fun r : Fin e => f' (i.succAbove r)) (J.1.orderEmbOfFin J.2)).det := by
    have hsi := sum_image (s := univ) (g := f')
      (f := fun x' => posSign (F := F) K'.1 x' * A x' x *
          (if h : (K'.1.erase x').card = e then (extSubmatrix A ⟨K'.1.erase x', h⟩ J).det else 0))
      (fun _ _ _ _ h => f'.injective h)
    rw [hK'_img] at hsi; rw [hsi]
    refine sum_congr rfl fun i _ => ?_
    have hcard : (K'.1.erase (f' i)).card = e := by
      rw [card_erase_of_mem (orderEmbOfFin_mem K'.1 K'.2 i), K'.2]; omega
    rw [posSign, posIn_orderEmbOfFin K'.1 K'.2 i, dite_pos hcard]
    congr 2; unfold extSubmatrix; rw [← orderEmbOfFin_comp_succAbove K'.1 K'.2 i hcard]
  rw [hsum_idx]
  by_cases hx : x ∉ J.1
  · rw [dite_pos hx]
    let K : {S : Finset (Fin D) // S.card = e + 1} :=
      ⟨insert x J.1, by rw [card_insert_of_notMem hx, J.2]⟩
    let fK := K.1.orderEmbOfFin K.2
    obtain ⟨j, hj⟩ : x ∈ Set.range fK := by rw [range_orderEmbOfFin]; exact mem_insert_self x J.1
    have hK_erase : K.1.erase (fK j) = J.1 := by rw [hj]; exact erase_insert hx
    have hsucc : ∀ c : Fin e, fK (j.succAbove c) = J.1.orderEmbOfFin J.2 c := by
      intro c
      have h2 := congrFun (orderEmbOfFin_comp_succAbove K.1 K.2 j (by rw [hK_erase]; exact J.2)) c
      change fK (j.succAbove c) = ((K.1.erase (fK j)).orderEmbOfFin _) c at h2
      rw [h2]
      exact (by rintro S₁ _ h₁ h₂ rfl; rfl : ∀ (S₁ S₂ : Finset (Fin D)) (h₁ : S₁.card = e) (h₂ : S₂.card = e), S₁ = S₂ → S₁.orderEmbOfFin h₁ c = S₂.orderEmbOfFin h₂ c) _ _ _ _ hK_erase
    have hpos : posSign (F := F) K.1 x = (-1 : F) ^ (j : ℕ) := by
      unfold posSign; rw [← hj, posIn_orderEmbOfFin K.1 K.2 j]
    rw [hpos, Matrix.det_succ_column (extSubmatrix A K' K) j, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hsub : (extSubmatrix A K' K).submatrix i.succAbove j.succAbove =
        A.submatrix (fun r : Fin e => f' (i.succAbove r)) (J.1.orderEmbOfFin J.2) := by
      ext r c; dsimp only [extSubmatrix, Matrix.submatrix_apply]; change A (f' (i.succAbove r)) (fK (j.succAbove c)) = _; rw [hsucc c]
    have hentry : extSubmatrix A K' K i j = A (f' i) x := by change A (f' i) (fK j) = _; rw [hj]
    rw [hsub, hentry, pow_add]
    have hsq : (-1 : F) ^ (j : ℕ) * (-1 : F) ^ (j : ℕ) = 1 := neg_one_pow_mul_self _
    calc _ = ((-1 : F) ^ (j : ℕ) * (-1 : F) ^ (j : ℕ)) * (-1 : F) ^ (i : ℕ) * A (f' i) x *
          (A.submatrix (fun r => f' (i.succAbove r)) (J.1.orderEmbOfFin J.2)).det := by rw [hsq]; ring
      _ = _ := by ring
  · rw [dite_neg hx]
    push Not at hx
    let fJ := J.1.orderEmbOfFin J.2
    obtain ⟨j₀, hj₀⟩ : x ∈ Set.range fJ := by rw [range_orderEmbOfFin]; exact hx
    let M : Matrix (Fin (e + 1)) (Fin (e + 1)) F :=
      fun i c => Fin.cases (A (f' i) x) (fun c' => A (f' i) (fJ c')) c
    have hdet0 : M.det = 0 :=
      Matrix.det_zero_of_column_eq (i := 0) (j := j₀.succ) (Fin.succ_ne_zero j₀).symm fun i => by simp [M, hj₀]
    rw [Matrix.det_succ_column_zero] at hdet0; rw [← hdet0]
    exact sum_congr rfl fun i _ => by congr 1

/-- **Functoriality on wedge products**: `(Λ^{e+1} A)(v ∧ ω) = (A v) ∧ (Λ^e A)(ω)`. -/
theorem extMap_wedgeVec {e : ℕ} (A : Matrix (Fin D') (Fin D) F) (v : Fin D → F)
    (ω : ExtPower D e F) :
    extMap A (wedgeVec v ω) = wedgeVec (A.mulVec v) (extMap A ω) := by
  ext K'
  change (∑ K : {S : Finset (Fin D) // S.card = e + 1},
      (extSubmatrix A K' K).det * ∑ x ∈ K.1, posSign (F := F) K.1 x * v x * extEval ω (K.1.erase x)) =
    ∑ x' ∈ K'.1, posSign (F := F) K'.1 x' * A.mulVec v x' * extEval (extMap A ω) (K'.1.erase x')
  have hRHS :
      (∑ x' ∈ K'.1, posSign (F := F) K'.1 x' * A.mulVec v x' * extEval (extMap A ω) (K'.1.erase x')) =
      ∑ J : {S : Finset (Fin D) // S.card = e}, ∑ x : Fin D,
        v x * ω J *
          (∑ x' ∈ K'.1, posSign (F := F) K'.1 x' * A x' x *
            (if h : (K'.1.erase x').card = e then (extSubmatrix A ⟨K'.1.erase x', h⟩ J).det else 0)) := by
    have hstep : ∀ x' ∈ K'.1,
        posSign (F := F) K'.1 x' * A.mulVec v x' * extEval (extMap A ω) (K'.1.erase x') =
        ∑ J : {S : Finset (Fin D) // S.card = e}, ∑ x : Fin D,
          v x * ω J * (posSign (F := F) K'.1 x' * A x' x *
            (if h : (K'.1.erase x').card = e then (extSubmatrix A ⟨K'.1.erase x', h⟩ J).det else 0)) := by
      intro x' hx'
      have hcard : (K'.1.erase x').card = e := by rw [card_erase_of_mem hx', K'.2]; omega
      rw [extEval_eq _ _ hcard]; simp only [dite_pos hcard]
      simp only [extMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
      rw [mul_assoc, mul_sum]; simp_rw [sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [sum_congr rfl hstep, sum_comm]
    refine sum_congr rfl fun J _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [← mul_sum]
  rw [hRHS]; simp_rw [laplace_col_insert]
  have h1 :
      (∑ K : {S : Finset (Fin D) // S.card = e + 1},
          (extSubmatrix A K' K).det *
            ∑ x ∈ K.1, posSign (F := F) K.1 x * v x * extEval ω (K.1.erase x)) =
      ∑ K : {S : Finset (Fin D) // S.card = e + 1}, ∑ x : Fin D,
        if x ∈ K.1 then
          (extSubmatrix A K' K).det * (posSign (F := F) K.1 x * v x * extEval ω (K.1.erase x))
        else 0 := by
    refine sum_congr rfl fun K _ => ?_
    rw [mul_sum, ← sum_filter]
    exact sum_congr (by ext x; simp) fun _ _ => rfl
  rw [h1, sum_comm]; conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  have hR :
      (∑ J : {S : Finset (Fin D) // S.card = e},
        v x * ω J *
          if hx : x ∉ J.1 then
            posSign (F := F) (insert x J.1) x *
              (extSubmatrix A K' ⟨insert x J.1, by rw [card_insert_of_notMem hx, J.2]⟩).det
          else 0) =
      ∑ J ∈ univ.filter (fun J : {S : Finset (Fin D) // S.card = e} => x ∉ J.1),
        v x * ω J *
          (if hx : x ∉ J.1 then
            posSign (F := F) (insert x J.1) x *
              (extSubmatrix A K' ⟨insert x J.1, by rw [card_insert_of_notMem hx, J.2]⟩).det
          else 0) := by
    rw [sum_filter]
    exact sum_congr rfl fun J _ => by by_cases hx : x ∉ J.1 <;> simp [hx]
  rw [hR]
  refine sum_bij
    (fun K hK => ⟨K.1.erase x, by rw [card_erase_of_mem (mem_filter.mp hK).2, K.2]; omega⟩)
    (fun _ _ => by simp)
    (fun K₁ hK₁ K₂ hK₂ heq => Subtype.ext <| by
      have hs : K₁.1.erase x = K₂.1.erase x := congrArg Subtype.val heq
      rw [← insert_erase (mem_filter.mp hK₁).2, ← insert_erase (mem_filter.mp hK₂).2, hs])
    (fun J hJ => by
      have hxJ : x ∉ J.1 := (mem_filter.mp hJ).2
      exact ⟨⟨insert x J.1, by rw [card_insert_of_notMem hxJ, J.2]⟩, by simp,
        Subtype.ext (erase_insert hxJ)⟩)
    (fun K hK => by
      have hxK : x ∈ K.1 := (mem_filter.mp hK).2
      have hcard : (K.1.erase x).card = e := by rw [card_erase_of_mem hxK, K.2]; omega
      rw [extEval_eq ω (K.1.erase x) hcard,
        dite_pos (notMem_erase x K.1)]
      have hins : (⟨insert x (K.1.erase x), by rw [card_insert_of_notMem (notMem_erase x K.1), hcard]⟩ :
          {S : Finset (Fin D) // S.card = e + 1}) = K := Subtype.ext (insert_erase hxK)
      rw [hins, insert_erase hxK]; ring)

lemma extSupport_stdBasis_univ (e : ℕ) :
    extSupport (D := D) (F := F) (e := e) (stdBasis D F) univ = ⊤ := by
  rw [eq_top_iff]; intro ω _; rw [mem_extSupport_stdBasis_iff]; intro K hdisj
  have h0 : K.1 = ∅ := by simpa using disjoint_iff_inter_eq_empty.mp hdisj
  have := h0 ▸ K.2; simp at this

private lemma extPower_linearMap_eq_of_wedge {e : ℕ} {M : Type*} [AddCommGroup M] [Module F M]
    (f g : ExtPower D (e + 1) F →ₗ[F] M)
    (h : ∀ (i : Fin D) (η : ExtPower D e F), f (wedgeVec (stdBasis D F i) η) = g (wedgeVec (stdBasis D F i) η)) :
    f = g := by
  apply LinearMap.ext; intro ω
  have hle : extSupport (e := e) (stdBasis D F) univ ≤ LinearMap.eqLocus f g := by
    refine iSup₂_le fun i _ => ?_
    rintro _ ⟨η, rfl⟩; exact h i η
  exact hle (by rw [extSupport_stdBasis_univ]; trivial)

theorem extMap_one (e : ℕ) :
    extMap (D := D) (D' := D) (F := F) (e := e) (1 : Matrix (Fin D) (Fin D) F) = LinearMap.id := by
  induction e with
  | zero =>
    apply LinearMap.ext; intro ω; ext K'
    simp only [extMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    rw [sum_eq_single K'
      (fun K _ hne => absurd (Subtype.ext (by rw [card_eq_zero.mp K.2, card_eq_zero.mp K'.2])) hne)
      (fun h => absurd (mem_univ K') h)]
    simp [Matrix.det_isEmpty]
  | succ e ih =>
    refine extPower_linearMap_eq_of_wedge _ _ fun i η => ?_
    rw [extMap_wedgeVec, Matrix.one_mulVec, ih, LinearMap.id_apply, LinearMap.id_apply]

/-- **Cauchy–Binet functoriality**: `extMap (A * B) = (extMap A).comp (extMap B)`. -/
theorem extMap_mul {e : ℕ} (A : Matrix (Fin D'') (Fin D') F) (B : Matrix (Fin D') (Fin D) F) :
    extMap (e := e) (A * B) = (extMap A).comp (extMap B) := by
  induction e with
  | zero =>
    apply LinearMap.ext; intro ω; ext K''
    simp only [extMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.det_isEmpty, one_mul]
    symm
    refine sum_eq_single (⟨∅, rfl⟩ : {S : Finset (Fin D') // S.card = 0})
      (fun K _ hne => absurd (Subtype.ext (card_eq_zero.mp K.2)) hne)
      (fun h => absurd (mem_univ _) h)
  | succ e ih =>
    refine extPower_linearMap_eq_of_wedge _ _ fun i η => ?_
    simp only [LinearMap.comp_apply]
    rw [extMap_wedgeVec, extMap_wedgeVec, extMap_wedgeVec, Matrix.mulVec_mulVec]
    have hη : extMap (A * B) η = extMap A (extMap B η) := by simpa using congrArg (fun f => f η) ih
    rw [hη]

/-- Exterior equivalence induced by an invertible matrix `A` (`A * B = 1`, `B * A = 1`). -/
def extEquiv {e : ℕ} (A B : Matrix (Fin D) (Fin D) F) (hAB : A * B = 1) (hBA : B * A = 1) :
    ExtPower D e F ≃ₗ[F] ExtPower D e F :=
  LinearEquiv.ofLinearMap (extMap A) (extMap B)
    (by rw [← extMap_mul, hAB, extMap_one])
    (by rw [← extMap_mul, hBA, extMap_one])

lemma extSupport_map_extMap {X : Type*} {e : ℕ} (A : Matrix (Fin D') (Fin D) F)
    (w : X → (Fin D → F)) (I : Finset X) :
    (extSupport (e := e) w I).map (extMap A) ≤ extSupport (e := e) (fun i => A.mulVec (w i)) I := by
  unfold extSupport; rw [Submodule.map_iSup]
  refine iSup_le fun i => by
    rw [Submodule.map_iSup]
    refine iSup_le fun hi => le_trans ?_ (le_iSup₂ (f := fun i (_ : i ∈ I) =>
      LinearMap.range (wedgeVecLin (e := e) (A.mulVec (w i)))) i hi)
    rintro _ ⟨_, ⟨η, rfl⟩, rfl⟩
    exact ⟨extMap A η, (extMap_wedgeVec A (w i) η).symm⟩

/-- Cast-free iterated wedge product `v₁ ∧ ... ∧ v_μ ∧ ω : Λ^{m + μ}(F^D)`. -/
def wedgeList : ∀ (vs : List (Fin D → F)) {m : ℕ}, ExtPower D m F → ExtPower D (m + vs.length) F
  | [], _, ω => ω
  | v :: vs, _, ω => wedgeVec v (wedgeList vs ω)

lemma wedgeList_add (vs : List (Fin D → F)) {m : ℕ} (ω₁ ω₂ : ExtPower D m F) :
    wedgeList vs (ω₁ + ω₂) = wedgeList vs ω₁ + wedgeList vs ω₂ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change wedgeVecLin v (wedgeList vs (ω₁ + ω₂)) = wedgeVecLin v (wedgeList vs ω₁) + wedgeVecLin v (wedgeList vs ω₂)
    rw [ih, map_add]

lemma wedgeList_smul (vs : List (Fin D → F)) {m : ℕ} (r : F) (ω : ExtPower D m F) :
    wedgeList vs (r • ω) = r • wedgeList vs ω := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change wedgeVecLin v (wedgeList vs (r • ω)) = r • wedgeVecLin v (wedgeList vs ω)
    rw [ih, map_smul]

lemma extMap_wedgeList (A : Matrix (Fin D') (Fin D) F) (vs : List (Fin D → F)) {m : ℕ}
    (ω : ExtPower D m F) (K : Finset (Fin D')) :
    extEval (extMap A (wedgeList vs ω)) K = extEval (wedgeList (vs.map A.mulVec) (extMap A ω)) K := by
  induction vs generalizing K with
  | nil => rfl
  | cons v vs ih =>
    simp only [wedgeList]
    rw [extMap_wedgeVec]
    by_cases hK : K.card = m + vs.length + 1
    · have hK' : K.card = m + (vs.map A.mulVec).length + 1 := by simpa using hK
      rw [extEval_eq _ K hK, extEval_eq _ K hK']
      exact sum_congr rfl fun _ _ => by rw [ih]
    · have hK1 : K.card ≠ m + (v :: vs).length := by simp [List.length_cons]; exact hK
      have hK2 : K.card ≠ m + (List.map A.mulVec (v :: vs)).length := by simp [List.length_cons]; exact hK
      unfold extEval; rw [dite_neg hK1,
        dite_neg hK2]

/-- Wedge-ideal subspace `A_E^{(e)} = w_{x₁} ∧ ... ∧ w_{x_μ} ∧ Λ^{e - μ}(F^D) ⊆ Λ^e(F^D)`. -/
def extWedgeSubspace {X : Type*} [LinearOrder X] (w : X → (Fin D → F)) (E : Finset X) (e : ℕ) :
    Submodule F (ExtPower D e F) :=
  if h : E.card ≤ e then
    let vs : List (Fin D → F) := (E.sort (· ≤ ·)).map w
    have hlen : (e - E.card) + vs.length = e := by simp [vs, length_sort]; omega
    { carrier := {ω | ∃ η : ExtPower D (e - E.card) F,
        ∀ K : {S : Finset (Fin D) // S.card = e}, ω K = wedgeList vs η ⟨K.1, by rw [K.2, hlen]⟩}
      add_mem' := fun ⟨η₁, h₁⟩ ⟨η₂, h₂⟩ => ⟨η₁ + η₂, fun K => by simp only [Pi.add_apply, h₁ K, h₂ K, wedgeList_add]⟩
      zero_mem' := ⟨0, fun K => by
        have h0 : wedgeList vs (0 : ExtPower D (e - E.card) F) = 0 := by
          simpa using wedgeList_smul vs (0 : F) (0 : ExtPower D (e - E.card) F)
        simp [h0]⟩
      smul_mem' := fun r _ ⟨η, hη⟩ => ⟨r • η, fun K => by simp only [Pi.smul_apply, hη K, wedgeList_smul]⟩ }
  else ⊥

end ExteriorFunctoriality

/-! ### Part 4: Lemma 2.4 (Complementation), Support Repair (Lemma 2.5/3.3), and Lemma 2.6 -/

section Lemma24AndSupportRepair

variable {F : Type*} [Field F]

/-- Pigeonhole matching cancellation for `Disjoint S ·` when `|S| < a`. -/
lemma matchingDiff_disjoint_indicator_eq_zero {X : Type*} [DecidableEq X] {a : ℕ}
    (P : Fin a → X × X) (hP : IsPresentedMatching P) (S : Finset X) (hS : S.card < a) :
    matchingDiff P (fun R => if Disjoint S R then (1 : F) else 0) = 0 := by
  have hex : ∃ i₀ : Fin a, (P i₀).1 ∉ S ∧ (P i₀).2 ∉ S := by
    by_contra hall; push Not at hall
    have hpick : ∀ i : Fin a, ∃ x ∈ S, x = (P i).1 ∨ x = (P i).2 := fun i =>
      if h1 : (P i).1 ∈ S then ⟨(P i).1, h1, Or.inl rfl⟩ else ⟨(P i).2, hall i h1, Or.inr rfl⟩
    choose g hgS hgeq using hpick
    have hginj : Function.Injective g := fun i j hij => by
      rcases hgeq i with hi | hi <;> rcases hgeq j with hj | hj
      · exact congrArg Prod.fst (hP (a₁ := (i, false)) (a₂ := (j, false)) (by simpa [hi, hj] using hij))
      · exact congrArg Prod.fst (hP (a₁ := (i, false)) (a₂ := (j, true)) (by simpa [hi, hj] using hij))
      · exact congrArg Prod.fst (hP (a₁ := (i, true)) (a₂ := (j, false)) (by simpa [hi, hj] using hij))
      · exact congrArg Prod.fst (hP (a₁ := (i, true)) (a₂ := (j, true)) (by simpa [hi, hj] using hij))
    have hle : a ≤ S.card := calc a = (univ : Finset (Fin a)).card := by simp
      _ = (univ.image g).card := (card_image_of_injective _ hginj).symm
      _ ≤ S.card := card_le_card (fun _ hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hgS i)
    omega
  obtain ⟨i₀, hi1, hi2⟩ := hex
  let flip : (Fin a → Bool) → (Fin a → Bool) := fun ε => Function.update ε i₀ (!ε i₀)
  have hflip_invol : ∀ ε, flip (flip ε) = ε := fun ε => by ext i; by_cases h : i = i₀ <;> simp [flip, h]
  have hflip_disj : ∀ ε, Disjoint S (transversal P (flip ε)) ↔ Disjoint S (transversal P ε) := fun ε => by
    simp only [disjoint_left, transversal, mem_image, mem_univ, true_and, not_exists]
    constructor <;> intro h x hx i hxi <;> by_cases hi : i = i₀
    · subst i; cases hε : ε i₀ <;> simp [hε] at hxi; exact hi1 (hxi ▸ hx); exact hi2 (hxi ▸ hx)
    · exact h hx i (by simpa [flip, hi] using hxi)
    · subst i; cases hε : flip ε i₀ <;> simp [hε] at hxi; exact hi1 (hxi ▸ hx); exact hi2 (hxi ▸ hx)
    · exact h hx i (by simpa [flip, hi] using hxi)
  unfold matchingDiff
  rw [← sum_filter_add_sum_filter_not univ (fun ε : Fin a → Bool => ε i₀ = false)]
  have hbij :
      (∑ ε ∈ univ.filter (fun ε : Fin a → Bool => ¬ ε i₀ = false),
        matchingSign ε • (if Disjoint S (transversal P ε) then (1 : F) else 0)) =
      - ∑ ε ∈ univ.filter (fun ε : Fin a → Bool => ε i₀ = false),
        matchingSign ε • (if Disjoint S (transversal P ε) then (1 : F) else 0) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun ε _ => flip ε)
      (fun ε hε => by
        simp only [mem_filter, mem_univ, true_and] at hε ⊢
        cases h : ε i₀ <;> simp [flip, h] at hε ⊢)
      (fun ε₁ _ ε₂ _ h => by simpa [hflip_invol] using congrArg flip h)
      (fun ε hε => ⟨flip ε, by simp only [mem_filter, mem_univ, true_and] at hε ⊢; simp [flip, hε], hflip_invol ε⟩)
      (fun ε _ => by rw [← hflip_invol ε, matchingSign_update_not, neg_zsmul]; simp only [hflip_invol, hflip_disj])
  rw [hbij, add_neg_cancel]

/-- **Lemma 2.4 (Complementation Transfer to `L_r`)**. -/
theorem lemma_2_4_complement_matching {p r : ℕ} [CharP F p] (hp : Nat.Prime p)
    (a : Finset (Fin (2 * (p + r) - 3)) → F)
    (hsum : ∀ A : Finset (Fin (2 * (p + r) - 3)), A.card = p + r - 2 →
      (∑ B ∈ (univ : Finset (Fin (2 * (p + r) - 3))).powersetCard (p + r - 1),
        if A ⊆ B then a B else 0) = 0) :
    ∀ (D : Finset (Fin (2 * (p + r) - 3))), D.card = p - 1 →
      ∀ (P : Fin r → Fin (2 * (p + r) - 3) × Fin (2 * (p + r) - 3)),
        IsPresentedMatching P → Disjoint (matchingSupport P) D →
        matchingDiff P (fun R => a (D ∪ R)) = 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  let N := 2 * (p + r) - 3
  let aTilde : SubsetSpace N (p + r - 2) F := fun C => a (univ \ C.1)
  have hup0 : upLin N (p + r - 1) F aTilde = 0 := by
    ext B'
    have hj_ne0 : p + r - 1 ≠ 0 := by omega
    simp only [upLin, ite_neg hj_ne0, incLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    let A := univ \ B'.1
    have hA_card : A.card = p + r - 2 := by
      have := B'.2; simp only [A, card_sdiff, inter_univ, card_univ, Fintype.card_fin, N]; omega
    rw [← hsum A hA_card, ← sum_filter]
    refine sum_bij (fun C _ => univ \ C)
      (fun C hC => by
        obtain ⟨hCB, hCc⟩ := mem_powersetCard.mp hC
        rw [mem_filter, mem_powersetCard]
        exact ⟨⟨subset_univ _, by simp only [card_sdiff, inter_univ, card_univ, Fintype.card_fin, N]; omega⟩,
          fun x hx => by simp only [A, mem_sdiff, mem_univ, true_and] at hx ⊢; exact fun hxC => hx (hCB hxC)⟩)
      (fun C₁ _ C₂ _ h => by
        ext x; have := Finset.ext_iff.mp h x
        simpa only [mem_sdiff, mem_univ, true_and, not_iff_not] using this)
      (fun B hB => by
        rw [mem_filter, mem_powersetCard] at hB
        obtain ⟨⟨_, hBc⟩, hAB⟩ := hB
        refine ⟨univ \ B, mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩, by ext x; simp⟩
        · simp only [mem_sdiff, mem_univ, true_and] at hx
          by_contra hxB'; exact hx (hAB (by simp [A, hxB']))
        · simp only [card_sdiff, inter_univ, card_univ, Fintype.card_fin, N]; omega)
      (fun C hC => by rw [dite_pos (mem_powersetCard.mp hC).2])
  have hker := ker_upLin_eq_range_incLin (F := F) hp (N := N) (j := p + r - 1)
    (by omega) (by simp only [N]; omega) aTilde hup0
  intro D hD P hP hdisj
  by_cases hr : r = 0
  · subst hr
    have hD0 : a D = 0 := by
      have hcc : (univ \ D).card = p + 0 - 2 := by
        simp only [card_sdiff, inter_univ, card_univ, Fintype.card_fin, N]; omega
      simpa [aTilde, show univ \ (univ \ D) = D by ext x; simp] using
        congrFun (hker.1 (by omega)) ⟨univ \ D, hcc⟩
    exact sum_eq_zero fun ε _ => by
      dsimp only; rw [show transversal P ε = ∅ by simp [transversal], union_empty, hD0, smul_zero]
  · obtain ⟨g, hg⟩ := hker.2 (by omega)
    have hexpand : ∀ ε : Fin r → Bool,
        a (D ∪ transversal P ε) =
          ∑ S ∈ (univ \ D).powersetCard (r - 1),
            (if hS : S.card = r - 1 then g ⟨S, by omega⟩ else 0) *
              (if Disjoint S (transversal P ε) then (1 : F) else 0) := by
      intro ε
      have hR_disj : Disjoint (transversal P ε) D :=
        disjoint_of_subset_left (transversal_subset_support P ε) hdisj
      have hDR_c : (D ∪ transversal P ε).card = p + r - 1 := by
        rw [card_union_of_disjoint hR_disj.symm, hD, transversal_card hP ε]; omega
      have hcc : (univ \ (D ∪ transversal P ε)).card = p + r - 2 := by
        simp only [card_sdiff, inter_univ, card_univ, Fintype.card_fin, N]; omega
      have ha_eq : a (D ∪ transversal P ε) = aTilde ⟨univ \ (D ∪ transversal P ε), hcc⟩ := by
        simp [aTilde, show univ \ (univ \ (D ∪ transversal P ε)) = D ∪ transversal P ε by ext x; simp]
      rw [ha_eq, hg]; simp only [incLin, LinearMap.coe_mk, AddHom.coe_mk]
      have hflt : (univ \ (D ∪ transversal P ε)).powersetCard (p + r - 1 - p) =
          ((univ \ D).powersetCard (r - 1)).filter (fun S => Disjoint S (transversal P ε)) := by
        rw [show p + r - 1 - p = r - 1 by omega]
        ext S
        simp only [mem_powersetCard, mem_filter, subset_iff, mem_sdiff, mem_univ,
          true_and, mem_union, not_or, disjoint_left]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun x hx => (h1 hx).1, h2⟩, fun x hx => (h1 hx).2⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun x hx => ⟨h1 hx, h3 hx⟩, h2⟩⟩
      rw [hflt, sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases hd : Disjoint S (transversal P ε)
      · simp only [hd, ↓reduceIte, mul_one]
        by_cases hS : S.card = r - 1
        · rw [dite_pos (show S.card = p + r - 1 - p by omega),
            dite_pos hS]
        · rw [dite_neg (show S.card ≠ p + r - 1 - p by omega),
            dite_neg hS]
      · simp [hd]
    unfold matchingDiff; simp_rw [hexpand, smul_sum]; rw [sum_comm]
    refine sum_eq_zero fun S hS => ?_
    have hlt : S.card < r := by have := (mem_powersetCard.mp hS).2; omega
    have hpull :
        (∑ ε : Fin r → Bool,
          matchingSign ε • ((if hS' : S.card = r - 1 then g ⟨S, by omega⟩ else 0) *
            (if Disjoint S (transversal P ε) then (1 : F) else 0))) =
        (if hS' : S.card = r - 1 then g ⟨S, by omega⟩ else 0) *
          matchingDiff P (fun R => if Disjoint S R then (1 : F) else 0) := by
      unfold matchingDiff; rw [mul_sum]
      exact sum_congr rfl fun _ _ => by simp only [zsmul_eq_mul]; ring
    rw [hpull, matchingDiff_disjoint_indicator_eq_zero P hP S hlt, mul_zero]

/-- **Split bijection `permSplit K`**: sends `0 .. D - |K| - 1` onto `univ \ K` and
    `D - |K| .. D - 1` onto `K`. -/
noncomputable def permSplit {D : ℕ} (K : Finset (Fin D)) : Fin D ≃ Fin D :=
  let Z := univ \ K
  have hZ : Z.card = D - K.card := by simp [Z, card_sdiff]
  have hK_le : K.card ≤ D := by simpa using K.card_le_univ
  let fZ : Fin (D - K.card) ↪o Fin D := Z.orderEmbOfFin hZ
  let fK : Fin K.card ↪o Fin D := K.orderEmbOfFin rfl
  let fn : Fin D → Fin D := fun i =>
    if h : i.1 < D - K.card then fZ ⟨i.1, h⟩
    else fK ⟨i.1 - (D - K.card), by have := i.2; omega⟩
  have hfn_inj : Function.Injective fn := fun i j hij => by
    dsimp only [fn] at hij
    by_cases hi : i.1 < D - K.card <;> by_cases hj : j.1 < D - K.card
    · simp [hi, hj] at hij; exact Fin.ext hij
    · rw [dite_pos hi, dite_neg hj] at hij; exact absurd (orderEmbOfFin_mem K rfl _) (mem_sdiff.mp (hij ▸ orderEmbOfFin_mem Z hZ _)).2
    · rw [dite_neg hi, dite_pos hj] at hij; exact absurd (orderEmbOfFin_mem K rfl _) (mem_sdiff.mp (hij.symm ▸ orderEmbOfFin_mem Z hZ _)).2
    · simp [hi, hj] at hij; exact Fin.ext (by omega)
  Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)

lemma permSplit_lt_iff_notMem {D : ℕ} (K : Finset (Fin D)) (i : Fin D) :
    i.1 < D - K.card ↔ permSplit K i ∉ K := by
  let Z := univ \ K
  have hZ : Z.card = D - K.card := by simp [Z, card_sdiff]
  have hK_le : K.card ≤ D := by simpa using K.card_le_univ
  by_cases hlt : i.1 < D - K.card
  · simp only [hlt, true_iff]
    have hval : permSplit K i = Z.orderEmbOfFin hZ ⟨i.1, hlt⟩ := by
      unfold permSplit; simp [Equiv.ofBijective_apply, hlt, Z]
    rw [hval]; exact (mem_sdiff.mp (orderEmbOfFin_mem Z hZ _)).2
  · simp only [hlt, false_iff, not_not]
    have hval : permSplit K i = K.orderEmbOfFin rfl ⟨i.1 - (D - K.card), by have := i.2; omega⟩ := by
      unfold permSplit; simp [Equiv.ofBijective_apply, hlt, Z]
    rw [hval]; exact orderEmbOfFin_mem K rfl _

/-! #### Shared private helpers for pullback/extension along `Z.orderEmbOfFin` -/

private lemma preimage_orderEmb_image {D N' : ℕ} {Z : Finset (Fin D)} (hZ : Z.card = N')
    {I : Finset (Fin D)} (hIZ : I ⊆ Z) :
    (univ.filter (fun i : Fin N' => Z.orderEmbOfFin hZ i ∈ I)).image (Z.orderEmbOfFin hZ) = I := by
  ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
  refine ⟨by rintro ⟨_, hi, rfl⟩; exact hi, fun hx => ?_⟩
  obtain ⟨i, rfl⟩ : x ∈ Set.range (Z.orderEmbOfFin hZ) := by rw [range_orderEmbOfFin]; exact hIZ hx
  exact ⟨i, hx, rfl⟩

private lemma incLin_pullback_orderEmb {D N' a b : ℕ} {Z : Finset (Fin D)} (hZ : Z.card = N')
    (c : Finset (Fin D) → F) (B : {S : Finset (Fin N') // S.card = a}) :
    incLin N' a b F (fun A => c (A.1.image (Z.orderEmbOfFin hZ))) B =
      incOp b c (B.1.image (Z.orderEmbOfFin hZ)) := by
  let fZ := Z.orderEmbOfFin hZ
  simp only [incLin, LinearMap.coe_mk, AddHom.coe_mk, incOp]
  refine sum_bij (fun A _ => A.image fZ)
    (fun A hA => by
      obtain ⟨hAB, hAc⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr
        ⟨image_subset_image hAB, by rw [card_image_of_injective _ fZ.injective, hAc]⟩)
    (fun _ _ _ _ h => image_injective fZ.injective h)
    (fun A' hA' => by
      obtain ⟨hA'B, hA'c⟩ := mem_powersetCard.mp hA'
      have himg : (B.1.filter (fun i => fZ i ∈ A')).image fZ = A' := by
        ext x; simp only [mem_image, mem_filter]
        exact ⟨by rintro ⟨_, ⟨_, hi⟩, rfl⟩; exact hi,
          fun hx => by obtain ⟨i, hiB, rfl⟩ := mem_image.mp (hA'B hx); exact ⟨i, ⟨hiB, hx⟩, rfl⟩⟩
      refine ⟨B.1.filter (fun i => fZ i ∈ A'), mem_powersetCard.mpr ⟨filter_subset _ _, ?_⟩, himg⟩
      rw [← card_image_of_injective _ fZ.injective, himg, hA'c])
    (fun A hA => by rw [dite_pos (mem_powersetCard.mp hA).2])

private noncomputable def extendByOrderEmb {D N' b : ℕ} (K : Finset (Fin D))
    (hZ : (univ \ K).card = N') (g : SubsetSpace N' b F) (S : Finset (Fin D)) : F :=
  if hSZ : Disjoint K S then
    if hSc : S.card = b then
      g ⟨univ.filter (fun i => (univ \ K).orderEmbOfFin hZ i ∈ S), by
        have hsub : S ⊆ univ \ K := fun x hx =>
          mem_sdiff.mpr ⟨mem_univ x, disjoint_right.mp hSZ hx⟩
        rw [← card_image_of_injective _ ((univ \ K).orderEmbOfFin hZ).injective,
          preimage_orderEmb_image hZ hsub, hSc]⟩
    else 0
  else 0

private lemma incOp_extendByOrderEmb {D N' a b : ℕ} (K : Finset (Fin D))
    (hZ : (univ \ K).card = N') (g : SubsetSpace N' b F)
    (I : Finset (Fin D)) (hI : I.card = a) (hdisj : Disjoint K I) :
    incOp b (extendByOrderEmb K hZ g) I =
      incLin N' a b F g ⟨univ.filter (fun i => (univ \ K).orderEmbOfFin hZ i ∈ I), by
        have hIZ : I ⊆ univ \ K := fun x hx =>
          mem_sdiff.mpr ⟨mem_univ x, disjoint_right.mp hdisj hx⟩
        rw [← card_image_of_injective _ ((univ \ K).orderEmbOfFin hZ).injective,
          preimage_orderEmb_image hZ hIZ, hI]⟩ := by
  let fZ := (univ \ K).orderEmbOfFin hZ
  have hIZ : I ⊆ univ \ K := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ x, disjoint_right.mp hdisj hx⟩
  let A : {S : Finset (Fin N') // S.card = a} :=
    ⟨univ.filter (fun i => fZ i ∈ I), by
      rw [← card_image_of_injective _ fZ.injective, preimage_orderEmb_image hZ hIZ, hI]⟩
  have hA_img : A.1.image fZ = I := preimage_orderEmb_image hZ hIZ
  have hpull := incLin_pullback_orderEmb (b := b) hZ (extendByOrderEmb K hZ g) A
  rw [hA_img] at hpull
  rw [← hpull]
  simp only [incLin, LinearMap.coe_mk, AddHom.coe_mk]
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨hBA, hBc⟩ := mem_powersetCard.mp hB
  rw [dite_pos hBc, dite_pos hBc]
  have hBdisj : Disjoint K (B.image fZ) :=
    disjoint_of_subset_right ((image_subset_image hBA).trans (by rw [hA_img])) hdisj
  have hBimg_c : (B.image fZ).card = b := by rw [card_image_of_injective _ fZ.injective, hBc]
  dsimp only [extendByOrderEmb]
  rw [dite_pos hBdisj, dite_pos hBimg_c]
  congr 1; exact Subtype.ext (by ext i; simp)

/-- **Support Repair for `upOp` on the standard basis (Lemma 2.5(1) / Lemma 3.3(1) base case)**. -/
theorem support_repair_upOp_stdBasis {D e a p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hD : 2 * a + e + 2 ≤ D)
    (c : Finset (Fin D) → ExtPower D (e + 1) F)
    (hc : ∀ J : Finset (Fin D), J.card = a + 1 →
      upOp (a + 1) c J ∈ extSupport (stdBasis D F) J) :
    (a + 1 < p → ∀ I : Finset (Fin D), I.card = a → c I ∈ extSupport (stdBasis D F) I) ∧
    (p ≤ a + 1 → ∃ q : Finset (Fin D) → ExtPower D (e + 1) F,
      ∀ I : Finset (Fin D), I.card = a →
        c I - incOp (a + 1 - p) q I ∈ extSupport (stdBasis D F) I) := by
  have hcoord : ∀ K : {S : Finset (Fin D) // S.card = e + 1},
      (a + 1 < p → ∀ I : Finset (Fin D), I.card = a → Disjoint K.1 I → c I K = 0) ∧
      (p ≤ a + 1 → ∃ uK : Finset (Fin D) → F,
        ∀ I : Finset (Fin D), I.card = a → Disjoint K.1 I → c I K = incOp (a + 1 - p) uK I) := by
    intro K
    have hZ : (univ \ K.1).card = D - (e + 1) := by simp [card_sdiff, K.2]
    let fZ := (univ \ K.1).orderEmbOfFin hZ
    let fK : SubsetSpace (D - (e + 1)) a F := fun A => c (A.1.image fZ) K
    have hupK : upLin (D - (e + 1)) (a + 1) F fK = 0 := by
      ext B
      simp only [upLin, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Pi.zero_apply]
      change incLin (D - (e + 1)) (a + 1) a F (fun A => c (A.1.image fZ) K) B = 0
      rw [incLin_pullback_orderEmb (b := a) hZ (fun S => c S K) B]
      have hBJ_disj : Disjoint K.1 (B.1.image fZ) := disjoint_right.mpr fun _ hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (mem_sdiff.mp (orderEmbOfFin_mem _ hZ i)).2
      have h0 := (mem_extSupport_stdBasis_iff (B.1.image fZ) _).mp
        (hc _ (by rw [card_image_of_injective _ fZ.injective, B.2])) K hBJ_disj
      simpa [upOp, incOp, Finset.sum_apply] using h0
    have hker := ker_upLin_eq_range_incLin (F := F) hp (N := D - (e + 1)) (j := a + 1)
      (by omega) (by omega) fK hupK
    refine ⟨fun hlt I hI hdisj => ?_, fun hge => ?_⟩
    · have hIZ : I ⊆ univ \ K.1 := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, disjoint_right.mp hdisj hx⟩
      have himg := preimage_orderEmb_image hZ hIZ
      have h0 : c ((univ.filter (fun i => fZ i ∈ I)).image fZ) K = 0 :=
        congrFun (hker.1 hlt) ⟨univ.filter (fun i => fZ i ∈ I), by
          rw [← card_image_of_injective _ fZ.injective, himg, hI]⟩
      rwa [himg] at h0
    · obtain ⟨gK, hgK⟩ := hker.2 hge
      refine ⟨extendByOrderEmb K.1 hZ gK, fun I hI hdisj => ?_⟩
      have hIZ : I ⊆ univ \ K.1 := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, disjoint_right.mp hdisj hx⟩
      have himg := preimage_orderEmb_image hZ hIZ
      rw [incOp_extendByOrderEmb K.1 hZ gK I hI hdisj]
      have h1 : c ((univ.filter (fun i => fZ i ∈ I)).image fZ) K =
          incLin (D - (e + 1)) a (a + 1 - p) F gK ⟨univ.filter (fun i => fZ i ∈ I), by
            rw [← card_image_of_injective _ fZ.injective, himg, hI]⟩ :=
        congrFun hgK ⟨univ.filter (fun i => fZ i ∈ I), by
          rw [← card_image_of_injective _ fZ.injective, himg, hI]⟩
      conv_lhs at h1 => rw [himg]
      exact h1
  refine ⟨fun hlt I hI => (mem_extSupport_stdBasis_iff I _).mpr fun K hd => (hcoord K).1 hlt I hI hd, fun hge => ?_⟩
  choose uK huK using fun K => (hcoord K).2 hge
  exact ⟨fun S K => uK K S, fun I hI => (mem_extSupport_stdBasis_iff I _).mpr fun K hd => by
    simp only [Pi.sub_apply, incOp, Finset.sum_apply]; rw [huK K I hI hd]; simp [incOp]⟩

/-- **Support Repair for `incOp` on the standard basis (Lemma 2.5(2) / Lemma 3.3(2) base case)**. -/
theorem support_repair_incOp_stdBasis {D e a p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (hD : 2 * a + p + e ≤ D)
    (c : Finset (Fin D) → ExtPower D (e + 1) F)
    (hc : ∀ J : Finset (Fin D), J.card = a + p - 1 →
      incOp a c J ∈ extSupport (stdBasis D F) J) :
    ∃ q : Finset (Fin D) → ExtPower D (e + 1) F,
      ∀ I : Finset (Fin D), I.card = a →
        c I - upOp a q I ∈ extSupport (stdBasis D F) I := by
  have hp1 : 1 ≤ p := hp.one_le
  have hcoord : ∀ K : {S : Finset (Fin D) // S.card = e + 1},
      ∃ uK : Finset (Fin D) → F,
        ∀ I : Finset (Fin D), I.card = a → Disjoint K.1 I → c I K = upOp a uK I := by
    intro K
    have hZ : (univ \ K.1).card = D - (e + 1) := by simp [card_sdiff, K.2]
    let fZ := (univ \ K.1).orderEmbOfFin hZ
    let fK : SubsetSpace (D - (e + 1)) a F := fun A => c (A.1.image fZ) K
    have hincK : incLin (D - (e + 1)) (a + p - 1) a F fK = 0 := by
      ext B; rw [Pi.zero_apply, incLin_pullback_orderEmb hZ (fun S => c S K) B]
      have hBJ_disj : Disjoint K.1 (B.1.image fZ) := disjoint_right.mpr fun _ hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (mem_sdiff.mp (orderEmbOfFin_mem _ hZ i)).2
      have h0 := (mem_extSupport_stdBasis_iff (B.1.image fZ) _).mp
        (hc _ (by rw [card_image_of_injective _ fZ.injective, B.2])) K hBJ_disj
      simpa [incOp, Finset.sum_apply] using h0
    obtain ⟨gK, hgK⟩ := ker_incLin_char_eq_range_upLin (F := F) hp (N := D - (e + 1)) (a := a)
      (by omega) fK hincK
    by_cases ha0 : a = 0
    · subst ha0
      refine ⟨fun _ => 0, fun I hI _ => ?_⟩
      have hI0 := card_eq_zero.mp hI; subst hI0
      simpa [fK, upLin, upOp] using congrFun hgK ⟨∅, rfl⟩
    · refine ⟨extendByOrderEmb K.1 hZ gK, fun I hI hdisj => ?_⟩
      have hIZ : I ⊆ univ \ K.1 := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, disjoint_right.mp hdisj hx⟩
      have himg := preimage_orderEmb_image hZ hIZ
      simp only [upOp, ite_neg ha0]
      rw [incOp_extendByOrderEmb K.1 hZ gK I hI hdisj]
      have h1 : c ((univ.filter (fun i => fZ i ∈ I)).image fZ) K =
          upLin (D - (e + 1)) a F gK ⟨univ.filter (fun i => fZ i ∈ I), by
            rw [← card_image_of_injective _ fZ.injective, himg, hI]⟩ :=
        congrFun hgK ⟨univ.filter (fun i => fZ i ∈ I), by
          rw [← card_image_of_injective _ fZ.injective, himg, hI]⟩
      conv_lhs at h1 => rw [himg]
      simp only [upLin, ite_neg ha0] at h1; exact h1
  choose uK huK using hcoord
  refine ⟨fun S K => uK K S, fun I hI => (mem_extSupport_stdBasis_iff I _).mpr fun K hd => ?_⟩
  simp only [Pi.sub_apply]
  by_cases ha0 : a = 0
  · subst ha0; have h0 := huK K I hI hd; simp [upOp] at h0 ⊢; exact h0
  · simp only [upOp, ite_neg ha0, incOp, Finset.sum_apply]
    have h0 := huK K I hI hd; simp only [upOp, ite_neg ha0, incOp] at h0; rw [h0]; simp

private lemma image_equiv_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (S : Finset α) : (S.image e).image e.symm = S := by
  ext x; simp only [mem_image]
  exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy, fun hx => ⟨e x, ⟨x, hx, rfl⟩, by simp⟩⟩

private lemma inMatchingKernel_pullback_equiv {D t : ℕ} (σ : Fin D ≃ Fin D)
    {H : Type*} [AddCommGroup H] {f : Finset (Fin D) → H} (hf : InMatchingKernel t f) :
    InMatchingKernel t (fun S => f (S.image σ)) := fun P hP => by
  let P' : Fin t → Fin D × Fin D := fun i => (σ (P i).1, σ (P i).2)
  have hP' : IsPresentedMatching P' := fun {a b} hab => hP <| σ.injective <| by
    cases ha : a.2 <;> cases hb : b.2 <;> simp [P', ha, hb] at hab ⊢ <;> exact hab
  rw [← hf P' hP']
  refine sum_congr rfl fun ε _ => congrArg (matchingSign ε • f ·) ?_
  ext x; simp only [transversal, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by cases hε : ε i <;> simp [P']⟩,
    by rintro ⟨i, rfl⟩; exact ⟨if ε i then (P i).2 else (P i).1, ⟨i, rfl⟩, by cases hε : ε i <;> simp [P']⟩⟩

/-- **Lemma 2.6 on the standard basis (Supported Lower-Inclusion Decomposition)**. -/
theorem supported_lower_decomp_stdBasis {D e t : ℕ}
    (hD : 2 * t + e ≤ D)
    (f : Finset (Fin D) → ExtPower D (e + 1) F)
    (hf_supp : ∀ A : Finset (Fin D), A.card = t → f A ∈ extSupport (stdBasis D F) A)
    (hf_ker : InMatchingKernel t f) :
    ∃ g : Fin t → (Finset (Fin D) → ExtPower D (e + 1) F),
      (∀ (j : Fin t) (B : Finset (Fin D)), B.card = j.1 → g j B ∈ extSupport (stdBasis D F) B) ∧
      (∀ A : Finset (Fin D), A.card = t → f A = ∑ j : Fin t, incOp j.1 (g j) A) := by
  have h2t : 2 * t ≤ D := by omega
  have htD : t ≤ D := by omega
  have hcoord : ∀ K : {S : Finset (Fin D) // S.card = e + 1},
      ∃ gK : Fin t → (Finset (Fin D) → F),
        (∀ (j : Fin t) (B : Finset (Fin D)), B.card = j.1 → Disjoint K.1 B → gK j B = 0) ∧
        (∀ A : Finset (Fin D), A.card = t → f A K = ∑ j : Fin t, incOp j.1 (gK j) A) := by
    intro K
    let σ : Fin D ≃ Fin D := permSplit K.1
    let fK : SubsetSpace D t F := fun A => f (A.1.image σ) K
    have hfK_ker : InMatchingKernel t (extendZero fK) := fun P hP => by
      have h0 : matchingDiff P (fun S => f (S.image σ)) K = 0 := by
        rw [inMatchingKernel_pullback_equiv σ hf_ker P hP]; rfl
      rw [← h0]; unfold matchingDiff; rw [Finset.sum_apply]
      exact sum_congr rfl fun ε _ => by
        dsimp only [extendZero]; rw [dite_pos (transversal_card hP ε)]; rfl
    let B := ballotBasis D t htD F
    have htop0 : ∀ I : BallotIdx D t, I.1.card = t → B.repr fK I = 0 :=
      (inMatchingKernel_iff_ballot_top_zero h2t fK).mp hfK_ker
    have hfK_exp : fK = ∑ I : BallotIdx D t, B.repr fK I • ballotVec I := by
      simpa [B, ballotBasis] using (B.sum_repr fK).symm
    let N' := D - (e + 1)
    have hN'_le : N' ≤ D := Nat.sub_le D (e + 1)
    have hlow0 : ∀ I : BallotIdx D t, (∀ x ∈ I.1, x.1 < N') → B.repr fK I = 0 := by
      by_cases ht0 : t = 0
      · intro I _; exact htop0 I (by have := I.2.2; omega)
      · have htN' : t ≤ N' := by omega
        let subSet := univ.filter (fun I : BallotIdx D t => I.1.card < t ∧ ∀ x ∈ I.1, x.1 < N')
        let emb : {I : BallotIdx D t // I ∈ subSet} → BallotIdx N' t := fun I =>
          let I' : Finset (Fin N') := univ.filter (fun y : Fin N' => Fin.castLE hN'_le y ∈ I.1.1)
          have hI'_img : I'.image (Fin.castLE hN'_le) = I.1.1 := by
            ext x; simp only [I', mem_image, mem_filter, mem_univ, true_and]
            exact ⟨by rintro ⟨_, hy, rfl⟩; exact hy, fun hx => ⟨⟨x.1, (mem_filter.mp I.2).2.2 x hx⟩, hx, rfl⟩⟩
          ⟨I', fun m => by
            have hflt : (I'.filter (fun y : Fin N' => y.1 < m)).image (Fin.castLE hN'_le) =
                I.1.1.filter (fun x : Fin D => x.1 < m) := by
              ext x; simp only [mem_image, mem_filter]
              refine ⟨by rintro ⟨y, ⟨hy, hym⟩, rfl⟩; exact ⟨hI'_img ▸ mem_image_of_mem _ hy, hym⟩,
                fun ⟨hx, hxm⟩ => ⟨⟨x.1, (mem_filter.mp I.2).2.2 x hx⟩, ⟨by simpa [I'] using hx, hxm⟩, rfl⟩⟩
            rw [← card_image_of_injective _ (Fin.castLE_injective hN'_le), hflt]
            exact I.1.2.1 m,
          by have := (mem_filter.mp I.2).2.1
             rw [← card_image_of_injective _ (Fin.castLE_injective hN'_le), hI'_img]; omega⟩
        have hemb_inj : Function.Injective emb := fun I₁ I₂ h => by
          apply Subtype.ext; apply Subtype.ext; ext x
          by_cases hxlt : x.1 < N'
          · simpa [emb] using Finset.ext_iff.mp (congrArg Subtype.val h) ⟨x.1, hxlt⟩
          · exact ⟨fun hx => absurd ((mem_filter.mp I₁.2).2.2 x hx) hxlt,
              fun hx => absurd ((mem_filter.mp I₂.2).2.2 x hx) hxlt⟩
        have hsum0 : (∑ I ∈ subSet.attach, B.repr fK I.1 • ballotVec (F := F) (a := t) (emb I)) = 0 := by
          ext A'; simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
          let A : Finset (Fin D) := A'.1.image (Fin.castLE hN'_le)
          have hA_card : A.card = t := by rw [card_image_of_injective _ (Fin.castLE_injective hN'_le), A'.2]
          have hA_disj : Disjoint K.1 (A.image σ) := disjoint_right.mpr fun _ hz => by
            obtain ⟨x, hxA, rfl⟩ := mem_image.mp hz
            obtain ⟨y, _, rfl⟩ := mem_image.mp hxA
            exact (permSplit_lt_iff_notMem K.1 _).mp (by simpa [K.2, N'] using y.2)
          have hfA0 : fK ⟨A, hA_card⟩ = 0 :=
            (mem_extSupport_stdBasis_iff _ _).mp (hf_supp (A.image σ)
              (by rw [card_image_of_injective _ σ.injective, hA_card])) K hA_disj
          have hexpA := congrFun hfK_exp ⟨A, hA_card⟩
          rw [hfA0] at hexpA; simp only [Finset.sum_apply, Pi.smul_apply] at hexpA; rw [hexpA]; symm
          calc (∑ I : BallotIdx D t, B.repr fK I • ballotVec I ⟨A, hA_card⟩)
              = ∑ I ∈ subSet, B.repr fK I • ballotVec I ⟨A, hA_card⟩ := by
                symm; refine sum_subset (subset_univ _) fun I _ hnot => ?_
                simp only [subSet, mem_filter, mem_univ, true_and, not_and] at hnot
                by_cases hlt : I.1.card < t
                · have hna := hnot hlt; push Not at hna; obtain ⟨x, hxI, hxge⟩ := hna
                  have hns : ¬ I.1 ⊆ A := fun hs => by
                    obtain ⟨y, _, hyx⟩ := mem_image.mp (hs hxI)
                    have : x.1 = y.1 := congrArg Fin.val hyx.symm; omega
                  simp [ballotVec, hns]
                · rw [htop0 I (by have := I.2.2; omega), zero_smul]
            _ = ∑ I ∈ subSet.attach, B.repr fK I.1 • ballotVec (F := F) (a := t) (emb I) A' := by
                rw [← sum_attach subSet (fun I => B.repr fK I • ballotVec I ⟨A, hA_card⟩)]
                refine sum_congr rfl fun I _ => congrArg (B.repr fK I.1 • ·) ?_
                have hiff : I.1.1 ⊆ A ↔ (emb I).1 ⊆ A'.1 :=
                  ⟨fun hs y hy => by
                    obtain ⟨y', hy'A, heq⟩ := mem_image.mp (hs (mem_filter.mp hy).2)
                    exact (Fin.castLE_injective hN'_le heq) ▸ hy'A,
                   fun hs x hx => mem_image.mpr ⟨⟨x.1, (mem_filter.mp I.2).2.2 x hx⟩,
                    hs (by simp [emb, hx]), rfl⟩⟩
                simp only [ballotVec, hiff]
        have hli := (ballotVec_linearIndependent htN' F).comp emb hemb_inj
        intro I hIlt
        by_cases hcard : I.1.card < t
        · exact (Fintype.linearIndependent_iff.mp hli (fun J : {I // I ∈ subSet} => B.repr fK J.1)
            (by simpa using hsum0)) ⟨I, mem_filter.mpr ⟨mem_univ _, hcard, hIlt⟩⟩
        · exact htop0 I (by have := I.2.2; omega)
    classical
    let gK : Fin t → (Finset (Fin D) → F) := fun j S =>
      let I0 := S.image σ.symm
      if hI : IsBallot I0 ∧ I0.card ≤ min t (D - t) then
        if I0.card = j.1 then B.repr fK ⟨I0, hI⟩ else 0
      else 0
    refine ⟨gK, fun j S _ hdisj => ?_, fun A hA => ?_⟩
    · dsimp only [gK]; split_ifs with hI _
      · apply hlow0 ⟨S.image σ.symm, hI⟩
        intro x hx; obtain ⟨z, hzS, rfl⟩ := mem_image.mp hx
        simpa [K.2, N'] using (permSplit_lt_iff_notMem K.1 (σ.symm z)).mpr
          (by simpa [σ] using disjoint_right.mp hdisj hzS)
      · rfl
      · rfl
    · let A0 := A.image σ.symm
      have hA0_img : A0.image σ = A := image_equiv_symm σ.symm A
      have hA0_card : A0.card = t := by rw [card_image_of_injective _ σ.symm.injective, hA]
      have hexp := congrFun hfK_exp ⟨A0, hA0_card⟩
      change f (A0.image σ) K = _ at hexp; rw [hA0_img] at hexp; rw [hexp]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incOp]
      -- Direct bijection between surviving `I : BallotIdx D t` (`|I| < t`, `I ⊆ A0`) and `(j, S)` (`S ∈ A.powersetCard j`)!
      have hL : (∑ I : BallotIdx D t, B.repr fK I * ballotVec I ⟨A0, hA0_card⟩) =
          ∑ I ∈ univ.filter (fun I : BallotIdx D t => I.1.card < t ∧ I.1 ⊆ A0), B.repr fK I := by
        rw [sum_filter]
        refine sum_congr rfl fun I _ => ?_
        by_cases hlt : I.1.card < t
        · by_cases hsub : I.1 ⊆ A0 <;> simp [ballotVec, hlt, hsub]
        · simp [hlt, htop0 I (by have := I.2.2; omega)]
      have hR : (∑ j : Fin t, ∑ S ∈ A.powersetCard j.1, gK j S) =
          ∑ p ∈ ((univ : Finset (Fin t)).sigma (fun j => A.powersetCard j.1)).filter
            (fun p => IsBallot (p.2.image σ.symm) ∧ (p.2.image σ.symm).card ≤ min t (D - t)),
            gK p.1 p.2 := by
        conv_rhs => rw [sum_filter, Finset.sum_sigma]
        exact sum_congr rfl fun j _ => sum_congr rfl fun S _ => by dsimp only [gK]; split_ifs <;> rfl
      rw [hL, hR]
      refine sum_bij
        (fun I hI => ⟨⟨I.1.card, (mem_filter.mp hI).2.1⟩, I.1.image σ⟩)
        (fun I hI => by
          obtain ⟨hlt, hIA0⟩ := (mem_filter.mp hI).2
          rw [mem_filter, mem_sigma, mem_powersetCard]
          exact ⟨⟨mem_univ _, (by rw [← hA0_img]; exact image_subset_image hIA0),
            card_image_of_injective _ σ.injective⟩, by rw [image_equiv_symm]; exact I.2⟩)
        (fun I₁ _ I₂ _ h => Subtype.ext (image_injective σ.injective (by simpa using congrArg Sigma.snd h)))
        (fun p hp => by
          rw [mem_filter, mem_sigma, mem_powersetCard] at hp
          obtain ⟨⟨_, hSA, hSc⟩, hball, hle⟩ := hp
          refine ⟨⟨p.2.image σ.symm, hball, hle⟩, ?_, ?_⟩
          · rw [mem_filter]
            exact ⟨mem_univ _, by rw [card_image_of_injective _ σ.symm.injective, hSc]; exact p.1.2,
              image_subset_image hSA⟩
          · refine Sigma.ext (Fin.ext ?_) (heq_of_eq (image_equiv_symm σ.symm p.2))
            dsimp only; rw [card_image_of_injective _ σ.symm.injective, hSc])
        (fun I _ => by
          have hinv := image_equiv_symm σ I.1
          dsimp only [gK]
          have hI2 : IsBallot ((I.1.image σ).image σ.symm) ∧ ((I.1.image σ).image σ.symm).card ≤ min t (D - t) := by
            rw [hinv]; exact I.2
          rw [dite_pos hI2, ite_pos (by rw [hinv])]
          congr 1; exact Subtype.ext hinv.symm)
  choose gK hgK_supp hgK_rec using hcoord
  exact ⟨fun j B K => gK K j B,
    fun j B hB => (mem_extSupport_stdBasis_iff B _).mpr fun K hd => hgK_supp K j B hB hd,
    fun A hA => by ext K; rw [hgK_rec K A hA]; simp only [Finset.sum_apply, incOp]⟩

end Lemma24AndSupportRepair

end FiniteFieldFermat.ExteriorMatchingDescent
