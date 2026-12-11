import FiniteFieldFermat.Stage26GenGlynnProjectiveAndObstructions

/-!
# Stage 31: Odd-Characteristic Higher-Rank Degeneration of `genGlynnFullProj` at `r = 4` (`𝔽₂₅`)

Stage 28 proved that in characteristic `2`, `genGlynnFullProj r σ c eF` is NEVER an arc for any
`r ≥ 2`. This module settles the first odd-characteristic higher-rank member of the infinite
Glynn–Frobenius family, `r = 4` over `𝔽₂₅` (`26` points in `ℙ⁸(𝔽₂₅)`):

1. **Pure-Kernel Construction of `𝔽₂₅ = 𝔽₅[i]/(i² - 2)` (`F25`)**:
   - Concrete `Field F25`, `Fintype F25` (`Fintype.card F25 = 25`), order-2 Frobenius
     `F25.frob5 : F25 ≃+* F25` (`frob5 x = x ^ 5`), and bijection `F25.f25Enum : Fin 25 ≃ F25`.
2. **All-Parameter Non-Arc Theorem (`genGlynnFullProj_F25_not_isArc`)**:
   - For EVERY `c : F25` satisfying `1 + c * F25.frob5 c = 0` (all 6 norm-`(-1)` parameters in
     `𝔽₂₅`), `genGlynnFullProj 4 F25.frob5 c F25.f25Enum` admits an explicit 9-point subset
     `{±t₀, ±t₁, ±t₂, ±t₃, ∞}` annihilated by a nonzero 4-coordinate even hyperplane
     `β₀ v₀ + β₂ v₂ + β₄ v₄ + β₆ v₆ = 0`.
   - Hence `genGlynnFullProj 4 F25.frob5 c F25.f25Enum` is **NEVER an arc** in `ℙ⁸(𝔽₂₅)`,
     supporting Conjecture IV(1) that Glynn's `10`-arc at `r = 2` (`𝔽₉`) is isolated in the
     infinite family `genGlynnFullProj`.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage31

open FiniteFieldFermat.Stage26

/-! ### Part 1: Concrete Field `𝔽₂₅ = 𝔽₅[i] / (i² - 2)` -/

/-- Elements of `𝔽₂₅ = 𝔽₅[i] / (i² - 2)`. -/
@[ext]
structure F25 where
  re : ZMod 5
  im : ZMod 5
  deriving DecidableEq

namespace F25

private def zero : F25 := ⟨0, 0⟩
private def one : F25 := ⟨1, 0⟩
private def add (a b : F25) : F25 := ⟨a.re + b.re, a.im + b.im⟩
private def neg (a : F25) : F25 := ⟨-a.re, -a.im⟩
private def sub (a b : F25) : F25 := ⟨a.re - b.re, a.im - b.im⟩
private def mul (a b : F25) : F25 :=
  ⟨a.re * b.re + 2 * a.im * b.im, a.re * b.im + a.im * b.re⟩
private def inv (a : F25) : F25 :=
  let d := a.re * a.re - 2 * a.im * a.im
  ⟨a.re * d⁻¹, (-a.im) * d⁻¹⟩

instance : Zero F25 := ⟨zero⟩
instance : One F25 := ⟨one⟩
instance : Add F25 := ⟨add⟩
instance : Neg F25 := ⟨neg⟩
instance : Sub F25 := ⟨sub⟩
instance : Mul F25 := ⟨mul⟩
instance : Inv F25 := ⟨inv⟩

@[simp] lemma zero_re : (0 : F25).re = 0 := rfl
@[simp] lemma zero_im : (0 : F25).im = 0 := rfl
@[simp] lemma one_re : (1 : F25).re = 1 := rfl
@[simp] lemma one_im : (1 : F25).im = 0 := rfl
@[simp] lemma add_re (a b : F25) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : F25) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : F25) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : F25) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : F25) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : F25) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : F25) : (a * b).re = a.re * b.re + 2 * a.im * b.im := rfl
@[simp] lemma mul_im (a b : F25) : (a * b).im = a.re * b.im + a.im * b.re := rfl

private lemma norm_ne_zero {a : F25} (ha : a ≠ 0) : a.re * a.re - 2 * a.im * a.im ≠ 0 := by
  intro h
  apply ha
  rcases a with ⟨x, y⟩
  change x * x - 2 * y * y = 0 at h
  have hxy : x = 0 ∧ y = 0 := by revert x y h; decide
  ext <;> simp [hxy.1, hxy.2]

instance : CommRing F25 where
  add := (· + ·)
  add_assoc := fun a b c => by ext <;> simp [add_assoc]
  zero := 0
  zero_add := fun a => by ext <;> simp
  add_zero := fun a => by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg := fun a b => by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel := fun a => by ext <;> simp
  add_comm := fun a b => by ext <;> simp [add_comm]
  mul := (· * ·)
  mul_assoc := fun a b c => by ext <;> simp <;> ring
  one := 1
  one_mul := fun a => by ext <;> simp
  mul_one := fun a => by ext <;> simp
  left_distrib := fun a b c => by ext <;> simp <;> ring
  right_distrib := fun a b c => by ext <;> simp <;> ring
  zero_mul := fun a => by ext <;> simp
  mul_zero := fun a => by ext <;> simp
  mul_comm := fun a b => by ext <;> simp <;> ring

instance : Field F25 where
  exists_pair_ne := ⟨0, 1, by intro h; have := congr_arg F25.re h; revert this; decide⟩
  inv := Inv.inv
  mul_inv_cancel := fun a ha => by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hd : a.re * a.re - 2 * a.im * a.im ≠ 0 := norm_ne_zero ha
    ext
    · change a.re * (a.re * (a.re * a.re - 2 * a.im * a.im)⁻¹) +
          2 * a.im * ((-a.im) * (a.re * a.re - 2 * a.im * a.im)⁻¹) = 1
      have h1 : a.re * (a.re * (a.re * a.re - 2 * a.im * a.im)⁻¹) +
          2 * a.im * ((-a.im) * (a.re * a.re - 2 * a.im * a.im)⁻¹) =
          (a.re * a.re - 2 * a.im * a.im) * (a.re * a.re - 2 * a.im * a.im)⁻¹ := by ring
      rw [h1, mul_inv_cancel₀ hd]
    · change a.re * ((-a.im) * (a.re * a.re - 2 * a.im * a.im)⁻¹) +
          a.im * (a.re * (a.re * a.re - 2 * a.im * a.im)⁻¹) = 0
      ring
  inv_zero := by
    ext
    · change (0 : ZMod 5) * _ = 0; simp
    · change (-(0 : ZMod 5)) * _ = 0; simp
  qsmul := _
  nnqsmul := _

/-- Equivalence `F25 ≃ ZMod 5 × ZMod 5`. -/
def equivProd : F25 ≃ ZMod 5 × ZMod 5 where
  toFun a := (a.re, a.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance : Fintype F25 := Fintype.ofEquiv (ZMod 5 × ZMod 5) equivProd.symm

theorem card_F25 : Fintype.card F25 = 25 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card]

/-- Bijection `Fin 25 ≃ F25`. -/
def f25Enum : Fin 25 ≃ F25 :=
  (finProdFinEquiv (m := 5) (n := 5)).symm.trans equivProd.symm

/-- Order-2 Frobenius automorphism `σ : x ↦ x ^ 5` on `F25`: `⟨a, b⟩ ↦ ⟨a, -b⟩`. -/
def frob5 : F25 ≃+* F25 where
  toFun a := ⟨a.re, -a.im⟩
  invFun a := ⟨a.re, -a.im⟩
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp; ring
  map_add' a b := by
    ext
    · simp
    · simp; ring

theorem frob5_apply_eq_pow_five (x : F25) : frob5 x = x ^ 5 := by
  rcases x with ⟨a, b⟩
  revert a b
  decide

end F25

/-! ### Part 2: All-Parameter Non-Arc Proof for `genGlynnFullProj 4 F25.frob5 c F25.f25Enum` -/

private lemma not_isArc_of_four_even_witness (c : F25)
    (t₀ t₁ t₂ t₃ β₀ β₂ β₄ β₆ : F25)
    (hβ : β₀ ≠ 0 ∨ β₂ ≠ 0 ∨ β₄ ≠ 0 ∨ β₆ ≠ 0)
    (hdist :
      t₀ ≠ -t₀ ∧ t₀ ≠ t₁ ∧ t₀ ≠ -t₁ ∧ t₀ ≠ t₂ ∧ t₀ ≠ -t₂ ∧ t₀ ≠ t₃ ∧ t₀ ≠ -t₃ ∧
      -t₀ ≠ t₁ ∧ -t₀ ≠ -t₁ ∧ -t₀ ≠ t₂ ∧ -t₀ ≠ -t₂ ∧ -t₀ ≠ t₃ ∧ -t₀ ≠ -t₃ ∧
      t₁ ≠ -t₁ ∧ t₁ ≠ t₂ ∧ t₁ ≠ -t₂ ∧ t₁ ≠ t₃ ∧ t₁ ≠ -t₃ ∧
      -t₁ ≠ t₂ ∧ -t₁ ≠ -t₂ ∧ -t₁ ≠ t₃ ∧ -t₁ ≠ -t₃ ∧
      t₂ ≠ -t₂ ∧ t₂ ≠ t₃ ∧ t₂ ≠ -t₃ ∧
      -t₂ ≠ t₃ ∧ -t₂ ≠ -t₃ ∧
      t₃ ≠ -t₃)
    (hvan : ∀ t ∈ ({t₀, -t₀, t₁, -t₁, t₂, -t₂, t₃, -t₃} : Finset F25),
      β₀ + β₂ * t ^ 2 + β₄ * (t ^ 4 + c * (F25.frob5 t) ^ 4) + β₆ * t ^ 6 = 0) :
    ¬ (∀ S : Finset (Fin 26), S.card ≤ 9 →
        LinearIndependent F25
          (fun j : S => genGlynnFullProj 4 F25.frob5 c F25.f25Enum j.1)) := by
  intro harc
  let φ : Fin 9 → Fin 26 := fun i =>
    match i with
    | ⟨0, _⟩ => (F25.f25Enum.symm t₀).castSucc
    | ⟨1, _⟩ => (F25.f25Enum.symm (-t₀)).castSucc
    | ⟨2, _⟩ => (F25.f25Enum.symm t₁).castSucc
    | ⟨3, _⟩ => (F25.f25Enum.symm (-t₁)).castSucc
    | ⟨4, _⟩ => (F25.f25Enum.symm t₂).castSucc
    | ⟨5, _⟩ => (F25.f25Enum.symm (-t₂)).castSucc
    | ⟨6, _⟩ => (F25.f25Enum.symm t₃).castSucc
    | ⟨7, _⟩ => (F25.f25Enum.symm (-t₃)).castSucc
    | ⟨8, _⟩ => Fin.last 25
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    rcases hdist with
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
       h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
    fin_cases i <;> fin_cases j <;> dsimp only [φ] at hij ⊢
    all_goals first
      | exact absurd hij (Fin.castSucc_ne_last _)
      | exact absurd hij.symm (Fin.castSucc_ne_last _)
      | (have h := F25.f25Enum.symm.injective (Fin.castSucc_injective 25 hij);
         first | exact absurd h h0 | exact absurd h.symm h0
               | exact absurd h h1 | exact absurd h.symm h1
               | exact absurd h h2 | exact absurd h.symm h2
               | exact absurd h h3 | exact absurd h.symm h3
               | exact absurd h h4 | exact absurd h.symm h4
               | exact absurd h h5 | exact absurd h.symm h5
               | exact absurd h h6 | exact absurd h.symm h6
               | exact absurd h h7 | exact absurd h.symm h7
               | exact absurd h h8 | exact absurd h.symm h8
               | exact absurd h h9 | exact absurd h.symm h9
               | exact absurd h h10 | exact absurd h.symm h10
               | exact absurd h h11 | exact absurd h.symm h11
               | exact absurd h h12 | exact absurd h.symm h12
               | exact absurd h h13 | exact absurd h.symm h13
               | exact absurd h h14 | exact absurd h.symm h14
               | exact absurd h h15 | exact absurd h.symm h15
               | exact absurd h h16 | exact absurd h.symm h16
               | exact absurd h h17 | exact absurd h.symm h17
               | exact absurd h h18 | exact absurd h.symm h18
               | exact absurd h h19 | exact absurd h.symm h19
               | exact absurd h h20 | exact absurd h.symm h20
               | exact absurd h h21 | exact absurd h.symm h21
               | exact absurd h h22 | exact absurd h.symm h22
               | exact absurd h h23 | exact absurd h.symm h23
               | exact absurd h h24 | exact absurd h.symm h24
               | exact absurd h h25 | exact absurd h.symm h25
               | exact absurd h h26 | exact absurd h.symm h26
               | exact absurd h h27 | exact absurd h.symm h27)
  let S : Finset (Fin 26) := Finset.univ.image φ
  have hS_card : S.card = 9 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  have hind := harc S (le_of_eq hS_card)
  let β : Fin 9 → F25 := fun a =>
    if a = 0 then β₀
    else if a = 2 then β₂
    else if a = 4 then β₄
    else if a = 6 then β₆
    else 0
  have hβ_ne : β ≠ 0 := by
    intro h0
    rcases hβ with h | h | h | h
    · exact h (by simpa [β] using congr_fun h0 0)
    · exact h (by simpa [β] using congr_fun h0 2)
    · exact h (by simpa [β] using congr_fun h0 4)
    · exact h (by simpa [β] using congr_fun h0 6)
  let L : (Fin 9 → F25) →ₗ[F25] F25 :=
    { toFun := fun v => ∑ a : Fin 9, β a * v a
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun k v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring }
  have horth : ∀ j ∈ S, L (genGlynnFullProj 4 F25.frob5 c F25.f25Enum j) = 0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    have hL9 : ∀ v : Fin 9 → F25,
        L v = β₀ * v 0 + β₂ * v 2 + β₄ * v 4 + β₆ * v 6 := by
      intro v
      change ∑ a : Fin 9, β a * v a = β₀ * v 0 + β₂ * v 2 + β₄ * v 4 + β₆ * v 6
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp only [β, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have h02 : (2 : Fin 9) ≠ 0 := by decide
      have h04 : (4 : Fin 9) ≠ 0 := by decide
      have h06 : (6 : Fin 9) ≠ 0 := by decide
      have h24 : (4 : Fin 9) ≠ 2 := by decide
      have h26 : (6 : Fin 9) ≠ 2 := by decide
      have h46 : (6 : Fin 9) ≠ 4 := by decide
      have h10 : (1 : Fin 9) ≠ 0 := by decide
      have h12 : (1 : Fin 9) ≠ 2 := by decide
      have h14 : (1 : Fin 9) ≠ 4 := by decide
      have h16 : (1 : Fin 9) ≠ 6 := by decide
      have h30 : (3 : Fin 9) ≠ 0 := by decide
      have h32 : (3 : Fin 9) ≠ 2 := by decide
      have h34 : (3 : Fin 9) ≠ 4 := by decide
      have h36 : (3 : Fin 9) ≠ 6 := by decide
      have h50 : (5 : Fin 9) ≠ 0 := by decide
      have h52 : (5 : Fin 9) ≠ 2 := by decide
      have h54 : (5 : Fin 9) ≠ 4 := by decide
      have h56 : (5 : Fin 9) ≠ 6 := by decide
      have h70 : (7 : Fin 9) ≠ 0 := by decide
      have h72 : (7 : Fin 9) ≠ 2 := by decide
      have h74 : (7 : Fin 9) ≠ 4 := by decide
      have h76 : (7 : Fin 9) ≠ 6 := by decide
      have h80 : (8 : Fin 9) ≠ 0 := by decide
      have h82 : (8 : Fin 9) ≠ 2 := by decide
      have h84 : (8 : Fin 9) ≠ 4 := by decide
      have h86 : (8 : Fin 9) ≠ 6 := by decide
      simp only [↓reduceIte, h02, h04, h06, h24, h26, h46, h10, h12, h14, h16,
        h30, h32, h34, h36, h50, h52, h54, h56, h70, h72, h74, h76, h80, h82, h84, h86,
        Fin.reduceSucc, zero_mul, add_zero, zero_add]
      ring
    rw [hL9]
    fin_cases i
    · dsimp only [φ]
      simp only [genGlynnFullProj, Fin.snoc_castSucc, genGlynnFullAffine, Equiv.apply_symm_apply]
      simpa using hvan t₀ (by simp)
    · dsimp only [φ]
      simp only [genGlynnFullProj, Fin.snoc_castSucc, genGlynnFullAffine, Equiv.apply_symm_apply]
      simpa using hvan (-t₀) (by simp)
    · dsimp only [φ]
      simp only [genGlynnFullProj, Fin.snoc_castSucc, genGlynnFullAffine, Equiv.apply_symm_apply]
      simpa using hvan t₁ (by simp)
    · dsimp only [φ]
      simp only [genGlynnFullProj, Fin.snoc_castSucc, genGlynnFullAffine, Equiv.apply_symm_apply]
      simpa using hvan (-t₁) (by simp)
    · dsimp only [φ]
      simp only [genGlynnFullProj, Fin.snoc_castSucc, genGlynnFullAffine, Equiv.apply_symm_apply]
      simpa using hvan t₂ (by simp)
    · dsimp only [φ]
      simp only [genGlynnFullProj, Fin.snoc_castSucc, genGlynnFullAffine, Equiv.apply_symm_apply]
      simpa using hvan (-t₂) (by simp)
    · dsimp only [φ]
      simp only [genGlynnFullProj, Fin.snoc_castSucc, genGlynnFullAffine, Equiv.apply_symm_apply]
      simpa using hvan t₃ (by simp)
    · dsimp only [φ]
      simp only [genGlynnFullProj, Fin.snoc_castSucc, genGlynnFullAffine, Equiv.apply_symm_apply]
      simpa using hvan (-t₃) (by simp)
    · have hlast : genGlynnFullProj 4 F25.frob5 c F25.f25Enum (φ 8) = topBasisVec F25 (2 * 4) := by
        change Fin.snoc (α := fun _ => Fin (2 * 4 + 1) → F25)
          (genGlynnFullAffine 4 F25.frob5 c F25.f25Enum) (topBasisVec F25 (2 * 4))
          (Fin.last ((4 + 1) ^ 2)) = topBasisVec F25 (2 * 4)
        exact Fin.snoc_last _ _
      rw [hlast]
      simp [topBasisVec]
  have hspan_top :
      Submodule.span F25
        (Set.range fun j : S => genGlynnFullProj 4 F25.frob5 c F25.f25Enum j.1) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hind, Fintype.card_coe, hS_card, Module.finrank_fin_fun]
  have hL_zero : ∀ v : Fin 9 → F25, L v = 0 := by
    intro v
    have hv : v ∈ Submodule.span F25
        (Set.range fun j : S => genGlynnFullProj 4 F25.frob5 c F25.f25Enum j.1) := by
      rw [hspan_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨j, hj⟩, rfl⟩; exact horth j hj
    · exact map_zero L
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro k x _ hx; rw [map_smul, hx, smul_zero]
  have hβ_zero : β = 0 := by
    funext a
    have h1 := hL_zero (Pi.single a 1)
    dsimp only [L] at h1
    simpa [Pi.single_apply] using h1
  exact hβ_ne hβ_zero

/-- **All-Parameter Non-Arc Theorem at `r = 4` (`𝔽₂₅`)**:
For EVERY `c : F25` satisfying `1 + c * F25.frob5 c = 0`, `genGlynnFullProj 4 F25.frob5 c F25.f25Enum`
in `ℙ⁸(𝔽₂₅)` is **NEVER an arc**. -/
theorem genGlynnFullProj_F25_not_isArc (c : F25) (hc : 1 + c * F25.frob5 c = 0) :
    ¬ (∀ S : Finset (Fin 26), S.card ≤ 9 →
        LinearIndependent F25
          (fun j : S => genGlynnFullProj 4 F25.frob5 c F25.f25Enum j.1)) := by
  have hcases : c = ⟨1, 1⟩ ∨ c = ⟨1, 4⟩ ∨ c = ⟨2, 0⟩ ∨ c = ⟨3, 0⟩ ∨ c = ⟨4, 1⟩ ∨ c = ⟨4, 4⟩ := by
    rcases c with ⟨a, b⟩
    revert a b hc
    decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_isArc_of_four_even_witness ⟨1, 1⟩
      ⟨1, 0⟩ ⟨2, 4⟩ ⟨0, 1⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨4, 0⟩ ⟨3, 1⟩ ⟨1, 0⟩
      (by decide) (by decide) (by decide)
  · exact not_isArc_of_four_even_witness ⟨1, 4⟩
      ⟨1, 0⟩ ⟨2, 4⟩ ⟨0, 1⟩ ⟨1, 2⟩ ⟨0, 3⟩ ⟨2, 3⟩ ⟨1, 0⟩ ⟨1, 0⟩
      (by decide) (by decide) (by decide)
  · exact not_isArc_of_four_even_witness ⟨2, 0⟩
      ⟨1, 0⟩ ⟨0, 1⟩ ⟨1, 1⟩ ⟨1, 4⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩
      (by decide) (by decide) (by decide)
  · exact not_isArc_of_four_even_witness ⟨3, 0⟩
      ⟨1, 0⟩ ⟨2, 4⟩ ⟨2, 1⟩ ⟨0, 1⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩ ⟨1, 0⟩
      (by decide) (by decide) (by decide)
  · exact not_isArc_of_four_even_witness ⟨4, 1⟩
      ⟨1, 0⟩ ⟨2, 4⟩ ⟨0, 2⟩ ⟨1, 2⟩ ⟨2, 4⟩ ⟨2, 3⟩ ⟨3, 0⟩ ⟨1, 0⟩
      (by decide) (by decide) (by decide)
  · exact not_isArc_of_four_even_witness ⟨4, 4⟩
      ⟨1, 0⟩ ⟨2, 4⟩ ⟨2, 2⟩ ⟨1, 4⟩ ⟨2, 3⟩ ⟨3, 3⟩ ⟨1, 0⟩ ⟨0, 0⟩
      (by decide) (by decide) (by decide)

end FiniteFieldFermat.Stage31
