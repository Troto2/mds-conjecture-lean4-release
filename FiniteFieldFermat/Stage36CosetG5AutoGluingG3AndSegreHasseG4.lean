import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import FiniteFieldFermat.Stage34HasseTangentDichotomyAndCrossLink
import FiniteFieldFermat.Stage35MultiTwistedVeroneseGluingAndG5

/-!
# Stage 36: Non-Coprime Coset-Covering `G5`, Weight-Free Automatic Gluing `G3`,
# and Subspace / Cross-Subset Segre–Hasse Coupling `G4`

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

This module deepens and cross-verifies all three generalized conjecture frontiers:

1. **`G5` — Non-Coprime Coset-Covering Degeneration Theorem (`g = gcd(k - m, q - 1) > 1`)**:
   - `forbiddenRatio m k t`: The homogeneous Vandermonde ratio
     `- (Matrix.vandermonde t).det / (perturbedColMat m k t).det`.
   - `perturbedRNC_forbids_coset_of_witness`: Over ANY field `F`, a single injective witness `t`
     with `(perturbedColMat m k t).det ≠ 0` kills every `c ∈ Fˣ` in the power coset
     `forbiddenRatio m k t * (Fˣ) ^ (k - m)`.
   - `perturbedRNC_not_isArc_of_coset_cover`: If witness ratios hit every `(Fˣ) ^ (k - m)`-coset,
     NO `c ≠ 0` makes `perturbedRNC m k c` an arc (generalizing Stage 35 beyond coprime `k - m`).
   - `finField_coset_tag_eq_imp_same_power_coset` & `perturbedRNC_not_isArc_of_finField_tag_cover`:
     Over ANY finite field `F` with `g = Nat.gcd (k - m) (Fintype.card F - 1)` and
     `e = (Fintype.card F - 1) / g`, equality of coset tags `c ^ e = ρ ^ e` implies membership
     in the same `(Fˣ) ^ (k - m)`-coset (via cyclicity of `Fˣ`). Thus covering all `g`-th roots
     of unity by witness tags `ρ ^ e` kills every `c ≠ 0` simultaneously (explaining the 100%
     coset coverage over `𝔽_25` and `𝔽_27`, and isolating Glynn's `2/4` coset escape on `𝔽_9`).

2. **`G3` — Weight-Free Automatic Gluing Engine**:
   - `cocycle_from_pairwise_proportional`: Pure 1-cocycle theorem — three separate weights
     `lam₀, lam₁, lam₂` on the complements `j ≠ i_k` of 3 distinct indices, which are pairwise
     proportional on double complements and nonzero at one common index `j_* ∉ {i₀, i₁, i₂}`,
     automatically satisfy the 1-cocycle identity `c₀₂ = c₁₂ * c₀₁` and glue to a single
     **nonzero global weight** `lam : Fin (N + 1) → F`.
   - `twistedVeroneseDep_auto_three_projection_gluing`: Combines the 1-cocycle theorem with
     Stage 35's `twistedVeroneseDep_three_projection_gluing` — NO pre-aligned global weight needed.
   - `twistedVeroneseDep_auto_gluing_of_finrank_le_one_double_proj`: **1D Double-Projection
     Automatic Gluing Engine** — whenever the 3 double projections `π_{a,b}(p)` into `ℙ^{r-1}(F)`
     each have `finrank (twistedVeroneseDep σ (π_{a,b}(p))) ≤ 1` (with nonzero overlap restrictions),
     pairwise proportionality is automatic, yielding an unconditional nonzero global weight
     `lam ∈ twistedVeroneseDep σ p`.

3. **`G4` — Subspace-Restricted Hasse Criticality & Cross-Subset Segre–Hasse Cocycle**:
   - `reducedHasseTangentDeriv`: The reduced `(k - 1)`-th Hasse derivative on `Finset.univ.erase i₀`.
   - `hasseTangentDeriv_eq_zero_on_unique_tangent`: At any unique root `T i₀ v = 0`,
     `hasseTangentDeriv k T v w = 0` for ALL `k ≥ 1` and ALL `w ∈ ker (T i₀)`.
   - `hasseTangentDeriv_subspace_unique_root_vanish`: Subspace-restricted `k`-th Hasse
     criticality on `W` (avoiding Hasse–Euler when `v ∉ W`, hence remaining nontrivial at
     `k = p, t = m · p`!) forces `reducedHasseTangentDeriv` to vanish on `W \ ker (T i₀)`.
   - `hasseTangentDeriv_arcExtension_external_factor`: For any valid arc extension
     `IsArcExtension p v` (Stage 33), every `(r - 1)`-subset `E` has a unique tangent root
     `T i₀ v = 0` with `T i₀ (p j) ≠ 0` for all `j ∉ E`, so `hasseTangentDeriv k T v (p j) = 0`
     iff `reducedHasseTangentDeriv k T i₀ v (p j) = 0`.
   - `segre_hasse_antisymmetric_cocycle`: **General `k`-th Cross-Subset Segre–Hasse
     Antisymmetric Cocycle Identity** — for ANY `k ≥ 1` (including `k = p` at `t = m · p`),
     ANY two adjacent `(r - 1)`-subsets with unique roots `i₁, i₂` at `v` whose determinant-normalized
     tangent forms satisfy `T₁ i₁ w₂ + T₂ i₂ w₁ = 0`, we have the exact identity
     `D^{(k)} g₁(v; w₂) * D^{(k-1)} g₂^{(-i₂)}(v; w₁) + D^{(k)} g₂(v; w₁) * D^{(k-1)} g₁^{(-i₁)}(v; w₂) = 0`
     with ZERO global criticality assumption!
-/

namespace FiniteFieldFermat.Stage36

open scoped Matrix BigOperators
open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage34
open FiniteFieldFermat.Stage35

section CosetG5

variable {F : Type*} [Field F]

/-- The homogeneous forbidden ratio of an `(r + 1)`-tuple `t` for the perturbed RNC
`perturbedRNC m k c`: `- det(V(t)) / det(V_{m → k}(t))`. -/
noncomputable def forbiddenRatio {r : ℕ} (m : Fin (r + 1)) (k : ℕ)
    (t : Fin (r + 1) → F) : F :=
  -((Matrix.vandermonde t).det) / (perturbedColMat m k t).det

/-- **Single-Witness Power-Coset Obstruction (`G5`)**:
Over ANY field `F` and ANY `m ≤ k`, if `t` is an injective `(r + 1)`-tuple with
`(perturbedColMat m k t).det ≠ 0`, then for every `c : F` lying in the `(Fˣ) ^ (k - m)`-coset
of `forbiddenRatio m k t` (i.e. `∃ α : Fˣ, c * (α : F) ^ (k - m) = forbiddenRatio m k t`),
`perturbedRNC m k c` is **not an arc** in `ℙ^r(F)`. -/
theorem perturbedRNC_forbids_coset_of_witness {r : ℕ} (m : Fin (r + 1)) (k : ℕ)
    (hk : m.1 ≤ k) {t : Fin (r + 1) → F} (ht : Function.Injective t)
    (hcol : (perturbedColMat m k t).det ≠ 0)
    {c : F} (hcoset : ∃ α : Fˣ, c * (α : F) ^ (k - m.1) = forbiddenRatio m k t) :
    ∃ t' : Fin (r + 1) → F, Function.Injective t' ∧
      ¬ LinearIndependent F (fun i : Fin (r + 1) => perturbedRNC m k c (t' i)) := by
  obtain ⟨αu, hαu⟩ := hcoset
  let α : F := (αu : F)
  have hα_ne : α ≠ 0 := αu.ne_zero
  refine ⟨fun i => α * t i, fun i j hij => ht (mul_left_cancel₀ hα_ne hij), ?_⟩
  intro hli
  have hdet_zero : (perturbedRNCMat m k c (fun i => α * t i)).det = 0 := by
    rw [perturbedRNC_det_scaling m k hk c α t]
    have hinner : (Matrix.vandermonde t).det +
        c * α ^ (k - m.1) * (perturbedColMat m k t).det = 0 := by
      have hmul : c * α ^ (k - m.1) = -((Matrix.vandermonde t).det) / (perturbedColMat m k t).det :=
        hαu
      rw [hmul]
      field_simp [hcol]
      ring
    rw [hinner, mul_zero]
  have hdetT : (perturbedRNCMat m k c (fun i => α * t i))ᵀ.det = 0 := by
    rwa [Matrix.det_transpose]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
  have hsum : ∑ i : Fin (r + 1), v i • perturbedRNC m k c (α * t i) = 0 := by
    ext j
    have hj := congr_fun hv_mul j
    simpa [Matrix.mulVec, dotProduct, perturbedRNCMat, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using hj
  have hli' := (linearIndependent_iff').1 hli Finset.univ v hsum
  apply hv_ne
  ext i
  exact hli' i (Finset.mem_univ i)

/-- **Universal Coset-Cover Degeneration (`G5` Arbitrary Field)**:
If every nonzero `c : F` lies in the `(Fˣ) ^ (k - m)`-coset of some injective witness `t`
with `(perturbedColMat m k t).det ≠ 0`, then NO `c ≠ 0` makes `perturbedRNC m k c` an arc. -/
theorem perturbedRNC_not_isArc_of_coset_cover {r : ℕ} (m : Fin (r + 1)) (k : ℕ)
    (hk : m.1 ≤ k)
    (hcover : ∀ c : F, c ≠ 0 →
      ∃ (t : Fin (r + 1) → F) (α : Fˣ),
        Function.Injective t ∧ (perturbedColMat m k t).det ≠ 0 ∧
        c * (α : F) ^ (k - m.1) = forbiddenRatio m k t)
    {c : F} (hc : c ≠ 0) :
    ∃ t' : Fin (r + 1) → F, Function.Injective t' ∧
      ¬ LinearIndependent F (fun i : Fin (r + 1) => perturbedRNC m k c (t' i)) := by
  obtain ⟨t, α, ht, hcol, hcoset⟩ := hcover c hc
  exact perturbedRNC_forbids_coset_of_witness m k hk ht hcol ⟨α, hcoset⟩

/-- **Finite-Field Coset-Tag Lemma**:
Over any finite field `F`, let `n = Fintype.card F - 1`, `g = Nat.gcd d n`, and `e = n / g`.
For any two units `u, w : Fˣ`, if their coset tags agree (`u ^ e = w ^ e`), then `u` and `w`
lie in the same `d`-th power coset (`∃ α : Fˣ, u * α ^ d = w`). -/
theorem finField_coset_tag_eq_imp_same_power_coset [Fintype F] (d : ℕ)
    (u w : Fˣ)
    (htag : u ^ ((Fintype.card F - 1) / Nat.gcd d (Fintype.card F - 1)) =
      w ^ ((Fintype.card F - 1) / Nat.gcd d (Fintype.card F - 1))) :
    ∃ α : Fˣ, u * α ^ d = w := by
  classical
  let n : ℕ := Fintype.card Fˣ
  have hn_eq : n = Fintype.card F - 1 := Fintype.card_units F
  rw [← hn_eq] at htag
  let g : ℕ := Nat.gcd d n
  let e : ℕ := n / g
  have hpos : 0 < n := Fintype.card_pos
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hpos
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right d n
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d n
  have hge : g * e = n := Nat.mul_div_cancel' hg_dvd_n
  -- Use cyclicity of Fˣ: pick a generator γ of Fˣ
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf γ = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card]
  have hmem : u⁻¹ * w ∈ Subgroup.zpowers γ := hγ (u⁻¹ * w)
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hmem
  -- From u^e = w^e we get (u⁻¹ * w)^e = 1, hence γ ^ (a * e) = 1, so n ∣ a * e.
  have huw_e : (u⁻¹ * w) ^ e = 1 := by
    rw [mul_pow, inv_pow, htag, inv_mul_cancel]
  have hγ_ae : γ ^ (a * (e : ℤ)) = 1 := by
    rw [zpow_mul, ha, zpow_natCast, huw_e]
  have hn_dvd : (n : ℤ) ∣ a * (e : ℤ) := by
    have h1 := orderOf_dvd_iff_zpow_eq_one.2 hγ_ae
    rwa [hord] at h1
  -- Since n = g * e and e > 0, g ∣ a.
  have he_pos : 0 < e := by
    have hle : g ≤ n := Nat.le_of_dvd hpos hg_dvd_n
    exact Nat.div_pos hle hg_pos
  have hg_dvd_a : (g : ℤ) ∣ a := by
    rcases hn_dvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hgeZ : (n : ℤ) = (g : ℤ) * (e : ℤ) := by exact_mod_cast hge.symm
    have heZ : (e : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt he_pos
    apply mul_right_cancel₀ heZ
    calc
      a * (e : ℤ) = (n : ℤ) * q := hq
      _ = (g : ℤ) * (e : ℤ) * q := by rw [hgeZ]
      _ = (g : ℤ) * q * (e : ℤ) := by ring
  rcases hg_dvd_a with ⟨b, hb⟩
  -- Bezout: d * x + n * y = g in ℤ, so d * (x * b) ≡ g * b = a (mod n).
  let x : ℤ := Nat.gcdA d n
  let y : ℤ := Nat.gcdB d n
  have hbez : (g : ℤ) = (d : ℤ) * x + (n : ℤ) * y := Nat.gcd_eq_gcd_ab d n
  refine ⟨γ ^ (x * b), ?_⟩
  have hpow : (γ ^ (x * b)) ^ d = u⁻¹ * w := by
    rw [← zpow_natCast, ← zpow_mul, ← ha]
    have hexp : x * b * (d : ℤ) = a - (n : ℤ) * (y * b) := by
      rw [hb, hbez]
      ring
    rw [hexp, zpow_sub, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, inv_one, mul_one]
  rw [hpow, mul_inv_cancel_left]

/-- **Finite-Field Coset-Tag Covering Theorem (`G5` Non-Coprime Closure)**:
Over ANY finite field `F`, let `e = (Fintype.card F - 1) / Nat.gcd (k - m) (Fintype.card F - 1)`.
If for every `c : Fˣ`, there exists an injective witness `t` with `(perturbedColMat m k t).det ≠ 0`
whose forbidden ratio has the same coset tag (`(c : F) ^ e = (forbiddenRatio m k t) ^ e`),
then NO `c ≠ 0` makes `perturbedRNC m k c` an arc in `ℙ^r(F)`. -/
theorem perturbedRNC_not_isArc_of_finField_tag_cover [Fintype F] {r : ℕ}
    (m : Fin (r + 1)) (k : ℕ) (hk : m.1 ≤ k)
    (htag_cover : ∀ c : Fˣ,
      ∃ t : Fin (r + 1) → F,
        Function.Injective t ∧ (perturbedColMat m k t).det ≠ 0 ∧
        (c : F) ^ ((Fintype.card F - 1) / Nat.gcd (k - m.1) (Fintype.card F - 1)) =
          (forbiddenRatio m k t) ^
            ((Fintype.card F - 1) / Nat.gcd (k - m.1) (Fintype.card F - 1)))
    {c : F} (hc : c ≠ 0) :
    ∃ t' : Fin (r + 1) → F, Function.Injective t' ∧
      ¬ LinearIndependent F (fun i : Fin (r + 1) => perturbedRNC m k c (t' i)) := by
  let cu : Fˣ := Units.mk0 c hc
  obtain ⟨t, ht, hcol, htag⟩ := htag_cover cu
  have hvand : (Matrix.vandermonde t).det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff).2 ht
  have hrho_ne : forbiddenRatio m k t ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hvand) hcol
  let ρu : Fˣ := Units.mk0 (forbiddenRatio m k t) hrho_ne
  have htag_u : cu ^ ((Fintype.card F - 1) / Nat.gcd (k - m.1) (Fintype.card F - 1)) =
      ρu ^ ((Fintype.card F - 1) / Nat.gcd (k - m.1) (Fintype.card F - 1)) := by
    apply Units.ext
    simpa [cu, ρu] using htag
  obtain ⟨α, hα⟩ := finField_coset_tag_eq_imp_same_power_coset (k - m.1) cu ρu htag_u
  have hcoset : c * (α : F) ^ (k - m.1) = forbiddenRatio m k t := by
    have hval := congr_arg (fun u : Fˣ => (u : F)) hα
    simpa [cu, ρu] using hval
  exact perturbedRNC_forbids_coset_of_witness m k hk ht hcol ⟨α, hcoset⟩

end CosetG5

section AutoGluingG3

variable {F : Type*} [Field F]

/-- **Pure 1-Cocycle Automatic Weight Gluing (`G3` Core Lemma)**:
Given 3 distinct indices `idx : Fin 3 → Fin (N + 1)` and 3 separate weight vectors
`lam : Fin 3 → Fin N → F` on the complements `j ≠ idx k`:
suppose on every pairwise overlap `j ∉ {idx a, idx b}` (`a < b`) the weights are proportional
with nonzero scalars `c₀₁, c₀₂, c₁₂`, and there exists a common index `j_* ∉ {idx 0, idx 1, idx 2}`
where `lam 0` is nonzero.
Then the 1-cocycle condition `c₀₂ = c₁₂ * c₀₁` holds automatically, and there exists a
**single nonzero global weight `g : Fin (N + 1) → F`** whose restriction to each complement
`j ≠ idx k` is a nonzero scalar multiple of `lam k`! -/
theorem cocycle_from_pairwise_proportional {N : ℕ}
    (idx : Fin 3 → Fin (N + 1)) (hidx : Function.Injective idx)
    (lam : Fin 3 → Fin N → F)
    {c₀₁ c₀₂ c₁₂ : F} (hc₀₁ : c₀₁ ≠ 0) (hc₀₂ : c₀₂ ≠ 0)
    (h01 : ∀ (i₀ i₁ : Fin N), (idx 0).succAbove i₀ = (idx 1).succAbove i₁ →
      lam 1 i₁ = c₀₁ * lam 0 i₀)
    (h02 : ∀ (i₀ i₂ : Fin N), (idx 0).succAbove i₀ = (idx 2).succAbove i₂ →
      lam 2 i₂ = c₀₂ * lam 0 i₀)
    (h12 : ∀ (i₁ i₂ : Fin N), (idx 1).succAbove i₁ = (idx 2).succAbove i₂ →
      lam 2 i₂ = c₁₂ * lam 1 i₁)
    {jstar : Fin (N + 1)} (hj0 : jstar ≠ idx 0) (hj1 : jstar ≠ idx 1) (hj2 : jstar ≠ idx 2)
    (hstar_nz : ∀ i₀ : Fin N, (idx 0).succAbove i₀ = jstar → lam 0 i₀ ≠ 0) :
    c₀₂ = c₁₂ * c₀₁ ∧
      ∃ g : Fin (N + 1) → F, g ≠ 0 ∧
        (∃ s : Fin 3 → F, ∀ k : Fin 3, s k ≠ 0 ∧
          ∀ i : Fin N, g ((idx k).succAbove i) = s k * lam k i) := by
  classical
  -- Step 1: Extract the automatic 1-cocycle identity `c₀₂ = c₁₂ * c₀₁` at `jstar`.
  obtain ⟨i₀star, hi₀star⟩ := Fin.exists_succAbove_eq hj0
  obtain ⟨i₁star, hi₁star⟩ := Fin.exists_succAbove_eq hj1
  obtain ⟨i₂star, hi₂star⟩ := Fin.exists_succAbove_eq hj2
  have h1s : lam 1 i₁star = c₀₁ * lam 0 i₀star := h01 i₀star i₁star (hi₀star.trans hi₁star.symm)
  have h2s : lam 2 i₂star = c₀₂ * lam 0 i₀star := h02 i₀star i₂star (hi₀star.trans hi₂star.symm)
  have h12s : lam 2 i₂star = c₁₂ * lam 1 i₁star := h12 i₁star i₂star (hi₁star.trans hi₂star.symm)
  have hcocycle : c₀₂ = c₁₂ * c₀₁ := by
    have hnz : lam 0 i₀star ≠ 0 := hstar_nz i₀star hi₀star
    have heq : c₀₂ * lam 0 i₀star = (c₁₂ * c₀₁) * lam 0 i₀star := by
      calc
        c₀₂ * lam 0 i₀star = lam 2 i₂star := h2s.symm
        _ = c₁₂ * lam 1 i₁star := h12s
        _ = c₁₂ * (c₀₁ * lam 0 i₀star) := by rw [h1s]
        _ = (c₁₂ * c₀₁) * lam 0 i₀star := by ring
    exact mul_right_cancel₀ hnz heq
  refine ⟨hcocycle, ?_⟩
  -- Step 2: Define the rescaled global weight `g : Fin (N + 1) → F`.
  have hne01 : idx 0 ≠ idx 1 := fun h => by have := hidx h; omega
  obtain ⟨i₁_at_0, hi₁_at_0⟩ := Fin.exists_succAbove_eq hne01
  let g : Fin (N + 1) → F := fun j =>
    if hj : j = idx 0 then c₀₁⁻¹ * lam 1 i₁_at_0
    else lam 0 (Classical.choose (Fin.exists_succAbove_eq hj))
  have hg_ne0 : ∀ i : Fin N, g ((idx 0).succAbove i) = lam 0 i := by
    intro i
    have hne : (idx 0).succAbove i ≠ idx 0 := Fin.succAbove_ne (idx 0) i
    simp only [g, hne, ↓reduceDIte]
    have hch : (idx 0).succAbove (Classical.choose (Fin.exists_succAbove_eq hne)) =
        (idx 0).succAbove i := Classical.choose_spec (Fin.exists_succAbove_eq hne)
    rw [Fin.succAbove_right_injective hch]
  have hg_ne1 : ∀ i : Fin N, g ((idx 1).succAbove i) = c₀₁⁻¹ * lam 1 i := by
    intro i
    by_cases h0 : (idx 1).succAbove i = idx 0
    · simp only [g, h0, ↓reduceDIte]
      have hi_eq : i = i₁_at_0 := Fin.succAbove_right_injective (h0.trans hi₁_at_0.symm)
      rw [hi_eq]
    · obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq h0
      have hg0 : g ((idx 1).succAbove i) = lam 0 i₀ := by
        rw [← hi₀]; exact hg_ne0 i₀
      rw [hg0, h01 i₀ i hi₀, inv_mul_cancel_left₀ hc₀₁]
  have hg_ne2 : ∀ i : Fin N, g ((idx 2).succAbove i) = c₀₂⁻¹ * lam 2 i := by
    intro i
    by_cases h0 : (idx 2).succAbove i = idx 0
    · simp only [g, h0, ↓reduceDIte]
      have h12_0 : lam 2 i = c₁₂ * lam 1 i₁_at_0 :=
        h12 i₁_at_0 i (hi₁_at_0.trans h0.symm)
      rw [h12_0, hcocycle]
      have hc12_ne : c₁₂ ≠ 0 := by
        intro h0'; rw [h0', zero_mul] at hcocycle; exact hc₀₂ hcocycle
      field_simp [hc₀₁, hc12_ne]
    · obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq h0
      have hg0 : g ((idx 2).succAbove i) = lam 0 i₀ := by
        rw [← hi₀]; exact hg_ne0 i₀
      rw [hg0, h02 i₀ i hi₀, inv_mul_cancel_left₀ hc₀₂]
  refine ⟨g, ?_, ![1, c₀₁⁻¹, c₀₂⁻¹], ?_⟩
  · intro hg0
    have h0 := congr_fun hg0 jstar
    rw [← hi₀star, hg_ne0 i₀star] at h0
    exact hstar_nz i₀star hi₀star h0
  · intro k
    fin_cases k
    · exact ⟨one_ne_zero, fun i => by simp [hg_ne0 i]⟩
    · exact ⟨inv_ne_zero hc₀₁, fun i => by simp [hg_ne1 i]⟩
    · exact ⟨inv_ne_zero hc₀₂, fun i => by simp [hg_ne2 i]⟩

/-- **Weight-Free Automatic Three-Projection Gluing Theorem (`G3`)**:
NO pre-aligned global weight is assumed! Given ANY 3 distinct arc indices `idx : Fin 3 → Fin (N + 1)`
and ANY 3 independent projection weights `lam k ∈ twistedVeroneseDep σ (π_k(p))` that are
pairwise proportional on double complements and nonzero at a single common point
`jstar ∉ {idx 0, idx 1, idx 2}`, they automatically glue to a **nonzero global**
`g ∈ twistedVeroneseDep σ p`! -/
theorem twistedVeroneseDep_auto_three_projection_gluing (σ : F ≃+* F) {r N : ℕ}
    (p : Fin (N + 1) → Fin (r + 2) → F)
    (E : (Fin (r + 2) → F) ≃ₗ[F] (Fin (r + 2) → F))
    (idx : Fin 3 → Fin (N + 1)) (hidx : Function.Injective idx)
    (coord : Fin 3 ↪ Fin (r + 2))
    (hbasis : ∀ k : Fin 3, E (p (idx k)) = Pi.single (coord k) 1)
    (lam : Fin 3 → Fin N → F)
    (hlam : ∀ k : Fin 3, lam k ∈ twistedVeroneseDep σ
      (fun i : Fin N => dropCoordLin (coord k) (E (p ((idx k).succAbove i)))))
    {c₀₁ c₀₂ c₁₂ : F} (hc₀₁ : c₀₁ ≠ 0) (hc₀₂ : c₀₂ ≠ 0)
    (h01 : ∀ (i₀ i₁ : Fin N), (idx 0).succAbove i₀ = (idx 1).succAbove i₁ →
      lam 1 i₁ = c₀₁ * lam 0 i₀)
    (h02 : ∀ (i₀ i₂ : Fin N), (idx 0).succAbove i₀ = (idx 2).succAbove i₂ →
      lam 2 i₂ = c₀₂ * lam 0 i₀)
    (h12 : ∀ (i₁ i₂ : Fin N), (idx 1).succAbove i₁ = (idx 2).succAbove i₂ →
      lam 2 i₂ = c₁₂ * lam 1 i₁)
    {jstar : Fin (N + 1)} (hj0 : jstar ≠ idx 0) (hj1 : jstar ≠ idx 1) (hj2 : jstar ≠ idx 2)
    (hstar_nz : ∀ i₀ : Fin N, (idx 0).succAbove i₀ = jstar → lam 0 i₀ ≠ 0) :
    ∃ g : Fin (N + 1) → F, g ≠ 0 ∧ g ∈ twistedVeroneseDep σ p := by
  obtain ⟨_, g, hg_ne, s, hs⟩ :=
    cocycle_from_pairwise_proportional idx hidx lam hc₀₁ hc₀₂ h01 h02 h12 hj0 hj1 hj2 hstar_nz
  refine ⟨g, hg_ne, ?_⟩
  rw [twistedVeroneseDep_three_projection_gluing σ p E idx coord hbasis g]
  intro k
  have hfun : (fun i : Fin N => g ((idx k).succAbove i)) = s k • lam k := by
    ext i
    simpa [Pi.smul_apply, smul_eq_mul] using (hs k).2 i
  rw [hfun]
  exact Submodule.smul_mem _ (s k) (hlam k)

/-- Helper: in a vector space of `finrank ≤ 1`, any two nonzero vectors are nonzero scalar
multiples of each other. -/
private lemma exists_smul_eq_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V]
    (hdim : Module.finrank F V ≤ 1) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ v = c • u := by
  have hspan_pos : 0 < Module.finrank F (Submodule.span F ({u} : Set V)) := by
    rw [finrank_span_singleton hu]
    exact Nat.one_pos
  have hspan_eq_top : Submodule.span F ({u} : Set V) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hle := Submodule.finrank_le (Submodule.span F ({u} : Set V))
    omega
  have hv_mem : v ∈ Submodule.span F ({u} : Set V) := hspan_eq_top ▸ Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  refine ⟨c, ?_, hc.symm⟩
  intro hc0
  rw [hc0, zero_smul] at hc
  exact hv hc.symm

/-- **1D Double-Projection Automatic Gluing Engine (`G3` Inductive Closure)**:
Suppose 3 independent projection weights `lam k ∈ twistedVeroneseDep σ (π_k(p))` are given
for 3 distinct arc indices `idx : Fin 3 → Fin (N + 1)` (with `N ≥ 1`), and for every pair
`a, b ∈ Fin 3` (`a ≠ b`), the double projection `π_{a,b}(p)` into `ℙ^{r-1}(F)` has
`Module.finrank F (twistedVeroneseDep σ (π_{a,b}(p))) ≤ 1`.
If `lam 0, lam 1, lam 2` are nonzero at a single common index `jstar ∉ {idx 0, idx 1, idx 2}`,
then pairwise proportionality holds **100% automatically** — yielding a **nonzero global**
`g ∈ twistedVeroneseDep σ p` with ZERO manual alignment! -/
theorem twistedVeroneseDep_auto_gluing_of_finrank_le_one_double_proj (σ : F ≃+* F) {r N : ℕ}
    (p : Fin (N + 2) → Fin (r + 3) → F)
    (E : (Fin (r + 3) → F) ≃ₗ[F] (Fin (r + 3) → F))
    (idx : Fin 3 → Fin (N + 2)) (hidx : Function.Injective idx)
    (coord : Fin 3 ↪ Fin (r + 3))
    (hbasis : ∀ k : Fin 3, E (p (idx k)) = Pi.single (coord k) 1)
    (lam : Fin 3 → Fin (N + 1) → F)
    (hlam : ∀ k : Fin 3, lam k ∈ twistedVeroneseDep σ
      (fun i : Fin (N + 1) => dropCoordLin (coord k) (E (p ((idx k).succAbove i)))))
    (hdouble_dim : ∀ (a b : Fin 3), a ≠ b →
      ∀ (i_b : Fin (N + 1)), (idx a).succAbove i_b = idx b →
      ∀ (c_b : Fin (r + 2)), (coord a).succAbove c_b = coord b →
        Module.finrank F (twistedVeroneseDep σ
          (fun t : Fin N =>
            dropCoordLin c_b (dropCoordLin (coord a) (E (p ((idx a).succAbove (i_b.succAbove t))))))) ≤ 1)
    {jstar : Fin (N + 2)} (hj0 : jstar ≠ idx 0) (hj1 : jstar ≠ idx 1) (hj2 : jstar ≠ idx 2)
    (hstar_nz : ∀ (k : Fin 3) (i : Fin (N + 1)), (idx k).succAbove i = jstar → lam k i ≠ 0) :
    ∃ g : Fin (N + 2) → F, g ≠ 0 ∧ g ∈ twistedVeroneseDep σ p := by
  -- Helper: extract pairwise proportionality for any pair a ≠ b directly from the 1D double projection!
  have hpair : ∀ (a b : Fin 3), a ≠ b →
      ∃ c : F, c ≠ 0 ∧
        ∀ (ia ib : Fin (N + 1)), (idx a).succAbove ia = (idx b).succAbove ib →
          lam b ib = c * lam a ia := by
    intro a b hab
    have hidx_ne : idx b ≠ idx a := fun h => hab (hidx h).symm
    have hcoord_ne : coord b ≠ coord a := fun h => hab (coord.injective h).symm
    obtain ⟨i_b, hi_b⟩ := Fin.exists_succAbove_eq hidx_ne
    obtain ⟨c_b, hc_b⟩ := Fin.exists_succAbove_eq hcoord_ne
    -- Define the double-projected point configuration `q : Fin N → Fin (r + 1) → F`.
    let q : Fin N → Fin (r + 1) → F := fun t =>
      dropCoordLin c_b (dropCoordLin (coord a) (E (p ((idx a).succAbove (i_b.succAbove t)))))
    -- Vector u_a : Fin N → F is the restriction of lam a to t ↦ i_b.succAbove t.
    let u_a : Fin N → F := fun t => lam a (i_b.succAbove t)
    have hu_a_mem : u_a ∈ twistedVeroneseDep σ q := by
      rw [← multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
      refine multiTwistedVeroneseDep_project_point (d := 2) (by omega)
        ![RingEquiv.refl F, σ]
        (fun i : Fin (N + 1) => dropCoordLin (coord a) (E (p ((idx a).succAbove i))))
        i_b (dropCoordLin c_b) ?_ ?_
      · ext x
        simp [dropCoordLin, hi_b, hbasis b, ← hc_b, Fin.succAbove_ne c_b x]
      · rw [multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
        exact hlam a
    -- For each t : Fin N, `(idx a).succAbove (i_b.succAbove t) ≠ idx b`, so lift it to `idx b`.
    have hne_b : ∀ t : Fin N, (idx a).succAbove (i_b.succAbove t) ≠ idx b := by
      intro t heq
      have h1 : i_b.succAbove t = i_b := Fin.succAbove_right_injective (heq.trans hi_b.symm)
      exact Fin.succAbove_ne i_b t h1
    let lift_b : Fin N → Fin (N + 1) := fun t => Classical.choose (Fin.exists_succAbove_eq (hne_b t))
    have hlift_b : ∀ t : Fin N, (idx b).succAbove (lift_b t) = (idx a).succAbove (i_b.succAbove t) :=
      fun t => Classical.choose_spec (Fin.exists_succAbove_eq (hne_b t))
    let u_b : Fin N → F := fun t => lam b (lift_b t)
    -- Show u_b also lies in `twistedVeroneseDep σ q` by projecting `lam b` along `coord a`!
    have hidx_a_ne : idx a ≠ idx b := hidx_ne.symm
    have hcoord_a_ne : coord a ≠ coord b := hcoord_ne.symm
    obtain ⟨i_a, hi_a⟩ := Fin.exists_succAbove_eq hidx_a_ne
    obtain ⟨c_a, hc_a⟩ := Fin.exists_succAbove_eq hcoord_a_ne
    let q_b : Fin N → Fin (r + 1) → F := fun t =>
      dropCoordLin c_a (dropCoordLin (coord b) (E (p ((idx b).succAbove (i_a.succAbove t)))))
    have hvb_mem : (fun t : Fin N => lam b (i_a.succAbove t)) ∈ twistedVeroneseDep σ q_b := by
      rw [← multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
      refine multiTwistedVeroneseDep_project_point (d := 2) (by omega)
        ![RingEquiv.refl F, σ]
        (fun i : Fin (N + 1) => dropCoordLin (coord b) (E (p ((idx b).succAbove i))))
        i_a (dropCoordLin c_a) ?_ ?_
      · ext x
        simp [dropCoordLin, hi_a, hbasis a, ← hc_a, Fin.succAbove_ne c_a x]
      · rw [multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
        exact hlam b
    -- Relate `q_b` to `q` via the exact permutation of indices and coordinates!
    -- Both `Fin.succAbove (idx a) ∘ Fin.succAbove i_b` and `Fin.succAbove (idx b) ∘ Fin.succAbove i_a`
    -- are strictly increasing bijections from `Fin N` to `{j | j ≠ idx a ∧ j ≠ idx b}`,
    -- hence they are EQUAL! Same for coordinates `coord a, c_b` vs `coord b, c_a`!
    have hstrict_idx : ∀ t : Fin N,
        (idx a).succAbove (i_b.succAbove t) = (idx b).succAbove (i_a.succAbove t) := by
      let f1 : Fin N → Fin (N + 2) := fun t => (idx a).succAbove (i_b.succAbove t)
      let f2 : Fin N → Fin (N + 2) := fun t => (idx b).succAbove (i_a.succAbove t)
      have hf1_mono : StrictMono f1 := (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)
      have hf2_mono : StrictMono f2 := (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)
      have hrange : Set.range f1 = Set.range f2 := by
        ext j
        simp only [Set.mem_range, f1, f2]
        constructor
        · rintro ⟨t, rfl⟩
          have hjb : (idx a).succAbove (i_b.succAbove t) ≠ idx b := hne_b t
          have hja : (idx a).succAbove (i_b.succAbove t) ≠ idx a := Fin.succAbove_ne _ _
          obtain ⟨ib0, hib0⟩ := Fin.exists_succAbove_eq hjb
          have hib0_ne : ib0 ≠ i_a := fun h => hja (hib0.symm.trans (h ▸ hi_a))
          obtain ⟨t', ht'⟩ := Fin.exists_succAbove_eq hib0_ne
          exact ⟨t', by rw [ht', hib0]⟩
        · rintro ⟨t, rfl⟩
          have hja : (idx b).succAbove (i_a.succAbove t) ≠ idx a := by
            intro heq
            exact Fin.succAbove_ne i_a t (Fin.succAbove_right_injective (heq.trans hi_a.symm))
          have hjb : (idx b).succAbove (i_a.succAbove t) ≠ idx b := Fin.succAbove_ne _ _
          obtain ⟨ia0, hia0⟩ := Fin.exists_succAbove_eq hja
          have hia0_ne : ia0 ≠ i_b := fun h => hjb (hia0.symm.trans (h ▸ hi_b))
          obtain ⟨t', ht'⟩ := Fin.exists_succAbove_eq hia0_ne
          exact ⟨t', by rw [ht', hia0]⟩
      have heq_f : f1 = f2 :=
        StrictMono.range_inj_of_wellFoundedLT hf1_mono hf2_mono |>.1 hrange
      exact fun t => congr_fun heq_f t
    have hstrict_coord : ∀ x : Fin (r + 1),
        (coord a).succAbove (c_b.succAbove x) = (coord b).succAbove (c_a.succAbove x) := by
      let g1 : Fin (r + 1) → Fin (r + 3) := fun x => (coord a).succAbove (c_b.succAbove x)
      let g2 : Fin (r + 1) → Fin (r + 3) := fun x => (coord b).succAbove (c_a.succAbove x)
      have hg1_mono : StrictMono g1 := (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)
      have hg2_mono : StrictMono g2 := (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)
      have hrange : Set.range g1 = Set.range g2 := by
        ext y
        simp only [Set.mem_range, g1, g2]
        constructor
        · rintro ⟨x, rfl⟩
          have hyb : (coord a).succAbove (c_b.succAbove x) ≠ coord b := fun h =>
            Fin.succAbove_ne c_b x (Fin.succAbove_right_injective (h.trans hc_b.symm))
          have hya : (coord a).succAbove (c_b.succAbove x) ≠ coord a := Fin.succAbove_ne _ _
          obtain ⟨cb0, hcb0⟩ := Fin.exists_succAbove_eq hyb
          have hcb0_ne : cb0 ≠ c_a := fun h => hya (hcb0.symm.trans (h ▸ hc_a))
          obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq hcb0_ne
          exact ⟨x', by rw [hx', hcb0]⟩
        · rintro ⟨x, rfl⟩
          have hya : (coord b).succAbove (c_a.succAbove x) ≠ coord a := fun h =>
            Fin.succAbove_ne c_a x (Fin.succAbove_right_injective (h.trans hc_a.symm))
          have hyb : (coord b).succAbove (c_a.succAbove x) ≠ coord b := Fin.succAbove_ne _ _
          obtain ⟨ca0, hca0⟩ := Fin.exists_succAbove_eq hya
          have hca0_ne : ca0 ≠ c_b := fun h => hyb (hca0.symm.trans (h ▸ hc_b))
          obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq hca0_ne
          exact ⟨x', by rw [hx', hca0]⟩
      have heq_g : g1 = g2 :=
        StrictMono.range_inj_of_wellFoundedLT hg1_mono hg2_mono |>.1 hrange
      exact fun x => congr_fun heq_g x
    have hq_eq : q_b = q := by
      ext t x
      simp only [q_b, q, dropCoordLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hstrict_idx t, hstrict_coord x]
    have hub_eq : u_b = fun t => lam b (i_a.succAbove t) := by
      ext t
      have h1 : lift_b t = i_a.succAbove t :=
        Fin.succAbove_right_injective ((hlift_b t).trans (hstrict_idx t))
      simp [u_b, h1]
    have hu_b_mem : u_b ∈ twistedVeroneseDep σ q := by
      rw [hub_eq, ← hq_eq]
      exact hvb_mem
    -- Show u_a and u_b are both nonzero using jstar!
    have hj_ne_a : jstar ≠ idx a := by fin_cases a <;> assumption
    have hj_ne_b : jstar ≠ idx b := by fin_cases b <;> assumption
    obtain ⟨ia_star, hia_star⟩ := Fin.exists_succAbove_eq hj_ne_a
    have hia_ne_ib : ia_star ≠ i_b := fun h => hj_ne_b (hia_star.symm.trans (h ▸ hi_b))
    obtain ⟨tstar, htstar⟩ := Fin.exists_succAbove_eq hia_ne_ib
    have hu_a_nz : (⟨u_a, hu_a_mem⟩ : twistedVeroneseDep σ q) ≠ 0 := by
      intro h0
      have hval := congr_fun (congr_arg Subtype.val h0) tstar
      simp only [u_a, ZeroMemClass.coe_zero, Pi.zero_apply, htstar] at hval
      exact hstar_nz a ia_star hia_star hval
    have hu_b_nz : (⟨u_b, hu_b_mem⟩ : twistedVeroneseDep σ q) ≠ 0 := by
      intro h0
      have hval := congr_fun (congr_arg Subtype.val h0) tstar
      simp only [u_b, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
      have hlb : (idx b).succAbove (lift_b tstar) = jstar := by
        rw [hlift_b tstar, htstar, hia_star]
      exact hstar_nz b (lift_b tstar) hlb hval
    have hdim := hdouble_dim a b hab i_b hi_b c_b hc_b
    obtain ⟨c, hc_ne, hc_eq⟩ := exists_smul_eq_of_finrank_le_one hdim hu_a_nz hu_b_nz
    refine ⟨c, hc_ne, fun ia ib hab_eq => ?_⟩
    have hia_ne : ia ≠ i_b := fun h =>
      Fin.succAbove_ne (idx b) ib (hab_eq.symm.trans (h ▸ hi_b))
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hia_ne
    have hval := congr_fun (congr_arg Subtype.val hc_eq) t
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, u_a, u_b, ht] at hval
    have hib_eq : lift_b t = ib :=
      Fin.succAbove_right_injective ((hlift_b t).trans (ht.symm ▸ hab_eq))
    rwa [hib_eq] at hval
  obtain ⟨c₀₁, hc₀₁, h01⟩ := hpair 0 1 (by decide)
  obtain ⟨c₀₂, hc₀₂, h02⟩ := hpair 0 2 (by decide)
  obtain ⟨c₁₂, _, h12⟩ := hpair 1 2 (by decide)
  exact twistedVeroneseDep_auto_three_projection_gluing σ p E idx hidx coord hbasis lam hlam
    hc₀₁ hc₀₂ h01 h02 h12 hj0 hj1 hj2 (hstar_nz 0)

end AutoGluingG3

section SegreHasseG4

variable {F : Type*} [Field F]

/-- The reduced `(k - 1)`-th Hasse–Schmidt directional derivative on `Finset.univ.erase i₀`,
matching the exact cofactor in Stage 34's `hasseTangentDeriv_of_root`. -/
def reducedHasseTangentDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (k : ℕ) (T : ι → (Fin (r + 1) → F) →ₗ[F] F) (i₀ : ι) (v w : Fin (r + 1) → F) : F :=
  ∑ S' ∈ (Finset.univ.erase i₀).powersetCard (k - 1),
    (∏ j ∈ (Finset.univ.erase i₀) \ S', T j v) * (∏ i ∈ S', T i w)

/-- **Tangent-Hyperplane Vanishing at a Unique Root (`G4`)**:
Whenever `T i₀ v = 0`, for EVERY `k ≥ 1` and EVERY `w ∈ ker (T i₀)`,
`hasseTangentDeriv k T v w = 0`. -/
theorem hasseTangentDeriv_eq_zero_on_unique_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r k : ℕ} {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {v w : Fin (r + 1) → F} {i₀ : ι}
    (hk : 1 ≤ k) (h0 : T i₀ v = 0) (hw : T i₀ w = 0) :
    hasseTangentDeriv k T v w = 0 := by
  rw [hasseTangentDeriv_of_root hk h0 w, hw, zero_mul]

/-- **Subspace-Restricted Hasse Criticality Theorem (`G4` Escape from Hasse–Euler)**:
Unlike Stage 34's global criticality (which triggers Hasse–Euler at `w = v` and empties out
for `k = p, t = m · p`), restricting `k`-th Hasse criticality to a subspace `W` (possibly
not containing `v`) at a root `T i₀ v = 0` forces `reducedHasseTangentDeriv k T i₀ v w = 0`
for every `w ∈ W` outside `ker (T i₀)`. -/
theorem hasseTangentDeriv_subspace_unique_root_vanish {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r k : ℕ} {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {W : Submodule F (Fin (r + 1) → F)}
    {v : Fin (r + 1) → F} {i₀ : ι}
    (hk : 1 ≤ k) (h0 : T i₀ v = 0)
    (hcritW : ∀ w ∈ W, hasseTangentDeriv k T v w = 0) :
    ∀ w ∈ W, T i₀ w ≠ 0 → reducedHasseTangentDeriv k T i₀ v w = 0 := by
  intro w hw hTw
  have hfact := hasseTangentDeriv_of_root hk h0 w
  rw [hcritW w hw] at hfact
  exact (mul_eq_zero.1 hfact.symm).resolve_left hTw

/-- **Arc-Extension External Factorization (`G4` Coupling to `IsArcExtension`)**:
If `v` is a valid arc extension (`IsArcExtension p v`, Stage 33) of `p`, then for any
`(r - 1)`-subset `E` of `p` with a tangent cover `T`, `v` is a root of some tangent form
`T i₀ v = 0`, and for every external arc point `p j` (`j ∉ E`), `T i₀ (p j) ≠ 0`.
Consequently, for EVERY `k ≥ 1`, `hasseTangentDeriv k T v (p j) = 0` if and only if
`reducedHasseTangentDeriv k T i₀ v (p j) = 0`! -/
theorem hasseTangentDeriv_arcExtension_external_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r N k : ℕ} {p : Fin N → Fin (r + 1) → F} {E : Finset (Fin N)}
    {T : ι → (Fin (r + 1) → F) →ₗ[F] F} {v : Fin (r + 1) → F}
    (hk : 1 ≤ k)
    (hEcard : E.card + 1 = r)
    (hcover : ∀ φ : (Fin (r + 1) → F) →ₗ[F] F, φ ≠ 0 → (∀ e ∈ E, φ (p e) = 0) →
      (∃ j : Fin N, j ∉ E ∧ φ (p j) = 0) ∨ (∃ i : ι, ∀ w, φ w = 0 ↔ T i w = 0))
    (hext : IsArcExtension p v) :
    ∃ i₀ : ι, T i₀ v = 0 ∧
      (∀ j : Fin N, j ∉ E → T i₀ (p j) ≠ 0) ∧
      (∀ j : Fin N, j ∉ E →
        (hasseTangentDeriv k T v (p j) = 0 ↔ reducedHasseTangentDeriv k T i₀ v (p j) = 0)) := by
  classical
  -- Build a nonzero linear form φ vanishing on E and v (span(E ∪ {v}) has dim ≤ r < r + 1).
  let U : Submodule F (Fin (r + 1) → F) :=
    Submodule.span F (insert v (Set.range (fun e : E => p e.1)))
  have hU_lt : U < ⊤ := by
    refine Submodule.lt_top_of_finrank_lt_finrank ?_
    have hle : Module.finrank F U ≤ r := by
      have hcard : (insert v (E.image p) : Finset (Fin (r + 1) → F)).card ≤ r := by
        calc
          (insert v (E.image p)).card ≤ (E.image p).card + 1 := Finset.card_insert_le _ _
          _ ≤ E.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = r := hEcard
      have hset : (insert v (Set.range (fun e : E => p e.1)) : Set (Fin (r + 1) → F)) =
          ((insert v (E.image p) : Finset (Fin (r + 1) → F)) : Set (Fin (r + 1) → F)) := by
        ext x; simp [Set.mem_range]
      rw [show U = Submodule.span F ((insert v (E.image p) : Finset (Fin (r + 1) → F)) :
          Set (Fin (r + 1) → F)) by simp [U, hset]]
      exact le_trans (finrank_span_finset_le_card _) hcard
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl U
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcompl
    have htop : U = ⊤ := by simpa using hcompl.sup_eq_top
    exact ne_of_lt hU_lt htop
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
  have ⟨a, ha⟩ : ∃ a : Fin (r + 1), w₀ a ≠ 0 := by
    by_contra hall; push Not at hall; exact hw₀_ne (funext hall)
  let projW' : (Fin (r + 1) → F) →ₗ[F] W' := W'.projectionOnto U hcompl.symm
  let φ : (Fin (r + 1) → F) →ₗ[F] F := (LinearMap.proj a).comp (W'.subtype.comp projW')
  have hker : LinearMap.ker projW' = U := Submodule.ker_projectionOnto hcompl.symm
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hval := congr_arg (fun f : (Fin (r + 1) → F) →ₗ[F] F => f w₀) h0
    have hpw : projW' w₀ = ⟨w₀, hw₀_mem⟩ := Submodule.projectionOnto_apply_left hcompl.symm ⟨w₀, hw₀_mem⟩
    simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
      LinearMap.zero_apply, hpw] at hval
    exact ha hval
  have hφ_E : ∀ e ∈ E, φ (p e) = 0 := by
    intro e he
    have hu : p e ∈ U := Submodule.subset_span (Set.mem_insert_of_mem v ⟨⟨e, he⟩, rfl⟩)
    have hp0 : projW' (p e) = 0 := LinearMap.mem_ker.1 (hker.symm ▸ hu)
    simp [φ, hp0]
  have hφ_v : φ v = 0 := by
    have hv : v ∈ U := Submodule.subset_span (Set.mem_insert v _)
    have hp0 : projW' v = 0 := LinearMap.mem_ker.1 (hker.symm ▸ hv)
    simp [φ, hp0]
  -- `φ` cannot vanish on any `p j` (`j ∉ E`), because `E ∪ {j}` has size `r` and `IsArcExtension p v`
  -- implies `E ∪ {j} ∪ {v}` is a basis of `Fin (r + 1) → F`!
  have hφ_ext : ∀ j : Fin N, j ∉ E → φ (p j) ≠ 0 := by
    intro j hj hφj
    let S : Finset (Fin N) := insert j E
    have hScard : S.card = r := by rw [Finset.card_insert_of_notMem hj]; omega
    have hli : LinearIndependent F (Option.elim' v (fun x : S => p x.1)) := hext S hScard
    have hspan_top : Submodule.span F (Set.range (Option.elim' v (fun x : S => p x.1))) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hli, Fintype.card_option, Fintype.card_coe, hScard,
        Module.finrank_fin_fun]
    apply hφ_ne
    apply LinearMap.ext
    intro u
    have hu : u ∈ Submodule.span F (Set.range (Option.elim' v (fun x : S => p x.1))) :=
      hspan_top ▸ Submodule.mem_top
    have hker_le : Submodule.span F (Set.range (Option.elim' v (fun x : S => p x.1))) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact hφ_v
      | some x =>
        rcases Finset.mem_insert.1 x.2 with hx_eq | hxE
        · simpa [hx_eq] using hφj
        · exact hφ_E x.1 hxE
    exact hker_le hu
  rcases hcover φ hφ_ne hφ_E with ⟨j, hj, hφj⟩ | ⟨i₀, hi₀⟩
  · exact (hφ_ext j hj hφj).elim
  · have hT0 : T i₀ v = 0 := (hi₀ v).1 hφ_v
    have hTj : ∀ j : Fin N, j ∉ E → T i₀ (p j) ≠ 0 := fun j hj h0 =>
      hφ_ext j hj ((hi₀ (p j)).2 h0)
    refine ⟨i₀, hT0, hTj, fun j hj => ?_⟩
    rw [hasseTangentDeriv_of_root hk hT0 (p j)]
    change T i₀ (p j) * reducedHasseTangentDeriv k T i₀ v (p j) = 0 ↔
      reducedHasseTangentDeriv k T i₀ v (p j) = 0
    exact mul_eq_zero_iff_left (hTj j hj)

/-- **General `k`-th Cross-Subset Segre–Hasse Antisymmetric Cocycle Identity (`G4`)**:
For ANY `k ≥ 1` (including `k = p` at `t = m · p`, where global criticality fails!),
ANY two tangent systems `T₁, T₂` (corresponding to adjacent `(r - 1)`-subsets `E₁ = C ∪ {a}`,
`E₂ = C ∪ {b}`) with roots `T₁ i₁ v = 0` and `T₂ i₂ v = 0` whose determinant-normalized
tangent forms satisfy the antisymmetry `T₁ i₁ w₂ + T₂ i₂ w₁ = 0` (at `w₂ = p b`, `w₁ = p a`),
we have the exact cross-subset Segre–Hasse cocycle identity:
`D^{(k)} g₁(v; w₂) * D^{(k-1)} g₂^{(-i₂)}(v; w₁) + D^{(k)} g₂(v; w₁) * D^{(k-1)} g₁^{(-i₁)}(v; w₂) = 0`. -/
theorem segre_hasse_antisymmetric_cocycle {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {r k : ℕ}
    {T₁ : ι₁ → (Fin (r + 1) → F) →ₗ[F] F}
    {T₂ : ι₂ → (Fin (r + 1) → F) →ₗ[F] F}
    {v w₁ w₂ : Fin (r + 1) → F} {i₁ : ι₁} {i₂ : ι₂}
    (hk : 1 ≤ k) (h0₁ : T₁ i₁ v = 0) (h0₂ : T₂ i₂ v = 0)
    (hanti : T₁ i₁ w₂ + T₂ i₂ w₁ = 0) :
    hasseTangentDeriv k T₁ v w₂ * reducedHasseTangentDeriv k T₂ i₂ v w₁ +
      hasseTangentDeriv k T₂ v w₁ * reducedHasseTangentDeriv k T₁ i₁ v w₂ = 0 := by
  rw [hasseTangentDeriv_of_root hk h0₁ w₂, hasseTangentDeriv_of_root hk h0₂ w₁]
  change (T₁ i₁ w₂ * reducedHasseTangentDeriv k T₁ i₁ v w₂) *
      reducedHasseTangentDeriv k T₂ i₂ v w₁ +
    (T₂ i₂ w₁ * reducedHasseTangentDeriv k T₂ i₂ v w₁) *
      reducedHasseTangentDeriv k T₁ i₁ v w₂ = 0
  calc
    (T₁ i₁ w₂ * reducedHasseTangentDeriv k T₁ i₁ v w₂) *
        reducedHasseTangentDeriv k T₂ i₂ v w₁ +
      (T₂ i₂ w₁ * reducedHasseTangentDeriv k T₂ i₂ v w₁) *
        reducedHasseTangentDeriv k T₁ i₁ v w₂
        = (T₁ i₁ w₂ + T₂ i₂ w₁) *
            (reducedHasseTangentDeriv k T₁ i₁ v w₂ *
              reducedHasseTangentDeriv k T₂ i₂ v w₁) := by ring
    _ = 0 := by rw [hanti, zero_mul]

end SegreHasseG4

end FiniteFieldFermat.Stage36
