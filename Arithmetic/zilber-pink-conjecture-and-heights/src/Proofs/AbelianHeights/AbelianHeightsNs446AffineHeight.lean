import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev affineHeight {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def primeSpectrumIdealNormIdealDef_8 (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def finrankLogDef_8 (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (primeSpectrumIdealNormIdealDef_8 F t) / (Module.finrank ℚ F : ℝ)

def discrFinrankLogDef (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def FinrankStruct54 (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + finrankLogDef_8 F t + discrFinrankLogDef F)

noncomputable instance h_step_hyp_41300 (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

abbrev ArtinGaloisNs1088 {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine⁄(AlgebraicClosure K)).Point

abbrev galois_mem_lem_4 {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : ArtinGaloisNs1088 W →+ ArtinGaloisNs1088 W :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

def IsAbelianHeightsExistsPred120 {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ T : ArtinGaloisNs1088 W, addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, galois_mem_lem_4 W σ T ∈ AddSubgroup.zmultiples T

def IsAbelianHeightsExistsPred60 {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ φ : ArtinGaloisNs1088 W →+ ArtinGaloisNs1088 W, (∀ n : ℤ, ∃ P : ArtinGaloisNs1088 W, φ P ≠ n • P) ∧
    ∃ a b : (AlgebraicClosure K)[X], b ≠ 0 ∧
      ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
        b.eval x ≠ 0 → ∃ (y' : AlgebraicClosure K)
          (h' : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular (a.eval x / b.eval x) y'),
          φ (Point.some x y h) = Point.some (a.eval x / b.eval x) y' h'

def FinrankStruct126 (c κ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
    ¬ IsAbelianHeightsExistsPred60 W → IsAbelianHeightsExistsPred120 W N →
      (N : ℝ) ≤ c * ((Module.finrank ℚ K : ℝ) * (1 + affineHeight W.j)) ^ κ

def MatrixLinearNs650 (A : ℝ) (B : ℕ) (d : ℕ) : ℕ := ⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊

def linear_recurrence_eq_lem_486 : ℕ := 10 ^ 53

def IsFinrankLogLePred4 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → FinrankStruct54 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      IsAbelianHeightsExistsPred120 W N →
        N ≤ MatrixLinearNs650 A B (Module.finrank ℚ K) ^ linear_recurrence_eq_lem_486 ∨
          affineHeight W.j ≤ (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) ^ linear_recurrence_eq_lem_486 * Real.log (6 * N)

def IsFinrankLePred68 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → FinrankStruct54 A B → 1 ≤ c → 1 ≤ κ → FinrankStruct126 c κ →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ IsAbelianHeightsExistsPred60 W → IsAbelianHeightsExistsPred120 W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) ^ (linear_recurrence_eq_lem_486 + 2)) ^ (2 * κ)

theorem abelian_heights_le_lem_234 {K : Type} [Field K] (W : WeierstrassCurve K) : IsAbelianHeightsExistsPred120 W 1 :=
  ⟨0, addOrderOf_zero, fun σ => by simp⟩

theorem abelian_heights_le_lem_1120 {A : ℝ} (hA : 1 ≤ A) (B : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1024 ≤ MatrixLinearNs650 A B d := by
  unfold MatrixLinearNs650
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := one_le_pow₀ core_arithmetic_eq_lem_23628
  have h2 : (1024 : ℝ) ≤ 1024 * A * (6 * (d : ℝ)) ^ (B + 4) := by nlinarith
  have h3 : ((1024 : ℕ) : ℝ) ≤ (⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊ : ℝ) :=
    le_trans (by norm_num) (le_trans h2 (Nat.le_ceil _))
  exact_mod_cast h3

end

end AbelianHeightsNs446
