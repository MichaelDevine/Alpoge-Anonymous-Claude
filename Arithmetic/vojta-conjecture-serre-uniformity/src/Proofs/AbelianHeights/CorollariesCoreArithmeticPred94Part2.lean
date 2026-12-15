module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups ModularForm Manifold Classical

def IsCoreArithmeticPropPred94 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e₁ e₂, IsInjZmodEqZeroPred W₁ p e₁ ∧ IsInjZmodEqZeroPred W₂ p e₂ ∧
    ∀ σ a b, schemesCurvesDef_452 W₁ σ (e₁ a) = e₁ b → schemesCurvesDef_452 W₂ σ (e₂ a) = e₂ b

def IsPolyExistsPred34 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∃ (φ : SchemesCurvesStruct92 W₁ →+ SchemesCurvesStruct92 W₂) (f g : Polynomial F), Finite φ.ker ∧
    (∀ σ P, φ (schemesCurvesDef_452 W₁ σ P) = schemesCurvesDef_452 W₂ σ (φ P)) ∧ ∀ P, φ P ≠ 0 →
      Polynomial.aeval (P.xRep 0) g ≠ 0 ∧
        (φ P).xRep 0 * Polynomial.aeval (P.xRep 0) g = Polynomial.aeval (P.xRep 0) f

def IsAbelianHeightsExistsPred86 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∃ (σ : F →+* ℂ) (L₁ L₂ : PeriodPair) (α : F), IsAbelianHeightsEqPred336 (W₁.map σ) L₁ ∧
    IsAbelianHeightsEqPred336 (W₂.map σ) L₂ ∧ α ≠ 0 ∧ ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice

def AbelianHeightsStruct36 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    IsAbelianHeightsExistsPred86 W₁ W₂ → IsPolyExistsPred34 W₁ W₂

def IsAbelianHeightsEqZeroPred6 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L₁ L₂ : PeriodPair), IsAbelianHeightsEqPred336 (W₁.map σ) L₁ → IsAbelianHeightsEqPred336 (W₂.map σ) L₂ →
    ∀ α : ℂ, (∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice) → α = 0

def FinrankPrimeStruct30 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → IsAbelianHeightsEqZeroPred6 W₁ W₂ → IsCoreArithmeticPropPred94 W₁ W₂ p →
      (p : ℝ) ≤ c * (finrank ℚ F + ht (jInv W₁) + ht (jInv W₂)) ^ γ

def IsAbelianHeightsExistsPred54 {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* ℂ) : Prop :=
  ∀ L : PeriodPair, IsAbelianHeightsEqPred336 (W.map σ) L → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def IsAbelianHeightsNeZeroPred88 (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * logarithmicRadical x + c

noncomputable def abelianHeightsDef_108 (d : ℕ) (D κ c : ℝ) : ℝ :=
  (10 ^ 50 * d ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2) ^ (640 * d)

def DiscrFinrankPrimeStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → IsAbelianHeightsNeZeroPred88 F κ c →
    ∀ (W : WeierstrassCurve F) (σ : F →+* ℂ) (p : ℕ), W.Δ ≠ 0 → IsAbelianHeightsExistsPred54 W σ → p.Prime →
      abelianHeightsDef_108 (finrank ℚ F) |(NumberField.discr F : ℝ)| κ c < p → IsMatrixZmodExistsPred4 W p

def DiscrFinrankPrimeStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → IsAbelianHeightsNeZeroPred88 F κ c →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      abelianHeightsDef_108 (finrank ℚ F) |(NumberField.discr F : ℝ)| κ c < p → IsCoreArithmeticPropPred94 W₁ W₂ p → IsPolyExistsPred34 W₁ W₂

noncomputable def wittSubspaceDef_546 (d : ℕ) (D h : ℝ) : ℝ :=
  (10 ^ 12 * d ^ 7 * 2 ^ d * 144 ^ (2 * d) * D ^ 8 * (h + 1) ^ 2) ^ (4 * d)

def DiscrFinrankPrimeStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p : ℕ), W.Δ ≠ 0 →
    IsAbelianHeightsExistsPred54 W σ → p.Prime → ¬ IsMatrixZmodExistsPred4 W p → (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
      wittSubspaceDef_546 (finrank ℚ F) |(NumberField.discr F : ℝ)| (ht (jInv W)) * (ht (jInv W) + log p ^ 3)

def DiscrFinrankPrimeStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) (h : ℝ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → IsAbelianHeightsEqZeroPred6 W₁ W₂ → p.Prime → IsCoreArithmeticPropPred94 W₁ W₂ p → h = ht (jInv W₁) + ht (jInv W₂) →
      (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
        wittSubspaceDef_546 (finrank ℚ F) |(NumberField.discr F : ℝ)| h * (h + log p ^ 3)

noncomputable def discrMatrixDef (τ : ℍ) : ℂ := ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

def CoreArithmeticNs3616 (X : Matrix (Fin 2) (Fin 2) ℤ) (τ₁ τ₂ : ℍ) : Prop :=
  0 < X.det ∧ (X 0 0 : ℂ) * τ₁ + X 0 1 = (X 1 0 * τ₁ + X 1 1) * τ₂

def IsMatrixPrimeNormExistsPred2 (f : ℍ → ℍ → ℂ) (τ₁ τ₂ : ℍ) (μ : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ → dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ →
    ‖f z₁ z₂‖ ≤ C * ρ ^ μ

variable {p : ℕ} [Fact p.Prime]

def SchemesCurvesNs516 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∨ ∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ

def CombinatoricsGraphNs160 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  X.map ((↑) : ℤ → ZMod p) ≠ 0 ∧ 0 < X.det ∧
    ((X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∧ X.det ^ 2 ≤ p ∨
    (∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ) ∧ X.det ^ 2 ≤ p ^ 3)

def PolynomialRingsNs2194 (p A : ℕ) (f : ℍ → ℂ) (φ : ℕ → ℂ) : Prop :=
  MDiff f ∧ ∀ τ : ℍ, HasSum (fun n => φ n * Function.Periodic.qParam p τ ^ n)
    (Function.Periodic.qParam p τ ^ A * f τ)

structure ConvexMeasureNs256 (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → matrixZmodPrimeDef p) (n : ℕ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p)
    (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ i, PolynomialRingsNs2194 p A (b i) fun k => β i k
  prop_fld_472 : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  convex_measure_eq_of_cont_lem_46 : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  matrix_linear_le_of_mvpoly_poly_lem_2 : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, CombinatoricsGraphNs160 ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : matrixZmodPrimeDef p) (G : MvPowerSeries (Fin 2) (matrixZmodPrimeDef p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N)
  order : ∀ ψ (τ₁ τ₂ : ℍ) (s : Finset (Matrix (Fin 2) (Fin 2) ℤ)), ψ.det = t →
    (∀ X ∈ s, CombinatoricsGraphNs160 ψ X ∧ CoreArithmeticNs3616 X τ₁ τ₂ ∧ -X ∉ s) → ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ →
      dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ → ‖R ψ z₁ z₂‖ ≤ C * ρ ^ (N * s.card)
  ne_zero : ∀ ψ τ₁ τ₂, ψ.det = t → (∀ X, CoreArithmeticNs3616 X τ₁ τ₂ → SchemesCurvesNs516 ψ X →
    ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1) → R ψ τ₁ τ₂ ≠ 0
  size : ∀ ψ τ₁ τ₂, ψ.det = t → log ‖R ψ τ₁ τ₂‖ ≤
    10 ^ 30 * N * (log⁺ ‖discrMatrixDef τ₁‖ + log⁺ ‖discrMatrixDef τ₂‖ + log p ^ 3)

def SchemesCurvesNs854 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 37 ≤ p → t ≠ 0 → ∃ N A r b β n m R, ConvexMeasureNs256 t N A r b β n m R

end Corollaries
