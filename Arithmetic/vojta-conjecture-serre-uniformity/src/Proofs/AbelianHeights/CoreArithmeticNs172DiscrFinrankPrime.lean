module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part2
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups ModularForm Manifold Classical

def DiscrFinrankPrimeStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) (h : ℝ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → IsAbelianHeightsEqZeroPred6 W₁ W₂ → 2 ≤ p → IsCoreArithmeticPropPred94 W₁ W₂ p → h = ht (jInv W₁) + ht (jInv W₂) →
      (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
        wittSubspaceDef_546 (finrank ℚ F) |(NumberField.discr F : ℝ)| (h + log p) ^ 2 * matrixCardZmodDef p *
          (h + log p ^ 3)

variable {p : ℕ} [Fact (1 < p)]

def SchemesCurvesNs516 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∨ ∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ

def CombinatoricsGraphNs160 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  X.map ((↑) : ℤ → ZMod p) ≠ 0 ∧ 0 < X.det ∧
    ((X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∧ X.det ^ 2 ≤ p ∨
    (∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ) ∧ X.det ^ 2 ≤ p ^ 3)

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
    10 ^ 30 * N * matrixCardZmodDef p * (log⁺ ‖discrMatrixDef τ₁‖ + log⁺ ‖discrMatrixDef τ₂‖ + log p ^ 3)

def SchemesCurvesNs854 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (t : ZMod p), 100 ≤ p → IsUnit t → ∃ N A r b β n m R, ConvexMeasureNs256 t N A r b β n m R

end Corollaries.CoreArithmeticNs172
