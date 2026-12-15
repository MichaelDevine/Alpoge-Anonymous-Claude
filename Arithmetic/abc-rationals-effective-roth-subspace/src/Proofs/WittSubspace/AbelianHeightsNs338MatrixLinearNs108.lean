import Proofs.LinearRecurrence.AbelianHeightsNs338SymbolsPolyMatrixCoeff

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Polynomial NumberField

def MatrixLinearNs108 {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((sumDef_18 (WittSubspaceNs940.coeffDef_90 d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (sumDef_18 (WittSubspaceNs940.coeffDef_90 d x₀))))

def IsMvpolyPolyCoeffEqZeroPred2 {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ linearRecurrenceDef_122 γ, PowerSeries.coeff 0 f = 0 → f = 0

def polynomialRingsDef_630 {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def FinrankCoeffProdStruct : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  IsMvpolyPolyCoeffEqZeroPred2 (WittSubspaceNs940.coeffDef_90 d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    sumDef_18 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (MatrixLinearNs108 x₀ u)

def ArtinGaloisNs2506 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ)
    (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      IsMvpolyPolyCoeffEqZeroPred2 (WittSubspaceNs940.coeffDef_90 d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) u f : F) ≤ 1) →
    w (MatrixLinearNs108 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (MatrixLinearNs108 x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ 𝒮, MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f ≠ 0 → padicNorm q (polynomialRingsDef_630
            (WittSubspaceNs940.coeffDef_90 d x₀) u f - ρ * padicValRat q (MvPolynomial.eval
                (WittSubspaceNs940.coeffDef_90 d x₀) f)) < 1) →
        w x₀ = 1 → w (MatrixLinearNs108 x₀ u) < 1

def FinrankLinIndepMatrixStruct : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d →
      LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (WittSubspaceNs940.coeffDef_90 d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (MatrixLinearNs108 x₀ (v b))).det ≠ 0

def WittSubspaceNs782 : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, IsIdealNormIdealMatrixExistsPred q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧
      IsIdealNormIdealMatrixExistsPred q x ((C' * V) a₀) ∧ ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def MvpolyPolyFinrankStruct44 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (WittSubspaceNs940.coeffDef_90 d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f ∧ ∀ b, V b l / x l =
      polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) (v b) f) →
  IsInfPlaceFinPlaceFinrankExistsPred4 x V (s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| /
      d) - wittSubspaceDef_38 d)

def CombinatoricsGraphNs50 : Prop := PolynomialRingsNs2050 → CoeffNatDegProdStruct → FinrankCoeffProdStruct
def PolynomialRingsNs794 : Prop := PolynomialRingsNs2050 → FinrankCoeffProdStruct → PrimeCoeffNatDegStruct → CoeffNatDegStruct4 →
    ArtinGaloisNs2506
def MatrixLinearNs548 : Prop := FinrankCoeffProdStruct → FinrankLinIndepMatrixStruct
def IsWittSubspaceEqPred1454 : Prop := ArtinGaloisNs2506 → FinrankLinIndepMatrixStruct → WittSubspaceNs782 → MvpolyPolyFinrankStruct44
def PolynomialRingsNs228 : Prop := PolynomialRingsNs2050 → MvpolyPolyFinrankStruct44 → CoreArithmeticNs138

theorem witt_subspace_prop_lem_626 (h₀ : PolyDerivStruct) (h₁ : PolynomialRingsNs2050) (h₂ : CombinatoricsGraphNs658) (h₃ : ProdStruct6)
    (h₄ : LinearRecurrenceNs122)
    (h₅ : IsLinearRecurrenceEqPred182) (h₆ : CombinatoricsGraphNs50) (h₇ : PolynomialRingsNs794) (h₈ : MatrixLinearNs548)
    (h₉ : WittSubspaceNs782)
    (h₁₀ : IsWittSubspaceEqPred1454) (h₁₁ : PolynomialRingsNs228) : CoreArithmeticNs138 :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have core_arithmetic_prop_of_finrank_compact_lem := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ core_arithmetic_prop_of_finrank_compact_lem roots.1 roots.2) (h₈ core_arithmetic_prop_of_finrank_compact_lem) h₉)

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
