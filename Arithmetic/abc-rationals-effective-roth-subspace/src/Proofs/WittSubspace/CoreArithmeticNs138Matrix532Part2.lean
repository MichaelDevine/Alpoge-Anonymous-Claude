import Proofs.WittSubspace.AbelianHeightsNs338MatrixLinearNs108
import Proofs.ArtinGalois.WittSubspaceNs940GaloisCardStruct

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open Polynomial NumberField IsDedekindDomain PolynomialRingsNs1930.AbelianHeightsNs338

def matrixDef_532 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (AbelianHeightsNs338.MatrixLinearNs108 x₀ (u a))

def valPrimeSpectrumDef_2 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
              1 then 1 - 1 / (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) : ℝ) else 1

def CoreArithmeticNs2298 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ)
  (u u' : Fin d → ℚ), AbelianHeightsNs338.MatrixLinearNs108 x₀ (c • u + u') = (c : F) * AbelianHeightsNs338.MatrixLinearNs108 x₀ u + AbelianHeightsNs338.MatrixLinearNs108 x₀ u'

def MatrixDetStruct32 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (matrixDef_532 x₀ ψ (C * v)).det = (C.det : L) * (matrixDef_532 x₀ ψ v).det

def PrimeSpectrumMatrixDetStruct2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), WittSubspaceNs940.LiesOver2 w q →
      (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ WittSubspaceNs940.wittSubspaceDef_478 w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ WittSubspaceNs940.wittSubspaceDef_478 w q N.det

def CombinatoricsGraphNs990 : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def PrimeSpectrumFinrankStruct4 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → WittSubspaceNs940.LiesOver2 w q → x₀ ≠ 0 → x₀ ≠ 1 → IsMvpolyPolyCoeffEqZeroPred2 (WittSubspaceNs940.coeffDef_90 d
      x₀) u γ →
      AbelianHeightsNs338.MatrixLinearNs108 x₀ u ≠ 0 →
  let 𝒮 := linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) u f) ≤ 1) →
    WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) (ψ x₀) - d * (padicValNat q d.factorial +
        Real.logb q (4 * d * 4 ^ d)) ≤
      WittSubspaceNs940.wittSubspaceDef_478 w q (ψ (AbelianHeightsNs338.MatrixLinearNs108 x₀ u)) ∧
    (d < q → WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) (ψ x₀) ≤ WittSubspaceNs940.wittSubspaceDef_478
        w q (ψ (AbelianHeightsNs338.MatrixLinearNs108 x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f ≠
        0 →
      padicNorm q (polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) u f - ρ * padicValRat q
      (MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f)) < 1) → w.valuation L (ψ x₀) = 1 → ∀ P :
        HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
            1 / (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) : ℝ) ≤ WittSubspaceNs940.wittSubspaceDef_478 w q (ψ (AbelianHeightsNs338.MatrixLinearNs108
                x₀ u)))

def IsMatrixPropPred12 {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (WittSubspaceNs940.coeffDef_90 d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f ∧ ∀ b, V b l / x l =
          polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) (v b) f

def PrimeSpectrumMatrixDetStruct : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ)
  (C : Matrix (Fin s) (Fin s) ℚ),
  IsMatrixPropPred12 d s e x₀ v x V → WittSubspaceNs940.LiesOver2 w q → d < q →
      (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (matrixDef_532 x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, IsIdealNormIdealMatrixExistsPred q x ((C * V) a)) →
    ∑ a', (WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) (ψ a' x₀) - valPrimeSpectrumDef_2 (P a') q x₀) ≤
        WittSubspaceNs940.wittSubspaceDef_478 w q (matrixDef_532 x₀ ψ (C * v)).det

def PrimeSpectrumPadicValMatrixStruct : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  IsMatrixPropPred12 d s e x₀ v x V → WittSubspaceNs940.LiesOver2 w q → (matrixDef_532 x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
    (∀ a, IsIdealNormIdealMatrixExistsPred q x ((C * V) a)) → ∑ a', WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) (ψ
        a' x₀) - s *
      (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
          WittSubspaceNs940.wittSubspaceDef_478 w q (matrixDef_532 x₀ ψ (C * v)).det

def MatrixDetLogStruct4 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), IsMatrixPropPred12 d s e x₀ v x V → (matrixDef_532 x₀ ψ v).det ≠ 0 →
      C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', WittSubspaceNs940.linearRecurrenceDef_36 (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (matrixDef_532 x₀ ψ (C * v)).det‖

def PrimeSpectrumGaloisLogStruct : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F)
  (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, WittSubspaceNs940.LiesOver2 (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧
    (w q).valuation L (1 - g (σ x)) = 1) → AbcStatement.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 (w q) q) (g (σ
          x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, WittSubspaceNs940.linearRecurrenceDef_36
            (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def GaloisFinrankStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def WittSubspaceNs700 : Prop := GaloisFinrankStruct6 → FinrankLinIndepMatrixStruct → MatrixDetStruct32 → PrimeSpectrumMatrixDetStruct → PrimeSpectrumPadicValMatrixStruct →
  MatrixDetLogStruct4 → PrimeSpectrumGaloisLogStruct → WittSubspaceNs940.GaloisPrimeStruct6 → WittSubspaceNs940.GaloisIdealNormIdealStruct → WittSubspaceNs940.IsGaloisPrimeValIffPred →
      MvpolyPolyFinrankStruct44

def WittSubspacePadicNs : Prop := WittSubspaceNs782 → CoreArithmeticNs2298 → MatrixDetStruct32 → PrimeSpectrumFinrankStruct4 → PrimeSpectrumMatrixDetStruct2 → PrimeSpectrumMatrixDetStruct
def WittSubspaceNs618 : Prop := CoreArithmeticNs2298 → MatrixDetStruct32 → PrimeSpectrumFinrankStruct4 → PrimeSpectrumMatrixDetStruct2 → PrimeSpectrumPadicValMatrixStruct
def PolynomialRingsNs1446 : Prop := MatrixDetStruct32 → ArtinGaloisNs2506 → CombinatoricsGraphNs990 → MatrixDetLogStruct4
def WittSubspaceBaseNs : Prop := ArtinGaloisNs2506 → PrimeSpectrumFinrankStruct4
def AbelianHeightsNs222 : Prop := WittSubspaceNs940.GaloisPrimeStruct6 → WittSubspaceNs940.GaloisIdealNormIdealStruct → WittSubspaceNs940.IsGaloisPrimeNeZeroPred → PrimeSpectrumGaloisLogStruct
def IsWittSubspaceEqPred1350 : Prop := CoreArithmeticNs2298 → MatrixDetStruct32

structure WittSubspaceStruct310 : Prop where
  linear : CoreArithmeticNs2298
  mul : IsWittSubspaceEqPred1350
  order : PrimeSpectrumMatrixDetStruct2
  arch : CombinatoricsGraphNs990
  place : WittSubspaceBaseNs
  core_arithmetic_prop_of_prime_lem_8 : WittSubspacePadicNs
  schemes_curves_eq_lem_2522 : WittSubspaceNs618
  infinity : PolynomialRingsNs1446
  avg : AbelianHeightsNs222
  frame : GaloisFinrankStruct6
  wittSubspaceDef_534 : WittSubspaceNs700

theorem witt_subspace_prop_lem_782 (s : WittSubspaceStruct310) (hP : WittSubspaceNs940.GaloisPrimeStruct6) (hC : WittSubspaceNs940.GaloisIdealNormIdealStruct) (hH :
    WittSubspaceNs940.IsGaloisPrimeNeZeroPred)
    (hR : WittSubspaceNs940.IsGaloisPrimeValIffPred) :
    IsWittSubspaceEqPred1454 := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.wittSubspaceDef_534 s.frame hM mul (s.core_arithmetic_prop_of_prime_lem_8 hL s.linear mul place s.order) (s.schemes_curves_eq_lem_2522 s.linear mul place s.order)
      (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
