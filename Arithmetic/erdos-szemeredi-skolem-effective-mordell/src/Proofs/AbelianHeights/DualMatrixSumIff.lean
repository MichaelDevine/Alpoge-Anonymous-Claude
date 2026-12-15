import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves368
import Proofs.ArtinGalois.CoreArithmeticNs2796SumExists54
import Proofs.ArtinGalois.ArtinGaloisNs2628PrimeSpectrumIdeal

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 NumberField Module Height

def IsMatrixSumIffPred2 {g : ℕ} (L : AddSubgroup (PolynomialRingsStruct384 (Fin g))) (φ : Fin 8 → PolynomialRingsStruct384 (Fin (8 * g)) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)) : Prop :=
  ∃ a : Matrix (Fin 4) (Fin 4) ℤ, ∀ b, b ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ ↔ ∀ i : Fin 4,
    LinearRecurrenceNs14 L (φ (i.castAdd 4) b) ∧ φ (i.natAdd 4) b - ∑ j, a i j • φ (j.castAdd 4) b ∈ L

def ArtinGaloisNs632 : Prop := ∀ (K M : AlgClosureLoc10) (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) (ε : ℚ → AlgebraicNumbers) (g : ℕ) (X : Ab M e ε (Fin g))
  (π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A), CoreArithmeticNs1276 A X π →
    ∃ W φ l, CoreArithmeticNs1252 X π W φ l ∧ (∀ γ, SchemesCurvesNs450 A ε γ → SchemesCurvesNs922 ε π φ γ) ∧ IsMatrixSumIffPred2 π.ker φ

def IsMatrixEqPred28 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) c ε θ,
  MatrixLinearNs1644 (algebraMap ArtinGaloisStruct462 ℂ) Ω c ε θ → SchemesCurvesNs270 Ω

def SchemesCurvesNs376 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (K M : AlgClosureLoc10) [NumberField K] (A : AbelianVariety K) (ε : ℚ → AlgebraicNumbers) (g : ℕ)
  (X : Ab M (algebraMap ArtinGaloisStruct462 ℂ) ε (Fin g)) π, CoreArithmeticNs1276 (⟨A.toOver, A.grp, A.proper, A.integral⟩ : SchemesCurvesNs602 K) X π →
    ∃ m u, 0 < m ∧ CombinatoricsGraphNs134 A (algebraMap K ArtinGaloisStruct462) X.Ω m u ∧
      ∀ b : PolynomialRingsStruct384 (Fin g), Dual.convex_measure_exists_lem_240 X.Ω (Sum.elim b.1 b.2) ∈ u.ker ↔ b ∈ π.ker

def CoreArithmeticNs2770 : Prop := ∀ (g l : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
  (L : AddSubgroup (PolynomialRingsStruct384 (Fin g))) (φ : Fin 8 → PolynomialRingsStruct384 (Fin (8 * g)) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)) (Λ : AddSubgroup (Fin g → ℂ)),
  MatrixLinearNs1282 Ω → MatrixLinearNs1282 W → MatrixLinearNs62 W Ω φ l → (∀ x : Fin 8 → PolynomialRingsStruct384 (Fin g), ∃ b, ∀ i, φ i b = x i) → IsMatrixSumIffPred2 L φ →
  (∀ z ∈ Λ, MatrixLinearNs2484 Ω 1 z) → (∀ b : PolynomialRingsStruct384 (Fin g), Dual.convex_measure_exists_lem_240 Ω (Sum.elim b.1 b.2) ∈ Λ ↔ b ∈ L) → ∃ T, IsMatrixPropPred8 Ω Λ W T

def ArtinGaloisNs236 : Prop := ∀ (g R : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
  (y : CoreArithmeticNs3768 g R → L), matrixDef_668 R W ≠ 0 → IsAbelianHeightsExistsPred10 i (matrixDef_668 R W) y →
    IsLogHeightFinrankExistsPred6 W R (2 * logHeight y / finrank ℚ L)

def abelianHeightsDef_84 (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let D := ArtinGaloisNs2628.IsFinrankNeZeroPred (g + R g n + d)
  (4 * g + 1) * (D.factorial + ArtinGaloisNs2628.IsPrimeSpectrumIdealFinrankLePred2 D) + C (8 * g + n + R g n + D)

def CoreArithmeticNs1910 : Prop := CoreArithmeticNs3110 → ArtinGaloisNs632 → IsMatrixEqPred28 → SchemesCurvesNs376 → CoreArithmeticNs2770 → ArtinGaloisNs236 →
  ∀ (M₁ R : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Monotone C → (MatrixLinearNs2836.IsLogHeightDiscrFinrankLePred M₁ fun g n M d => C (g + n + M + d)) →
    (∀ g n, 0 < R g n ∧ 8 ∣ R g n ∧ M₁ (8 * g) n ∣ R g n) → IsPrimeSpectrumMatrixSumExistsPred R (abelianHeightsDef_84 R C)

end Arithmetic2.AbelianHeights.Dual
