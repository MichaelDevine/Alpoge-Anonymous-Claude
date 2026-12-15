module
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232
public import Proofs.ArtinGalois.CoreArithmeticNs3454ConvexMeasureExists

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open NumberField Module Polynomial Corollaries.Curves

def PlaneModel : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], MatrixLinearNs232 F K → Corollaries.Curves.genus F K = g → ∃ (G : F[X][X]) (t y : K), Corollaries.Curves.IsModel G t y ∧ DegreeLe G n

def ArtinGaloisNs1676 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], MatrixLinearNs232 F K → ArtinGaloisStruct84 F K

def IsDiscrFinrankLogExistsPred28 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    MatrixLinearNs232 F K → Corollaries.Curves.genus F K = g → ∀ (G : F[X][X]) (t y : K), Corollaries.Curves.IsModel G t y → DegreeLe G n →
      {O ∈ points_2 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        AbcStatement.ht a ≤ A * (height_2 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def IsFinrankNcardValExistsPred (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    MatrixLinearNs232 F K → Corollaries.Curves.genus F K = g → ∀ (G : F[X][X]) (t y : K), Corollaries.Curves.IsModel G t y → DegreeLe G n →
      ∀ J : ℝ, height_2 G ≤ J →
        (N : ℕ∞) < {O ∈ points_2 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          AbcStatement.ht a ≤ A * J}.encard →
        ∃ (G' : F[X][X]) (t' y' : K), Corollaries.Curves.IsModel G' t' y' ∧ DegreeLe G' n₀ ∧
          height_2 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def FinrankNcardValStruct : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], MatrixLinearNs232 F K →
  ∀ t : K, Transcendental F t → ∀ Z : Set F,
    {O ∈ points_2 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K * Z.encard

def IsArtinGaloisEqPred838 : Prop := ArtinGaloisNs1676 → FinrankNcardValStruct4 → FinrankNcardValStruct

def IsFinrankNcardAbsExistsPred2 : Prop := ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {a : F | AbcStatement.ht a ≤ B}.encard ≤ k

def IsArtinGaloisEqPred330 : Prop := Arithmetic2.PolynomialRingsNs518.IsLogHeightFinrankNcardExistsPred → IsFinrankNcardAbsExistsPred2

def IsWittSubspaceEqPred328 : Prop := PlaneModel → FinrankNcardValStruct → IsFinrankNcardAbsExistsPred2 → (∀ d : ℕ, IsDiscrFinrankLogExistsPred28 {d}) →
  (∀ d : ℕ, IsFinrankNcardValExistsPred {d}) → IsNcardExistsPred

def IsWittSubspaceEqPred1478 : Prop := PlaneModel → IsDiscrFinrankLogExistsPred28 Set.univ → IsFinrankNcardValExistsPred Set.univ → IsDiscrFinrankLogExistsPred10

end Arithmetic2.CoreArithmeticNs3454
