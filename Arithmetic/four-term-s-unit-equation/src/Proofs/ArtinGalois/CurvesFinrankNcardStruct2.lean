module
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232
public import Proofs.WittSubspace.CoreArithmeticNs1128DefsMatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

def FinrankNcardStruct2 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  MatrixLinearNs232 F K → 2 ≤ genus F K → (points_2 F K).encard ≤ G (genus F K + finrank ℚ F)

def DiscrFinrankLogStruct32 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  MatrixLinearNs232 F K → 2 ≤ genus F K → G (genus F K) < (points_2 F K).encard →
    ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P (G (genus F K)) ∧
      height_2 P ≤ G (genus F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsFinrankNcardAbsEqZeroPred (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K), MatrixLinearNs232 F K → 2 ≤ genus F K → IsModel P t y → DegreeLe P n → P.IsPrimitive →
    {p : F × F | P.evalEval p.1 p.2 = 0}.encard ≤ G (n + finrank ℚ F)

def DiscrFinrankLogStruct6 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (T : Set F) (H : ℝ), IntermediateField.adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, AbcStatement.ht x ≤ H) →
    Real.log |(discr F : ℝ)| ≤ G (finrank ℚ F) * (1 + H)) ∧
  ∀ H : ℕ, {x : F | AbcStatement.ht x ≤ H}.encard ≤ G (finrank ℚ F + H)

def CombinatoricsGraphNs374 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → DiscrFinrankLogStruct6 G'

def IsWittSubspaceEqPred988 : Prop := ∀ G G' : ℕ → ℕ, CoreArithmeticNs78 5 G G' →
  (IsWittSubspaceEqPred96 G → DiscrFinrankLogStruct32 G') ∧ (IsWittSubspaceLePred134 G → FinrankNcardStruct2 G' ∧ IsFinrankNcardAbsEqZeroPred G')

end Corollaries.Curves
