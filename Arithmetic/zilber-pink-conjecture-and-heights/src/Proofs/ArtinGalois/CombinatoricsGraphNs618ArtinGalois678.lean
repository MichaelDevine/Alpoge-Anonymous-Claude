module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois996
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardEq
public import Proofs.CoreArithmetic.FieldDigitsZmodZmodLe
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2172
variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364)

def N₀ : ℕ := ∏ Q ∈ D.Qs, (Q : ℕ)

def M (α : κ) : ℕ := D.N₀ * D.u α

def Ω (α : κ) : ℕ := w.m0 * D.M α

def P₂ : Finset (CoreArithmeticNs226 L) := IsPrimeAbsPrimeIffPred D.Qs

open Classical in
def artinGaloisDef_678 (α : κ) (p : CoreArithmeticNs226 L) : ℝ := if p ∈ D.Ps then D.s α p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def idealDef_12 (p : CoreArithmeticNs226 L) : ℝ := if p ∈ D.Ps then D.val_fld_2002 p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def idealDef_218 (p : CoreArithmeticNs226 L) : Ideal (𝓞 L) :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)}
  else Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

abbrev CoreArithmeticNs706 (α : κ) : Type := (w.D → ZMod (D.v₁ * D.v' α)) × convexMeasureDef_696 w.D w.m0

def artinGaloisDef_122 (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) (i : κ × Fin D.N) : towerBound → 𝓞 L :=
  w.artinGaloisDef_1058 1 fun o => zmodDef_256 w.m0 (D.M i.1) (X i o)

def artinGaloisDef_352 (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) (i : κ × Fin D.N) (o : towerBound) : D.CoreArithmeticNs706 i.1 :=
  zmodDef_220 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o)

def artinGaloisDef_1000 (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) (p : CoreArithmeticNs226 L) (i : κ × Fin D.N) (o : towerBound) :
    PrimeZmodPrimeStruct p.1.P × D.CoreArithmeticNs706 i.1 :=
  (p.1.ι (D.artinGaloisDef_122 X i o), D.artinGaloisDef_352 X i o)

def artinGaloisDef_860 (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) (i : κ × Fin D.N) (o : towerBound) : convexMeasureDef_696 w.D D.N₀ × D.CoreArithmeticNs706 i.1 :=
  (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) D.N₀ (D.artinGaloisDef_122 X i o), D.artinGaloisDef_352 X i o)

def IsCoeffExistsPred14 (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) : w.W.M.F := IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => D.artinGaloisDef_860 X i o

open Classical in
def artinGaloisDef_1078 (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) (p : CoreArithmeticNs226 L) : w.W.M.F :=
  if p ∈ D.Ps then coreArithmeticDef_1216 w.W (D.artinGaloisDef_1000 X p) (fun i => (D.s i.1 p).toNNReal) else D.a₂.toNNReal • D.IsCoeffExistsPred14 X

open Classical in
def ν (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) : w.ConvexMeasureNs := artinGaloisDef_996 (D.Ps ∪ D.P₂) (D.artinGaloisDef_1078 X)

end ArtinGaloisNs2172
end AnalyticZeroFree.Field.Quantitative
