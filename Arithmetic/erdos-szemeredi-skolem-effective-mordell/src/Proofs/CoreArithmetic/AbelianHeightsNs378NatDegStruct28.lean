module
public import Proofs.AbelianHeights.AbelianHeightsNs378AbelianHeights306

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Polynomial Corollaries.Curves

def NatDegStruct28 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → 0 < f.natDegree → IsModel (X ^ 2 - C f) t y → MatrixLinearNs232 k K

def NatDegStruct : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → y ^ 2 = aeval t f → y ≠ 0 →
      LinearRecurrenceNs k t y⁻¹ ∧ LinearRecurrenceNs k t (t * y⁻¹)

def NatDegStruct34 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → IsModel (X ^ 2 - C f) t y → MatrixLinearNs232 k K ∧ 2 ≤ genus k K

def IsCoreArithmeticEqPred2076 : Prop :=
  ArtinGaloisNs2778 → LinIndepSubmoduleBijStruct → NatDegStruct28 → NatDegStruct → NatDegStruct34

def IsCoreArithmeticEqPred2276 : Prop :=
  SchemesCurvesNs184 → NatDegStruct34 → ∀ G : ℕ → ℕ, IsFinrankNcardAbsEqZeroPred G → IsNcardNatDegLePred (G 7)

end Corollaries.AbelianHeightsNs378
