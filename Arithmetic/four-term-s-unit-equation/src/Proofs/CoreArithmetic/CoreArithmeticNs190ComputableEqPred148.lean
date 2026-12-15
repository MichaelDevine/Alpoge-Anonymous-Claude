import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart7
import Proofs.CoreArithmetic.Arithmetic2Mono
import Proofs.WittSubspace.Arithmetic2DiscrLogAbs
import Proofs.MatrixLinear.ConstantTupleConstantSizeC
import Proofs.WittSubspace.FLogNorm

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2.WittSubspaceNs70

def IsComputableEqPred148 : Prop :=
  IsCoreArithmeticEqPred2144 → ComputableStruct6 → ∀ (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ), Computable supp_coeff_eq_lem_2 → Computable kf →
    Computable₂ fun d t => polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t))

def IsComputableEqPred20 : Prop :=
  IsCoreArithmeticEqPred2144 → ComputableStruct6 → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => coreArithmeticDef_1432 cF d t (J d t) (Q d t)

def IsComputableEqPred56 : Prop := IsCoreArithmeticEqPred2144 → ComputableStruct6 → Computable blockSize

def IsComputableEqPred82 : Prop := IsCoreArithmeticEqPred2144 → ComputableStruct6 → Computable ConstantTuple.constantSizeC

def IsComputableEqPred136 : Prop := IsCoreArithmeticEqPred2144 → ComputableStruct6 → Computable₂ Arithmetic2.F.wittSubspaceDef_370

end Arithmetic2.E.CoreArithmeticNs190
