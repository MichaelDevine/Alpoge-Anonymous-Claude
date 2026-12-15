module
public import Proofs.MatrixLinear.CoreArithmeticNs758ConvexMeasureNs1584

@[expose] public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

def IsCoreArithmeticExistsPred188 : Prop :=
  ∃ (F : MatrixLinearNs1642 ℤ (RatFunc ℚ) 0) (i : F.Open) (E : Fin 0 → F.val_fld_2828),
    F.den i * F.minor E = 1 ∧ ∀ (k : Type) [Field k], Nonempty (F.MatrixLinearNs112 k)

def IsCoreArithmeticEqPred902 : Prop := MatrixLinearNs8.MvpolyPolyIdealStruct190 → IsCoreArithmeticExistsPred188

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
