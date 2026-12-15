module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part2

@[expose] public section

namespace Corollaries

def MatrixDetPrimeStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    ∀ e, IsInjZmodEqZeroPred W p e → ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
      ∀ σ (M : Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ v, schemesCurvesDef_452 W σ (e v) = e (M.mulVec v)) →
        σ ζ = ζ ^ M.det.val

end Corollaries
