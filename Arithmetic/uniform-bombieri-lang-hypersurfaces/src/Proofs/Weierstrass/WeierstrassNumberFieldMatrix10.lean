module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly5

@[expose] public section

namespace AuxNs3019

def weierstrassNumberFieldMatrixDef_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    ∀ e, weierstrassZmodDef_3 W p e → ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
      ∀ σ (M : Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ v, aux_sym_5431 W σ (e v) = e (M.mulVec v)) →
        σ ζ = ζ ^ M.det.val

end AuxNs3019
