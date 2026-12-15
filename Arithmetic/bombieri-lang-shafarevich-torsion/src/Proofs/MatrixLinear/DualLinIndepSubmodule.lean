module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace MatrixLinearRelationsNs

def LinIndepSubmoduleStruct : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L]
  (ι : Type) (x : ι → F), IsTranscendenceBasis L x →
    LinearIndependent F (fun i => KaehlerDifferential.D L F (x i)) ∧
      Submodule.span F (Set.range fun i => KaehlerDifferential.D L F (x i)) = ⊤

end MatrixLinearRelationsNs
end Arithmetic2.AbelianHeights.Dual
