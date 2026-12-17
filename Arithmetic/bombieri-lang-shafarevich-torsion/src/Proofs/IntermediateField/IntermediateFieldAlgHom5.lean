import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly48

set_option autoImplicit false
namespace aux_sym_9017
open GT

def auxDef_13971 : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
  {W : IntermediateField k K | auxDef_13048 k W}.Finite
def AuxNs8 : Prop := ∀ (k K W : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Field W] [Algebra k W],
  (⊤ : IntermediateField k K).FG → auxDef_13048 k W → Finite (W →ₐ[k] K)

end aux_sym_9017
