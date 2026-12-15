import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs2322

set_option autoImplicit false
namespace UniformBounds
open GT

def IsNcardAbsLePred36 : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
  {W : IntermediateField k K | GeneralType k W}.Finite
def PolynomialRingsNs4 : Prop := ∀ (k K W : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Field W] [Algebra k W],
  (⊤ : IntermediateField k K).FG → GeneralType k W → Finite (W →ₐ[k] K)

end UniformBounds
