import Proofs.CoreArithmetic.JMatrixLinearNs718

namespace PureShimuraBounds.J
def ArtinGaloisNs934 (F : Sc) : Prop := ∀ R, ack 7 R ≤ F R
theorem core_arithmetic_eq_lem_21820 : MatrixLinearNs718 7 0 ArtinGaloisNs934 := fun _ _ l R => (core_arithmetic_le_lem_6344 7 R).trans (l R)
def MonoAbsStruct (F : Sc) : Prop := ∀ R, ack 8 R ≤ F R
theorem core_arithmetic_eq_lem_17608 : MatrixLinearNs718 8 0 MonoAbsStruct := fun _ _ l R => (core_arithmetic_le_lem_6344 8 R).trans (l R)
def IsCoreArithmeticLePred148 (F : Sc) : Prop := ∀ R, ack 9 R ≤ F R
theorem core_arithmetic_eq_lem_2572 : MatrixLinearNs718 9 0 IsCoreArithmeticLePred148 := fun _ _ l R => (core_arithmetic_le_lem_6344 9 R).trans (l R)
def IsCoreArithmeticLePred56 (F : Sc) : Prop := ∀ R, ack 10 R ≤ F R
theorem core_arithmetic_eq_lem_3886 : MatrixLinearNs718 10 0 IsCoreArithmeticLePred56 := fun _ _ l R => (core_arithmetic_le_lem_6344 10 R).trans (l R)
end PureShimuraBounds.J
