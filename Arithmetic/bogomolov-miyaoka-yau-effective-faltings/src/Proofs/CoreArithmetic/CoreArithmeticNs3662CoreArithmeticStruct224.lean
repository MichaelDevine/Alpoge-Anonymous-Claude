import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearPred70

namespace Arithmetic2.CoreArithmeticNs3662

def CoreArithmeticStruct224 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
  (t : Ω), CoreArithmeticValuesNs L t → ∀ X : Frame Ω F, ∃ C : AbelianHeightsStateNs L F t, C.X = X

def CoreArithmeticStruct128 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  [MatrixLinearNs232 Ω F] (t : Ω), CoreArithmeticValuesNs L t → 2 ≤ genus Ω F → ∀ (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t),
    ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel X b.1 M ∧ S.IsMatrixLinearIffPred42 ∧ S.ComplexAnalyticNs122

def IsCoreArithmeticEqPred2592 : Prop := IsMatrixLinearPropPred70 fun _ _ _ _ _ _ _ _ _ _ C => MatrixLinearLocalNs (C.ν 1) (C.X.R 1 0) ∧
  submoduleDef_78 (C.ν 1) (C.X.R 1 0) = C.la ∧ ∀ n ≥ (1 : ℤ), submoduleDef_78 (C.ν n) (C.X.R n 0) =
    (6 * n ^ 2 - 6 * n + 1) * submoduleDef_78 (C.ν 1) (C.X.R 1 0) - n * (n - 1) / 2 * C.deriv_eq_zero_lem

namespace Variants

def IsCoreArithmeticExistsPred176 : Prop := IsMatrixLinearPropPred62 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ x, M.sp x ∉ S.convexMeasureDef_14 → ∀ k ≥ (1 : ℤ),
  ∀ y ∈ S.CoreArithmeticStepNs2 1 (M.push (Finsupp.single x k)),
    ∃ q ∈ X.R 1 (Finsupp.single x k), (∀ i, M.val_le_lem_110 X 1 i q ≤ 1) ∧ M.norm_le_lem_972 X 1 q = y

def IsCoreArithmeticEqPred2660 : Prop := IsMatrixLinearPropPred70 fun _ _ _ _ _ _ _ _ _ _ C => MatrixLinearLocalNs (C.ν 1) (C.X.R 1 0)

end Variants

end Arithmetic2.CoreArithmeticNs3662
