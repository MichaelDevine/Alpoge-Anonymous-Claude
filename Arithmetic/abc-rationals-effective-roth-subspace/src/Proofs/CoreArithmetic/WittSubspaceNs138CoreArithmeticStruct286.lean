import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart4
import Proofs.AbelianHeights.WittSubspaceNs138PolynomialRingsNs116
import Proofs.PolynomialRings.WittSubspaceNs138PolynomialRingsNs1506
import Proofs.WittSubspace.EffectiveFormTangent2Part2
import Proofs.WittSubspace.WittSubspaceNs86MvpolyPolyInf
import Proofs.CoreArithmetic.AbcStatementTowerPart2

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

structure CoreArithmeticStruct286 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296
  height : MatrixLinearNs1300 Arithmetic2.V.EffectiveForm.IsSumLePred28
  root : MatrixLinearNs1300 Arithmetic2.V.EffectiveForm.Lang.AbelianHeightsNs158
  kernel : MatrixLinearNs1300 PolynomialRingsNs1506
  inverse : MatrixLinearNs1300 PolynomialRingsNs1234
  parameters : IsPolynomialRingsEqPred690
  factor : IsPolynomialRingsEqPred1302
  generator : PolynomialRingsNs626
  model : IsPolynomialRingsEqPred744

variable (s : CoreArithmeticStruct286) (a : ℕ)
include s

theorem core_arithmetic_eq_lem_11902 {P : (ℕ → ℕ) → Prop} (h : MatrixLinearNs1300 P) (j : ℕ) : P (artinGaloisDef_40 a (j + 1)) :=
  h a _ _ (core_arithmetic_eq_lem_17012 s.witt_subspace_eq_of_mvpoly_poly_lem_350 j.succ_pos)

theorem core_arithmetic_eq_lem_9884 (j : ℕ) : PolynomialRingsNs1758 a (artinGaloisDef_40 a (j + 2)) :=
  s.parameters a _ _ (core_arithmetic_eq_lem_17012 (i := 1) s.witt_subspace_eq_of_mvpoly_poly_lem_350 (by omega)) (core_arithmetic_eq_lem_11902 s a s.kernel 0)

theorem core_arithmetic_eq_lem_5068 : AbelianHeightsNs20 a (artinGaloisDef_40 a 3) :=
  s.generator a _ _ (core_arithmetic_eq_lem_17012 (i := 2) s.witt_subspace_eq_of_mvpoly_poly_lem_350) (core_arithmetic_eq_lem_11902 s a s.height 1)
      (core_arithmetic_eq_lem_9884 s a 0)
    (s.factor a _ _ (core_arithmetic_eq_lem_17012 (i := 1) s.witt_subspace_eq_of_mvpoly_poly_lem_350) (core_arithmetic_eq_lem_11902 s a s.root 0)
        (core_arithmetic_eq_lem_11902 s a s.height 0))

theorem core_arithmetic_eq_lem_18778 (lift : MatrixLinearNs1236.PolynomialRingsNs14.IsMvpolyPolyExistsPred24)
    (free : ExplicitBounds.ArtinGaloisNs3096.ArtinGaloisStruct378)
    (covers : ExplicitBounds.ArtinGaloisNs3096.IsMvpolyPolyEqZeroPred8) : CoreArithmeticNs3494 (artinGaloisDef_40 a 4) (IsMvpolyPolySumNeZeroPred8 a) := fun _ h =>
  s.model lift free covers a _ _ (convex_measure_le_lem_3640 s.witt_subspace_eq_of_mvpoly_poly_lem_350 h) (core_arithmetic_eq_lem_11902 s a s.height 2)
      (core_arithmetic_eq_lem_9884 s a 1)
    (core_arithmetic_eq_lem_5068 s a) (core_arithmetic_eq_lem_11902 s a s.inverse 2)

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
