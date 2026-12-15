import Proofs.LinearRecurrence.CoreArithmeticNs2434LinearRecurrenceEq
import Proofs.CoreArithmetic.PolynomialRingsNs10PolynomialRingsPred54

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162

theorem CoreArithmeticNs2434.core_arithmetic_eq_lem_11730 (s : LinearRecurrenceNs130.WittSubspaceNs1034) (e : WittSubspaceLawsNs2.IsMvpolyPolyDegLtPred4) (b : Genus.WittSubspaceStruct108) (p : CoreArithmeticStruct500) : CoreArithmeticNs2434.IsMvpolyPolyDegLtPred4 :=
  ⟨e.val_fld_2524, e.val_fld_2382, e.val_fld_3280, e.val_fld_4598,
    s.val_fld_3776 e.val_fld_2524 e.val_fld_2382 e.val_fld_3280 e.val_fld_4598 e.lattice (s.leading e.val_fld_3280 e.val_fld_4598),
    e.val_fld_3800, s.matrixLinearDef_136, e.val_fld_442, s.val_fld_1196 e.val_fld_2382 e.val_fld_4598 e.val_fld_442, s.avoid,
    s.val_fld_4252 e.val_fld_2524 e.val_fld_2382 e.val_fld_3280 s.avoid s.degenerate,
    s.matrix_linear_le_of_mvpoly_poly_lem_2 e.val_fld_2524 e.val_fld_2382 e.val_fld_4598 e.val_fld_442 s.val_fld_1642
      (s.frames e.val_fld_2524 e.val_fld_2382 e.val_fld_3280 e.val_fld_4598 e.val_fld_5672 e.family), b, p⟩

theorem PolynomialRingsNs10.core_arithmetic_eq_lem_11730 (s : WittSubspaceLawsNs2.WittSubspaceNs1034) (l : CoreArithmeticNs134) (x : ArtinGaloisDefsNs) (e : WittSubspaceLawsNs2.IsMvpolyPolyDegLtPred4) (b : Genus.WittSubspaceStruct108)
    (p : CoreArithmeticStruct500) : PolynomialRingsNs10.IsMvpolyPolyDegLtPred4 := by
  have form := s.val_fld_4122 e
  have dual := s.core_arithmetic_eq_lem_1738 e (s.val_fld_4076 e)
  have finite := s.val_fld_3514 l e dual (s.abelian_heights_le_lem_190 e)
  exact ⟨e, form, s.val_fld_1956 l e form dual finite (s.core_arithmetic_eq_lem_2864 l e), s.val_fld_5924 l e form dual, s.val_fld_6536 e form,
    s.val_fld_766 l (s.val_fld_2472 l x) (s.val_fld_2684 l) (s.val_fld_5870 l (s.tensor l)), s.positive l,
    s.IdealSurjStruct2 l e form dual (s.val_fld_2684 l) (s.matrixDef_80 l e form finite) (s.val_fld_2052 l), b, p⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
