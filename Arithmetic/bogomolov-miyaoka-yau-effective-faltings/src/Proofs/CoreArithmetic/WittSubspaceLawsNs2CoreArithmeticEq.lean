import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq
import Proofs.PolynomialRings.MilnorWoodComp
import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

theorem core_arithmetic_eq_lem_11730 (s : LinearRecurrenceNs130.WittSubspaceNs1034) (l : CoreArithmeticNs134) (e : LinearRecurrenceNs130.IsMvpolyPolyDegLtPred4) (b : IsMvpolyPolyContEventuallyPred2) (c : Genus.PolynomialRingsNs50.ConvexMeasureNs20)
    (v : Core.IsMvpolyPolyDegLtPred4) (a : IsContExistsPred10) : IsMvpolyPolyDegLtPred4 := by
  have abelian_heights_eq_lem_3072 := s.val_fld_2382 s.val_fld_2524
  have discr := s.val_fld_4598 abelian_heights_eq_lem_3072 s.val_fld_3280
  have lattice := s.lattice s.val_fld_2524
  have leading := s.leading s.val_fld_3280 discr
  have family := s.family s.val_fld_2524
  have wittSubspaceDef_970 := s.wittSubspaceDef_970 l s.val_fld_3280
  exact ⟨s.val_fld_2524, abelian_heights_eq_lem_3072, s.val_fld_3280, discr, lattice, s.val_fld_5672 s.val_fld_2524 abelian_heights_eq_lem_3072 s.val_fld_3280 discr lattice leading,
    family, s.val_fld_3800 s.val_fld_2524 abelian_heights_eq_lem_3072 s.val_fld_3280 discr
      (s.val_fld_3776 s.val_fld_2524 abelian_heights_eq_lem_3072 s.val_fld_3280 discr lattice leading) family, wittSubspaceDef_970,
    s.val_fld_442 l e b s.val_fld_3280 discr wittSubspaceDef_970, c.core_arithmetic_eq_lem_24118.val_fld_4804, c.core_arithmetic_eq_lem_24118.root, c.core_arithmetic_eq_lem_24118.val_fld_5560,
    c.normalForm, c.val_fld_5428, e.val_fld_138, v.val_fld_614, v.val_fld_5310, v.dual, a⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
