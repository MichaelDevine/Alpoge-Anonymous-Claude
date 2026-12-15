import Proofs.CoreArithmetic.ArtinGaloisNs386SchemesCurves330
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticLe
import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

theorem core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4 :=
  have s := Field.core_arithmetic_prop_lem_2590
  have p := s.prime_abs_eq_lem s.closure
  ⟨s.closure, p, s.val_fld_2594 s.closure p, s.card_le_of_prime_lem_16 Genus.PolynomialRingsNs50.card_le_lem_4 s.closure p (s.val_fld_2594 s.closure p),
    Field.core_arithmetic_le_lem_5394, Field.ArtinGaloisNs386.schemes_curves_prop_lem_330⟩

theorem core_arithmetic_eq_lem_22174 : Field.ArtinGaloisNs386.WittSubspaceWeightsNs ∧ Field.ArtinGaloisNs386.IdealFinrankSubmoduleStruct :=
  ⟨Field.ArtinGaloisNs386.core_arithmetic_prop_lem_2590.slope Field.core_arithmetic_prop_lem_2590.closure, Field.ArtinGaloisNs386.core_arithmetic_prop_lem_2590.val_fld_2660 Genus.PolynomialRingsNs50.card_le_lem_4⟩

theorem core_arithmetic_exists_lem_426 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    ∃ B, FinPlaceDiscrFinrankStruct g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B :=
  ⟨_, (witt_subspace_iff_lem_38 _ _ _ _).1 (linearRecurrenceDef_120 s g pos le)⟩

end Arithmetic2.MilnorWood.ArtinGaloisNs490
