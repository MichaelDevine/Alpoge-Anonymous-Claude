import Proofs.CombinatoricsGraph.TowerConstantsCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs3692CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs3692DiscrFinrankLog
import Proofs.LinearRecurrence.Torsion2DiscrFinrankPrime
import Proofs.CoreArithmetic.CountingFieldsDiscrFinrankPrime
import Proofs.CoreArithmetic.ArtinGaloisCoreNs2DiscrSumLe
import Proofs.CoreArithmetic.CoreArithmeticNs3692DiscrFinrankPrime
import Proofs.CoreArithmetic.CoreArithmeticNs3692DiscrFinrankAbs
import Proofs.CoreArithmetic.CoreArithmeticNs3692CoreArithmeticLt
import Proofs.ArtinGalois.ArtinGaloisNs2664SumEq2074
import Proofs.CoreArithmetic.CoreArithmeticNs3692DiscrLt2
import Proofs.ArtinGalois.CoreArithmeticNs3692CardLt6
import Proofs.MatrixLinear.MatrixLinearNs1614ZmodPrime26Part2
import Proofs.ArtinGalois.ArtinGaloisNs152ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs2216ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1128ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1518DerivIdealPrime
import Proofs.ArtinGalois.ArtinGaloisNs770ArtinGaloisMem

section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 Arithmetic2.Variants.ExplicitInequalities.Torsion2 CountingFieldsBounds.CoreArithmeticNs3692

theorem core_arithmetic_prop_lem_2152 (k : CoreArithmeticStruct526) (count : CoreArithmeticNs3692.IsExpCardNormExistsPred2 coreArithmeticDef_2012) :
    CountsFiveExponentials := by
  have core := CoreArithmeticNs3692.core_arithmetic_le_lem_4566 _ ArtinGaloisNs1054.ArtinGaloisNs48.matrix_linear_eq_lem_6118
      (CoreArithmeticNs3692.discr_finrank_prime_eq_zero_lem CoreArithmeticNs3692.artinGaloisDef_848 _ k.discriminant k.generated count)
  have h : UnramifiedOutsideWith fiveExponentialsConstant := fun d g m hm =>
    WittSubspaceNs38.core_arithmetic_prop_lem_1748 (core d g m hm) subset_rfl
        (CountingFieldsBounds.combinatorics_graph_le_lem_98 (core_arithmetic_eq_lem_16866.1 d g) (Nat.cast_nonneg m) _)
  exact ⟨h, CoreArithmeticNs3692.core_arithmetic_eq_lem_6352 _ h, CoreArithmeticNs3692.core_arithmetic_eq_lem_16900 _
      (CoreArithmeticNs3692.core_arithmetic_eq_lem_6352 _ h),
    CoreArithmeticNs3692.core_arithmetic_lt_lem_374 _ (ArtinGaloisNs1054.ArtinGaloisNs48.artin_galois_eq_lem_2912
        ArtinGaloisNs1054.ArtinGaloisNs48.artin_galois_eq_lem_3342 ArtinGaloisNs1054.ArtinGaloisNs48.artin_galois_eq_lem_3626) h,
            fun d l g hl K _ _ hK =>
      (CoreArithmeticNs3692.discr_lt_lem_2 _ (CoreArithmeticNs3692.artin_galois_eq_lem_9856 _
          ArtinGaloisNs1054.ArtinGaloisNs48.core_arithmetic_ne_zero_lem_522 ArtinGaloisNs1054.ArtinGaloisNs48.artin_galois_eq_lem_910 h) d
              l g hl K hK).trans
        (CountingFieldsBounds.combinatorics_graph_le_lem_98 (core_arithmetic_eq_lem_16866.2 d l g) (abs_nonneg _) _)⟩

theorem core_arithmetic_prop_lem_464 (k : CoreArithmeticStruct526) (s : WittSubspaceNs1034) (convexMeasureDef_208 : PolynomialRingsNs1930.AbelianHeightsNs338.SumStruct158) :
    CountsFiveExponentials :=
  have val_fld_1070 := s.val_fld_1070 k.witt_subspace_eq_of_mvpoly_poly_lem_350 k.short
      (s.frames s.cut (s.step s.mvpolyPolyDef_368 (s.wittSubspaceDef_534 k.IsDisjointAbsPrimeEventuallyPred) k.mono s.height convexMeasureDef_208))
  have linear := s.linear k.witt_subspace_eq_of_mvpoly_poly_lem_350 (s.speed k.witt_subspace_eq_of_mvpoly_poly_lem_350 k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.complex_analytic_iff_of_mvpoly_poly_lem_6 k.witt_subspace_eq_of_mvpoly_poly_lem_350 (k.roots.roots k.witt_subspace_eq_of_mvpoly_poly_lem_350)))
  core_arithmetic_prop_lem_2152 k (combinatorics_graph_le_lem_2294 k.mvpolyPolyDef_616 linear
    (s.core_arithmetic_eq_lem_5498 k.roots.core_arithmetic_prop_of_prime_lem_8 k.roots.polyCoeffSumDef k.roots.split
    (s.integral k.card_le_lem_860 k.radical k.roots.core_arithmetic_prop_of_prime_lem_8 k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_1070 s.witt_subspace_eq_lem_3240)))

end ExplicitBounds.CountingFieldsBounds.TowerConstants
