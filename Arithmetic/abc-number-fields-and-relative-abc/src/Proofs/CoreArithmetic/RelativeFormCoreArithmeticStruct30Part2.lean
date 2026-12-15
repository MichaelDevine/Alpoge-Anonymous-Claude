import Proofs.CoreArithmetic.RelativeFormCoreArithmeticEqPart7
import Proofs.WittSubspace.RelativeFormDefsOrderPart2
import Proofs.PolynomialRings.WittSubspaceNs66WeightedBelowPart2
import Proofs.WittSubspace.WittSubspaceNs66PolynomialRingsEqPart2
import Proofs.PolynomialRings.WittSubspaceNs66MonomialAbsLe2340
import Proofs.WittSubspace.WittSubspaceNs66LawsWittSubspaceWittPart2
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceLePart4
import Proofs.WittSubspace.WittSubspaceNs66WittSubspace728Part2
import Proofs.PolynomialRings.WittSubspaceNs66LawsMvpolyPolySuppPart2
import Proofs.WittSubspace.WittSubspaceNs66CoeffEqZeroPart2
import Proofs.CombinatoricsGraph.WittSubspaceNs66WittMvpolyPoly
import Proofs.CombinatoricsGraph.WittSubspaceNs66SizeMvpolyPolySuppPart2
import Proofs.PolynomialRings.WittSubspaceNs66NormMvpolyPolySuppPart2
import Proofs.WittSubspace.WittSubspaceNs66TotDegMemPart2
import Proofs.WittSubspace.WittSubspaceNs66WittWittSubspaceEqPart4
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceMemPart2
import Proofs.MatrixLinear.WittSubspaceNs66MainArtinGaloisMvpolyPart2
import Proofs.WittSubspace.WittSubspaceNs66ClassesWittSubspaceEqPart2
import Proofs.ArtinGalois.WittSubspaceNs66DegreesArtinGaloisEqPart2
import Proofs.WittSubspace.WittSubspaceNs66ConstructionMvpolyPolySuppPart2
import Proofs.MatrixLinear.VCoreArithmeticEq
import Proofs.WittSubspace.OneDerivSumEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs70PolynomialRingsEqPart2
import Proofs.WittSubspace.CoreArithmeticNs3150ProdLePred12Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1128CoreArithmetic224Part3
import Proofs.CoreArithmetic.OneCoreArithmeticDvdPart2
import Proofs.CombinatoricsGraph.OneMvpolyPolyCoeff
import Proofs.CombinatoricsGraph.OneCoeffLePred2Part2
import Proofs.LinearRecurrence.OneDefsCoeffProdExists
import Proofs.CombinatoricsGraph.CoreArithmeticNs138CoeffEqZeroPart3
import Proofs.LinearRecurrence.CoreArithmeticNs138ValuesLinearRecurrenceEqPart3
import Proofs.LinearRecurrence.CoreArithmeticNs138CoeffEqZeroPart3
import Proofs.LinearRecurrence.CoreArithmeticNs138RingNatDegEqPart3
import Proofs.CoreArithmetic.PolynomialRingsNs14CoreArithmeticEqPart4
import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrimePart3
import Proofs.WittSubspace.WittSubspaceNs48WeightsWittSubspacePred52
import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76Part2
import Proofs.ArtinGalois.WittSubspaceNs612DegreesLogLe1510
import Proofs.WittSubspace.WittSubspaceNs612LogLe1510Part2
import Proofs.WittSubspace.WittSubspaceNs612WittSubspaceLePart2
import Proofs.AbelianHeights.ExplicitInequalitiesAbelianHeightsEqPart2

namespace Arithmetic2.RelativeForm
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.Variants Arithmetic2.Variants.PolynomialRingsNs2322 Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.WittSubspaceNs612

structure CoreArithmeticStruct30 : Prop where
  choice : IsWittSubspaceEqPred436
  model : IsWittSubspaceEqPred100
  gate : IsWittSubspaceEqPred904
  convexMeasureDef_208 : AbelianHeightsAlgebraNs

structure CoreArithmeticStruct44 : Prop where
  congruence : IsWittSubspaceEqPred1474
  core_arithmetic_prop_of_finrank_compact_lem : CombinatoricsGraphNs50
  polynomial_rings_prop_of_finrank_lem : PolynomialRingsNs794
  minor : MatrixLinearNs548
  card_le_lem_860 : WittSubspaceNs834
  val_fld_1638 : WittSubspaceNs342
  matrixLinearDef_696 : WittSubspaceNs200
  row : IsWittSubspaceEqPred60
  wittSubspaceDef_534 : IsWittSubspaceEqPred1454
  symbols : PolynomialRingsNs228

structure CoreArithmeticStruct380 : Prop where
  tangent : PolynomialRingsStruct82
  abs_ne_zero_of_mvpoly_poly_lem_22 : PolynomialRingsNs1140
  next : IsWittSubspaceEqPred1272
  zero : AbelianHeightsNs42
  relation : PolynomialRingsNs902
  mvpolyPolyDef_368 : MvpolyPolyMatrixStruct52
  height : MvpolyPolyFinrankStruct4
  mono : IsMatrixLePred4
  step : MatrixLinearNs1966
  core_arithmetic_eq_lem_18102 : AbelianHeightsNs386
  polynomial_rings_prop_of_finrank_lem : IsPolynomialRingsLePred50

theorem core_arithmetic_lt_lem_908 (s : WittSubspaceStruct28) (a : ℕ) :
    CoreArithmeticNs3494 (artinGaloisDef_40 a 7) (IsInfPlaceFinPlaceFinrankLePred12 a) := by
  have up : ∀ i j, i < j → CoreArithmeticNs24 a (artinGaloisDef_40 a i) (artinGaloisDef_40 a j) := fun _ _ h => core_arithmetic_eq_lem_17012 core_arithmetic_eq_lem_16344 h
  have clear := WittSubspaceNs48.witt_subspace_eq_lem_3210 core_arithmetic_eq_lem_17390
  have root := core_arithmetic_eq_lem_8290 a _ _ (up 0 1 (by norm_num))
  exact witt_subspace_prop_lem_432 s core_arithmetic_eq_lem_10332 core_arithmetic_eq_lem_16780 (witt_subspace_ne_zero_lem_22 matrix_linear_eq_lem_11342)
    (CoreArithmeticNs3150.witt_subspace_eq_lem_880 core_arithmetic_eq_lem_23668) ExplicitInequalities.abelian_heights_eq_lem_2852
        CoreArithmeticNs174.fin_place_supp_eq_lem core_arithmetic_eq_lem_16344
    abs_eq_lem_794 CombinatoricsGraphNs718.combinatorics_graph_eq_lem_1580 CombinatoricsGraphNs718.PolynomialRingsNs704
        CombinatoricsGraphNs718.witt_subspace_le_lem_522
    CombinatoricsGraphNs718.polynomial_rings_eq_lem_5378 CombinatoricsGraphNs718.witt_subspace_eq_lem_934 CombinatoricsGraphNs718.polynomial_rings_le_lem_354
        CombinatoricsGraphNs718.polynomial_rings_eq_lem_1302
    witt_subspace_eq_lem_1462
    (witt_subspace_eq_lem_2948 a _ _ (up 2 5 (by norm_num))
        (witt_subspace_eq_lem_3482 a _ _ (up 1 2 (by norm_num)) root))
    (artin_galois_eq_lem_5184 (witt_subspace_eq_lem_2264 artin_galois_eq_lem_5028 abs_eq_lem_630) a _ _
        (up 3 6 (by norm_num))
      (witt_subspace_eq_lem_2424 a _ _ (up 1 3 (by norm_num)) root)
      (matrix_linear_eq_lem_10036 a _ _ (up 2 3 (by norm_num))
          (witt_subspace_eq_lem_2424 a _ _ (up 1 2 (by norm_num)) root))
      (witt_subspace_eq_lem_3146 clear a _ _ (up 1 3 (by norm_num))
        (CombinatoricsGraphNs718.witt_subspace_eq_lem_1834 a _ _ (up 0 1 (by norm_num))))
      (witt_subspace_exists_lem_26 clear PolynomialRingsNs1992.elim a _ _ (up 0 3 (by norm_num))))

theorem core_arithmetic_prop_lem_398 (f : WittSubspaceStruct28) (s : CoreArithmeticStruct30) (a : ℕ) : TotDegSumStruct a (artinGaloisDef_40 a 8) :=
  s.gate core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 (s.choice (witt_subspace_le_lem_254 matrix_linear_eq_lem_11342)
      (witt_subspace_eq_lem_3042 core_arithmetic_eq_lem_23668))
    (One.card_le_lem_790 CombinatoricsGraphNs30.abs_eq_lem_1488 One.polynomial_rings_eq_lem_7356 core_arithmetic_eq_lem_2700 core_arithmetic_eq_lem_23128
        core_arithmetic_eq_lem_1178) a _ _
    (core_arithmetic_eq_lem_17012 (i := 7) core_arithmetic_eq_lem_16344)
    (s.model combinatorics_graph_eq_lem_6106 core_arithmetic_eq_lem_16344 a _ _ (core_arithmetic_eq_lem_17012 (i := 4) core_arithmetic_eq_lem_16344)
      (core_arithmetic_eq_lem_18778 (CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344) a MatrixLinearNs768.PolynomialRingsNs14.core_arithmetic_eq_lem_5062
          ArtinGaloisNs3096.polynomial_rings_eq_lem_6494
        ArtinGaloisNs3096.polynomial_rings_eq_lem_5468 _ fun _ => le_rfl))
    (core_arithmetic_lt_lem_908 f a _ fun _ => le_rfl)

open One PolynomialRingsNs2322.CoreArithmeticNs138 in
theorem witt_subspace_prop_lem_626 (s : CoreArithmeticStruct44) : CoreArithmeticNs138 :=
  have split := linear_recurrence_eq_lem_832 core_arithmetic_eq_lem_9030 linear_recurrence_eq_lem_752
  have roots := core_arithmetic_prop_lem_2966 core_arithmetic_eq_lem_5814 core_arithmetic_eq_lem_15892 core_arithmetic_ne_zero_lem_362 linear_recurrence_eq_lem_406 core_arithmetic_le_lem_3674
      core_arithmetic_lt_lem_332 core_arithmetic_eq_lem_8990
    combinatorics_graph_eq_lem_4270 linear_recurrence_eq_lem_942 linear_recurrence_lt_lem_30 linear_recurrence_eq_lem_752 split combinatorics_graph_eq_lem_1880
  have core_arithmetic_prop_of_finrank_compact_lem := s.core_arithmetic_prop_of_finrank_compact_lem polynomial_rings_lt_lem_110 split
  have polynomial_rings_prop_of_finrank_lem := s.polynomial_rings_prop_of_finrank_lem polynomial_rings_lt_lem_110 core_arithmetic_prop_of_finrank_compact_lem roots.1 roots.2
      (s.congruence linear_recurrence_eq_lem_752 split combinatorics_graph_eq_lem_1880)
  s.symbols polynomial_rings_lt_lem_110 (s.wittSubspaceDef_534 polynomial_rings_prop_of_finrank_lem (s.minor core_arithmetic_prop_of_finrank_compact_lem) s.card_le_lem_860 s.matrixLinearDef_696
      (s.row polynomial_rings_prop_of_finrank_lem s.val_fld_1638))

theorem RelativeAt.mono {r n C E C' E' : ℕ} (h : RelativeAt r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    RelativeAt r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (CoreArithmeticNs6.polynomial_rings_le_of_finrank_log_lem E' k).2.2.2.1 C E hE
  have high := (CoreArithmeticNs6.polynomial_rings_le_of_finrank_log_lem E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold CoreArithmeticNs6.artinGaloisDef_40 discrFinrankLogDef_4 at low high
  linarith

theorem core_arithmetic_prop_lem_3670 (f : WittSubspaceStruct28) (g : CoreArithmeticStruct30) (y : CoreArithmeticStruct44) (s : CoreArithmeticStruct380) :
    (∀ r n, RelativeAt r n (polynomialRingsDef_342 r n) (polynomialRingsDef_644 r n)) ∧ IsCoreArithmeticEqPred368 :=
  have fibre := CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344
  have main := s.core_arithmetic_eq_lem_18102 core_arithmetic_eq_lem_16780 (s.next PolynomialRingsNs70.core_arithmetic_prop_lem_2)
    (fun d => s.zero d _ _ (core_arithmetic_eq_lem_17012 (i := 2) core_arithmetic_eq_lem_16344) (core_arithmetic_eq_lem_11902 fibre d fibre.root 1)
        (core_arithmetic_eq_lem_9884 fibre d 0))
    s.height (s.step core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 s.tangent
      (fun d => s.relation s.abs_ne_zero_of_mvpoly_poly_lem_22 d _ _ (core_arithmetic_eq_lem_17012 (i := 2) core_arithmetic_eq_lem_16344)
          (core_arithmetic_eq_lem_11902 fibre d fibre.height 1)
        (core_arithmetic_eq_lem_9884 fibre d 0))
      s.mvpolyPolyDef_368 s.height s.mono (witt_subspace_prop_lem_626 y) (g.convexMeasureDef_208 core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 (core_arithmetic_prop_lem_398 f g)))
  ⟨main, fun r n => (main r n).mono (s.polynomial_rings_prop_of_finrank_lem core_arithmetic_eq_lem_16344 r n).1 (s.polynomial_rings_prop_of_finrank_lem core_arithmetic_eq_lem_16344 r n).2⟩

end Arithmetic2.RelativeForm
