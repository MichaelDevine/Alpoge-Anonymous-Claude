import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.WittSubspace.SharpFormWittSubspacePred8
import Proofs.CoreArithmetic.SharpFormCoreArithmeticStruct526

namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm

structure CoreArithmeticStruct180 : Prop where
  core_arithmetic_eq_lem_16344 : IsCoreArithmeticLePred296
  bounded : CombinatoricsGraphNs518
  parameters : ∀ a, PolynomialRingsNs1758 a (coreArithmeticDef_1626 a)^[81]
  card_le_lem_860 : MatrixLinearNs1664.TensorLiouvilleTellNs.WittSubspaceNs912
  polynomial_rings_eq_lem_4394 : One.WittSubspaceNs782
  minpoly : MatrixLinearNs768.TensorLiouvilleTellNs.FinrankCoeffStruct
  infPlaceFinPlaceDef_4 : ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4
  quot : MatrixLinearNs1300 IsSumLePred28
  tangent : MatrixLinearNs1300 IsMvpolyPolyCardLePred28
  root : MatrixLinearNs1300 Lang.AbelianHeightsNs158

structure CoreArithmeticStruct134 : Prop where
  card_le_lem_860 : CompleteVarieties.WittSubspaceNs188
  dual : CompleteVarieties.AbelianHeightsStruct226
  val_fld_3284 : MatrixLinearNs2812 → ValStruct54

structure CoreArithmeticStruct300 : Prop where
  complement : MvpolyPolyFinrankStruct
  witt_subspace_eq_lem_1792 : MatrixLinearNs1388
  abelian_heights_eq_lem_2172 : AbelianHeightsNs444
  polynomial_rings_eq_lem_7408 : PolynomialRingsNs1578
  matrix_linear_eq_lem_448 : LinearRecurrenceNs36
  witt_subspace_eq_lem_3296 : WittSubspaceNs248
  matrix_linear_eq_lem_12492 : MatrixLinearNs2182
  core_arithmetic_eq_lem_12126 : IsWittSubspaceEqPred140
  matrix_linear_lt_lem_234 : MatrixLinearNs1190
  log_height_finrank_sum_le_lem_14 : AbelianHeightsNs96
  abelian_heights_eq_lem_2190 : AbelianHeightsPointNs2
  core_arithmetic_eq_lem_14228 : CoreArithmeticNs3520
  abelian_heights_eq_lem_1358 : AbelianHeightsNs570
  ArtinGaloisNs926 : AbelianHeightsNs200
  witt_subspace_le_lem_896 : WittSubspaceNs90

structure CoreArithmeticStruct108 : Prop where
  abelian_heights_eq_lem_2066 : AbelianHeightsNs548
  polynomial_rings_eq_lem_5986 : IsArtinGaloisEqPred1944
  combinatorics_graph_eq_lem_5172 : NcardAbsStruct10
  polynomial_rings_le_lem_1414 : PolynomialRingsNs1420
  witt_subspace_eq_lem_986 : WittSubspaceNs268
  core_arithmetic_eq_lem_10016 : CoreArithmeticNs1180
  witt_subspace_le_lem_1282 : WittSubspaceNormsNs
  abelian_heights_lt_lem_20 : PolynomialRingsNs1220
  schemes_curves_eq_lem_1550 : SchemesCurvesNs394
  matrix_linear_ne_zero_lem_526 : MatrixLinearNs2812
  core_arithmetic_eq_lem_12062 : PolynomialRingsNs1440
  polynomial_rings_eq_lem_5688 : PolynomialRingsNs980
  core_arithmetic_eq_lem_18358 : CoreArithmeticNs3326

theorem core_arithmetic_eq_lem_3404 (t : PolynomialRingsNs54) (k : CoreArithmeticStruct180) (s : CoreArithmeticStruct300) : IsWittSubspaceEqPred314 :=
  s.abelian_heights_eq_lem_1358
    (s.log_height_finrank_sum_le_lem_14 k.minpoly t.reg t.extension t.mult t.adjoin
      (s.matrix_linear_lt_lem_234 k.bounded t.reg t.mult s.polynomial_rings_eq_lem_7408
        (s.matrix_linear_eq_lem_448 k.core_arithmetic_eq_lem_16344 k.bounded k.parameters t.extension t.above)
        (s.core_arithmetic_eq_lem_12126 t.reg t.extension t.mult s.abelian_heights_eq_lem_2172 s.polynomial_rings_eq_lem_7408 t.lift t.basis
          (s.witt_subspace_eq_lem_3296 k.card_le_lem_860 k.polynomial_rings_eq_lem_4394 t.ball))
        (s.matrix_linear_eq_lem_12492 t.reg t.linear t.dependent)
        s.complement
        (s.witt_subspace_eq_lem_1792 k.card_le_lem_860)))
    (s.abelian_heights_eq_lem_2190 k.core_arithmetic_eq_lem_16344 k.bounded k.infPlaceFinPlaceDef_4 k.quot k.tangent k.root) (s.core_arithmetic_eq_lem_14228 t.mult)

theorem core_arithmetic_eq_lem_9552 (t : PolynomialRingsNs54) (k : CoreArithmeticStruct180) (s : CoreArithmeticStruct300) : IsWittSubspaceEqPred1382 :=
  ⟨s.ArtinGaloisNs926 t.reg t.extension t.above t.dependent (core_arithmetic_eq_lem_3404 t k s), s.witt_subspace_le_lem_896 k.bounded (core_arithmetic_eq_lem_3404 t k s)⟩

theorem core_arithmetic_prop_lem_1674 (t : PolynomialRingsNs54) (k : CoreArithmeticStruct180) (k' : CoreArithmeticStruct134) (s : CoreArithmeticStruct108) (h : IsWittSubspaceEqPred314) :
    IsCoreArithmeticEqPred600 ∧ IsCoreArithmeticEqPred2234 :=
  have transfer := s.witt_subspace_eq_lem_986 k'.card_le_lem_860 t.reg t.mvpolyPolyDef_636
  have artin_galois_eq_lem_7100 := s.core_arithmetic_eq_lem_10016 k'.card_le_lem_860 t.reg transfer
  have val_fld_3284 := k'.val_fld_3284 s.matrix_linear_ne_zero_lem_526
  s.core_arithmetic_eq_lem_18358
    (s.core_arithmetic_eq_lem_12062 k'.card_le_lem_860 k'.dual t.reg s.schemes_curves_eq_lem_1550 val_fld_3284 (s.polynomial_rings_eq_lem_5986 t.reg t.dependent) s.combinatorics_graph_eq_lem_5172
      (s.polynomial_rings_le_lem_1414 t.reg t.linear) artin_galois_eq_lem_7100 (s.witt_subspace_le_lem_1282 k'.card_le_lem_860 t.reg t.linear transfer)
      (s.abelian_heights_lt_lem_20 k'.card_le_lem_860 k.core_arithmetic_eq_lem_16344 k.bounded k.root t.reg t.dependent transfer)
      (s.abelian_heights_eq_lem_2066 k'.card_le_lem_860 t.reg t.linear t.dependent))
    h (s.polynomial_rings_eq_lem_5688 k'.card_le_lem_860 k'.dual s.schemes_curves_eq_lem_1550 val_fld_3284 artin_galois_eq_lem_7100)

end Arithmetic2.V.SharpForm
