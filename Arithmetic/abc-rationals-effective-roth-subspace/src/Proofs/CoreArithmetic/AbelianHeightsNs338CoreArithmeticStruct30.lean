import Proofs.WittSubspace.AbelianHeightsNs338MatrixLinearNs108
import Proofs.WittSubspace.AbelianHeightsNs338Lead
import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart4

namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2 Arithmetic2.V PolynomialRingsNs1930.WittSubspaceNs138 Arithmetic2.V.EffectiveForm

structure CoreArithmeticStruct30 : Prop where
  polynomial_rings_eq_lem_1288 : MatrixStruct32
  matrixDef_68 : MatrixSumStruct2
  choice : IsWittSubspaceEqPred436
  sections : IsWittSubspaceEqPred240
  model : IsWittSubspaceEqPred100
  gate : IsWittSubspaceEqPred904

theorem core_arithmetic_prop_lem_398 (s : CoreArithmeticStruct30) (span : WittSubspaceNs626.IsWittPrimeMonoMemPred2) (bounded : CombinatoricsGraphNs518)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296)
    (aux : IsWittMvpolyPolyExistsPred44) (h_step_hyp_60470 : WittSubspaceWeightNs4) (tensor : WittSubspaceHelpersNs) {a : ℕ}
    (point : IsMvpolyPolySumNeZeroPred8 a (artinGaloisDef_40 a 6)) (formula : IsInfPlaceFinPlaceFinrankLePred12 a (artinGaloisDef_40 a 7)) :
        CoreArithmeticNs3494 (artinGaloisDef_40 a 8) (TotDegSumStruct a) :=
  fun _ h => s.gate witt_subspace_eq_of_mvpoly_poly_lem_350 (s.choice s.polynomial_rings_eq_lem_1288 s.matrixDef_68)
      (s.sections span s.matrixDef_68 aux h_step_hyp_60470 tensor) a _ _
    (convex_measure_le_lem_3640 witt_subspace_eq_of_mvpoly_poly_lem_350 h) (s.model bounded witt_subspace_eq_of_mvpoly_poly_lem_350 a _ _ (convex_measure_le_lem_3640 witt_subspace_eq_of_mvpoly_poly_lem_350 fun _ => le_rfl) point) formula

structure CoreArithmeticStruct380 : Prop where
  integer : IsWittSubspaceLePred66
  convexMeasureDef_208 : AbelianHeightsAlgebraNs
  simple : CombinatoricsGraphOrderNs
  core_arithmetic_eq_lem_24118 : PolyDerivStruct
  relation : CombinatoricsGraphNs540
  height : CombinatoricsGraphNs736
  mono : IsMatrixLePred4
  core_arithmetic_prop_of_finrank_compact_lem : PolynomialRingsNs902
  mvpolyPolyDef_368 : MvpolyPolyMatrixStruct52
  step : AbelianHeightsNs546
  core_arithmetic_eq_lem_18102 : AbelianHeightsNs386
  bound : IsAbelianHeightsLePred90

theorem core_arithmetic_prop_lem_1570 (s : CoreArithmeticStruct380) (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (gate : ∀ a, TotDegSumStruct a (artinGaloisDef_40 a 8))
    (symbols : CoreArithmeticNs138)
    (hD : WittSubspaceNs940.ArtinGaloisConstantsNs2 WittSubspaceNs940.ArtinGaloisConstantsNs2.IsArtinGaloisLePred164) (IsConvexMeasureExistsPred82 : WittSubspaceNs940.IsFinrankLogLePred8
        WittSubspaceNs940.IsFinrankLogLePred2) (hM : WittSubspaceNs940.IsAbsExistsPred172) :
    (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (core_arithmetic_eq_lem_19206 d n)) ∧ AbcStatement.IsMvpolyPolyEqPred12 :=
  have main := s.core_arithmetic_eq_lem_18102 hD IsConvexMeasureExistsPred82 hM (s.step s.simple
    (s.core_arithmetic_prop_of_finrank_compact_lem s.core_arithmetic_eq_lem_24118 s.relation) s.mvpolyPolyDef_368 s.height s.mono symbols (s.convexMeasureDef_208 witt_subspace_eq_of_mvpoly_poly_lem_350 s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans
      (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
