module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.CoreArithmetic.EffectiveFormNext

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting

structure CoreArithmeticStruct526 : Prop where
  wedge : IsSumExistsPred68
  evaluation : InjStruct16
  basis : SchemesCurvesStruct86
  contDef_14 : SchemesCurvesStruct38
  dual : MatrixLinearNs2526.PolynomialRingsStruct130
  combinatorics_graph_eq_lem_5172 : HeightTransfer.IsPolynomialRingsEqPred992
  transfer : HeightTransfer.IsPolynomialRingsEqPred126
  sections : Lang.ArtinGaloisNs442
  prime_eq_of_computable_lem_2 : IsComputableEqPred2

structure CoreArithmeticNs908 : Prop where
  val_fld_784 : MatrixLinearNs764
  val_fld_5194 : CoreArithmeticNs2076
  val_fld_3604 : MatrixLinearNs1838
  val_fld_3968 : CoreArithmeticNs2656
  val_fld_676 : MatrixLinearNs1660
  localFrame : MatrixLinearNs558
  centre : SchemesCurvesNs524
  schemesCurvesDef_644 : SchemesCurvesNs190
  mvpolyPolyDef_1202 : SchemesCurvesNs688
  val_fld_5276 : SchemesCurvesNs578
  val_fld_1754 : SchemesCurvesNs150
  parameters : SchemesCurvesNs846
  rank : SchemesCurvesNs884
  val_fld_5472 : SchemesCurvesNs422
  val_fld_2318 : SchemesCurvesNs326
  card_le_lem_860 : WittSubspaceNs188
  val_fld_4324 : WittSubspaceNs268
  infPlaceFinPlaceDef_4 : CoreArithmeticNs1378
  val_fld_4852 : WittSubspaceNormsNs
  val_fld_916 : WittSubspaceNs1118
  val_fld_1578 : PolynomialRingsNs1220
  genericPoint : PolynomialRingsNs1858
  val_fld_2776 : SchemesCurvesNs950
  dualBasis : PolynomialRingsNs812
  val_fld_5280 : PolynomialRingsNs980
  core_arithmetic_eq_lem_10550 : CoreArithmeticNs3132
  val_fld_6300 : PolynomialRingsNs196
  val_fld_5260 : ArtinGaloisNs2226
  val_fld_5890 : ArtinGaloisNs438
  atlas : SchemesCurvesNs148
  val_fld_2672 : MatrixLinearNs1138
  core_arithmetic_eq_lem_10078 : WittSubspaceNs670
  val_fld_2234 : SchemesCurvesNs852
  core_arithmetic_eq_lem_3552 : CoreArithmeticNs1116
  val_fld_1530 : WittSubspaceNs196
  val_fld_2268 : SchemesCurvesNs120
  placesOver : WittSubspaceNs980
  val_fld_866 : CoreArithmeticNs504
  core_arithmetic_eq_lem_12274 : CoreArithmeticNs2212

theorem core_arithmetic_prop_lem_260 (k : CoreArithmeticStruct526) (s : CoreArithmeticNs908) {G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G) (core_arithmetic_eq_lem_14920 : CoreArithmeticNs3494 G CoreArithmeticStruct370) :
    IsCoreArithmeticLePred46 (jump (jump G)) ∧ IsCoreArithmeticEqPred2884 (jump (jump G)) ∧
      (CoreArithmeticNs3494 G TensorLiouvilleTellNs.IsFinrankExistsPred64 → IsCoreArithmeticEqPred1300 (jump (jump G))) := by
  have basis := s.val_fld_1754 s.schemesCurvesDef_644
  have frame := s.val_fld_5472 (s.localFrame s.val_fld_784 s.val_fld_5194 s.val_fld_3604
    s.val_fld_3968 s.val_fld_676) s.val_fld_5276 basis s.parameters s.rank k.wedge
  have cr : CoreArithmeticNs3494 (jump G)^[99 ^ 0] IsAbelianHeightsExistsPred206 := h₀.core_arithmetic_eq_lem_1572 fun _ h =>
    s.val_fld_2776 frame s.rank k.evaluation _ _ h (core_arithmetic_eq_lem_14920 _ fun _ => le_rfl).core_arithmetic_eq_lem_13418.1
  have up : ∀ {P}, CoreArithmeticNs3494 G P → CoreArithmeticNs3494 (jump G)^[99 ^ 0] P := fun h _ h' => h _ fun b => (h₀.core_arithmetic_le_lem_3312 b).trans (h' b)
  have IsMatrixLinearExistsPred212 := up core_arithmetic_eq_lem_14920
  have h₁ := h₀.jump
  generalize jump G = H at cr up IsMatrixLinearExistsPred212 h₁
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ i, PolynomialRingsNs10.CoreArithmeticNs134 H^[99 ^ i] := fun i => (IsMatrixLinearExistsPred212.at h₁ i (Nat.zero_le i)).core_arithmetic_eq_lem_13418.1
  have ce := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => k.combinatorics_graph_eq_lem_5172 _ _ h
  have witt_subspace_prop_lem_328 := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => k.transfer _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0) (IsMatrixLinearExistsPred212.at h₁ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.1
  have hs := h₁.core_arithmetic_eq_lem_22326 0 fun _ h =>
    k.sections _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0) (IsMatrixLinearExistsPred212.at h₁ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1 (IsMatrixLinearExistsPred212.at h₁ 0).sumDef_416
  have gp := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => s.genericPoint _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0)
  have pt := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => s.val_fld_4324 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (witt_subspace_prop_lem_328.at h₁ 1)
  have IsProdLePred14 := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => (s.infPlaceFinPlaceDef_4 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (ce.at h₁ 1)).2 (IsMatrixLinearExistsPred212.at h₁ 1).core_arithmetic_eq_lem_18852
  have fa := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_4852 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (ce.at h₁ 2) (pt.at h₁ 2)
  have matrixLinearDef_96 := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_916 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (pt.at h₁ 2)
  have hb := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_1578 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have complexAnalyticDef_134 := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_5280 s.card_le_lem_860 s.centre _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := s.core_arithmetic_eq_lem_10550 s.card_le_lem_860 (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.val_fld_2318 s.val_fld_5276 basis k.wedge) _ _ (h₁.core_arithmetic_le_lem_572 3 (h₁.core_arithmetic_le_lem_926 (by norm_num))) (witt_subspace_eq_of_mvpoly_poly_lem_350 3)
    (gp.at h₁ 3) (complexAnalyticDef_134.at h₁ 3) (cr.at h₁ 3) (fa.at h₁ 3) (matrixLinearDef_96.at h₁ 3) (hb.at h₁ 3)
  refine ⟨complexAnalyticDef_134 _ (h₁.core_arithmetic_le_lem_926 (by norm_num)), top.2 (IsProdLePred14.at h₁ 3), fun core_arithmetic_eq_lem_20108 => top.1 ?_⟩
  exact (h₁.core_arithmetic_eq_lem_22326 1 fun _ h => (s.infPlaceFinPlaceDef_4 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (ce.at h₁ 1)).1 ((up core_arithmetic_eq_lem_20108).at h₁ 1)).at h₁ 3

theorem core_arithmetic_prop_lem_242 (k : CoreArithmeticStruct526) (s : CoreArithmeticNs908) (w : IsComputableEqPred30) (e : IsComputableEqPred54) : ExplicitInequalities := by
  have two : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[2] G = f (f G) := fun _ _ => rfl
  have a := core_arithmetic_prop_lem_260 k s w.1 w.2.2
  have b := core_arithmetic_prop_lem_260 k s e.1 fun _ h => (e.2.2 _ h).weak
  unfold ExplicitInequalities linearRecurrenceDef_166 coreArithmeticDef_2840
  rw [two, two]
  exact ⟨⟨k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ e.2.1), b.2.2 fun _ h => (e.2.2 _ h).core_arithmetic_eq_lem_18852⟩,
    k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ w.2.1), a.2.1, a.1⟩

theorem core_arithmetic_prop_lem_990 (k : CoreArithmeticStruct526) (s : CoreArithmeticNs908) (h : ExplicitInequalities) :
    CoreArithmeticStruct320 ∧ CoreArithmeticStruct510 ∧ FinrankStruct140 ∧ FinrankStruct38 ∧ SumStruct140 := by
  have atlas := s.atlas k.contDef_14 s.mvpolyPolyDef_1202 s.schemesCurvesDef_644 (s.val_fld_1754 s.schemesCurvesDef_644)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.core_arithmetic_eq_lem_10078 s.card_le_lem_860
  have of := s.val_fld_866 s.card_le_lem_860 atlas
    (s.val_fld_2672 (s.val_fld_5890 s.val_fld_6300 s.val_fld_5260) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.core_arithmetic_eq_lem_3552 s.card_le_lem_860 poly s.val_fld_2234) s.val_fld_2268 _ h.2.2.2
  have pr := s.core_arithmetic_eq_lem_12274 s.card_le_lem_860 (s.val_fld_1530 s.card_le_lem_860) s.val_fld_2268 (s.placesOver s.card_le_lem_860)
  have core_arithmetic_eq_lem_20108 := (of _).1 h.1.2
  have weak := (of _).2 h.2.2.1
  exact ⟨core_arithmetic_eq_lem_20108, weak, (pr.1 core_arithmetic_eq_lem_20108).1, (pr.1 core_arithmetic_eq_lem_20108).2, pr.2 weak⟩

end Arithmetic2.CompleteVarieties
