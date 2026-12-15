module
public import Proofs.CoreArithmetic.EffectiveFormNext
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 PolynomialRingsNs14 HeightTransfer MatrixLinearNs12 MatrixLinearNs2264 TensorLiouvilleTellNs
variable {G : ℕ → ℕ}

def WittSubspaceNs958 (G : ℕ → ℕ) : Prop := PolynomialRingsNs10.CoreArithmeticNs134 G ∧ PolynomialRingsNs10.MatrixLinearNs724 G ∧ IsSumLePred28 G ∧ IsMvpolyPolyCardLePred28 G ∧ IsWittSubspaceExistsPred102 G ∧
  IsPolynomialRingsNeZeroPred20 G ∧ IsPolynomialRingsExistsPred480 G ∧ IsMvpolyPolyExistsPred206 G ∧ IsSumExistsPred92 G ∧ WittSubspaceNs774 G

def IsCoreArithmeticEqPred1730 : Prop := ∀ G G', CoreArithmeticNs78 4 G G' → IsCardLePred42 G → WittSubspaceNs958 G'

def Local2 (G : ℕ → ℕ) : Prop := WittSubspaceNs958 G ∧ SchemesCurvesNs258 G ∧ IsArtinGaloisExistsPred574 G ∧ IsCardSumExistsPred22 G ∧ IsSumExistsPred128 G ∧
  IsPrimeExistsPred50 G ∧ IsSubmoduleExistsPred96 G ∧ IsPrimeLePred118 G ∧ IsSubmoduleMatrixPrimeNeZeroPred G ∧ TensorLiouvilleLocalNs G ∧
  IsMatrixLinearLtPred18 G ∧ ArtinGaloisNs1686 G ∧ PolynomialRingsNs1948 G ∧ MatrixLinearNs710 G ∧ IsPolynomialRingsExistsPred144 G ∧ WittSubspaceNs498 G

def IsCoreArithmeticEqPred762 (G : ℕ → ℕ) : Prop := IsMvpolyPolyInfPlaceLePred G G ∧ IsFinPlaceLogHeightDiscrExistsPred2 G G ∧ IsMvpolyPolyLogHeightLePred6 G G

structure CoreArithmeticStruct526 : Prop where
  dual : AbelianHeightsStruct214
  core_arithmetic_eq_lem_14346 : MatrixLinearNs2526.PolynomialRingsStruct130
  ext : MatrixLinearNs2526.PolynomialRingsStruct226
  expansion : MatrixLinearNs1664.WittSubspaceNs58.SumStruct56
  val_fld_1434 : MatrixLinearNs1664.WittSubspaceNs58.PolynomialRingsStruct144
  IsDisjointAbsPrimeEventuallyPred : MatrixLinearNs1664.WittSubspaceNs58.IsFinPlaceIdealNormIdealExistsPred2
  card_le_lem_860 : MatrixLinearNs1664.MatrixLinearNs12.WittSubspaceNs188
  bracket : MatrixLinearNs1664.MatrixLinearStruct192
  mvpolyPolyDef_368 : MatrixLinearNs1664.LinIndepSubmoduleCardStruct2
  short : MatrixLinearNs1664.PadicNormMatrixDetStruct
  wronskian : MatrixLinearNs1664.MatrixLinearNs2264.MatrixLinearNs58
  simple : CoreArithmeticNs144.MatrixLinearNs602
  IsMatrixLePred24 : CoreArithmeticNs144.CoeffValStruct
  sum_ne_zero_of_abs_lem : CoreArithmeticNs144.DerivValStruct
  closure : CoreArithmeticNs144.ArtinGaloisStruct676
  above : MatrixLinearNs1664.TensorLiouvilleTellNs.WittSubspaceNs912
  rankOne : MatrixLinearNs1664.TensorLiouvilleTellNs.CombinatoricsGraphNs708
  compare : ArtinGaloisNs60.IsFinrankExistsPred114
  le : ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4
  sum : WittSubspaceNs1084.CombinatoricsGraphNs824
  count : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2
  etale : PolynomialRingsNs2248
  tangent : PolynomialRingsStruct82

structure CoreArithmeticStruct78 : Prop where
  mono : IsWittSubspaceLePred140
  values : IsCoreArithmeticEqPred1970
  lift : IsMvpolyPolyExistsPred24
  cut : PolynomialRingsNs1760
  artin_galois_eq_lem_7100 : IsArtinGaloisEqPred600
  next : IsArtinGaloisEqPred1090
  kernel : MatrixLinearNs214
  relative : AbelianHeightsNs124
  push : MatrixLinearNs716
  combinatorics_graph_eq_lem_5172 : IsPolynomialRingsEqPred992
  root : PolynomialRingsNs330
  minpoly : IsPolynomialRingsEqPred382
  core_arithmetic_prop_lem_1492 : IsPolynomialRingsEqPred622
  factor : IsPolynomialRingsEqPred638
  simple : IsPolynomialRingsEqPred1530
  extend : IsPolynomialRingsEqPred464
  transfer : IsPolynomialRingsEqPred126
  matrix_linear_mem_of_val_lem_10 : PolynomialRingsStruct296
  contDef_14 : IsPolynomialRingsEqPred1544
  expansion : IsPolynomialRingsEqPred1206
  pivot : IsMatrixLinearEqPred1090
  polynomial_rings_prop_of_finrank_lem : IsMatrixLinearEqPred732
  val_fld_5104 : IsMatrixLinearEqPred1938
  val_fld_500 : IsMatrixLinearEqPred1118
  val_fld_2906 : IsMatrixLinearEqPred874
  matrixLinearDef_792 : IsMatrixLinearEqPred2004
  mvpolyPolyDef_368 : IsMatrixLinearEqPred1002
  wittSubspaceDef_534 : WittSubspaceNs1070
  level : IsLogCardExistsPred6
  dichotomy : WittSubspaceNs1152
  commuting : IsMatrixLinearEqPred348
  wronskian : IsMatrixLinearEqPred1350
  IsCombinatoricsGraphIffPred16 : IsMatrixLinearEqPred1122
  val_fld_5706 : IsMatrixLinearEqPred1804
  degree : IsMatrixLinearEqPred210
  absDef_314 : IsMatrixLinearEqPred638
  val_fld_2518 : IsMatrixLinearEqPred1102
  combinatoricsGraphDef_72 : IsMatrixLinearEqPred1778
  leading : SumStruct36
  order : IsMatrixLinearEqPred706
  core_arithmetic_prop_lem_3652 : IsMatrixLinearEqPred1478
  core_arithmetic_eq_lem_14346 : IsMatrixLinearEqPred406
  split : IsMatrixLinearEqPred386
  gate : IsMatrixLinearEqPred1132
  quotient : IsMatrixLinearEqPred1842
  space : AbelianHeightsNs288
  tower : ArtinGaloisNs494
  val_fld_1488 : SchemesCurvesNs486
  sum : IsWittSubspaceEqPred1090

structure CoreArithmeticStruct94 : Prop where
  level : IsArtinGaloisEqPred98
  adjoin : IsArtinGaloisEqPred382
  val_fld_5466 : MatrixLinearBracketNs
  height : IsMatrixLinearEqPred1146
  mono : IsMatrixLinearEqPred984
  step : IsMatrixLinearEqPred1728
  matrixLinearDef_792 : IsWittSubspaceEqPred1466
  free : IsWittSubspaceLePred42
  tac_step_30 : CoreArithmeticNs2412
  pole : IsWittSubspaceEqPred1056
  tower : PolynomialRingsNs336
  base : PolynomialRingsNs404
  minpoly : FinrankCoeffStruct
  val_fld_6622 : IsWittSubspaceEqPred380
  frames : IsWittSubspaceEqPred1066
  quot : IsWittSubspaceEqPred646
  sum_eq_lem_2612 : IsWittSubspaceEqPred818
  field : IsWittSubspaceEqPred1244
  val_fld_930 : IsWittSubspaceEqPred284
  core_arithmetic_eq_of_log_lem_2 : IsWittSubspaceEqPred1310

theorem core_arithmetic_prop_lem_3522 (k : CoreArithmeticStruct526) (s : CoreArithmeticStruct78) (h₀ : CoreArithmeticNs3170 G) (core_arithmetic_prop_lem_1676 : CoreArithmeticNs3494 G^[99 ^ 0] WittSubspaceNs958) :
    CoreArithmeticNs3494 (jump^[4] G) Local2 := by
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have h₃ := h₂.jump
  have mvpoly_poly_ideal_mem_lem_34 := s.val_fld_5104 k.card_le_lem_860
  have wr := s.wronskian k.wronskian
  have va := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.values _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1 (core_arithmetic_prop_lem_1676.at h₀ 0).2.2.1
  have ch := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.artin_galois_eq_lem_7100 k.dual s.lift k.etale _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1
  have IsCombinatoricsGraphLePred60 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.next s.cut _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).2.2.1
  have ke := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.kernel _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).2.2.1
  have coreArithmeticDef_1504 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.relative _ _ h (ke.at h₀ 1)
  have pu := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => s.push k.core_arithmetic_eq_lem_14346 k.expansion _ _ h (core_arithmetic_prop_lem_1676.at h₀ 2).1 (va.at h₀ 2) (coreArithmeticDef_1504.at h₀ 2)
  have ce := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.combinatorics_graph_eq_lem_5172 _ _ h
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.root _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1
  have mp := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.minpoly _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1
  have fa := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.factor _ _ h (core_arithmetic_prop_lem_1676.at h₀ 1).1 (convexMeasureDef_652.at h₀ 1)
  have polynomial_rings_eq_lem_2330 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => s.simple k.core_arithmetic_eq_lem_14346 _ _ h (core_arithmetic_prop_lem_1676.at h₀ 2).1 (ce.at h₀ 2) (convexMeasureDef_652.at h₀ 2) (fa.at h₀ 2)
  have witt_subspace_prop_lem_328 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.transfer _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1 (core_arithmetic_prop_lem_1676.at h₀ 0).2.2.2.2.2.2.1
  have coreArithmeticDef_584 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.pivot _ _ h
  have core_arithmetic_eq_lem_13698 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.polynomial_rings_prop_of_finrank_lem _ _ h (coreArithmeticDef_584.at h₀ 1)
  have de := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.val_fld_500 k.expansion _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1 (core_arithmetic_prop_lem_1676.at h₀ 0).2.1
  have polynomial_rings_exists_lem_180 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.val_fld_2906 k.card_le_lem_860 k.expansion _ _ h (core_arithmetic_prop_lem_1676.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have combinatorics_graph_eq_lem_5482 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h =>
    s.matrixLinearDef_792 k.expansion k.ext mvpoly_poly_ideal_mem_lem_34 _ _ h (core_arithmetic_prop_lem_1676.at h₀ 2).1 (de.at h₀ 2) (polynomial_rings_exists_lem_180.at h₀ 2) (core_arithmetic_eq_lem_13698.at h₀ 2).2.2
  have cs := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.mvpolyPolyDef_368 k.expansion k.bracket k.mvpolyPolyDef_368 _ _ h (core_arithmetic_prop_lem_1676.at h₀ 1).1 (de.at h₀ 1)
  have cg := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => s.wittSubspaceDef_534 k.card_le_lem_860 mvpoly_poly_ideal_mem_lem_34 k.bracket _ _ h (core_arithmetic_prop_lem_1676.at h₀ 2).1 (va.at h₀ 2) (de.at h₀ 2)
    (polynomial_rings_exists_lem_180.at h₀ 2) (core_arithmetic_eq_lem_13698.at h₀ 2).1 (core_arithmetic_eq_lem_13698.at h₀ 2).2.1
  have matrixDetMatrixDef_20 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => s.dichotomy k.card_le_lem_860 k.short _ _ h (core_arithmetic_prop_lem_1676.at h₀ 2).1 (de.at h₀ 2) (polynomial_rings_exists_lem_180.at h₀ 2)
  have IsCoreArithmeticLtPred24 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.commuting k.expansion _ _ h (core_arithmetic_prop_lem_1676.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have dg := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.degree _ _ h (core_arithmetic_prop_lem_1676.at h₀ 1).1 (de.at h₀ 1)
  have matrixLinearDef_1370 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => s.absDef_314 _ _ h (va.at h₀ 2) (de.at h₀ 2) (dg.at h₀ 2)
  have polynomial_rings_eq_lem_1228 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_2518 k.card_le_lem_860 mvpoly_poly_ideal_mem_lem_34 _ _ h (polynomial_rings_exists_lem_180.at h₀ 2)
  have fd := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.core_arithmetic_eq_lem_14346 k.core_arithmetic_eq_lem_14346 k.expansion _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1
  have sd := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.split k.expansion _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1
  have sg := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => s.gate s.mono k.dual k.val_fld_1434 k.IsDisjointAbsPrimeEventuallyPred _ _ h (core_arithmetic_prop_lem_1676.at h₀ 3).1 (va.at h₀ 3)
    (ce.at h₀ 3) (pu.at h₀ 3) (core_arithmetic_prop_lem_1676.at h₀ 3).2.2.2.2.1
  have core_arithmetic_eq_lem_17194 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.tower k.dual k.ext s.lift _ _ h (core_arithmetic_prop_lem_1676.at h₀ 1).1 (convexMeasureDef_652.at h₀ 1)
  have cf := h₀.core_arithmetic_eq_lem_22326 0 fun _ h =>
    s.val_fld_1488 k.dual k.ext k.compare _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1 (core_arithmetic_prop_lem_1676.at h₀ 0).2.2.1 (core_arithmetic_prop_lem_1676.at h₀ 0).2.2.2.2.2.1
  have artin_galois_le_lem_2234 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.sum k.above k.rankOne _ _ h
  have matrixLinearDef_184 := h₁.core_arithmetic_eq_lem_1572 fun _ h => s.core_arithmetic_prop_lem_1492 k.simple k.IsMatrixLePred24 k.sum_ne_zero_of_abs_lem _ _ h ((core_arithmetic_prop_lem_1676.next h₀).at h₁ 0).1
    ((convexMeasureDef_652.next h₀).at h₁ 0) ((mp.next h₀).at h₁ 0)
  have wo := h₀.core_arithmetic_eq_lem_1572 fun _ h => s.IsCombinatoricsGraphIffPred16 _ _ h (core_arithmetic_prop_lem_1676.at h₀ 0).1
  have i₁ := core_arithmetic_prop_lem_1676.next h₀
  have io := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => s.val_fld_5706 k.expansion wr _ _ h (i₁.at h₁ 0).1 (wo.at h₁ 0)
  have logSuppCoeffDef := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => s.combinatoricsGraphDef_72 k.card_le_lem_860 s.level _ _ h (i₁.at h₁ 0).1 ((va.next h₀).at h₁ 0)
    ((de.next h₀).at h₁ 0) ((polynomial_rings_exists_lem_180.next h₀).at h₁ 0) (wo.at h₁ 0)
  have matrix_linear_mem_lem_2394 := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => s.order k.card_le_lem_860 s.leading _ _ h (i₁.at h₁ 1).1 ((va.next h₀).at h₁ 1)
    ((de.next h₀).at h₁ 1) ((polynomial_rings_exists_lem_180.next h₀).at h₁ 1) (wo.at h₁ 1) (logSuppCoeffDef.at h₁ 1)
  have two : ∀ {P i}, CoreArithmeticNs3494 G^[99 ^ i] P → i ≤ 99 → CoreArithmeticNs3494 (jump (jump G))^[99 ^ 0] P := fun h hi => (h.next h₀ hi).next h₁
  have three : ∀ {P i}, CoreArithmeticNs3494 G^[99 ^ i] P → i ≤ 99 → CoreArithmeticNs3494 (jump (jump (jump G)))^[99 ^ 0] P :=
    fun h hi => (two h hi).next h₂
  have i₂ := i₁.next h₁
  have i₃ := i₂.next h₂
  have al := h₂.core_arithmetic_eq_lem_1572 fun _ h => s.core_arithmetic_prop_lem_3652 wr _ _ h (i₂.at h₂ 0).1 ((two va (by norm_num)).at h₂ 0)
    ((two polynomial_rings_exists_lem_180 (by norm_num)).at h₂ 0) ((wo.next h₁).at h₂ 0) ((two IsCoreArithmeticLtPred24 (by norm_num)).at h₂ 0) ((io.next h₁).at h₂ 0)
    ((two matrixLinearDef_1370 (by norm_num)).at h₂ 0) ((two polynomial_rings_eq_lem_1228 (by norm_num)).at h₂ 0) ((matrix_linear_mem_lem_2394.next h₁).at h₂ 0)
  have ex := h₂.core_arithmetic_eq_lem_1572 fun _ h => s.extend _ _ h (matrixLinearDef_184.at h₂ 0) ((two polynomial_rings_eq_lem_2330 (by norm_num)).at h₂ 0)
  have le := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => s.expansion k.ext k.closure s.matrix_linear_mem_of_val_lem_10 _ _ h (i₂.at h₂ 0).1
    ((two ce (by norm_num)).at h₂ 0) (matrixLinearDef_184.at h₂ 0) ((two witt_subspace_prop_lem_328 (by norm_num)).at h₂ 0)
  have lp := h₃.core_arithmetic_eq_lem_22326 0 fun _ h => s.contDef_14 k.core_arithmetic_eq_lem_14346 k.ext k.closure s.matrix_linear_mem_of_val_lem_10 _ _ h (i₃.at h₃ 0).1
    ((three ce (by norm_num)).at h₃ 0) (ex.at h₃ 0) ((three witt_subspace_prop_lem_328 (by norm_num)).at h₃ 0)
  have lq := h₃.core_arithmetic_eq_lem_22326 1 fun _ h => s.quotient _ _ h (i₃.at h₃ 1).1 ((three va (by norm_num)).at h₃ 1)
    ((three de (by norm_num)).at h₃ 1) ((three polynomial_rings_exists_lem_180 (by norm_num)).at h₃ 1) ((three fd (by norm_num)).at h₃ 1)
    ((three sd (by norm_num)).at h₃ 1) (lp.at h₃ 1)
  have artin_galois_le_lem_820 := h₃.core_arithmetic_eq_lem_22326 2 fun _ h => s.space s.mono k.card_le_lem_860 _ _ h ((three va (by norm_num)).at h₃ 2)
    ((three polynomial_rings_exists_lem_180 (by norm_num)).at h₃ 2) ((three fd (by norm_num)).at h₃ 2) ((three sg (by norm_num)).at h₃ 2)
    (lq.at h₃ 2)
  intro G' hG
  have four : ∀ {P i}, CoreArithmeticNs3494 G^[99 ^ i] P → i ≤ 99 → P G' := fun h hi => ((three h hi).next h₃) _ hG
  exact ⟨four core_arithmetic_prop_lem_1676 (by norm_num), four va (by norm_num), four ch (by norm_num), four IsCombinatoricsGraphLePred60 (by norm_num),
    four de (by norm_num), four polynomial_rings_exists_lem_180 (by norm_num), four cs (by norm_num), four combinatorics_graph_eq_lem_5482 (by norm_num), four cg (by norm_num),
    four matrixDetMatrixDef_20 (by norm_num), (al.next h₃) _ hG, (artin_galois_le_lem_820.next h₃) _ hG, four core_arithmetic_eq_lem_17194 (by norm_num), four cf (by norm_num),
    ((le.next h₂).next h₃) _ hG, four artin_galois_le_lem_2234 (by norm_num)⟩

theorem core_arithmetic_eq_lem_6000 (t : CoreArithmeticStruct94) (h : CoreArithmeticNs3170 G) (loc : CoreArithmeticNs3494 G Local2) : IsWittSubspaceLePred (jump G) (jump^[3] G)^[99 ^ 0] :=
  have l := loc _ h.core_arithmetic_le_lem_3312
  t.adjoin _ (jump^[2] G) _ ⟨h.abs_le_lem_2052 2, fun _ => le_rfl⟩ (t.level _ _ ⟨h.jump, fun _ => le_rfl⟩ l.2.2.1 l.2.2.2.1)

theorem core_arithmetic_prop_lem_648 (h : CoreArithmeticNs3170 G) (i : ℕ) {G' : ℕ → ℕ} (hG : ∀ b, (jump^[3] G)^[99 ^ (i + 1)] b ≤ G' b) :
    IsWittSubspaceLePred52 G (jump G) (jump^[3] G)^[99 ^ i] G' :=
  ⟨CoreArithmeticNs78.lift (i := 0) ⟨h, fun _ => le_rfl⟩,
    fun b => (h.core_arithmetic_le_lem_2706 1 2 b).trans ((h.abs_le_lem_2052 3).discr_log_abs_le_lem_54 (Nat.zero_le i) b), (h.abs_le_lem_2052 3).core_arithmetic_le_lem_572 i hG⟩

theorem core_arithmetic_eq_lem_8364 (k : CoreArithmeticStruct526) (s : CoreArithmeticStruct78) (t : CoreArithmeticStruct94) (h : CoreArithmeticNs3170 G) (loc : CoreArithmeticNs3494 G Local2) :
    CoreArithmeticNs3494 (tac_step_30 G) fun G' => IsMatrixLinearEqPred282 G' fun _ => True := by
  have step : ∀ {G}, CoreArithmeticNs3170 G → CoreArithmeticNs3494 G Local2 → IsPrimeExistsPred66 G (jump^[3] G)^[99 ^ 1] := fun h loc =>
    have ⟨⟨la, _, he, _⟩, va, _, _, de, polynomial_rings_exists_lem_180, cs, combinatorics_graph_eq_lem_5482, cg, _⟩ := loc _ fun _ => le_rfl
    t.step s.mono (t.val_fld_5466 k.expansion k.ext) (t.height k.card_le_lem_860) s.level _ _ _ _ (core_arithmetic_prop_lem_648 h 0 fun _ => le_rfl)
      la he va de polynomial_rings_exists_lem_180 cs combinatorics_graph_eq_lem_5482 cg (core_arithmetic_eq_lem_6000 t h loc)
  have top : ∀ n b, (jump^[3] (jump^[4 * n] G))^[99 ^ (1 + 1)] b ≤ jump^[4 * n + 4] G b := fun n b => by
    rw [Nat.add_comm (4 * n), Function.iterate_add_apply]
    exact ((h.abs_le_lem_2052 _).abs_le_lem_2052 3).core_arithmetic_le_lem_926 (by norm_num) b
  have up : ∀ n, CoreArithmeticNs3494 (jump^[4 * n] G) Local2 := fun n _ hG => loc _ fun b => by
    have := h.core_arithmetic_le_lem_2706 0 (4 * n) b
    rw [Nat.zero_add] at this
    exact this.trans (hG b)
  have below : ∀ n, IsPrimeLePred82 (jump^[4 * n] G) n := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      obtain ⟨-, va, -, -, -, -, -, combinatorics_graph_eq_lem_5482, -, matrixDetMatrixDef_20, al, artin_galois_le_lem_820, -⟩ := up n _ fun _ => le_rfl
      exact t.matrixLinearDef_792 s.mono n _ _ _ _ (core_arithmetic_prop_lem_648 (h.abs_le_lem_2052 _) 1 (top n)) va matrixDetMatrixDef_20 (t.mono _ combinatorics_graph_eq_lem_5482) al artin_galois_le_lem_820
        (step (h.abs_le_lem_2052 _) (up n)) ih
  refine (t.tac_step_30 s.mono G h).2.2 fun n => ?_
  obtain ⟨-, va, -, -, -, -, -, -, -, matrixDetMatrixDef_20, -⟩ := up n _ fun _ => le_rfl
  exact t.free s.mono k.expansion n _ _ _ _ (core_arithmetic_prop_lem_648 (h.abs_le_lem_2052 _) 1 (top n)) va matrixDetMatrixDef_20 (step (h.abs_le_lem_2052 _) (up n)) (below n)

theorem core_arithmetic_eq_lem_1850 {P : (ℕ → ℕ) → Prop} (h : CoreArithmeticNs3494 G P) : CoreArithmeticNs3494 G^[99 ^ 0] P := h

theorem core_arithmetic_eq_lem_15268 {P : (ℕ → ℕ) → Prop} (hG : CoreArithmeticNs3170 G) (h : CoreArithmeticNs3494 G P) (n : ℕ) : CoreArithmeticNs3494 (jump^[n] G) P :=
  fun _ h' => h _ fun b => (Nat.zero_add n ▸ hG.core_arithmetic_le_lem_2706 0 n b :).trans (h' b)

theorem core_arithmetic_prop_lem_2096 (k : CoreArithmeticStruct526) (s : CoreArithmeticStruct78) (t : CoreArithmeticStruct94) (h : CoreArithmeticNs3170 G) (loc : CoreArithmeticNs3494 G Local2)
    (free : IsMatrixLinearEqPred282 G fun _ => True) : CoreArithmeticNs3956 (jump^[3 + 1] G) := by
  have h₃ := h.abs_le_lem_2052 3
  have pole : ArtinGaloisValuesNs6 (jump^[3] G)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.card_le_lem_860 s.level _ _ _ _ (core_arithmetic_prop_lem_648 h 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 free (core_arithmetic_eq_lem_6000 t h loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, artin_galois_le_lem_2234⟩ := (core_arithmetic_eq_lem_1850 (core_arithmetic_eq_lem_15268 h loc 3)).at h₃ (0 + 1)
  rw [Function.iterate_succ_apply']
  exact t.tower s.mono _ _ (h₃.core_arithmetic_le_lem_572 (0 + 1) (h₃.core_arithmetic_le_lem_926 (by norm_num))) la va cf le pole artin_galois_le_lem_2234

theorem core_arithmetic_prop_lem_3270 (k : CoreArithmeticStruct526) (s : CoreArithmeticStruct78) (t : CoreArithmeticStruct94) (h : CoreArithmeticNs3170 G) (loc : CoreArithmeticNs3494 G Local2)
    (tower : CoreArithmeticNs3956 G) : WittSubspacePointNs2 (jump^[3 + 1] G) := by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, core_arithmetic_eq_lem_17194, -⟩ := loc _ fun _ => le_rfl
  rw [Function.iterate_succ_apply']
  exact t.val_fld_6622 s.mono t.base t.minpoly k.tangent _ _ _ _ (core_arithmetic_prop_lem_648 h 0 ((h.abs_le_lem_2052 3).core_arithmetic_le_lem_926 (by norm_num)))
    la ta core_arithmetic_eq_lem_17194 tower (core_arithmetic_eq_lem_6000 t h loc)

theorem matrix_linear_prop_lem_2180 (k : CoreArithmeticStruct526) (t : CoreArithmeticStruct94) (h : CoreArithmeticNs3170 G) (loc : CoreArithmeticNs3494 G Local2) (matrixDef_726 : WittSubspacePointNs2 G) :
    IsCoreArithmeticEqPred762 (jump G) := by
  have core_arithmetic_prop_lem_1676 : CoreArithmeticNs3494 G^[99 ^ 0] WittSubspaceNs958 := fun _ h' => (loc _ h').1
  have fr := h.core_arithmetic_eq_lem_22326 0 fun _ h' => t.frames k.le _ _ h' (core_arithmetic_prop_lem_1676.at h 0).2.2.1 (core_arithmetic_prop_lem_1676.at h 0).2.2.2.1 matrixDef_726
  have matrixMatrixDef_250 := h.core_arithmetic_eq_lem_22326 1 fun _ h' => t.quot _ _ h' (core_arithmetic_prop_lem_1676.at h 1).2.2.1 (fr.at h 1)
  have tm := h.core_arithmetic_eq_lem_22326 2 fun _ h' => t.sum_eq_lem_2612 _ _ h' (matrixMatrixDef_250.at h 2)
  have artin_galois_prop_of_ideal_lem_22 := h.core_arithmetic_eq_lem_22326 1 fun _ h' => t.field _ _ h' (core_arithmetic_prop_lem_1676.at h 1).1 (core_arithmetic_prop_lem_1676.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have matrix_det_le_of_prod_lem_2 := h.core_arithmetic_eq_lem_22326 2 fun _ h' => t.val_fld_930 k.sum k.count _ _ h' (core_arithmetic_prop_lem_1676.at h 2).1 (core_arithmetic_prop_lem_1676.at h 2).2.2.2.2.2.2.2.1
    (core_arithmetic_prop_lem_1676.at h 2).2.2.2.2.2.2.2.2.2 (artin_galois_prop_of_ideal_lem_22.at h 2)
  exact ⟨fr _ (h.core_arithmetic_le_lem_926 (by norm_num)), tm _ (h.core_arithmetic_le_lem_926 (by norm_num)),
    t.core_arithmetic_eq_of_log_lem_2 k.dual k.ext _ (matrix_det_le_of_prod_lem_2 _ (h.core_arithmetic_le_lem_926 (by norm_num)))⟩

theorem core_arithmetic_prop_lem_1688 (k : CoreArithmeticStruct526) (s : CoreArithmeticStruct78) (t : CoreArithmeticStruct94) (base : CoreArithmeticNs2410) (core_arithmetic_eq_lem_13418 : IsCoreArithmeticEqPred1730)
    {B blockSize : ℕ → ℕ} (abelian_heights_prop_lem_146 : IsCardLePred14 B) (pass : IsCardLePred122 blockSize) : IsCoreArithmeticEqPred762 (wittSubspaceDef_300 B blockSize) := by
  obtain ⟨h₀, hc⟩ := base B blockSize abelian_heights_prop_lem_146 pass
  have matrix_eq_zero_lem_78 : ∀ {α : Type} (f : α → α) x, f^[8] x = f^[4] (f^[4] x) := fun _ _ => rfl
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  rw [wittSubspaceDef_300, matrix_eq_zero_lem_78, nine]
  generalize baseBound B blockSize = G at h₀ hc
  have core_arithmetic_prop_lem_1676 : CoreArithmeticNs3494 (jump^[4] G) WittSubspaceNs958 := fun _ h => core_arithmetic_eq_lem_13418 _ _ ⟨h₀, h⟩ hc
  have loc := core_arithmetic_prop_lem_3522 k s (h₀.abs_le_lem_2052 4) (core_arithmetic_eq_lem_1850 core_arithmetic_prop_lem_1676)
  have h₈ := (h₀.abs_le_lem_2052 4).abs_le_lem_2052 4
  obtain ⟨hC, hle, -⟩ := t.tac_step_30 s.mono _ h₈
  have free := core_arithmetic_eq_lem_8364 k s t h₈ loc _ fun _ => le_rfl
  replace loc : CoreArithmeticNs3494 (tac_step_30 (jump^[4] (jump^[4] G))) Local2 := fun _ h => loc _ fun b => (hle b).trans (h b)
  exact matrix_linear_prop_lem_2180 k t ((hC.abs_le_lem_2052 _).abs_le_lem_2052 _) (core_arithmetic_eq_lem_15268 (hC.abs_le_lem_2052 _) (core_arithmetic_eq_lem_15268 hC loc _) _)
    (core_arithmetic_prop_lem_3270 k s t (hC.abs_le_lem_2052 _) (core_arithmetic_eq_lem_15268 hC loc _) (core_arithmetic_prop_lem_2096 k s t hC loc free))

end Arithmetic2.V.MatrixLinearNs768
