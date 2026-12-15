import Proofs.CoreArithmetic.PolynomialRingsNs966LogEqPred2

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

structure PolynomialRingsNs54 (G : ℕ → ℕ) : Prop where
  good : CoreArithmeticNs3170 G
  pole : MatrixLinearNs2526.MvpolyPolyPrimeStruct40
  dual : MatrixLinearNs2526.PolynomialRingsStruct130
  ext : MatrixLinearNs2526.PolynomialRingsStruct226
  val_fld_6606 : CompleteVarieties.CoreArithmeticNs2554.IsMvpolyPolyEqPred96
  val_fld_1906 : PolynomialRingsNs1984
  val_fld_1438 : PolynomialRingsStruct372
  val_fld_5574 : MatrixLinearNs2156
  val_fld_3950 : PolynomialRingsNs1742
  conductor : PolynomialRingsNs22
  lift : ArtinGaloisMainNs4
  etale : PolynomialRingsNs2248
  count : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2
  witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 G^[99 ^ 0] PolynomialRingsNs10.CoreArithmeticNs134
  combinatorics_graph_eq_lem_5172 : CoreArithmeticNs3494 G^[99 ^ 0] NcardAbsStruct10
  matrix_linear_eq_lem_6808 : CoreArithmeticNs3494 G^[99 ^ 0] PolynomialRingsNs10.PolynomialRingsNs292
  generator : CoreArithmeticNs3494 G^[99 ^ 0] AbelianHeightsNs20
  core_arithmetic_prop_lem_1400 : CoreArithmeticNs3494 G^[99 ^ 0] ArtinGaloisNs748
  schemes_curves_eq_lem_248 : CoreArithmeticNs3494 G^[99 ^ 0] CoreArithmeticNs50
  core_arithmetic_prop_lem_1492 : CoreArithmeticNs3494 (jump G)^[99 ^ 0] HeightTransfer.IsAbsMemPred12
  model : CoreArithmeticNs3494 (jump G)^[99 ^ 0] PolynomialRingsNs858.IsCardExistsPred66

structure WittSubspaceNs1034 : Prop where
  val_fld_3480 : IsPolynomialRingsEqPred324
  val_fld_4014 : IsPolynomialRingsEqPred1430
  val_fld_4202 : IsPolynomialRingsEqPred1668
  power : IsPolynomialRingsEqPred1312
  val_fld_1480 : IsPolynomialRingsEqPred1684
  denominator : WittSubspaceNs1030
  IsSubmoduleCoeffWittLtPred : IsPolynomialRingsEqPred1048
  val_fld_2876 : IsPolynomialRingsEqPred864
  val_fld_1430 : IsCoreArithmeticEqPred1292
  val_fld_1584 : IsPolynomialRingsEqPred338
  cut : IsArtinGaloisEqPred1278
  val_fld_4706 : IsPolynomialRingsEqPred1146
  round : WittSubspaceNs1068
  val_fld_6036 : IsPolynomialRingsEqPred98
  step : AbelianHeightsNs546
  shrink : IsCoreArithmeticEqPred2550
  val_fld_2170 : IsPolynomialRingsEqPred434
  val_fld_670 : IsCoreArithmeticLePred178
  core_arithmetic_eq_lem_18102 : AbelianHeightsNs386
  val_fld_6096 : IsAnalyticExistsPred4
  points : IsAbelianHeightsEqPred872
  core_arithmetic_eq_lem_21400 : IsAbelianHeightsEqPred488

structure CoreArithmeticNs908 : Prop where
  size : IsCoreArithmeticLePred398
  val_fld_5482 : IsNormProdExistsPred
  wittSubspaceDef_454 : IsMvpolyPolyDiscrExistsPred10
  divisors : IsWittSubspaceEqPred440
  integers : IsWittSubspaceEqPred910
  complex : IsWittSubspaceEqPred770
  val_fld_4474 : IsWittSubspaceEqPred146
  monic : IsWittSubspaceEqPred1480
  core_arithmetic_eq_lem_7474 : IsWittSubspaceEqPred130
  val_fld_764 : IsWittSubspaceLePred120
  core_arithmetic_prop_lem_1290 : IsWittSubspaceLePred110
  canonical : IsWittSubspaceLtPred62
  powers : IsWittSubspaceLePred168

variable {G : ℕ → ℕ}

theorem core_arithmetic_prop_lem_624 (t : PolynomialRingsNs54 G) (p : WittSubspaceNs1034) (forms : InjValStruct) :
    CoreArithmeticNs3494 (jump (jump (jump (jump G))))^[99 ^ 1] IsPolynomialRingsExistsPred382 := by
  have h₀ := t.good
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have h₃ := h₂.jump
  have h₄ := h₃.jump
  have pl := p.val_fld_3480 t.val_fld_1906 t.val_fld_1438 t.val_fld_5574
  have ul := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.val_fld_1480 t.conductor _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0) (t.generator.at h₀ 0)
  have mvpolyPolyIdealDef_138 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.IsSubmoduleCoeffWittLtPred t.pole _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0) (t.generator.at h₀ 0)
  have fs := h₀.core_arithmetic_eq_lem_22326 1 fun _ h =>
    p.val_fld_2876 pl _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (p.denominator t.pole pl _ (ul.at h₀ 1)) (mvpolyPolyIdealDef_138.at h₀ 1)
  have matrix_linear_eq_lem_2250 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.cut _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.round t.val_fld_5574 (p.val_fld_4014 t.val_fld_3950) _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
    (t.core_arithmetic_prop_lem_1400.at h₀ 0) (t.schemes_curves_eq_lem_248.at h₀ 0)
  have l₁ := t.witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀
  have sf := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => p.val_fld_1430 t.dual t.ext t.val_fld_6606 _ _ h (l₁.at h₁ 0)
    ((t.combinatorics_graph_eq_lem_5172.next h₀).at h₁ 0) (t.core_arithmetic_prop_lem_1492.at h₁ 0) (t.model.at h₁ 0)
  have lw := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => p.val_fld_4706 _ _ h (l₁.at h₁ 1) ((t.combinatorics_graph_eq_lem_5172.next h₀).at h₁ 1) (sf.at h₁ 1)
    (p.val_fld_1584 t.pole _ ((t.matrix_linear_eq_lem_6808.next h₀).at h₁ 1))
  have rw := h₁.core_arithmetic_eq_lem_1572 fun _ h => p.val_fld_6036 _ _ h ((convexMeasureDef_652.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => p.step _ _ h (l₂.at h₂ 0) (((matrix_linear_eq_lem_2250.next h₀).next h₁).at h₂ 0)
    ((lw.next h₁).at h₂ 0) (rw.at h₂ 0)
  have sh := h₃.core_arithmetic_eq_lem_1572 fun _ h => p.shrink _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.core_arithmetic_eq_lem_22326 0 fun _ h => p.val_fld_2170 forms (p.power (p.val_fld_4202 t.val_fld_1438 t.dual t.ext)) _ _ h
    (((l₂.next h₂).next h₃).at h₄ 0) (((((fs.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (sh.at h₄ 0)

theorem core_arithmetic_eq_lem_15626 (t : PolynomialRingsNs54 G) (p : WittSubspaceNs1034) (sums : MatrixLinearNs110.FinPlaceInjStruct4) {G₀ H : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 H)
    (h_le_hyp_12506 : ∀ b, G₀ b ≤ H b) (le : ∀ b, G b ≤ H b) (small : CoreArithmeticNs3494 H^[99 ^ 1] IsPolynomialRingsExistsPred382) :
    (DivisorialModels.IsMvpolyPolyLogHeightLePred6 G₀ → CoreArithmeticNs3494 (jump (jump H))^[99 ^ 1] (WittSubspaceNs38 DiscrFinrankLogStruct36)) ∧
      (IsLogEqPred2 G₀ → CoreArithmeticNs3494 (jump (jump H))^[99 ^ 1] (WittSubspaceNs38 fun d _ => DiscrFinrankLogStruct16 d)) := by
  have h₁ := h₀.jump
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 H^[99 ^ 0] PolynomialRingsNs10.CoreArithmeticNs134 := fun _ h => t.witt_subspace_eq_of_mvpoly_poly_lem_350 _ fun b => (le b).trans (h b)
  have complex_analytic_eq_lem_432 := p.val_fld_670 t.count sums G₀ _ _ (fun b => (h_le_hyp_12506 b).trans (h₀.discr_log_abs_le_lem_54 (Nat.zero_le 1) b))
    (h₀.core_arithmetic_le_lem_572 1 (h₀.core_arithmetic_le_lem_926 (by norm_num))) (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (small.at h₀ 1)
  have de := p.core_arithmetic_eq_lem_18102 t.lift t.etale t.dual t.ext _ h₁ ((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).at h₁ 0)
  exact ⟨fun v => h₁.jump.core_arithmetic_eq_lem_22326 0 fun _ h => p.points sums p.val_fld_6096 _ _ _ h₁ h de (complex_analytic_eq_lem_432.1 v),
    fun v => h₁.jump.core_arithmetic_eq_lem_22326 0 fun _ h => p.core_arithmetic_eq_lem_21400 sums p.val_fld_6096 _ _ _ h₁ h de (complex_analytic_eq_lem_432.2 v)⟩

theorem core_arithmetic_prop_lem_3744 (s : CoreArithmeticNs908) (convex_measure_eq_lem_1400 : Curves.InjAbsStruct6) (lower : Curves.FinrankInjAbsStruct) (h₀ : CoreArithmeticNs3170 G)
    (core_arithmetic_eq_lem_16174 : CoreArithmeticNs3494 G^[99 ^ 1] (WittSubspaceNs38 DiscrFinrankLogStruct36)) : CoreArithmeticNs3494 (jump G) (WittSubspaceNs38 IsArtinGaloisLePred120) := by
  have up : ∀ {P Q} (i : ℕ), IsWittSubspaceEqPred142 P Q → CoreArithmeticNs3494 G^[99 ^ i] (WittSubspaceNs38 P) → CoreArithmeticNs3494 G^[99 ^ (i + 1)] (WittSubspaceNs38 Q) :=
    fun i y f => h₀.core_arithmetic_eq_lem_22326 i fun _ h => y _ _ h (f.at h₀ i le_rfl)
  have matrixDetMatrixDef_20 := up 1 s.divisors core_arithmetic_eq_lem_16174
  have matrixLinearDef_510 := up 3 s.val_fld_4474 (up 2 s.complex matrixDetMatrixDef_20)
  have mvpolyPolyIdealDef_142 := up 4 (s.val_fld_764 s.size s.val_fld_5482) matrixLinearDef_510
  have mvpolyPolyDef_720 := up 5 (s.core_arithmetic_prop_lem_1290 s.size s.wittSubspaceDef_454) mvpolyPolyIdealDef_142
  intro G' h g d hd
  exact ⟨core_arithmetic_eq_lem_16174.next h₀ (by norm_num) G' h g d hd, matrixDetMatrixDef_20.next h₀ (by norm_num) G' h g d hd,
    (up 1 s.integers core_arithmetic_eq_lem_16174).next h₀ (by norm_num) G' h g d hd, matrixLinearDef_510.next h₀ (by norm_num) G' h g d hd,
    (up 4 s.monic matrixLinearDef_510).next h₀ (by norm_num) G' h g d hd, (up 4 (s.core_arithmetic_eq_lem_7474 s.size) matrixLinearDef_510).next h₀ (by norm_num) G' h g d hd,
    (up 2 (s.canonical convex_measure_eq_lem_1400 lower) matrixDetMatrixDef_20).next h₀ (by norm_num) G' h g d hd, fun h₃ =>
      ⟨mvpolyPolyIdealDef_142.next h₀ (by norm_num) G' h g d hd h₃, mvpolyPolyDef_720.next h₀ (by norm_num) G' h g d hd h₃,
        (up 6 s.powers mvpolyPolyDef_720).next h₀ (by norm_num) G' h g d hd h₃⟩⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs966
