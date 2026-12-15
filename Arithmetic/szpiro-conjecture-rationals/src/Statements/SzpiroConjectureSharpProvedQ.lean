import Statements.SzpiroConjectureSharp
import Proofs.AbelianHeights.PolynomialRingsNs22AbelianHeightsEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_7644 : @SzpiroConjectureSharp.AbcStatement.tower = @_root_.AbcStatement.tower := rfl

theorem CoreArithmeticNs1588.definitions_rfl_bridge :
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.Corollaries.ConductorCount.HasCoefficientOrders ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.Corollaries.ConductorCount.HasCuspAtOrigin ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.cubicDisc = @_root_.Corollaries.ConductorCount.cubicDisc ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasStarOrders = @_root_.Corollaries.ConductorCount.HasStarOrders ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.Corollaries.ConductorCount.SatisfiesStarCondition ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf = @_root_.Corollaries.ConductorCount.IsModelOf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs1588.abelian_heights_eq_lem_904 : @SzpiroConjectureSharp.Corollaries.twoCubic = @_root_.Corollaries.twoCubic := rfl

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_14096 : @SzpiroConjectureSharp.Corollaries.curveArea = @_root_.Corollaries.curveArea := rfl

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_5496 : @SzpiroConjectureSharp.Corollaries.faltingsHeightInt = @_root_.Corollaries.faltingsHeightInt := rfl

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_25484 : @SzpiroConjectureSharp.Corollaries.nonsingularPoints = @_root_.Corollaries.nonsingularPoints := rfl

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_24640 : @SzpiroConjectureSharp.Corollaries.localIndex = @_root_.Corollaries.localIndex := rfl

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_7952 : @SzpiroConjectureSharp.Corollaries.tamagawaProduct = @_root_.Corollaries.tamagawaProduct := rfl

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_1554 : @SzpiroConjectureSharp.Corollaries.IsGloballyMinimal = @_root_.Corollaries.IsGloballyMinimal := rfl

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_4662 : @SzpiroConjectureSharp.Corollaries.sizeRoot = @_root_.Corollaries.sizeRoot := rfl

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_10216 : @SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.Arithmetic2.ExplicitConstantsForm.integerConstant := by
  funext n
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant _root_.Arithmetic2.ExplicitConstantsForm.integerConstant
  rw [CoreArithmeticNs1588.core_arithmetic_eq_lem_7644]

theorem CoreArithmeticNs1588.abs_eq_lem_560 : @SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues = @_root_.Corollaries.ConductorCount.oggValues := by
  funext p _ E
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_2236 n, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_5436, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_5670, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_2224, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_2836 0, h1, h2, h3⟩
      | succ n => exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_2836 (n + 1), h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_1134, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_1782, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.AbelianHeightsNs354.val_fld_6626, h1, h2, h3⟩
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem CoreArithmeticNs1588.core_arithmetic_eq_lem_7336 : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent = @_root_.Corollaries.ConductorCount.conductorExponent := by
  funext p _ E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent _root_.Corollaries.ConductorCount.conductorExponent
  rw [CoreArithmeticNs1588.abs_eq_lem_560]

theorem CoreArithmeticNs1588.abs_eq_lem_1124 : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductor = @_root_.Corollaries.ConductorCount.conductor_2 := by
  funext E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor _root_.Corollaries.ConductorCount.conductor_2
  first
    | (rw [CoreArithmeticNs1588.core_arithmetic_eq_lem_7336]; done)
    | (rw [CoreArithmeticNs1588.core_arithmetic_eq_lem_7336]; rfl)

theorem CoreArithmeticNs1588.statement_type_bridge : SzpiroConjectureSharp.OverRationals =
    (type_of% @Arithmetic2.CoreArithmeticNs202.PolynomialRingsNs22.abelian_heights_le_of_abs_lem_2) := by
  unfold SzpiroConjectureSharp.OverRationals
  first
    | (rw [CoreArithmeticNs1588.abs_eq_lem_1124, CoreArithmeticNs1588.core_arithmetic_eq_lem_10216, CoreArithmeticNs1588.core_arithmetic_eq_lem_4662, CoreArithmeticNs1588.core_arithmetic_eq_lem_1554,
        CoreArithmeticNs1588.core_arithmetic_eq_lem_5496, CoreArithmeticNs1588.core_arithmetic_eq_lem_7952]; done)
    | (rw [CoreArithmeticNs1588.abs_eq_lem_1124, CoreArithmeticNs1588.core_arithmetic_eq_lem_10216, CoreArithmeticNs1588.core_arithmetic_eq_lem_4662, CoreArithmeticNs1588.core_arithmetic_eq_lem_1554,
        CoreArithmeticNs1588.core_arithmetic_eq_lem_5496, CoreArithmeticNs1588.core_arithmetic_eq_lem_7952]; rfl)

theorem CoreArithmeticNs1588.conjecture_proved_entry : SzpiroConjectureSharp.OverRationals :=
  CoreArithmeticNs1588.statement_type_bridge.mpr @Arithmetic2.CoreArithmeticNs202.PolynomialRingsNs22.abelian_heights_le_of_abs_lem_2
