import Statements.SzpiroConjecture
import Proofs.AbelianHeights.PolynomialRingsNs22AbelianHeightsEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem CoreArithmeticNs1268.core_arithmetic_eq_lem_7644 : @SzpiroConjecture.AbcStatement.tower = @_root_.AbcStatement.tower := rfl

theorem CoreArithmeticNs1268.definitions_rfl_bridge :
    @SzpiroConjecture.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.Corollaries.ConductorCount.HasCoefficientOrders ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.Corollaries.ConductorCount.HasCuspAtOrigin ∧
    @SzpiroConjecture.Corollaries.ConductorCount.cubicDisc = @_root_.Corollaries.ConductorCount.cubicDisc ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasStarOrders = @_root_.Corollaries.ConductorCount.HasStarOrders ∧
    @SzpiroConjecture.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.Corollaries.ConductorCount.SatisfiesStarCondition ∧
    @SzpiroConjecture.Corollaries.ConductorCount.IsModelOf = @_root_.Corollaries.ConductorCount.IsModelOf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs1268.core_arithmetic_eq_lem_1554 : @SzpiroConjecture.Corollaries.IsGloballyMinimal = @_root_.Corollaries.IsGloballyMinimal := rfl

theorem CoreArithmeticNs1268.core_arithmetic_eq_lem_4662 : @SzpiroConjecture.Corollaries.sizeRoot = @_root_.Corollaries.sizeRoot := rfl

theorem CoreArithmeticNs1268.core_arithmetic_eq_lem_10216 : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.Arithmetic2.ExplicitConstantsForm.integerConstant := by
  funext n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant _root_.Arithmetic2.ExplicitConstantsForm.integerConstant
  rw [CoreArithmeticNs1268.core_arithmetic_eq_lem_7644]

theorem CoreArithmeticNs1268.abs_eq_lem_560 : @SzpiroConjecture.Corollaries.ConductorCount.oggValues = @_root_.Corollaries.ConductorCount.oggValues := by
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
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem CoreArithmeticNs1268.core_arithmetic_eq_lem_7336 : @SzpiroConjecture.Corollaries.ConductorCount.conductorExponent = @_root_.Corollaries.ConductorCount.conductorExponent := by
  funext p _ E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent _root_.Corollaries.ConductorCount.conductorExponent
  rw [CoreArithmeticNs1268.abs_eq_lem_560]

theorem CoreArithmeticNs1268.abs_eq_lem_1124 : @SzpiroConjecture.Corollaries.ConductorCount.conductor = @_root_.Corollaries.ConductorCount.conductor_2 := by
  funext E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor _root_.Corollaries.ConductorCount.conductor_2
  first
    | (rw [CoreArithmeticNs1268.core_arithmetic_eq_lem_7336]; done)
    | (rw [CoreArithmeticNs1268.core_arithmetic_eq_lem_7336]; rfl)

theorem CoreArithmeticNs1268.statement_type_bridge : SzpiroConjecture.OverRationals =
    (type_of% fun n W hΔ hW B hB => (@Arithmetic2.CoreArithmeticNs202.PolynomialRingsNs22.abelian_heights_le_of_abs_lem_2 n W hΔ hW B hB).1) := by
  unfold SzpiroConjecture.OverRationals
  first
    | (rw [CoreArithmeticNs1268.abs_eq_lem_1124, CoreArithmeticNs1268.core_arithmetic_eq_lem_10216, CoreArithmeticNs1268.core_arithmetic_eq_lem_4662, CoreArithmeticNs1268.core_arithmetic_eq_lem_1554]; done)
    | (rw [CoreArithmeticNs1268.abs_eq_lem_1124, CoreArithmeticNs1268.core_arithmetic_eq_lem_10216, CoreArithmeticNs1268.core_arithmetic_eq_lem_4662, CoreArithmeticNs1268.core_arithmetic_eq_lem_1554]; rfl)

theorem CoreArithmeticNs1268.conjecture_proved_entry : SzpiroConjecture.OverRationals :=
  CoreArithmeticNs1268.statement_type_bridge.mpr fun n W hΔ hW B hB => (@Arithmetic2.CoreArithmeticNs202.PolynomialRingsNs22.abelian_heights_le_of_abs_lem_2 n W hΔ hW B hB).1
