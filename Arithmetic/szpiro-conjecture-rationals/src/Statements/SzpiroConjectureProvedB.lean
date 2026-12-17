import Statements.SzpiroConjecture
import Proofs.Weierstrass.WeierstrassLog

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem AuxNs2248.aux_eq_lem_4942 : @SzpiroConjecture.AbcStatement.tower = @_root_.aux_sym_4157.aux_sym_8097 := rfl

theorem AuxNs2248.aux_eq_lem_11606 :
    @SzpiroConjecture.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.AuxNs3019.AuxNs531.AuxNs631 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.AuxNs3019.AuxNs531.HasCuspAtOriginInternal ∧
    @SzpiroConjecture.Corollaries.ConductorCount.cubicDisc = @_root_.AuxNs3019.AuxNs531.aux_sym_4929 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasStarOrders = @_root_.AuxNs3019.AuxNs531.HasStarOrdersInternal ∧
    @SzpiroConjecture.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.AuxNs3019.AuxNs531.SatisfiesStarConditionInternal ∧
    @SzpiroConjecture.Corollaries.ConductorCount.IsModelOf = @_root_.AuxNs3019.AuxNs531.IsModelOfInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AuxNs2248.aux_eq_lem_1116 : @SzpiroConjecture.Corollaries.IsGloballyMinimal = @_root_.AuxNs3019.IsGloballyMinimalInternal := rfl

theorem AuxNs2248.aux_eq_lem_3158 : @SzpiroConjecture.Corollaries.sizeRoot = @_root_.AuxNs3019.aux_sym_7981 := rfl

theorem AuxNs2248.aux_eq_lem_6567 : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.aux_sym_5167.AuxNs2861.integerConstant_2 := by
  funext n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant _root_.aux_sym_5167.AuxNs2861.integerConstant_2
  rw [AuxNs2248.aux_eq_lem_4942]

theorem AuxNs2248.aux_eq_lem_5766 : @SzpiroConjecture.Corollaries.ConductorCount.oggValues = @_root_.AuxNs3019.AuxNs531.oggValues_2 := by
  funext p _ E
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor_4 n, h1, h2, h3⟩
    · exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor_8, h1, h2, h3⟩
    · exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor_9, h1, h2, h3⟩
    · exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor_3, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor_5 0, h1, h2, h3⟩
      | succ n => exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor_5 (n + 1), h1, h2, h3⟩
    · exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor, h1, h2, h3⟩
    · exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor_2, h1, h2, h3⟩
    · exact ⟨W, _root_.AuxNs3019.AuxNs531.KodairaSymbolInternal.ctor_10, h1, h2, h3⟩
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

theorem AuxNs2248.aux_lem_9443 : @SzpiroConjecture.Corollaries.ConductorCount.conductorExponent = @_root_.AuxNs3019.AuxNs531.conductorExponentInternal := by
  funext p _ E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent _root_.AuxNs3019.AuxNs531.conductorExponentInternal
  rw [AuxNs2248.aux_eq_lem_5766]

theorem AuxNs2248.aux_eq_lem_12090 : @SzpiroConjecture.Corollaries.ConductorCount.conductor = @_root_.AuxNs3019.AuxNs531.aux_decl_261 := by
  funext E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor _root_.AuxNs3019.AuxNs531.aux_decl_261
  first
    | (rw [AuxNs2248.aux_lem_9443]; done)
    | (rw [AuxNs2248.aux_lem_9443]; rfl)

theorem AuxNs2248.aux_sym_1626 : SzpiroConjecture.OverRationals =
    (type_of% fun n W hΔ hW B hB => (@aux_sym_5167.AuxNs404.AuxNs88.szpiro_over_rationals n W hΔ hW B hB).1) := by
  unfold SzpiroConjecture.OverRationals
  first
    | (rw [AuxNs2248.aux_eq_lem_12090, AuxNs2248.aux_eq_lem_6567, AuxNs2248.aux_eq_lem_3158, AuxNs2248.aux_eq_lem_1116]; done)
    | (rw [AuxNs2248.aux_eq_lem_12090, AuxNs2248.aux_eq_lem_6567, AuxNs2248.aux_eq_lem_3158, AuxNs2248.aux_eq_lem_1116]; rfl)

theorem AuxNs2248.aux_sym_8590 : SzpiroConjecture.OverRationals :=
  AuxNs2248.aux_sym_1626.mpr fun n W hΔ hW B hB => (@aux_sym_5167.AuxNs404.AuxNs88.szpiro_over_rationals n W hΔ hW B hB).1
