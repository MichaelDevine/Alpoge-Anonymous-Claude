import Statements.SzpiroConjectureSharp
import Proofs.Weierstrass.WeierstrassLog

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem AuxNs2756.aux_eq_lem_4942 : @SzpiroConjectureSharp.AbcStatement.tower = @_root_.aux_sym_4157.aux_sym_8097 := rfl

theorem AuxNs2756.aux_eq_lem_11606 :
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.AuxNs3019.AuxNs531.AuxNs631 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.AuxNs3019.AuxNs531.HasCuspAtOriginInternal ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.cubicDisc = @_root_.AuxNs3019.AuxNs531.aux_sym_4929 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasStarOrders = @_root_.AuxNs3019.AuxNs531.HasStarOrdersInternal ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.AuxNs3019.AuxNs531.SatisfiesStarConditionInternal ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf = @_root_.AuxNs3019.AuxNs531.IsModelOfInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AuxNs2756.aux_eq_lem_4627 : @SzpiroConjectureSharp.Corollaries.twoCubic = @_root_.AuxNs3019.aux_sym_6085 := rfl

theorem AuxNs2756.curveArea_eq : @SzpiroConjectureSharp.Corollaries.curveArea = @_root_.AuxNs3019.curveArea_2 := rfl

theorem AuxNs2756.faltingsHeightInt_eq : @SzpiroConjectureSharp.Corollaries.faltingsHeightInt = @_root_.AuxNs3019.faltingsHeightIntInternal := rfl

theorem AuxNs2756.nonsingularPoints_eq : @SzpiroConjectureSharp.Corollaries.nonsingularPoints = @_root_.AuxNs3019.nonsingularPoints_2 := rfl

theorem AuxNs2756.localIndex_eq : @SzpiroConjectureSharp.Corollaries.localIndex = @_root_.AuxNs3019.auxDef_1900 := rfl

theorem AuxNs2756.tamagawaProduct_eq : @SzpiroConjectureSharp.Corollaries.tamagawaProduct = @_root_.AuxNs3019.tamagawaProduct_2 := rfl

theorem AuxNs2756.aux_eq_lem_1116 : @SzpiroConjectureSharp.Corollaries.IsGloballyMinimal = @_root_.AuxNs3019.IsGloballyMinimalInternal := rfl

theorem AuxNs2756.aux_eq_lem_3158 : @SzpiroConjectureSharp.Corollaries.sizeRoot = @_root_.AuxNs3019.aux_sym_7981 := rfl

theorem AuxNs2756.aux_eq_lem_6567 : @SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.aux_sym_5167.AuxNs2861.integerConstant_2 := by
  funext n
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant _root_.aux_sym_5167.AuxNs2861.integerConstant_2
  rw [AuxNs2756.aux_eq_lem_4942]

theorem AuxNs2756.aux_eq_lem_5766 : @SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues = @_root_.AuxNs3019.AuxNs531.oggValues_2 := by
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

theorem AuxNs2756.aux_lem_9443 : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent = @_root_.AuxNs3019.AuxNs531.conductorExponentInternal := by
  funext p _ E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent _root_.AuxNs3019.AuxNs531.conductorExponentInternal
  rw [AuxNs2756.aux_eq_lem_5766]

theorem AuxNs2756.aux_eq_lem_12090 : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductor = @_root_.AuxNs3019.AuxNs531.aux_decl_261 := by
  funext E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor _root_.AuxNs3019.AuxNs531.aux_decl_261
  first
    | (rw [AuxNs2756.aux_lem_9443]; done)
    | (rw [AuxNs2756.aux_lem_9443]; rfl)

theorem AuxNs2756.aux_sym_1626 : SzpiroConjectureSharp.OverRationals =
    (type_of% @aux_sym_5167.AuxNs404.AuxNs88.szpiro_over_rationals) := by
  unfold SzpiroConjectureSharp.OverRationals
  first
    | (rw [AuxNs2756.aux_eq_lem_12090, AuxNs2756.aux_eq_lem_6567, AuxNs2756.aux_eq_lem_3158, AuxNs2756.aux_eq_lem_1116,
        AuxNs2756.faltingsHeightInt_eq, AuxNs2756.tamagawaProduct_eq]; done)
    | (rw [AuxNs2756.aux_eq_lem_12090, AuxNs2756.aux_eq_lem_6567, AuxNs2756.aux_eq_lem_3158, AuxNs2756.aux_eq_lem_1116,
        AuxNs2756.faltingsHeightInt_eq, AuxNs2756.tamagawaProduct_eq]; rfl)

theorem AuxNs2756.aux_sym_8590 : SzpiroConjectureSharp.OverRationals :=
  AuxNs2756.aux_sym_1626.mpr @aux_sym_5167.AuxNs404.AuxNs88.szpiro_over_rationals
