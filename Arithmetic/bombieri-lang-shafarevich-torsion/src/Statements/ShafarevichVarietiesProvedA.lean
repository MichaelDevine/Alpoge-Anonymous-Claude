import Statements.ShafarevichVarieties
import Proofs.CoreArithmetic.CoreArithmeticNs614CoreArithmeticEq

theorem CoreArithmeticNs972.definitions_rfl_bridge :
    @ShafarevichVarieties.SmoothHypersurfaces.IsSmoothForm = @_root_.SmoothHypersurfaces.IsSmoothForm ∧
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.SmoothHypersurfaces.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.Quantitative.GoodReduction = @_root_.SmoothHypersurfaces.Quantitative.GoodReduction ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.SmoothHypersurfaces.EffectiveCase.cond_2 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Szpiro = @_root_.SmoothHypersurfaces.EffectiveCase.Szpiro ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Count = @_root_.SmoothHypersurfaces.EffectiveCase.Count2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs972.statement_type_bridge : ShafarevichVarieties.Hypersurfaces = ((type_of% @CoreArithmeticNs614.count_2) ∧ (type_of% @CoreArithmeticNs614.core_arithmetic_eq_lem_10868)) :=
  rfl

theorem CoreArithmeticNs972.conjecture_proved_entry : ShafarevichVarieties.Hypersurfaces :=
  CoreArithmeticNs972.statement_type_bridge.mpr ⟨CoreArithmeticNs614.count_2, CoreArithmeticNs614.core_arithmetic_eq_lem_10868⟩
