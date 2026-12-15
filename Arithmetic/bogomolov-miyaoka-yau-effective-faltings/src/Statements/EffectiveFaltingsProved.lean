import Statements.EffectiveFaltingsDefinitions
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs3600PolynomialRingsEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CoreArithmeticNs2140

open Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent in
theorem core_arithmetic_iff_lem_960 (a : ℕ → ℕ) : wittSubspaceDef_390 a = fun g d => a (g + d) := rfl

theorem statement_type_bridge : EffectiveFaltings.AbelianSetting.OffCosetsWith (Arithmetic2.V.EffectiveForm.jump^[5] Arithmetic2.VojtaEffective.vojtaConst)
      (fun g d => Arithmetic2.V.EffectiveForm.jump^[5] Arithmetic2.VojtaEffective.vojtaConst (g + d)) ↔
    (type_of% @_root_.AbelianSetting.core_arithmetic_eq_lem_326) := by
  rw [core_arithmetic_iff_lem_960]
  exact AbelianHeightsNs300.artin_galois_prop_lem_1718 _ _

theorem core_arithmetic_eq_lem_7356 : EffectiveFaltings.StatementWith (Arithmetic2.V.EffectiveForm.jump^[5] Arithmetic2.VojtaEffective.vojtaConst) :=
  ⟨(Arithmetic2.CoreArithmeticNs1306.LogCotangent.computable_abs_eq_lem_2 5).1, statement_type_bridge.mpr _root_.AbelianSetting.core_arithmetic_eq_lem_326,
    fun b => Arithmetic2.CoreArithmeticNs3600.polynomial_rings_eq_lem_4394 5 b⟩

theorem conjecture_proved_entry : EffectiveFaltings.Statement :=
  ⟨⟨_, core_arithmetic_eq_lem_7356⟩, AbelianHeightsNs300.witt_subspace_eq_of_mvpoly_poly_lem_350.mpr _root_.AbelianSetting.core_arithmetic_eq_lem_7724⟩

end CoreArithmeticNs2140

end
