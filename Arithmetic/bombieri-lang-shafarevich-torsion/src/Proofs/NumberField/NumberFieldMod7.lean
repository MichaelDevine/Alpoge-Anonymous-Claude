import Proofs.General.AuxDefs4
import Proofs.Measure.MeasureIntermediateFieldNumberFieldLe
import Proofs.NumberField.NumberFieldMatrixSubmoduleLe
set_option autoImplicit false

namespace aux_sym_7646
open NumberField aux_sym_4033

theorem aux_lem_19039 : AuxStruct3 → numberFieldFinrankIdealDef_6 → numberFieldFinrankDef_105 := by
  intro o aux_sym_3644 N r
  obtain ⟨c₀, h⟩ := aux_sym_3644 r
  refine ⟨c₀ ^ N + c₀ * N + c₀ + 2, fun K _ _ hr M D g aux_sym_1531 hg => ?_⟩
  generalize hc : c₀ ^ N + c₀ * N + c₀ + 2 = c
  have d := MeasureIntermediateFieldNs2.aux_decl_247 K
  have q := Nat.zero_le (c₀ ^ N)
  have q' := Nat.zero_le (c₀ * N)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast aux_sym_1531
  obtain ⟨h1, h2⟩ := h K hr (D ^ 2) (Nat.pow_pos aux_sym_1531)
  obtain ⟨γ, t, t0, t1, a, b⟩ := NumberFieldMatrixNs2.aux_decl_21 o.aux_sym_10284 g aux_sym_1531 (AuxNs211 (c₀ * (D ^ 2 : ℕ) * |(discr K : ℝ)| ^ c₀))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ?_, fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  · rw [mul_pow, ← pow_mul, ← Nat.cast_pow]
    exact MeasureIntermediateFieldNs2.up d (by omega) (by omega)
  · rw [mul_pow, ← mul_assoc, Nat.cast_pow]
    exact mul_le_mul (MeasureIntermediateFieldNs2.up D1 (by omega) (by omega)) (pow_le_pow_right₀ d (by omega)) (by positivity) (by positivity)

end aux_sym_7646
