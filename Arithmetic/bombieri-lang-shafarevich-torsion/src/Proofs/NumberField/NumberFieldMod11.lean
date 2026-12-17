import Proofs.General.AuxDefs4
import Proofs.Measure.MeasureIntermediateFieldNumberFieldLe
set_option autoImplicit false

namespace aux_sym_7646
open NumberField MeasureIntermediateFieldNs2

theorem aux_lem_23229 : AuxStruct3 → numberFieldFinrankIdealDef_6 := by
  intro _ r
  refine ⟨4 ^ r + 4 + r * (4 * 2 ^ r) ^ r + r, fun K _ _ hr D aux_sym_1531 => ?_⟩
  generalize hc : 4 ^ r + 4 + r * (4 * 2 ^ r) ^ r + r = c
  have d := aux_decl_247 K
  have q : 0 < 4 ^ r := by positivity
  have h1 := up (a := 4 ^ r) (b := r) (c := c) d (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg_left (up (a := 4) (b := 1) (c := c) d (by omega) (by omega)) (Nat.cast_nonneg D)
  have h3 := mul_le_mul_of_nonneg_left (up (a := r * (4 * 2 ^ r) ^ r) (b := r) (c := c) d (by omega) (by omega)) (Nat.cast_nonneg D)
  push_cast at h1 h2 h3
  refine ⟨fun I hI => ?_, fun y => ?_⟩
  · obtain ⟨x, t, a, b, e, f, g⟩ := small K I aux_sym_1531 hI
    rw [hr, mul_pow] at e
    exact ⟨x, t, a, b, e.trans h1, ⟨x.isIntegral_coe, fun ι => (f ι).trans (by linarith)⟩, g⟩
  · obtain ⟨z, h⟩ := aux_sym_81 K aux_sym_1531 y
    rw [hr, mul_pow] at h
    exact ⟨z, RingOfIntegers.isIntegral_coe _, fun ι => (h ι).trans (by linarith)⟩

end aux_sym_7646
