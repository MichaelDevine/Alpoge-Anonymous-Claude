import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdeal

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open NumberField Module

private theorem log_le_lem_1510 (F : Type) [Field F] [NumberField F] : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem finrank_log_le_lem_16 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem core_arithmetic_eq_lem_16780 : WittSubspaceStruct50 := by
  intro F _ _
  have hd := finrank_log_le_lem_16 F
  have hD : 1 ≤ 1 + discrFinrankLogDef_4 F := by linarith [log_le_lem_1510 F]
  refine ⟨by simp [mvpolyPolyIdealDef_30, finrankLogDef_14], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold mvpolyPolyIdealDef_30
    linarith [one_le_pow₀ (n := B) hd]
  · unfold artinGaloisDef_10 mvpolyPolyIdealDef_30
    ring
  · unfold mvpolyPolyIdealDef_30
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
