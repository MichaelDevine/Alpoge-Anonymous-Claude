module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154ZmodZmod22

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open NumberField

theorem core_arithmetic_eq_zero_lem_702 : IsLinearRecurrenceNeZeroPred := by
  refine ⟨?_, fun b hb h => hb ?_⟩
  · simp [Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6]
  · have h' : ((b : 𝓞 ℚ) : ℚ) = 0 := by rw [h]; rfl
    exact_mod_cast h'

end Arithmetic2.LinearRecurrenceNs154
