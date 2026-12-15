import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

theorem SchemesCurvesNs200 : IsCoreArithmeticEqPred332 := by
  intro hFG h_le_hyp_10214 h_step_hyp_31332 hR F _ _ C
  have h_mem_hyp_2840 : IsFunctionField F C.field := ⟨(h_le_hyp_10214 F C).1, h_step_hyp_31332 F C⟩
  have h_step_hyp_44314 : C.forms = core_arithmetic_eq_lem_2900 F C.field := by
    obtain ⟨e, he⟩ := (h_le_hyp_10214 F C).2
    have hx : ∀ x : C.X,
        formsOn F (localRing x : Set C.field) = formsOn F ((e x).1 : Set C.field) := by
      intro x
      rw [← (he x).1]
      rfl
    simp only [forms, core_arithmetic_eq_lem_2900, hx]
    rw [e.iInf_comp
      (g := fun W : {W : ValuationSubring C.field // Over F W} => formsOn F (W.1 : Set C.field))]
    rw [iInf_subtype']
  refine ⟨h_mem_hyp_2840, h_step_hyp_44314, ?_, hR F C⟩
  exact ((hFG F C.field).1 C.genus).2 ⟨h_mem_hyp_2840, by rw [genus, h_step_hyp_44314]⟩

end Arithmetic2.SmoothCurve
