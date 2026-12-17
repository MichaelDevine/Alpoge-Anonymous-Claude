import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem AuxNs1466 : auxDef_1680 := by
  intro hFG h_step_36402 h_step_27643 hR F _ _ C
  have h_step_36822 : auxDef_3164 F C.field := ⟨(h_step_36402 F C).1, h_step_27643 F C⟩
  have h_step_39156 : C.aux_sym_4531 = aux_decl_512 F C.field := by
    obtain ⟨e, he⟩ := (h_step_36402 F C).2
    have hx : ∀ x : C.X,
        submoduleDef_49 F (aux_sym_5398 x : Set C.field) = submoduleDef_49 F ((e x).1 : Set C.field) := by
      intro x
      rw [← (he x).1]
      rfl
    simp only [aux_sym_4531, aux_decl_512, hx]
    rw [e.iInf_comp
      (g := fun W : {W : ValuationSubring C.field // Over F W} => submoduleDef_49 F (W.1 : Set C.field))]
    rw [iInf_subtype']
  refine ⟨h_step_36822, h_step_39156, ?_, hR F C⟩
  exact ((hFG F C.field).1 C.aux_sym_2928).2 ⟨h_step_36822, by rw [aux_sym_2928, h_step_39156]⟩

end aux_sym_5167.AuxNs2369
