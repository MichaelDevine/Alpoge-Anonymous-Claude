import Proofs.Measure.MeasureMvpolyTrace

namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844

theorem aux_lem_30935 : primeDef_14 := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel : ∀ A A' : N.Sub Unit, AuxStruct315.rel A A' = aux_sym_6360 A - aux_sym_6360 (A ⊓ A') := fun _ _ => rfl
  have h_step_38389 : ∀ A A' : Ω.Sub Unit, AuxStruct315.rel A A' = aux_sym_6360 A - aux_sym_6360 (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 h_step_51736 hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have aux_sym_7858 := L.length (S ⊔ S')
    have aux_sym_755 := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 h_step_51736] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at aux_sym_7858
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 h_step_51736)] at aux_sym_755
    simp only [Set.mem_Icc] at e1 e2 aux_sym_7858 aux_sym_755
    have hinf : L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' h_step_51736
    have hsup : L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := aux_eq_lem_14465 S S'
    have aux_sym_1112 := aux_eq_lem_14465 (L.lift S) (L.lift S')
    rw [← hinf] at aux_sym_1112
    refine ⟨?_, ?_⟩
    · rw [h_step_38389, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : aux_sym_6360 (S' ⊓ X.AuxNs187 P) ≤ aux_sym_6360 (S ⊓ X.AuxNs187 P) := aux_sym_4351.monotone (inf_le_inf_right _ hle)
    linarith

end aux_sym_5167.AuxNs6095
