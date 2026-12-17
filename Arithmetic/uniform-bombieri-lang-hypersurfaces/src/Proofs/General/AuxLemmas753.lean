import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_340

theorem aux_lem_6034 : auxDef_3784 := by
  rintro A ⟨hA, -, loc, free⟩ G' hG'
  have k := aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_sym_6007
  have s := aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_7616
  have t := aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_8265
  have h₃ := hA.aux_sym_9103 3
  have pole : AuxNs5821 (aux_sym_1727^[3] A)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.aux_sym_7738 s.level _ _ _ _ (aux_decl_543 hA 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 (free _ fun _ => le_rfl) (aux_lem_7759 t hA loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, aux_sym_6682⟩ := (aux_lem_2562 (aux_lem_19701 hA loc 3)).at h₃ (0 + 1)
  have top : ∀ b, aux_sym_1727 (aux_sym_1727^[3] A) b ≤ G' b := fun b => by
    rw [← Function.iterate_succ_apply' aux_sym_1727 3 A]
    exact hG' b
  exact t.aux_sym_8097 s.mono _ _ (h₃.aux_sym_1034 (0 + 1) fun b => (h₃.aux_sym_1554 (by norm_num) b).trans (top b)) la va cf
    le pole aux_sym_6682

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
