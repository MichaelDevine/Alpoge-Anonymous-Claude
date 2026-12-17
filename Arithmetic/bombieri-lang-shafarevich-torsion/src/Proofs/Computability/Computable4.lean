import Proofs.MvPolynomial.MvpolyComplexComputableDefs
import Proofs.Computability.ComputableListOption3

set_option autoImplicit false
namespace aux_sym_4970.AuxNs2263
open AuxStruct245

theorem aux_sym_7902 : auxDef_7525 := by
  intro Γ ι _ κ _ n
  refine ⟨computable_iff_lem_4.2 aux_lem_10399, fun h => computable_iff_lem_4.2 (of_computable_lem_33 h), fun h => ⟨computable_iff_lem_4.2 (computable_iff_lem_4.1 h).opt, fun h' => computable_iff_lem_4.2 ((computable_iff_lem_4.1 h).aux_sym_262 h'),
    fun h' => ⟨computable_iff_lem_4.2 ((computable_iff_lem_4.1 h).aux_decl_100 (computable_iff_lem_4.1 h')), computable_iff_lem_4.2 ((computable_iff_lem_4.1 h).aux_sym_39 (computable_iff_lem_4.1 h'))⟩⟩, fun _ => .rfl,
    fun v => aux_decl_36 (u := fun a => aux_decl_845.cd (v a).1) (v := fun a => aux_decl_845.cd (v a).2), fun w i h h' => ?_,
    fun v h => ⟨aux_decl_247 Primrec.succ h, (aux_decl_247 aux_sym_68 h :), (aux_decl_247 aux_sym_297 h :), fun v' h' => ?_, fun A h' => aux_decl_328 aux_sym_874 h' h⟩, _, Primrec.const 0, fun _ => rfl⟩
  · obtain ⟨g, p, q⟩ := aux_decl_328 (computable_list_lem_11 0) h h'
    exact ⟨g, p, fun a => (aux_lem_373 (aux_decl_845.cd ∘ w a) (i a)).trans (q a)⟩
  · obtain ⟨g, p, q⟩ := h
    obtain ⟨g', p', q'⟩ := h'
    exact ⟨_, Primrec.eq.comp p p', fun a => by rw [← q, ← q']; exact aux_decl_845.inj.eq_iff.symm⟩

end aux_sym_4970.AuxNs2263
