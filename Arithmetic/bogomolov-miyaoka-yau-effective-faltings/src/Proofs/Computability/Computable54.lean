import Proofs.Computability.ComputableListOption4

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open V.aux_sym_956 AuxNs5782 AuxNs1850

theorem aux_sym_5840 : AuxNs1850 := by
  intro T hK aux_sym_1499 h_step_21720 α _ R hR
  obtain ⟨E, hE, h_step_6700⟩ := hR
  obtain ⟨f, hf, hfG⟩ := T.enum.fld_2807 (of_computable_list_lem_3 T hE) (exists_of_list_lem_2 T hK aux_sym_1499 h_step_21720 E)
  refine of_complex_lem_131 (T.fld_2339.any (R := fun (b : α × AuxStruct21) x => AuxStruct101 b.2 x)
    (T.fld_2339.comp (list_lem_6 T).1 Computable.snd Computable.snd) (Computable.snd.comp hf))
    fun a x => ?_
  obtain ⟨hI, hO, hC⟩ := hfG a
  constructor
  · intro hx
    by_contra hno
    apply hC x
    refine ⟨fun p hp h_step_22956 => ?_, fun o ho h_step_46306 => hno ⟨o, ho, h_step_46306⟩⟩
    obtain ⟨θ, hθ⟩ := complex_list_eq_zero_lem _ h_step_22956.2 (fun i => (p.2.1.getD i []).val x) p.2.2.2.2
    apply hI p hp (aux_decl_83 θ x)
    refine ⟨h_step_22956, hθ, ?_⟩
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    exact hx ((h_step_6700 a x).2 ⟨fun j => (p.2.2.1.getD j []).val (aux_decl_83 θ x) / p.2.2.2.1.val x, aux_sym_3246⟩)
  · rintro ⟨o, ho, h_step_46306⟩ hx
    exact hO o ho x ⟨h_step_46306, (h_step_6700 a x).1 hx⟩

end aux_sym_5167.aux_sym_7037
