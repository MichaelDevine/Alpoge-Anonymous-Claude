import Proofs.MvPolynomial.MvpolyAlgHomComplex8
import Proofs.IntermediateField.IntermediateFieldLocalizationFinset
set_option autoImplicit false

open MvPolynomial

namespace aux_sym_7646

theorem aux_lem_4162 : aux_decl_844 → intermediateFieldDef_32 := by
  intro z N r E L _ _ _ _ x fg hx
  obtain ⟨M, w, aux_sym_6643, wn, aux_sym_9138, h⟩ := IntermediateFieldLocalizationNs.aux_sym_2838 x fg hx
  obtain ⟨n, τ, tb⟩ := IntermediateFieldLocalizationNs.aux_decl_210 fg
  obtain ⟨Y, H⟩ := z.aux_sym_5960 E L ⟨M, w, aux_sym_6643, wn, aux_sym_9138⟩ n 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X w 0).trans_ne (wn 0)⟩
  refine ⟨Y.M, Y.x, fun b => ⟨Y.x_ne b, IntermediateFieldLocalizationNs.aux_sym_7565 Y.intermediate_field_fld_3 Y.x_zero (Y.x_ne b), (H b).1, fun i => ?_⟩⟩
  obtain ⟨b₀, le, -⟩ := (H b).2
  obtain ⟨l, n, m⟩ := h b₀ i
  exact ⟨l, n, fun j => le (m j)⟩

end aux_sym_7646
