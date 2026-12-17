import Proofs.General.AuxDefs6
import Proofs.NumberField.NumberFieldMvpolyMatrixLe5

set_option autoImplicit false

open MvPolynomial

namespace aux_sym_7646

theorem aux_lem_5746 : ∀ a b, auxDef_4835 a b → AuxNs3857 a b := by
  intro a b h N n d K _ _ S
  obtain ⟨c, h⟩ := h N n d (Module.finrank ℚ K)
  have hf : {f : MvPolynomial (Fin N) K | f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
      c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(NumberField.discr K : ℝ)|)}.Finite :=
    aux_sym_4033.AuxNs6211.fin (aux_sym_4033.AuxNs6211.aux_sym_9307 _)
  refine ⟨(hf.finite_subsets.image fun G => aux_decl_279 (Ideal.span G)).toFinset, fun I hI hl hg => ?_⟩
  obtain ⟨g, G, h1, h2⟩ := h K rfl S I hI hl hg
  refine ⟨g, (Set.Finite.mem_toFinset _).2 ⟨G, h2, ?_⟩⟩
  ext f
  exact (h1 f).symm

end aux_sym_7646
