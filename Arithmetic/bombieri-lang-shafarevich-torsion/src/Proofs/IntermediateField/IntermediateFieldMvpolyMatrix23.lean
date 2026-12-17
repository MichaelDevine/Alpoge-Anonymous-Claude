import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldValuationDerivation28
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe7
set_option autoImplicit false

open MvPolynomial AuxNs5267.aux_sym_2504.J

namespace AuxNs2186.AuxNs5219

theorem up (aux_sym_5809 : AuxNs2186.auxDef_11003) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.AuxStruct134 := by
  rintro k F L _ _ _ _ _ _ _ _ K _ _ j cl ⟨hj, aux_sym_7125⟩ σ _ _ u m f ⟨η, q, χ, A, B, i, D, top, aux_sym_4243, ir, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have top' := IntermediateFieldValuationNs6.top (F := F) j η top hj
  obtain ⟨D', h_step_34112, -⟩ := (aux_sym_7649 F L (IntermediateField.fg_def.2 ⟨_, Set.finite_range (j ∘ η), top'⟩) σ (j ∘ η ∘ some)
    (aux_sym_9017.AuxNs572.aux_decl_19 hj aux_sym_7125 aux_sym_4243.tb)).1
  have J : aux_sym_7980 D' (j ∘ u) = j (aux_sym_7980 D u) := by
    rw [aux_sym_7980, aux_sym_7980, AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun a b => aux_sym_9017.AuxNs572.aux_sym_158 j aux_sym_4243.tb aux_sym_4243.dual h_step_34112.dual a (u b))
  have ev := IntermediateFieldValuationNs6.ev (F := F) j η q
  refine ⟨j ∘ η, algebraMap k F ∘ q, map (algebraMap k F) χ, map (algebraMap k F) A, map (algebraMap k F) B, i, D', top', h_step_34112,
    ((aux_sym_5809 k F (Option σ)).1 cl χ).2 ir, by rw [(ev χ).1, e1, map_zero], by rw [(ev χ).2, e2, map_zero], ?_, ?_, ?_, ?_⟩
  · rw [pderiv_map, (ev _).2]
    exact (_root_.map_ne_zero _).2 aux_sym_7858
  · rw [(ev _).2]
    exact (_root_.map_ne_zero _).2 aux_sym_755
  · rw [Function.comp_apply, aux_sym_6595, map_zero]
  · rw [(ev _).1, (ev _).1, aux_sym_8197, J, map_mul, map_mul, map_mul, map_pow, Function.comp_apply]

end AuxNs2186.AuxNs5219
