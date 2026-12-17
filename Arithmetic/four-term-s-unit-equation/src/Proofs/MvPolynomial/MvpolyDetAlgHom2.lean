module
public import Proofs.Derivation.DerivationMvpolyDet

public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs32

namespace MvpolyDetNs

theorem aeval_of_mvpoly_lem_41 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F) (h : MvPolynomial ι ℤ)
    (H : MvPolynomial (Option T) ℤ) :
    aeval x (aeval (fun o : Option T => o.elim h fun t => X (t : ι)) H) =
      aeval (fun o : Option T => o.elim (aeval x h) fun t => x t) H := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext o
  cases o <;> simp

end MvpolyDetNs

theorem aux_lem_7266 : auxDef_9479 := by
  intro h_step_42791 h_step_10585 h_step_10327 h_step_36785 h_step_34158 ι F _ _ _ _ T ρ x h g hx ⟨W, h_step_30850, h_step_53399, hW⟩
  obtain ⟨β, h_step_8519, h_step_44158, aux_sym_2099⟩ := h_step_36785 ι T W g h_step_30850 h_step_53399
  obtain ⟨D, hD⟩ := h_step_10585 ι T ρ
  refine ⟨(mvpolyFinsetOptionDef_3 T W).coeff β, h_step_8519, h_step_44158, ?_⟩
  rw [← MvpolyDetNs.aeval_of_mvpoly_lem_41]
  have key := h_step_10327 (MvPolynomial ι ℤ) F {i // i ∉ T} (aeval x).toRingHom (fun j => ρ j) (mvpolyMatrixFinsetDef_7 T ρ).det D
    (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mvpolyFinsetOptionDef_3 T W)) β
    (fun j => hx.1 j j.2) (h_step_42791 ι F T ρ x hx) (fun k j => hD k j) ((h_step_34158 ι T ρ h W).trans hW)
    (fun β' hβ' => aux_sym_2099 β' (support_map_subset _ _ hβ'))
  simpa [coeff_map] using key

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
