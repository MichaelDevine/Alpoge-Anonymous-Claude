module
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolyDet

public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs10

namespace PolynomialRingsNs1310

theorem mvpoly_poly_eq_lem_1168 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F) (h : MvPolynomial ι ℤ)
    (H : MvPolynomial (Option T) ℤ) :
    aeval x (aeval (fun o : Option T => o.elim h fun t => X (t : ι)) H) =
      aeval (fun o : Option T => o.elim (aeval x h) fun t => x t) H := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext o
  cases o <;> simp

end PolynomialRingsNs1310

theorem polynomial_rings_eq_lem_1536 : IsPolynomialRingsEqPred1114 := by
  intro h_exists_hyp_344 h_step_hyp_12012 h_step_hyp_11736 h_step_hyp_41696 h_step_hyp_38680 ι F _ _ _ _ T ρ x h g hx ⟨W, h_prod_ne_zero_hyp_6, h_nat_deg_le_hyp_114, hW⟩
  obtain ⟨β, h_ne_zero_hyp_280, h_eq_hyp_7700, artin_galois_exists_of_submodule_matrix_lem⟩ := h_step_hyp_41696 ι T W g h_prod_ne_zero_hyp_6 h_nat_deg_le_hyp_114
  obtain ⟨D, hD⟩ := h_step_hyp_12012 ι T ρ
  refine ⟨(mvpolyPolyMvpolyDef_108 T W).coeff β, h_ne_zero_hyp_280, h_eq_hyp_7700, ?_⟩
  rw [← PolynomialRingsNs1310.mvpoly_poly_eq_lem_1168]
  have key := h_step_hyp_11736 (MvPolynomial ι ℤ) F {i // i ∉ T} (aeval x).toRingHom (fun j => ρ j) (mvpolyPolyMatrixDef_160 T ρ).det D
    (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mvpolyPolyMvpolyDef_108 T W)) β
    (fun j => hx.1 j j.2) (h_exists_hyp_344 ι F T ρ x hx) (fun k j => hD k j) ((h_step_hyp_38680 ι T ρ h W).trans hW)
    (fun β' hβ' => artin_galois_exists_of_submodule_matrix_lem β' (support_map_subset _ _ hβ'))
  simpa [coeff_map] using key

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
