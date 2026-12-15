import Proofs.ArtinGalois.ProjectiveHeightsArtinGalois450

noncomputable section

namespace Arithmetic2.ProjectiveHeights

open MvPolynomial V.EffectiveForm Hyperbolic Brody ArtinGaloisNs2346

theorem PolynomialRingsNs1830 : ArtinGaloisNs2346 := by
  intro h_eq_hyp_746 hPG h_step_hyp_51260 G h_step_hyp_48220 g M E hMg hE F _ _ σ θ hθ y hy h_mem_hyp_3830
  rcases log_height_discr_exists_of_mvpoly_poly_lem h_eq_hyp_746 h_step_hyp_48220 hMg hE σ hθ hy with hle | ⟨k, _, η, b, hk, h_step_hyp_23556, h_step_hyp_42288, polynomial_rings_eq_lem_148, hgen⟩
  · exact hle
  exfalso
  obtain ⟨-, h_step_hyp_42288⟩ := h_step_hyp_42288
  let h_coeff_hyp_84 : k := ⟨σ θ, hk⟩
  have h_mem_hyp_2968 : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin (M + 1)) k),
      f.IsHomogeneous a → aeval η f = 0 → aeval x f = 0) → x ∈ zerosAt (σ θ) E := by
    intro x hx0 hx
    refine ⟨hx0, fun P hP => ?_⟩
    obtain ⟨a, ha⟩ := hE P hP
    have h1 := hx a (mvpolyPolyMvpolyDef_384 h_coeff_hyp_84 P) (witt_subspace_prop_of_mvpoly_poly_lem_230 h_coeff_hyp_84 ha.1) (by rw [witt_subspace_eq_of_mvpoly_poly_lem_186]; exact h_step_hyp_42288 P hP)
    rw [witt_subspace_eq_of_mvpoly_poly_lem_186] at h1
    exact h1
  refine hgen ?_
  rcases h_mem_hyp_3830 with h_step_hyp_62672 | ⟨s, a, h, sumDef_264, zmodDef_48, h_exp_hyp_84⟩
  · exact h_step_hyp_51260 k (M + 1) _ η b h_step_hyp_62672 h_step_hyp_23556 h_mem_hyp_2968
  · refine hPG k (M + 1) _ {x | value_2 (σ θ) x h = 0} η b a (mvpolyPolyMvpolyDef_384 h_coeff_hyp_84 h) h_exp_hyp_84 h_step_hyp_23556 h_mem_hyp_2968
      (witt_subspace_prop_of_mvpoly_poly_lem_230 h_coeff_hyp_84 sumDef_264.1) (fun x hx => by rw [witt_subspace_eq_of_mvpoly_poly_lem_186]; exact hx) fun h0 => zmodDef_48 ?_
    have h1 := polynomial_rings_eq_lem_148 a (mvpolyPolyMvpolyDef_384 h_coeff_hyp_84 h) (witt_subspace_prop_of_mvpoly_poly_lem_230 h_coeff_hyp_84 sumDef_264.1) h0
    rw [witt_subspace_eq_of_mvpoly_poly_lem_186] at h1
    refine (map_eq_zero σ).mp ((polynomial_rings_eq_of_mvpoly_poly_lem_440 σ _ h).trans (Eq.trans ?_ h1))
    refine congrArg (fun f => aeval f h) (funext fun o => ?_)
    cases o <;> rfl

end Arithmetic2.ProjectiveHeights
