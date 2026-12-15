import Proofs.PolynomialRings.SmoothHypersurfacesDefsConvexMeasureNs88
import Proofs.MatrixLinear.CombinatoricsGraphNs6MvpolyPolyMvpoly

namespace SmoothHypersurfaces
open MvPolynomial CombinatoricsGraphNs6

theorem mvpoly_poly_sum_exists_lem_22 : IsPolynomialRingsEqPred1062 := by
  intro n d
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin n) (MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℤ), U = ∑ α : mvpolyPolyMatrixDef_40 n d, monomial α.1 (X α) := ⟨_, rfl⟩
  have hom : U.IsHomogeneous d := by rw [hU]; exact IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (convex_measure_mem_lem_12.1 α.2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MvPolynomial (mvpolyPolyMatrixDef_40 n d) ℤ →+* MvPolynomial (ConvexMeasureNs88 n) ℤ, ∀ α, ρ (X α) = X α.1 := ⟨(rename Subtype.val).toRingHom, fun α => rename_X _ α⟩
  have e : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ j, map ((val F).comp ρ) (pderiv j U) = pderiv j F := fun A _ F hF j => by
    rw [← pderiv_map, hU, map_sum]
    refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun α _ => ?_) ((poly_tot_deg_mem_of_mvpoly_lem (e := d) hF).trans (if_pos rfl)))
    rw [map_monomial, RingHom.comp_apply, hρ, val, eval₂Hom_X']
  obtain ⟨s, N, φ, G, h1, h2⟩ := elim (U := fun j => pderiv j U) fun j => hom.pderiv
  refine ⟨⟨s, N, fun l => ρ (φ l), fun l i j => map ρ (G l i j), fun A _ F hF l i => ?_, fun L _ F h0 hF matrix_linear_le_lem_2338 => h2 L ((val F).comp ρ) fun i => ?_⟩⟩
  · have := congrArg (map ((val F).comp ρ)) (h1 l i)
    simp only [map_sum, map_mul, map_pow, map_C, map_X, e A F hF] at this
    simp only [map_map]
    exact this.symm
  · simp only [e L F hF]
    exact sum_mem_of_ideal_lem_10 h0 hF i fun k _ ψ a b => congrFun (matrix_linear_le_lem_2338 k (ψ.comp C) (ψ ∘ X) ((ev ψ F).trans a) fun j => (ev ψ _).trans (b j)) i

end SmoothHypersurfaces
