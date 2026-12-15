import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ConvexMeasure.ConvexMeasureNs1458SuppCoeff
set_option autoImplicit false

noncomputable section
open MeasureTheory Topology MvPolynomial

namespace ProjectiveVarieties

theorem polynomial_rings_eq_zero_lem_324 : CoreArithmeticNs14 → ConvexMeasureNs706 → ArtinGaloisNs1422 → MvpolyPolyNcardStruct → CombinatoricsGraphNs1060 := by
  intro _ measurable_det_deriv_subset_lem null supp_coeff_eq_lem_2 k L ι _ _ _ _ _ _ B _ z D g fg tb du polynomial_rings_eq_lem_3886
  by_cases matrixLinearDef_936 : g = 0
  · exact ⟨0, fun V Θ _ => by simp [matrixLinearDef_936]⟩
  obtain ⟨Δ, q, m, u, a, R, h_ne_zero_hyp_52, cd, fr⟩ := supp_coeff_eq_lem_2 k L ι B z D g fg tb du polynomial_rings_eq_lem_3886 matrixLinearDef_936
  refine ConvexMeasureNs1458.ideal_exists_of_prime_lem z g (aeval z Δ) u a R (fun w => eval w (map (algebraMap k ℂ) Δ)) (fun φ => ?_) (fun W U => measurable_det_deriv_subset_lem ι W U _ m) (fun U => null ι U _ fun e =>
    h_ne_zero_hyp_52 (map_injective _ (algebraMap k ℂ).injective (e.trans (map_zero _).symm))) cd fr
  exact (eval_map _ _ _).trans (comp_aeval_apply z φ Δ).symm

end ProjectiveVarieties
