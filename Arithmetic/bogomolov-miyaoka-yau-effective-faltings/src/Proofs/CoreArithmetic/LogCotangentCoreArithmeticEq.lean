module
public import Proofs.ArtinGalois.ArtinGaloisNs2394PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent

open ArtinGaloisNs2394 in
theorem core_arithmetic_eq_lem_22184 : ArtinGaloisNs2394 := by
  intro G G' G'' matrix_eq_zero_lem_168 hJ' hT h_eq_hyp_9156 h_step_hyp_45194 val_fld_1746 hFE h_step_hyp_16080 h_le_hyp_5934 h_eq_hyp_5894 h_step_hyp_36386 h_step_hyp_146 g k _ _ θ r ι ι' _ ρ hρ ω G₀ mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 hΛ hsize
    h_step_hyp_28838 K _ _ o ζ hgen σ hσ h_ne_zero_hyp_1246 F E _ _ _ _ _ _ _ _ P n z h_step_hyp_23300 hn hz
  have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact core_arithmetic_mem_lem_1072 matrix_eq_zero_lem_168 hJ' hT h_eq_hyp_9156 h_step_hyp_45194 val_fld_1746 hFE h_step_hyp_16080 h_le_hyp_5934 h_eq_hyp_5894 h_step_hyp_36386 h_step_hyp_146 ⟨k, r, ι, ρ, hρ, ω, G₀, mvpoly_poly_submodule_exists_lem_6, polynomial_rings_eq_lem_148, E⟩
    ⟨inferInstance, hsize, h_step_hyp_28838⟩ hΛ K o ζ hgen hσ h_ne_zero_hyp_1246 F P n z h_step_hyp_23300 hn hz

end Corollaries.LogCotangent
