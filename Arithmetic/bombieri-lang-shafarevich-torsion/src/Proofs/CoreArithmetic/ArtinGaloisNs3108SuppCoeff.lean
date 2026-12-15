import Proofs.MatrixLinear.ArtinGaloisNs3108WeightsPolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs3108ArtinGaloisEq

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs3108

theorem suppCoeffDef (sub : UniformBounds.IsMatrixLinearEqPred912) (rat : UniformBounds.MvpolyPolyAnalyticStruct4) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) : UniformBounds.IsLinIndepMatrixAbsExistsPred := by
  intro F K _ _ _ _ r ψ B μ δ gt polynomial_rings_eq_lem_2166 li top hδ
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 F K gt.1 (AlgebraicClosure F)
  obtain ⟨d, hd⟩ := artin_galois_eq_lem_10342 j fr.1 δ
  exact matrix_eq_lem_1402 j fr.1 ((sum_iff_lem_44.1 F (AlgebraicClosure F) L K j gt.1 polynomial_rings_eq_lem_2166 fr).2.1 _ ψ li) top hδ hd fun ⟨K₀, t, tr, submoduleDef_184⟩ => artin_galois_ne_lem_36 j sub rat gt fr.1 K₀ t tr submoduleDef_184

end UniformBounds.ArtinGaloisNs3108
