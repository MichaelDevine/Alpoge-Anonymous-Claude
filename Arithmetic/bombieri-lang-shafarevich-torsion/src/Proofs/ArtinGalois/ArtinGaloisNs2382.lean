import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.MatrixLinearNs176ExistsMvpolyPoly
import Proofs.ArtinGalois.ArtinGaloisNs352MatrixLinearLe
set_option autoImplicit false

open MvPolynomial MatrixLinearNs2160.MatrixLinearNs718.J

namespace UniformPoints2.ArtinGaloisNs2382

theorem up (ideal_prime_eq_lem_30 : UniformPoints2.IsMvpolyPolyIdealIffPred24) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.TensorLiouvilleNs96 := by
  rintro k F L _ _ _ _ _ _ _ _ K _ _ j cl ⟨hj, mvpolyPolyIdealDef_142⟩ σ _ _ u m f ⟨η, q, χ, A, B, i, D, top, polynomial_rings_iff_lem_218, ir, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have top' := ArtinGaloisNs352.top (F := F) j η top hj
  obtain ⟨D', h_step_hyp_38630, -⟩ := (matrixLinearDef_1116 F L (IntermediateField.fg_def.2 ⟨_, Set.finite_range (j ∘ η), top'⟩) σ (j ∘ η ∘ some)
    (UniformBounds.MatrixLinearNs176.ArtinGaloisStruct2 hj mvpolyPolyIdealDef_142 polynomial_rings_iff_lem_218.tb)).1
  have J : IsDerivExistsPred14 D' (j ∘ u) = j (IsDerivExistsPred14 D u) := by
    rw [IsDerivExistsPred14, IsDerivExistsPred14, AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun a b => UniformBounds.MatrixLinearNs176.val_mem_lem j polynomial_rings_iff_lem_218.tb polynomial_rings_iff_lem_218.dual h_step_hyp_38630.dual a (u b))
  have ev := ArtinGaloisNs352.ev (F := F) j η q
  refine ⟨j ∘ η, algebraMap k F ∘ q, map (algebraMap k F) χ, map (algebraMap k F) A, map (algebraMap k F) B, i, D', top', h_step_hyp_38630,
    ((ideal_prime_eq_lem_30 k F (Option σ)).1 cl χ).2 ir, by rw [(ev χ).1, e1, map_zero], by rw [(ev χ).2, e2, map_zero], ?_, ?_, ?_, ?_⟩
  · rw [pderiv_map, (ev _).2]
    exact (_root_.map_ne_zero _).2 matrix_linear_eq_lem_9940
  · rw [(ev _).2]
    exact (_root_.map_ne_zero _).2 matrix_linear_eq_lem_662
  · rw [Function.comp_apply, matrix_linear_eq_lem_8308, map_zero]
  · rw [(ev _).1, (ev _).1, core_arithmetic_eq_lem_18972, J, map_mul, map_mul, map_mul, map_pow, Function.comp_apply]

end UniformPoints2.ArtinGaloisNs2382
