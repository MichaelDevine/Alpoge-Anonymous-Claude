import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.PolynomialRings.ArtinGaloisNs1758MatrixDetAbs

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties
open ArtinGaloisNs1758 in
theorem matrix_linear_eq_lem_8076 : IsSubmoduleMatrixDetExistsPred6 := by
  intro s N d A _ G h
  have t : ∀ β, mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G) β = _ := fun β => submoduleDef_184 G β.1
  refine ⟨fun γ m => ?_, det_sum_eq_of_matrix_lem G, fun β => ?_, fun γ r => ?_, fun α => ⟨subsetEqualIndicator α, (diff_deriv_eq_lem G _).trans (congrArg Matrix.det (Matrix.ext fun j l => ?_))⟩, matrix_linear_prop_of_mvpoly_poly_lem_16 G, fun _ _ => witt_subspace_eq_lem_6 G, ac G,
    fun _ _ _ D => supp_coeff_eq_lem_16 G D⟩
  · have e := deg_ne_lem G h (((diff_deriv_eq_lem G γ).symm.trans_ne (mem_support_iff.1 m)))
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩, e⟩
    rw [Fintype.sum_prod_type]
    simp [e]
  · rw [t]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [show (idealMatrixDetDef G).coeff γ = _ from diff_deriv_eq_lem G γ]
    by_cases z : (sum_iff_lem G γ).det = 0
    · rw [z, zero_smul]
      exact zero_mem _
    · rw [matrix_linear_eventually_lem_2]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨subsetEqualIndicator fun i => γ.curry (l.succAbove i),
        Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩, t _⟩)
      have e : ∀ i, ∑ x, (subsetEqualIndicator fun i => γ.curry (l.succAbove i)) (i, x) = d := fun i =>
        (Finset.sum_congr rfl fun x _ => DFunLike.congr_fun (polynomial_rings_eq_lem_3858 (fun i => γ.curry (l.succAbove i)) i) x).trans (deg_ne_lem G h z _)
      rw [Fintype.sum_prod_type]
      simp [e]
  · rw [sum_iff_lem, Matrix.of_apply, polynomial_rings_eq_lem_3858, Matrix.of_apply]
end ProjectiveVarieties
