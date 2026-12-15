module
public import Proofs.WittSubspace.Subspace2Kappa3
public import Proofs.WittSubspace.Subspace2LogExpSqrt

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem witt_subspace_le_lem_540 (d : ℕ) : kappa32 d ≤ kappa3 d := by
  unfold kappa32 kappa3
  nlinarith

theorem inf_place_discr_le_of_finrank_lem : IsInfPlaceFinrankExpExistsPred8 := by
  intro d F _ _ hd x
  obtain ⟨a, ha, h_eq_hyp_3334⟩ := witt_subspace_eq_lem_2674 d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have diff_on_diff_exists_lem_8 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (kappa32 d : ℝ) ≤ kappa3 d := by exact_mod_cast witt_subspace_le_lem_540 d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (kappa32 d * (1 + Real.log |(discr F : ℝ)|)) := h_eq_hyp_3334 w
    _ ≤ Real.exp (discrLogAbsDef_10 F d) := by
        rw [Real.exp_le_exp, discrLogAbsDef_10]
        exact mul_le_mul_of_nonneg_right hC diff_on_diff_exists_lem_8

end Arithmetic2.Roth.Subspace2
