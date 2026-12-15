import Proofs.WittSubspace.RothTheoremWittSubspaceEq
import Proofs.MatrixLinear.RothTheoremArtinGaloisMem

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem log_supp_le_of_mvpoly_poly_lem_6 (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (PolynomialRingsNs2010 F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [PolynomialRingsNs2010, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans
        (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem polynomial_rings_eq_lem_2848 : IsWittSubspaceLePred50 := by
  unfold IsWittSubspaceLePred50
  intro h_step_hyp_61488 h_step_hyp_4508 core_arithmetic_eq_lem_23628 h_step_hyp_12012 h_step_hyp_41886 h_step_hyp_33876 h_eq_hyp_244 h_step_hyp_50254 n d k K h e t₀ ν κ hd hκ hA h_eq_hyp_3940
  obtain ⟨hn, ht₀, h_step_hyp_15468, hh, h_step_hyp_51584, prop_fld_1940⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, h_step_hyp_61858, h_step_hyp_15138⟩ := h_step_hyp_61488 d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine h_step_hyp_61858.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_supp_le_of_mvpoly_poly_lem_6 F]))
    exact_mod_cast prop_fld_1940
  intro x y hx hy hxy hF0 p hp hkp h_nat_deg_hyp lam s τ val_fld_4140 hs h_le_hyp_8702 h_le_hyp_8384 hτ1 h_le_hyp_11068 hτ2 h_le_hyp_5944
  have h_not_hyp_114 : ¬ (p : ℤ) ∣ D := fun h' => h_nat_deg_hyp (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => h_nat_deg_hyp (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := h_step_hyp_15138 p h_not_hyp_114
  obtain ⟨α, β, h_finite_hyp_214, hprim, hind⟩ := h_step_hyp_4508 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, h_ne_zero_hyp_604, hQ, h_lt_hyp_282⟩ := h_eq_hyp_3940 p α β hprim
  obtain ⟨f, δ, core_arithmetic_eq_zero_lem_46, hfh, hδ, h_step_hyp_58390⟩ := h_step_hyp_41886 n e p hn (by omega) (MatrixLinearNs370.AlgClosureLoc6 p) Q e h_ne_zero_hyp_604 hQ le_rfl
  refine ⟨IsPolynomialRingsExistsPred102 p _ _ (X 0 * X 1) ^ (2 * h), ?_, h_step_hyp_50254 p n h F x y hn hpxy⟩
  refine matrix_linear_prop_of_mvpoly_poly_lem_30 h_step_hyp_33876 hn core_arithmetic_eq_zero_lem_46 hfh (by omega) h_step_hyp_51584 hQ h_step_hyp_58390 (fun I hI => ?_) h_le_hyp_8384 h_le_hyp_11068
  refine witt_subspace_prop_of_witt_mvpoly_lem_28 h_eq_hyp_244 core_arithmetic_eq_lem_23628 h_step_hyp_12012 hn (by omega) hF.1 h_finite_hyp_214 hprim hind hQ h_lt_hyp_282 h_step_hyp_15468
      (by omega) hκ val_fld_4140 hs
    h_le_hyp_8702 h_le_hyp_8384 hτ1 h_le_hyp_11068 hτ2 h_le_hyp_5944 I ?_
  have h4 : (t₀ : ℝ) + 4 * n ≤ ν + 1 := by exact_mod_cast ht₀
  linarith

end ExplicitBounds.RothTheorem
