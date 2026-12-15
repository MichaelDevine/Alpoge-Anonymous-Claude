module
public import Proofs.WittSubspace.RothWittSubspaceLe
public import Proofs.MatrixLinear.RothWittSubspaceLe
public import Proofs.PolynomialRings.RothLogSuppLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem polynomial_rings_eq_lem_1528 : IsMatrixLinearLePred116 := by
  unfold IsMatrixLinearLePred116
  intro h_step_hyp_61488 h_step_hyp_4508 core_arithmetic_eq_lem_23628 h_step_hyp_12012 h_step_hyp_41886 h_step_hyp_33876 _ h_eq_hyp_244 hY hE h_step_hyp_50254 n d k r K h e t₀ ν hd ht₀ _ hA h_mem_hyp_4110 h_eq_hyp_3940
  obtain ⟨hn, hν, h_step_hyp_15468, hh, h_step_hyp_51584, prop_fld_1940⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, h_step_hyp_61858, h_step_hyp_15138⟩ := h_step_hyp_61488 d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine h_step_hyp_61858.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_supp_le_of_mvpoly_poly_lem_6 F]))
    exact_mod_cast prop_fld_1940
  intro x y hx hy hxy hF0 p hp hkp h_nat_deg_hyp lam s M τ val_fld_4140 hs hM h_log_hyp_324 hτ h_le_hyp_8702 hτ1 hτ2
  have h_not_hyp_114 : ¬ (p : ℤ) ∣ D := fun h' => h_nat_deg_hyp (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => h_nat_deg_hyp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _)
  obtain ⟨ha0, hsq⟩ := h_step_hyp_15138 p h_not_hyp_114
  obtain ⟨α, β, h_finite_hyp_214, hprim, hind⟩ := h_step_hyp_4508 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, h_ne_zero_hyp_604, hQ, h_lt_hyp_282⟩ := h_eq_hyp_3940 p α β hprim
  have hS : ∑ l : Fin 2, (wittPrimeDef_20 n l - 1) ≤ 2 * (n - 1) := by simp [wittPrimeDef_20, Fin.sum_univ_two]
  obtain ⟨f, δ, core_arithmetic_eq_zero_lem_46, hfh, hδ, h_step_hyp_58390⟩ := h_step_hyp_41886 (2 * (n - 1)) e p (by omega) (MatrixLinearNs370.AlgClosureLoc6 p) (Fin 2) (wittPrimeDef_20 n) Q e
    (fun _ => hn) hS h_ne_zero_hyp_604 hQ le_rfl
  refine ⟨IsPolynomialRingsExistsPred102 p _ _ (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * h), ?_, h_step_hyp_50254 p n r h F x y hn hpxy⟩
  refine matrix_linear_prop_of_mvpoly_poly_lem_450 h_step_hyp_33876 hn core_arithmetic_eq_zero_lem_46 hfh (by omega) h_step_hyp_51584 hQ h_step_hyp_58390 (fun I hI => ?_) h_le_hyp_8702 hτ1
  refine witt_subspace_prop_of_witt_mvpoly_lem_6 h_eq_hyp_244 hY hE core_arithmetic_eq_lem_23628 h_step_hyp_12012 hn (by omega) hF.1 h_finite_hyp_214 hprim hind hQ h_lt_hyp_282 h_step_hyp_15468 (by omega) h_mem_hyp_4110
    ht₀ val_fld_4140 hs hM h_log_hyp_324 hτ h_le_hyp_8702 hτ1 hτ2 I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end Arithmetic2.Roth
