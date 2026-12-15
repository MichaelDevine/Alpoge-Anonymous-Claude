import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212
import Proofs.MatrixLinear.MatrixLinearNs2016DiscrAbsLe
import Proofs.CombinatoricsGraph.MatrixLinearNs2016DiscrAbsLe
import Proofs.MatrixLinear.MatrixLinearNs2016DetCardLe

section

noncomputable section

namespace ExplicitBounds.MatrixLinearNs2016

open NumberField

private theorem discr_abs_le_lem_10 (F : Type) [Field F] [NumberField F] : 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
  linarith [Real.log_nonneg h]

private theorem core_arithmetic_le_lem_2608 (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ wittSubspaceDef_212 d := by
  unfold wittSubspaceDef_212
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem core_arithmetic_le_lem_1850 (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ wittSubspaceDef_212 d := by
  unfold wittSubspaceDef_212
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

theorem poly_exists_of_finrank_lem (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      PolyStruct4 F d θ f Δ co := by
  obtain ⟨θ, IsPolyCoeffNatDegLePred6, hθ⟩ := artin_galois_eq_lem_1814 F d hd
  obtain ⟨f, h_step_hyp_18768, hfd, witt_subspace_prop_of_mvpoly_poly_lem_138, hind, hf⟩ := poly_lin_indep_eq_zero_of_finrank_log_lem F d θ hd IsPolyCoeffNatDegLePred6 hθ
  obtain ⟨Δ, hΔ, h_step_hyp_22856, h_step_hyp_45600, h_step_hyp_46074⟩ :=
    mvpoly_poly_ne_zero_lem_194 F d θ f hd h_step_hyp_18768 hfd witt_subspace_prop_of_mvpoly_poly_lem_138 hind hθ
  choose c hc using h_step_hyp_46074
  have matrix_linear_le_lem_250 (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := discr_abs_le_lem_10 F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c matrix_linear_le_lem_250,
    { finrank_eq := hd
      monic := h_step_hyp_18768
      natDegree_eq := hfd
      aeval_eq_zero := witt_subspace_prop_of_mvpoly_poly_lem_138
      linearIndependent := hind
      coeff_sum_eq_zero_of_nat_deg_lem_2 := h_step_hyp_22856
      ne_zero := hΔ
      prop_fld_2354 := h_step_hyp_45600.trans <|
        mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_2608 d) hL
      prop_fld_1480 := hf
      witt_subspace_le_of_inf_place_exp_lem_6 := hθ.trans <|
        mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_1850 d) hL
      supp_sum_mem_lem_2 := hc
      matrix_linear_prop_of_poly_finrank_lem := fun x a =>
        matrix_linear_prop_of_poly_finrank_lem F d θ f Δ hd h_step_hyp_18768 hfd witt_subspace_prop_of_mvpoly_poly_lem_138 hind hθ hΔ h_step_hyp_45600 x (c x) (hc x) a }⟩

end ExplicitBounds.MatrixLinearNs2016
