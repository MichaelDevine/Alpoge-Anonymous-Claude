import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef)

private lemma norm_le_lem_182 {m : ℕ} (t : ℂ) (Y : Fin m → ℂ) : matrixNormSumDef (t • Y) = ‖t‖ ^ 2 * matrixNormSumDef Y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma log_exp_le_of_inj_lem {m : ℕ} (w Y : Fin m → ℂ) (t : ℂ) (ht : t ≠ 0)
    (hw : Function.Injective w) (h : ∀ i, w i = t * Y i) (hY : 1 ≤ matrixNormSumDef Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (matrixNormSumDef w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖abelian_heights_eq_lem_3072 Y‖ ^ 2 := by
  have h_step_hyp_24250 : w = t • Y := funext fun i => h i
  have h_step_hyp_41738 : matrixNormSumDef w = ‖t‖ ^ 2 * matrixNormSumDef Y := (congrArg matrixNormSumDef h_step_hyp_24250).trans (norm_le_lem_182 t Y)
  have htp : 0 < ‖t‖ ^ 2 := by positivity
  have val_fld_2332 : ‖abelian_heights_eq_lem_3072 Y‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖Y i - Y j‖ ^ 2 := by
    simp only [abelian_heights_eq_lem_3072, norm_prod, Finset.prod_pow]
  rw [val_fld_2332, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
  have hij : w i - w j ≠ 0 := sub_ne_zero.mpr (hw.ne (Finset.ne_of_mem_erase hj).symm)
  have hd : ‖w i - w j‖ ^ 2 = ‖t‖ ^ 2 * ‖Y i - Y j‖ ^ 2 := by
    rw [h i, h j, ← mul_sub, norm_mul, mul_pow]
  have h_lt_hyp_2004 : 0 < matrixNormSumDef Y := lt_of_lt_of_le one_pos hY
  rw [neg_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by rw [h_step_hyp_41738]; positivity), hd, h_step_hyp_41738,
    mul_div_mul_left _ _ htp.ne']
  exact div_le_self (sq_nonneg _) hY

private lemma log_exp_le_of_inj_lem_2 {d : ℕ} (w Y : Fin (d + 2) → ℂ) (l : Fin (d + 2))
    (hw : Function.Injective w) (h : w = w l • Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (matrixNormSumDef w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖abelian_heights_eq_lem_3072 Y‖ ^ 2 := by
  have hmul : ∀ i, w i = w l * Y i := fun i => congrFun h i
  have hl : w l ≠ 0 := by
    intro h0
    have matrix_linear_le_lem_662 : w 0 = w 1 := by rw [hmul 0, hmul 1, h0, zero_mul, zero_mul]
    exact zero_ne_one (hw matrix_linear_le_lem_662)
  have h_le_hyp_1588 : Y l = 1 := mul_left_cancel₀ hl ((hmul l).symm.trans (mul_one _).symm)
  have hY : 1 ≤ matrixNormSumDef Y := by
    have := Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l)
    simpa [matrixNormSumDef, h_le_hyp_1588] using this
  exact log_exp_le_of_inj_lem w Y (w l) hl hw hmul hY

theorem polynomial_rings_eq_zero_lem_324 : IsConvexMeasureEqPred22 := by
  intro _ comb cover integral
  unfold CombinatoricsGraphNs1060 IsConvexMeasurePropPred4
  intro n d N c X _ U y κ T σ a hU hy hA ε hε
  have hκ : ContinuousOn κ U.Ω := by
    have hc := (comb n d N c X U y κ T σ a hU hy hA (0, 0, 1)).2.1
    convert hc using 1
    funext x
    simp [MatrixLinearNs626.polynomial_rings_mem_lem_2]
  have h_step_hyp_41780 : ∀ x, 0 < matrixNormSumDef (y x) := fun x => by
    have := Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 1)
    have h1 : ‖y x 1‖ ^ 2 = 1 := by simp [(hy.2.1 x).2.2]
    exact lt_of_lt_of_le one_pos (h1 ▸ this)
  have hθ : Continuous (matrixLinearDef_20 y) := by
    have hyi : ∀ i, Continuous fun x => y x i := fun i => (continuous_apply i).comp hy.1
    have hn : Continuous fun x => matrixNormSumDef (y x) := by
      unfold matrixNormSumDef
      exact continuous_finsetSum _ fun i _ => ((hyi i).norm).pow 2
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
    refine (hn.log fun x => (h_step_hyp_41780 x).ne').sub ((((hyi i).sub (hyi j)).norm.pow 2).log fun x => ?_)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (((hy.2.1 x).1).ne (Finset.ne_of_mem_erase hj).symm)))
  refine cover n N X U T (fun x => Real.exp (κ x - ε * matrixLinearDef_20 y x)) hU hA.covers
    (hκ.sub (continuous_const.mul hθ).continuousOn).rexp fun γ => ?_
  obtain ⟨C₁, hC₁⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, h_eq_hyp_3080, h_le_hyp_1480⟩ := hA.monomial γ
  have hsub : (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 ⊆ ball (T γ).c (2 * (T γ).r) := fun ζ hζ => hζ.1
  have hopen : IsOpen (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  set K : ℝ := Real.exp C₁ * (C₂ ^ 2) ^ ε with hK
  have hK0 : 0 ≤ K := by positivity
  have matrix_linear_exists_lem_288 : ∀ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, Real.exp (κ ((T γ).ι ζ) - ε * matrixLinearDef_20 y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2 ≤
      K * ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖MatrixLinearNs72 (a γ) ζ‖ ^ 2) := by
    intro ζ hζ
    obtain ⟨coeff_ne_zero_of_val_lem, hb⟩ := hC₁ ζ hζ
    obtain ⟨matrix_eq_zero_lem_168, h_step_hyp_8784⟩ := div_ne_zero_iff.mp coeff_ne_zero_of_val_lem
    obtain ⟨-, -, h_step_hyp_12858⟩ := h_le_hyp_1480 ζ (hsub hζ)
    have h_exists_hyp_54 : 0 < ‖(T γ).J ((T γ).ι ζ)‖ := norm_pos_iff.mpr matrix_eq_zero_lem_168
    have hwn : 0 < ‖MatrixLinearNs72 (a γ) ζ‖ := norm_pos_iff.mpr h_step_hyp_8784
    have h_exp_hyp_40 : Real.exp (κ ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ‖ ^ 2 := by
      rw [← Real.exp_log (show 0 < ‖(T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ‖ ^ 2 by positivity), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    have h_step_hyp_32730 : Real.exp (-matrixLinearDef_20 y ((T γ).ι ζ)) ≤ ‖abelian_heights_eq_lem_3072 (Y ζ)‖ ^ 2 :=
      log_exp_le_of_inj_lem_2 _ (Y ζ) l (hy.2.1 _).1 (h_eq_hyp_3080 ζ hζ)
    have h_eq_hyp_1440 : (‖abelian_heights_eq_lem_3072 (Y ζ)‖ ^ 2) ^ ε ≤ (C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε := by
      rw [← Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← mul_pow]
      exact Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h_step_hyp_12858 2) hε.le
    have matrix_linear_eq_lem_5150 : Real.exp (κ ((T γ).ι ζ) - ε * matrixLinearDef_20 y ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ‖ ^ 2 *
          ((C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε) := by
      rw [show κ ((T γ).ι ζ) - ε * matrixLinearDef_20 y ((T γ).ι ζ) = κ ((T γ).ι ζ) + -matrixLinearDef_20 y ((T γ).ι ζ) * ε by ring,
        Real.exp_add, Real.exp_mul]
      exact mul_le_mul h_exp_hyp_40 ((Real.rpow_le_rpow (Real.exp_pos _).le h_step_hyp_32730 hε.le).trans h_eq_hyp_1440)
        (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine matrix_linear_eq_lem_5150.trans_eq ?_
    rw [hK, norm_div]
    field_simp
  calc ∫⁻ ζ in (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2,
        ENNReal.ofReal (Real.exp (κ ((T γ).ι ζ) - ε * matrixLinearDef_20 y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2)
      ≤ ∫⁻ ζ in (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖MatrixLinearNs72 (a γ) ζ‖ ^ 2) :=
        setLIntegral_mono' hopen.measurableSet fun ζ hζ =>
          (ENNReal.ofReal_le_ofReal (matrix_linear_exists_lem_288 ζ hζ)).trans_eq (ENNReal.ofReal_mul hK0)
    _ ≤ ∫⁻ ζ in ball (T γ).c (2 * (T γ).r), ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖MatrixLinearNs72 (a γ) ζ‖ ^ 2) := lintegral_mono_set hsub
    _ = ENNReal.ofReal K * ∫⁻ ζ in ball (T γ).c (2 * (T γ).r),
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖MatrixLinearNs72 (a γ) ζ‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral n (a γ) (T γ).c (2 * (T γ).r) ε hε)

end Arithmetic2.MilnorWood.MatrixLinearNs110
