import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private lemma aux_eq_lem_2454 {m : ℕ} (t : ℂ) (Y : Fin m → ℂ) : aux_sym_1914 (t • Y) = ‖t‖ ^ 2 * aux_sym_1914 Y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma norm_exp_le_of_complex_lem_4 {m : ℕ} (w Y : Fin m → ℂ) (t : ℂ) (ht : t ≠ 0)
    (hw : Function.Injective w) (h : ∀ i, w i = t * Y i) (hY : 1 ≤ aux_sym_1914 Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (aux_sym_1914 w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖aux_sym_10411 Y‖ ^ 2 := by
  have h_step_21484 : w = t • Y := funext fun i => h i
  have h_step_36821 : aux_sym_1914 w = ‖t‖ ^ 2 * aux_sym_1914 Y := (congrArg aux_sym_1914 h_step_21484).trans (aux_eq_lem_2454 t Y)
  have htp : 0 < ‖t‖ ^ 2 := by positivity
  have aux_sym_3898 : ‖aux_sym_10411 Y‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖Y i - Y j‖ ^ 2 := by
    simp only [aux_sym_10411, norm_prod, Finset.prod_pow]
  rw [aux_sym_3898, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
  have hij : w i - w j ≠ 0 := sub_ne_zero.mpr (hw.ne (Finset.ne_of_mem_erase hj).symm)
  have hd : ‖w i - w j‖ ^ 2 = ‖t‖ ^ 2 * ‖Y i - Y j‖ ^ 2 := by
    rw [h i, h j, ← mul_sub, norm_mul, mul_pow]
  have h_step_48149 : 0 < aux_sym_1914 Y := lt_of_lt_of_le one_pos hY
  rw [neg_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by rw [h_step_36821]; positivity), hd, h_step_36821,
    mul_div_mul_left _ _ htp.ne']
  exact div_le_self (sq_nonneg _) hY

private lemma norm_exp_le_of_complex_lem_5 {d : ℕ} (w Y : Fin (d + 2) → ℂ) (l : Fin (d + 2))
    (hw : Function.Injective w) (h : w = w l • Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (aux_sym_1914 w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖aux_sym_10411 Y‖ ^ 2 := by
  have hmul : ∀ i, w i = w l * Y i := fun i => congrFun h i
  have hl : w l ≠ 0 := by
    intro h0
    have aux_sym_3145 : w 0 = w 1 := by rw [hmul 0, hmul 1, h0, zero_mul, zero_mul]
    exact zero_ne_one (hw aux_sym_3145)
  have h_step_5914 : Y l = 1 := mul_left_cancel₀ hl ((hmul l).symm.trans (mul_one _).symm)
  have hY : 1 ≤ aux_sym_1914 Y := by
    have := Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l)
    simpa [aux_sym_1914, h_step_5914] using this
  exact norm_exp_le_of_complex_lem_4 w Y (w l) hl hw hmul hY

theorem aux_lem_20129 : auxDef_1516 := by
  intro _ comb cover integral
  unfold AuxNs6670 complexDef_54
  intro n d N c X _ U y κ T σ a hU hy hA ε hε
  have hκ : ContinuousOn κ U.Ω := by
    have hc := (comb n d N c X U y κ T σ a hU hy hA (0, 0, 1)).2.1
    convert hc using 1
    funext x
    simp [aux_sym_2191.aux_sym_113]
  have h_step_36865 : ∀ x, 0 < aux_sym_1914 (y x) := fun x => by
    have := Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 1)
    have h1 : ‖y x 1‖ ^ 2 = 1 := by simp [(hy.2.1 x).2.2]
    exact lt_of_lt_of_le one_pos (h1 ▸ this)
  have hθ : Continuous (aux_sym_153 y) := by
    have hyi : ∀ i, Continuous fun x => y x i := fun i => (continuous_apply i).comp hy.1
    have hn : Continuous fun x => aux_sym_1914 (y x) := by
      unfold aux_sym_1914
      exact continuous_finsetSum _ fun i _ => ((hyi i).norm).pow 2
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
    refine (hn.log fun x => (h_step_36865 x).ne').sub ((((hyi i).sub (hyi j)).norm.pow 2).log fun x => ?_)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (((hy.2.1 x).1).ne (Finset.ne_of_mem_erase hj).symm)))
  refine cover n N X U T (fun x => Real.exp (κ x - ε * aux_sym_153 y x)) hU hA.covers
    (hκ.sub (continuous_const.mul hθ).continuousOn).rexp fun γ => ?_
  obtain ⟨C₁, hC₁⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, h_step_17675, h_step_5484⟩ := hA.monomial γ
  have hsub : (T γ).aux_sym_94 ⊆ ball (T γ).c (2 * (T γ).r) := fun ζ hζ => hζ.1
  have hopen : IsOpen (T γ).aux_sym_94 :=
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  set K : ℝ := Real.exp C₁ * (C₂ ^ 2) ^ ε with hK
  have hK0 : 0 ≤ K := by positivity
  have aux_sym_2202 : ∀ ζ ∈ (T γ).aux_sym_94, Real.exp (κ ((T γ).ι ζ) - ε * aux_sym_153 y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2 ≤
      K * ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖AuxNs225 (a γ) ζ‖ ^ 2) := by
    intro ζ hζ
    obtain ⟨aux_sym_8036, hb⟩ := hC₁ ζ hζ
    obtain ⟨aux_sym_5952, h_step_7725⟩ := div_ne_zero_iff.mp aux_sym_8036
    obtain ⟨-, -, h_step_11357⟩ := h_step_5484 ζ (hsub hζ)
    have h_step_6023 : 0 < ‖(T γ).J ((T γ).ι ζ)‖ := norm_pos_iff.mpr aux_sym_5952
    have hwn : 0 < ‖AuxNs225 (a γ) ζ‖ := norm_pos_iff.mpr h_step_7725
    have h_step_13121 : Real.exp (κ ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ‖ ^ 2 := by
      rw [← Real.exp_log (show 0 < ‖(T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ‖ ^ 2 by positivity), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    have h_step_28844 : Real.exp (-aux_sym_153 y ((T γ).ι ζ)) ≤ ‖aux_sym_10411 (Y ζ)‖ ^ 2 :=
      norm_exp_le_of_complex_lem_5 _ (Y ζ) l (hy.2.1 _).1 (h_step_17675 ζ hζ)
    have h_step_8387 : (‖aux_sym_10411 (Y ζ)‖ ^ 2) ^ ε ≤ (C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε := by
      rw [← Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← mul_pow]
      exact Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h_step_11357 2) hε.le
    have aux_sym_4200 : Real.exp (κ ((T γ).ι ζ) - ε * aux_sym_153 y ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ‖ ^ 2 *
          ((C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε) := by
      rw [show κ ((T γ).ι ζ) - ε * aux_sym_153 y ((T γ).ι ζ) = κ ((T γ).ι ζ) + -aux_sym_153 y ((T γ).ι ζ) * ε by ring,
        Real.exp_add, Real.exp_mul]
      exact mul_le_mul h_step_13121 ((Real.rpow_le_rpow (Real.exp_pos _).le h_step_28844 hε.le).trans h_step_8387)
        (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine aux_sym_4200.trans_eq ?_
    rw [hK, norm_div]
    field_simp
  calc ∫⁻ ζ in (T γ).aux_sym_94,
        ENNReal.ofReal (Real.exp (κ ((T γ).ι ζ) - ε * aux_sym_153 y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2)
      ≤ ∫⁻ ζ in (T γ).aux_sym_94, ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖AuxNs225 (a γ) ζ‖ ^ 2) :=
        setLIntegral_mono' hopen.measurableSet fun ζ hζ =>
          (ENNReal.ofReal_le_ofReal (aux_sym_2202 ζ hζ)).trans_eq (ENNReal.ofReal_mul hK0)
    _ ≤ ∫⁻ ζ in ball (T γ).c (2 * (T γ).r), ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖AuxNs225 (a γ) ζ‖ ^ 2) := lintegral_mono_set hsub
    _ = ENNReal.ofReal K * ∫⁻ ζ in ball (T γ).c (2 * (T γ).r),
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖AuxNs225 (a γ) ζ‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral n (a γ) (T γ).c (2 * (T γ).r) ε hε)

end aux_sym_5167.aux_sym_7962.aux_sym_279
