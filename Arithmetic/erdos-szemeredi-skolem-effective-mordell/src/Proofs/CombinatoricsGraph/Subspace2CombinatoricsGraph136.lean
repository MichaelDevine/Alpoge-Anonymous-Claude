module
public import Proofs.MatrixLinear.Subspace2MatrixLinear718

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem combinatorics_graph_prop_lem_136 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IsWittSubspaceLePred64 A) (hF : LinIndepNormAbsStruct)
    (h_step_hyp_29370 : FinrankExpAbsStruct) (h_eq_hyp_4546 : FinrankLinIndepLogStruct4) (hR : FinrankLinIndepLogStruct2) (hB : AbsStruct104) : IsWittSubspaceEqPred742 (matrixLinearDef_884 A) := by
  intro n d t F _ _ hd σ α hind q hq
  obtain ⟨hα0, h_log_height_hyp_10⟩ := hB.1 F n α
  have h_step_hyp_26740 : 1 ≤ discrLogAbsDef_12 α := by linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have h_mem_hyp_2086 : (0 : ℝ) < |(q : ℝ)| := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have h_le_hyp_3200 : ∀ i, 0 ≤ absDef_110 ((q : ℝ) * σ (α i)) := fun i => abs_nonneg _
  have h_prod_ne_zero_hyp : 0 ≤ ∏ i, absDef_110 ((q : ℝ) * σ (α i)) := Finset.prod_nonneg fun i _ => h_le_hyp_3200 i
  have h_le_hyp_4208 : 1 ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) := Real.one_le_rpow polynomial_rings_eq_lem_774 (by positivity)
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ A (n + 1) (n + 1) d (2 * t + 1) := Nat.cast_nonneg _
  have hcast : (matrixLinearDef_884 A n d t : ℝ) = (1 + d) + n * d * (3 + d + (((n : ℝ) + 1) +
      A (n + 1) (n + 1) d (2 * t + 1) + d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1)))) := by
    simp only [matrixLinearDef_884]; push_cast; ring
  rw [hcast]
  set h_supp_sum_mem_hyp_2 : ℝ := (A (n + 1) (n + 1) d (2 * t + 1) : ℝ) with h_eq_hyp_6570
  set MatrixLinearNs2072 : ℝ := ((n : ℝ) + 1) + h_supp_sum_mem_hyp_2 + d * (n + 2 + h_supp_sum_mem_hyp_2) with hBc
  have h_le_hyp_12690 : 0 ≤ MatrixLinearNs2072 := by positivity
  set c : ℝ := (d : ℝ) * (3 + d + MatrixLinearNs2072) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hP : Real.exp (-((1 + (d : ℝ)) * discrLogAbsDef_12 α)) ≤
      |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, absDef_110 ((q : ℝ) * σ (α i))
  · refine le_trans (Real.exp_le_exp.mpr ?_) hP
    have : 0 ≤ (n : ℝ) * c * discrLogAbsDef_12 α := by positivity
    linarith
  push_neg at hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
    have : Real.exp (-((1 + (d : ℝ)) * discrLogAbsDef_12 α)) ≤ 1 := by
      have : 0 ≤ (1 + (d : ℝ)) * discrLogAbsDef_12 α := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨matrixLinearDef_1242, h_step_hyp_14080, mvpoly_poly_tot_deg_le_lem_206⟩ := hF F n α σ q
  have prod_prop_lem := h_step_hyp_29370 F n α σ q hq
  rw [hd] at prod_prop_lem
  set x := matrixLinearDef_984 σ α q with h_step_hyp_6264
  have hx0 : x 0 = q := by simp [h_step_hyp_6264, matrixLinearDef_984]
  have h_step_hyp_18298 : x ≠ 0 := fun h => hq (by rw [← hx0, h]; rfl)
  have h_le_hyp_14652 : 1 ≤ absDef_380 x := hB.2 _ x h_step_hyp_18298
  have h_ideal_hyp_46 : |(q : ℝ)| ≤ absDef_380 x := by
    have := le_ciSup (Set.finite_range fun i => |((x i : ℤ) : ℝ)|).bddAbove 0
    simpa [absDef_380, hx0] using this
  set E : ℝ := 2 * Real.exp ((d : ℝ) * formHeight α) with hE
  have val_fld_2826 : 1 ≤ E := by
    have : 1 ≤ Real.exp ((d : ℝ) * formHeight α) := Real.one_le_exp (by positivity)
    linarith
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_finrank_log_le_hyp_2 : Real.log E ≤ (1 + d) * discrLogAbsDef_12 α := by
    rw [hE, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : (d : ℝ) * formHeight α ≤ d * discrLogAbsDef_12 α := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828
    linarith
  have h_log_le_hyp_178 : 0 ≤ Real.log E := Real.log_nonneg val_fld_2826
  set e2 : ℝ := 1 / (((2 * t + 1 : ℕ) : ℝ) + 1) with matrix_linear_eq_lem_6442
  have h_step_hyp_54484 : e2 = (1 / ((t : ℝ) + 1)) / 2 := by rw [matrix_linear_eq_lem_6442]; push_cast; field_simp; ring
  have h_le_hyp_14096 : 0 ≤ e2 := by positivity
  have h_ne_zero_hyp_1314 : |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, absDef_110 ((q : ℝ) * σ (α i)) ≤ E ^ (-e2) := by
    refine hP.le.trans ?_
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log E * e2 ≤ Real.log E := by
      have : e2 ≤ 1 := by rw [h_step_hyp_54484]; linarith
      exact mul_le_of_le_one_right h_log_le_hyp_178 this
    have h3 : Real.log E * (-e2) = -(Real.log E * e2) := by ring
    rw [h3]; linarith
  have h_ne_zero_hyp_1728 : ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (matrixLinearDef_718 α (id i) j) *
      (x j : ℂ)‖ ≤ absDef_380 x ^ (-e2) := by
    rw [mvpoly_poly_tot_deg_le_lem_206]
    have hsplit : |(q : ℝ)| * ∏ i, absDef_110 ((q : ℝ) * σ (α i)) =
        |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, absDef_110 ((q : ℝ) * σ (α i))) := by
      rw [← mul_assoc, ← Real.rpow_add h_mem_hyp_2086]; simp
    rw [hsplit]
    have h_le_hyp_10594 : (E * |(q : ℝ)|) ^ (-e2) = E ^ (-e2) * |(q : ℝ)| ^ (-e2) :=
      Real.mul_rpow (by linarith) (by linarith)
    calc |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, absDef_110 ((q : ℝ) * σ (α i)))
        ≤ |(q : ℝ)| ^ (-e2) * E ^ (-e2) := by
          apply mul_le_mul _ h_ne_zero_hyp_1314 (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le polynomial_rings_eq_lem_774 (by rw [h_step_hyp_54484]; linarith)
      _ = (E * |(q : ℝ)|) ^ (-e2) := by rw [h_le_hyp_10594]; ring
      _ ≤ absDef_380 x ^ (-e2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) prod_prop_lem (by linarith)
  have h_log_hyp_70 : Real.log |(q : ℝ)| ≤ MatrixLinearNs2072 * discrLogAbsDef_12 α := by
    have h_log_abs_hyp_10 : Real.log |(q : ℝ)| ≤ Real.log (absDef_380 x) := Real.log_le_log h_mem_hyp_2086 h_ideal_hyp_46
    have h_step_hyp_16638 : h_supp_sum_mem_hyp_2 * discrLogAbsDef_8 (matrixLinearDef_718 α) ≤ h_supp_sum_mem_hyp_2 * discrLogAbsDef_12 α := mul_le_mul_of_nonneg_left h_step_hyp_14080 h_ne_zero_hyp_604
    by_cases h_eq_hyp_6070 : h_supp_sum_mem_hyp_2 * discrLogAbsDef_8 (matrixLinearDef_718 α) < Real.log (absDef_380 x)
    · obtain ⟨y, hy0, hyx, h_step_hyp_50376⟩ :=
        hQ (n + 1) (n + 1) d (2 * t + 1) (by omega) F hd (Complex.ofRealHom.comp σ) (matrixLinearDef_718 α) id
          matrixLinearDef_1242 x h_step_hyp_18298 h_ne_zero_hyp_1728 h_eq_hyp_6070
      have hrel := hR F n α σ hind q hq y hy0 hyx
      rw [hd] at hrel
      have hy1 : 1 ≤ absDef_380 y := hB.2 _ y hy0
      have hln : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h_log_hyp_302 : Real.log (((n : ℝ) + 1) * absDef_380 y) = Real.log ((n : ℝ) + 1) + Real.log (absDef_380 y) :=
        Real.log_mul (by positivity) (by linarith)
      rw [h_log_hyp_302] at hrel
      have h_le_hyp_7084 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * discrLogAbsDef_12 α := le_mul_of_one_le_right (by positivity) h_step_hyp_26740
      have hyh : Real.log (absDef_380 y) ≤ h_supp_sum_mem_hyp_2 * discrLogAbsDef_12 α := h_step_hyp_50376.trans h_step_hyp_16638
      have hinner : formHeight α + (Real.log ((n : ℝ) + 1) + Real.log (absDef_380 y)) ≤
          (n + 2 + h_supp_sum_mem_hyp_2) * discrLogAbsDef_12 α := by linarith
      have := mul_le_mul_of_nonneg_left hinner core_arithmetic_exists_lem_828
      rw [hBc]; linarith
    · push_neg at h_eq_hyp_6070
      have h_diff_hyp_96 : 0 ≤ (d : ℝ) * (n + 2 + h_supp_sum_mem_hyp_2) := by positivity
      have h_step_hyp_18422 : h_supp_sum_mem_hyp_2 ≤ MatrixLinearNs2072 := by rw [hBc]; linarith
      have : h_supp_sum_mem_hyp_2 * discrLogAbsDef_12 α ≤ MatrixLinearNs2072 * discrLogAbsDef_12 α := mul_le_mul_of_nonneg_right h_step_hyp_18422 (by linarith)
      linarith
  have hfac : ∀ i, Real.exp (-(c * discrLogAbsDef_12 α)) ≤ absDef_110 ((q : ℝ) * σ (α i)) := by
    intro i
    have hl := h_eq_hyp_4546 F n α σ hind q hq i
    rw [hd] at hl
    refine le_trans (Real.exp_le_exp.mpr ?_) hl
    have h_step_hyp_60530 : Real.log (2 * absDef_380 x) ≤ Real.log 2 + Real.log E + Real.log |(q : ℝ)| := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    have core_arithmetic_prop_lem_2620 : formHeight α + Real.log (2 * absDef_380 x) ≤ (3 + d + MatrixLinearNs2072) * discrLogAbsDef_12 α := by linarith
    have := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 core_arithmetic_exists_lem_828
    rw [hc]; linarith
  have h_step_hyp_28966 : Real.exp (-((n : ℝ) * c * discrLogAbsDef_12 α)) ≤ ∏ i, absDef_110 ((q : ℝ) * σ (α i)) := by
    calc Real.exp (-((n : ℝ) * c * discrLogAbsDef_12 α)) = ∏ _i : Fin n, Real.exp (-(c * discrLogAbsDef_12 α)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_eq_exp]
          ring
      _ ≤ ∏ i, absDef_110 ((q : ℝ) * σ (α i)) := by
          gcongr with i
          exact hfac i
  have h_card_le_hyp_212 : Real.exp (-(((1 + (d : ℝ)) + n * c) * discrLogAbsDef_12 α)) ≤ Real.exp (-((n : ℝ) * c * discrLogAbsDef_12 α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (1 + (d : ℝ)) * discrLogAbsDef_12 α := by positivity
    linarith
  calc Real.exp (-(((1 + (d : ℝ)) + n * d * (3 + d + MatrixLinearNs2072)) * discrLogAbsDef_12 α))
      = Real.exp (-(((1 + (d : ℝ)) + n * c) * discrLogAbsDef_12 α)) := by rw [hc, Real.exp_eq_exp]; ring
    _ ≤ ∏ i, absDef_110 ((q : ℝ) * σ (α i)) := h_card_le_hyp_212.trans h_step_hyp_28966
    _ ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, absDef_110 ((q : ℝ) * σ (α i)) :=
        le_mul_of_one_le_left h_prod_ne_zero_hyp h_le_hyp_4208

end Arithmetic2.Roth.Subspace2
