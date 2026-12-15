import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def mvpoly_poly_supp_le_lem (t : Fin n → Fin (n + 1)) (p : Space2 n) : ℂ := ∏ l, (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l)

private lemma convex_measure_ne_zero_lem_140 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_eq_of_sum_lem_2 (p : Space2 n) :
    ∑ t : Fin n → Fin (n + 1), ‖mvpoly_poly_supp_le_lem t p‖ ^ 2 = (1 + matrixNormSumDef p) ^ n := by
  have h1 : 1 + matrixNormSumDef p = ∑ i : Fin (n + 1), ‖(Fin.cons 1 p : Fin (n + 1) → ℂ) i‖ ^ 2 := by
    simp [Fin.sum_univ_succ, matrixNormSumDef]
  rw [h1, ← Fin.prod_const n, Fintype.prod_sum]
  simp [mvpoly_poly_supp_le_lem, norm_prod, Finset.prod_pow]

private lemma norm_le_lem_728 (t : Fin n → Fin (n + 1)) (p : Space2 n) :
    ‖mvpoly_poly_supp_le_lem t p‖ ^ 2 ≤ (1 + matrixNormSumDef p) ^ n := by
  rw [← norm_eq_of_sum_lem_2 p]
  exact Finset.single_le_sum (f := fun t => ‖mvpoly_poly_supp_le_lem t p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)

private lemma schemes_curves_prop_of_matrix_lem_10 {U : MatrixLinearNs626 X n} {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) :
    U.ComplexAnalyticNs154 fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma diff_prod_eq_lem (t : Fin n → Fin (n + 1)) : Differentiable ℂ (mvpoly_poly_supp_le_lem t) := by
  have h : mvpoly_poly_supp_le_lem t = ∏ l, fun p : Space2 n => (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l) := by
    funext p; simp [mvpoly_poly_supp_le_lem, Finset.prod_apply]
  rw [h]
  refine Finset.prod_induction _ (fun f => Differentiable ℂ f) (fun f g hf hg => hf.mul hg)
    (differentiable_const 1) fun l _ => ?_
  generalize t l = i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) j

private lemma exp_eq_lem_2 (U : MatrixLinearNs626 X n) (t : Fin n → Fin (n + 1)) : U.ComplexAnalyticNs154 fun x => mvpoly_poly_supp_le_lem t (U.p x) :=
  fun _ _ hσ => (diff_prod_eq_lem t).differentiableOn.congr fun ξ hξ => by
    simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

omit [TopologicalSpace X] in
private lemma exp_eq_lem_60 (U : MatrixLinearNs626 X n) (x : X) (m : ℕ) :
    Real.exp (m * U.α x) = (1 + matrixNormSumDef (U.p x)) ^ m := by
  unfold MatrixLinearNs626.α
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [convex_measure_ne_zero_lem_140 (U.p x)])]

omit [TopologicalSpace X] in
private lemma matrix_linear_exists_lem_492 (U : MatrixLinearNs626 X n) {r : ℕ} (V : Fin r → X → ℂ) :
    ∃ (r' : ℕ) (W : Fin r' → X → ℂ), (∀ j, ∃ (t : Fin n → Fin (n + 1)) (i : Fin r),
      W j = fun x => mvpoly_poly_supp_le_lem t (U.p x) * V i x) ∧ ∀ x, cont_measurable_norm_eq_lem W x = (1 + matrixNormSumDef (U.p x)) ^ n * cont_measurable_norm_eq_lem V x := by
  let e := Fintype.equivFin ((Fin n → Fin (n + 1)) × Fin r)
  refine ⟨_, fun j x => mvpoly_poly_supp_le_lem (e.symm j).1 (U.p x) * V (e.symm j).2 x, fun j => ⟨_, _, rfl⟩, fun x => ?_⟩
  simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  calc ∑ j, ‖mvpoly_poly_supp_le_lem (e.symm j).1 (U.p x) * V (e.symm j).2 x‖ ^ 2
      = ∑ q : (Fin n → Fin (n + 1)) × Fin r, ‖mvpoly_poly_supp_le_lem q.1 (U.p x) * V q.2 x‖ ^ 2 :=
        e.symm.sum_comp fun q => ‖mvpoly_poly_supp_le_lem q.1 (U.p x) * V q.2 x‖ ^ 2
    _ = ∑ t : Fin n → Fin (n + 1), ∑ i, ‖mvpoly_poly_supp_le_lem t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp only [norm_mul, mul_pow]
    _ = (1 + matrixNormSumDef (U.p x)) ^ n * ∑ i, ‖V i x‖ ^ 2 := by
        rw [← Finset.sum_mul_sum, norm_eq_of_sum_lem_2]

private lemma norm_le_of_exp_lem (hP : IsNormExistsPred66) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} {s k : ℝ}
    (hk : 0 < k) {σ : X → ℂ} (hσ : σ ∈ U.core_arithmetic_eq_lem_244 (k • s • φ)) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ f ∈ U.matrix_linear_eventually_lem_2 (s • φ + ((n : ℝ) + 1) • U.α), ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤
      (U.mass_2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))).toReal *
        cont_measurable_norm_eq_lem W x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖σ x‖ ^ (2 / k) ≤ C * ((1 + matrixNormSumDef (U.p x)) ^ n * cont_measurable_norm_eq_lem W x) := by
  obtain ⟨h_step_hyp_34774, -, matrix_eq_lem_160, h_eq_hyp_1114⟩ := hσ
  obtain ⟨C₀, hC₀⟩ := hP n
  have hk' : 0 < 1 / k := by positivity
  have hC' : 0 < max matrix_eq_lem_160 1 := lt_max_of_lt_right one_pos
  have hK : 0 < max matrix_eq_lem_160 1 ^ (1 / k) := Real.rpow_pos_of_pos hC' _
  have h_step_hyp_25826 : ∀ x, 0 ≤ cont_measurable_norm_eq_lem W x := fun x => convex_measure_ne_zero_lem_140 _
  have hsq : ∀ x, cont_measurable_norm_eq_lem (fun _ : Unit => σ) x = ‖σ x‖ ^ 2 := by
    intro x; simp [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  have matrix_linear_exists_lem_288 : ∀ x ∈ U.Ω, ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x)) ≤
      ENNReal.ofReal (max matrix_eq_lem_160 1 ^ (1 / k)) * U.convexMeasureDef_24 (fun _ : Unit => σ) (1 / k) (n + 1) x := by
    intro x hx
    have hq : 0 < 1 + matrixNormSumDef (U.p x) := by linarith [convex_measure_ne_zero_lem_140 (U.p x)]
    unfold MatrixLinearNs626.convexMeasureDef_24
    rw [hsq]
    by_cases h0 : σ x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hq _))).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
      exact le_top
    have hb : 0 < ‖σ x‖ ^ 2 := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hα : Real.exp (((n : ℝ) + 1) * U.α x) = (1 + matrixNormSumDef (U.p x)) ^ (n + 1) := by
      unfold MatrixLinearNs626.α
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hq]
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : (‖σ x‖ ^ 2) ^ (1 / k) ≤ max matrix_eq_lem_160 1 ^ (1 / k) * Real.exp (s * φ x) := by
      have h1 : ‖σ x‖ ^ 2 ≤ max matrix_eq_lem_160 1 * Real.exp (k * (s * φ x)) := by
        have := h_eq_hyp_1114 x hx
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      calc (‖σ x‖ ^ 2) ^ (1 / k) ≤ (max matrix_eq_lem_160 1 * Real.exp (k * (s * φ x))) ^ (1 / k) :=
            Real.rpow_le_rpow hb.le h1 hk'.le
        _ = max matrix_eq_lem_160 1 ^ (1 / k) * Real.exp (s * φ x) := by
            rw [Real.mul_rpow hC'.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2
            field_simp
    have hsplit : Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x) =
        (Real.exp (s * φ x))⁻¹ * ((1 + matrixNormSumDef (U.p x)) ^ (n + 1))⁻¹ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hα, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    rw [hsplit, Real.rpow_neg hb.le, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hr : 0 < (‖σ x‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
    rw [← div_eq_mul_inv, le_div_iff₀ hr]
    calc (Real.exp (s * φ x))⁻¹ * (‖σ x‖ ^ 2) ^ (1 / k) ≤
        (Real.exp (s * φ x))⁻¹ * (max matrix_eq_lem_160 1 ^ (1 / k) * Real.exp (s * φ x)) :=
          mul_le_mul_of_nonneg_left witt_subspace_prop_of_mvpoly_poly_lem_138 (by positivity)
      _ = max matrix_eq_lem_160 1 ^ (1 / k) := by field_simp
  refine ⟨max matrix_eq_lem_160 1 ^ (1 / k) * max C₀ 0, by positivity, fun x₀ hx₀ => ?_⟩
  by_cases h0 : σ x₀ = 0
  · rw [h0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith [convex_measure_ne_zero_lem_140 (U.p x₀)]) _) (h_step_hyp_25826 x₀))
  obtain ⟨F, ⟨h_step_hyp_8560, hF0, -⟩, val_fld_1424, -, h_ne_zero_hyp_850⟩ := hC₀ X U Unit (fun _ => σ) (1 / k) hU (fun _ => h_step_hyp_34774) hk'.le
    x₀ hx₀ (by rw [hsq]; positivity)
  have hcmp : U.mass_2 (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max matrix_eq_lem_160 1 ^ (1 / k)) *
        U.mass_2 (fun z => ‖F z‖ₑ ^ 2 * U.convexMeasureDef_24 (fun _ : Unit => σ) (1 / k) (n + 1) z) := by
    unfold MatrixLinearNs626.mass_2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (matrix_linear_exists_lem_288 x x.2.1) bot_le
  rw [hsq] at h_ne_zero_hyp_850
  have hb : 0 < ‖σ x₀‖ ^ 2 := by positivity
  have polynomial_rings_eq_lem_1442 : 0 ≤ 1 + matrixNormSumDef (U.p x₀) := by linarith [convex_measure_ne_zero_lem_140 (U.p x₀)]
  have hbound : U.mass_2 (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max matrix_eq_lem_160 1 ^ (1 / k) *
        (max C₀ 0 * (1 + matrixNormSumDef (U.p x₀)) ^ n * (‖σ x₀‖ ^ 2) ^ (-(1 / k)))) := by
    rw [ENNReal.ofReal_mul hK.le]
    refine hcmp.trans (mul_le_mul_of_nonneg_left (h_ne_zero_hyp_850.trans (ENNReal.ofReal_le_ofReal ?_)) bot_le)
    gcongr
    exact le_max_left _ _
  have h_mem_hyp_1132 : F ∈ U.matrix_linear_eventually_lem_2 (s • φ + ((n : ℝ) + 1) • U.α) :=
    ⟨h_step_hyp_8560, hF0, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have h1 := hW F h_mem_hyp_1132 x₀ hx₀
  rw [val_fld_1424, norm_one, one_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK.le (mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg polynomial_rings_eq_lem_1442 _)) (Real.rpow_nonneg hb.le _)))
      hbound) (h_step_hyp_25826 x₀))
  have hr : 0 < (‖σ x₀‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
  have deriv_coeff_nat_deg_le_lem_6 : ‖σ x₀‖ ^ (2 / k) = (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [deriv_coeff_nat_deg_le_lem_6, Real.rpow_neg hb.le] at *
  rw [deriv_coeff_nat_deg_le_lem_6]
  have h3 : 1 ≤ max matrix_eq_lem_160 1 ^ (1 / k) * max C₀ 0 * ((1 + matrixNormSumDef (U.p x₀)) ^ n * cont_measurable_norm_eq_lem W x₀) / (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [div_eq_mul_inv]
    calc (1 : ℝ) ≤ _ := h2
      _ = _ := by ring
  exact (one_le_div hr).mp h3

theorem core_arithmetic_eq_lem_12188 : IsMatrixLinearEqPred1638 := by
  intro hL hP hE n X _ U φ hU hφ
  have h_step_hyp_15734 : U.MatrixLinearNs220 U.α := (hL.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.2.1
  have h_step_hyp_63296 : U.ConvexMeasureAlgebraNs U.α := Submodule.subset_span h_step_hyp_15734
  obtain ⟨E, c, h_closed_hyp_24⟩ := hL.pointwise n X U (Fin 2) ![φ, U.α] hU (by
    intro i; fin_cases i
    · exact hφ
    · exact h_step_hyp_63296)
  refine ⟨E, c + 2 * n + 1, fun s => ?_⟩
  have h_step_hyp_19242 : s • φ + ((n : ℝ) + 1) • U.α ∈ Submodule.span ℝ (range ![φ, U.α]) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h_step_hyp_27102 : U.ConvexMeasureAlgebraNs (s • φ + ((n : ℝ) + 1) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ h_step_hyp_63296)
  obtain ⟨⟨r, W', h_step_hyp_12394, hW'⟩, -⟩ := hE n X U _ hU h_step_hyp_27102
  set V : Fin r → X → ℂ := fun i x => MvPolynomial.eval (U.p x) U.Δ ^ E * W' i x with h_step_hyp_56340
  have hV : ∀ i, V i ∈ U.core_arithmetic_eq_lem_244 (s • φ + ((n : ℝ) + 1) • U.α + (c : ℝ) • U.α) :=
    fun i => h_closed_hyp_24 _ h_step_hyp_19242 (W' i) (h_step_hyp_12394 i)
  obtain ⟨r', W, h_step_hyp_49266, h_le_hyp_4714⟩ := matrix_linear_exists_lem_492 U V
  refine ⟨r', W, fun j => ?_, fun k hk σ hσ => ?_⟩
  · obtain ⟨t, i, h_eq_hyp_2492⟩ := h_step_hyp_49266 j
    obtain ⟨h_step_hyp_37848, hV0, C, hC⟩ := hV i
    rw [h_eq_hyp_2492]
    refine ⟨schemes_curves_prop_of_matrix_lem_10 (exp_eq_lem_2 U t) h_step_hyp_37848, fun x hx => by simp [hV0 x hx], max C 0, fun x hx => ?_⟩
    have h1 := norm_le_lem_728 t (U.p x)
    have h2 := hC x hx
    rw [← exp_eq_lem_60 U x n] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [norm_mul, mul_pow]
    calc ‖mvpoly_poly_supp_le_lem t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2
        ≤ Real.exp (n * U.α x) * (max C 0 * Real.exp (s * φ x + ((n : ℝ) + 1) * U.α x + c * U.α x)) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
            (sq_nonneg _) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (s * φ x + ((c + 2 * n + 1 : ℕ) : ℝ) * U.α x) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring
  · obtain ⟨C, val_fld_5594, hC⟩ := norm_le_of_exp_lem hP hU hk hσ hW'
    refine ⟨C, fun x hx => ?_⟩
    have h_step_hyp_13428 : cont_measurable_norm_eq_lem V x = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) * cont_measurable_norm_eq_lem W' x := by
      simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, h_step_hyp_56340, Finset.mul_sum, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring_nf
    calc ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E)
        ≤ C * ((1 + matrixNormSumDef (U.p x)) ^ n * cont_measurable_norm_eq_lem W' x) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) :=
          mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
      _ = C * cont_measurable_norm_eq_lem W x := by rw [h_le_hyp_4714, h_step_hyp_13428]; ring

end Arithmetic2.MilnorWood.CoreArithmeticNs56
