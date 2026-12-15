import Proofs.MatrixLinear.CoreArithmeticNs2522IdealCardAbs

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem analytic_eq_of_diff_on_diff_lem_8 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {W : E → Matrix ν ν ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U)
    (h : ∀ u ∈ U, ((W u).map im).PosDef) (a : V ν) (j : Option ν) : AnalyticOnNhd ℂ (fun u => mvpoly_poly_ideal_eq_zero_lem_10 (W u) a j) U := by
  simp only [exp_norm_sum_eq_lem]
  refine analytic_sum_eq_of_diff_on_diff_lem hU (fun l => DifferentiableOn.const_mul (diff_eq_lem_84.comp_differentiableOn ?_) _) fun u hu => ?_
  · simp only [dotProduct, mulVec]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ => (hW i j).mul_const _) _).add_const _
  · obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 (h u hu) a j.toList.length
    obtain ⟨K', hK'⟩ := exp_norm_abs_le_lem_20 a j.toList
    have h1 : ∀ᶠ x in 𝓝 u, ∀ i j, ‖W x i j - W u i j‖ ≤ ε := by
      simp only [Filter.eventually_all]
      intro i j
      filter_upwards [Metric.tendsto_nhds.1 ((hW i j).continuousOn.continuousAt (hU.mem_nhds hu)).tendsto ε hε]
        with x hx using ((dist_eq_norm _ _).symm.trans_lt hx).le
    refine ⟨fun l => |K'| * (K * Real.exp (-∑ i, |(l i : ℝ)|)), (exp_abs_sum_eq_lem_2.mul_left _).mul_left _, ?_⟩
    filter_upwards [h1] with x hx l
    have h2 : ‖j.elim 1 (IsIdealCardAbsExistsPred a l)‖ ≤ |K'| * Real.exp (j.toList.length * ∑ i, |(l i : ℝ)|) :=
      (le_of_eq (by cases j <;> simp)).trans ((hK' l).trans (by gcongr; exact le_abs_self _))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hK _ hx l) (abs_nonneg _)))

theorem has_deriv_sum_eq_of_norm_lem {ι : Type} {c t : ι → ℂ} {u : ι → ℝ} {r : ℝ} (hr : 0 < r) (hu : Summable u)
    (hb : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) r, ‖ex (s * c l) * t l‖ ≤ u l) :
    HasDerivAt (fun s => ∑' l, ex (s * c l) * t l) (Real.pi * I * ∑' l, c l * t l) 0 := by
  have hd : ∀ l, DifferentiableOn ℂ (fun s => ex (s * c l) * t l) (Metric.ball 0 r) := fun l =>
    ((diff_eq_lem_84.comp (by fun_prop)).mul_const _).differentiableOn
  have h1 := (differentiableOn_tsum_of_summable_norm hu hd Metric.isOpen_ball hb).differentiableAt
    (Metric.ball_mem_nhds 0 hr)
  have h2 := hasSum_deriv_of_summable_norm hu hd Metric.isOpen_ball hb (Metric.mem_ball_self hr)
  have h3 : ∀ l, deriv (fun s => ex (s * c l) * t l) 0 = Real.pi * I * (c l * t l) := fun l => by
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (c l)).const_mul (Real.pi * I)).cexp.mul_const (t l)).deriv
    simpa [ex, mul_assoc] using this
  simp only [h3] at h2
  rw [← tsum_mul_left, h2.tsum_eq]
  exact h1.hasDerivAt

theorem has_deriv_sum_eq_of_matrix_lem_8 (h : (Ω.map im).PosDef) (D : Matrix ν ν ℂ) (a : V ν) :
    HasDerivAt (fun s : ℂ => mvpoly_poly_ideal_eq_zero_lem_10 (Ω + s • D) a none)
      (Real.pi * I * ∑' l, (IsIdealCardAbsExistsPred a l ⬝ᵥ D *ᵥ IsIdealCardAbsExistsPred a l) * term Ω a l) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 h a 0
  have e : ∀ (s : ℂ) l, term (Ω + s • D) a l = ex (s * (IsIdealCardAbsExistsPred a l ⬝ᵥ D *ᵥ IsIdealCardAbsExistsPred a l)) * term Ω a l := fun s l => by
    rw [term, term, ← matrix_linear_eq_lem_4958, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : ν × ν, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [exp_norm_sum_eq_lem, Option.elim, one_mul, e]
  refine has_deriv_sum_eq_of_norm_lem (div_pos hε h0) (exp_abs_sum_eq_lem_2.mul_left K) fun l s hs => ?_
  rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hs
  simpa [e] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : ν × ν => ‖D p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.le) l

theorem sum_eq_lem_754 (h : Ω.IsSymm) (c a : V ν) : mvpoly_poly_eq_lem_4 1 c (CoreArithmeticNs1748 Ω) a =
    ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a) * ∑' l, ex (2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * term Ω c l := by
  rw [mvpoly_poly_eq_lem_4, ← matrix_linear_eq_lem_10374 h, exp_norm_sum_eq_lem, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e₁ : IsIdealCardAbsExistsPred (a + c) l = artinGaloisDef_132 a.1 + IsIdealCardAbsExistsPred c l := funext fun i => by simp [IsIdealCardAbsExistsPred, artinGaloisDef_132]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • IsIdealCardAbsExistsPred b l - artinGaloisDef_132 b.1 := fun b =>
    funext fun i => by simp [IsIdealCardAbsExistsPred, artinGaloisDef_132]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [Option.elim, one_mul, ← matrix_linear_eq_lem_4958, sym, convex_measure_exists_lem_240, ofReal_sub, ← matrix_linear_eq_lem_3812, ofReal_one,
    Prod.fst_add, Prod.snd_add, matrix_linear_eq_lem_7634, mulVec_add, add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
    matrix_linear_eq_lem_12170 h (artinGaloisDef_132 a.1) (IsIdealCardAbsExistsPred c l), dotProduct_comm (artinGaloisDef_132 c.2)]
  congr 1
  ring

theorem has_deriv_deriv_eq_of_diff_lem_6 (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ z))) * term Ω c l)
      (2 * Real.pi * I * ((fun i => mvpoly_poly_ideal_eq_zero_lem_10 Ω c (some i)) ⬝ᵥ z)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 h c (Real.pi * (2 * ‖z‖))
  have h1 := has_deriv_sum_eq_of_norm_lem (c := fun l => 2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ z)) (t := term Ω c) one_pos
    ((exp_abs_sum_eq_lem_2.mul_left K).mul_left (Real.exp (Real.pi * (2 * ‖z‖) * ∑ i, |c.1 i|))) fun l s hs => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
      rw [norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, diff_exp_norm_eq_lem_2, ← mul_add, ← Finset.sum_add_distrib,
        mul_assoc, ← mul_neg]
      gcongr
      have h2 : ‖IsIdealCardAbsExistsPred c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm, add_comm]
        exact mul_le_mul (norm_le_pi_norm z i) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _) (norm_nonneg _)
      refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
      exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  convert h1 using 1
  have h3 : HasSum (fun l => ∑ i, IsIdealCardAbsExistsPred c l i * term Ω c l * z i) ((fun i => mvpoly_poly_ideal_eq_zero_lem_10 Ω c (some i)) ⬝ᵥ z) :=
    hasSum_sum fun i _ => (norm_eq_lem_54 h c (some i)).of_norm.hasSum.mul_right _
  rw [← h3.tsum_eq, mul_comm 2, mul_right_comm _ 2, mul_assoc _ 2, ← tsum_mul_left (a := 2)]
  congr 2
  funext l
  rw [dotProduct, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem has_deriv_eq_lem_104 (h : MatrixLinearNs1282 Ω) (c a : V ν) : HasDerivAt (fun t : ℝ => mvpoly_poly_eq_lem_4 1 c (CoreArithmeticNs1748 Ω) (t • a))
    (2 * Real.pi * I * ((fun i => mvpoly_poly_ideal_eq_zero_lem_10 Ω c (some i)) ⬝ᵥ convex_measure_exists_lem_240 Ω a)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := HasDerivAt.comp_ofReal (z := 0) (h1.mul (has_deriv_deriv_eq_of_diff_lem_6 h.2 c (convex_measure_exists_lem_240 Ω a)))
  convert h2 using 1
  · funext t
    simp only [sum_eq_lem_754 h.1, matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.mul_apply, mul_assoc, mul_left_comm (t : ℂ) 2]
  · simp [ex]

end CoreArithmeticNs2522
