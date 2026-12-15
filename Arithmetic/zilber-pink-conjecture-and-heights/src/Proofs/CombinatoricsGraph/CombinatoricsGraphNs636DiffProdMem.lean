import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680

set_option autoImplicit false

noncomputable section

namespace OptimalSubvarieties.CombinatoricsGraphGenNs.CombinatoricsGraphNs636
open MatrixLinearNs790

theorem diff_prod_mem_lem_6 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (S : Finset ℂ) (hz : ∀ c ∈ S, F c = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (∏ c ∈ S, (z - c)) * G z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨F, hF, fun z => by simp⟩
  | insert a S ha ih =>
    obtain ⟨G, hG, hFG⟩ := ih (fun c hc => hz c (Finset.mem_insert_of_mem hc))
    have hPa : (∏ j ∈ S, (a - j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h
      apply ha
      have h' : a = j := sub_eq_zero.mp h
      exact h' ▸ hj
    have h_le_hyp_4510 : G a = 0 := by
      have h := hFG a
      rw [hz a (Finset.mem_insert_self a S)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hPa
    refine ⟨dslope G a, ?_, fun z => ?_⟩
    · intro z
      have hd : DifferentiableOn ℂ (dslope G a) Set.univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr hG.differentiableOn
      exact (hd z (Set.mem_univ z)).differentiableAt Filter.univ_mem
    · have h := sub_smul_dslope_of_zero h_le_hyp_4510 z
      rw [smul_eq_mul] at h
      rw [Finset.prod_insert ha, hFG z, ← h]
      ring

theorem exp_le_lem_506 (R : ℕ) (s : ℝ) (hs : 0 ≤ s) (hr : 60 * (R : ℝ) * s ≤ 1) :
    Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * s / 2) * (1 / 2) ^ (2 * R) ≤ Real.exp (-((R : ℝ) / 2)) := by
  have h2 : ((1 : ℝ) / 2) ^ (2 * R) = Real.exp (-((2 * R : ℕ) : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simp [one_div, inv_pow]
  rw [h2, ← Real.exp_add, Real.exp_le_exp]
  have hr0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hpi := Real.pi_lt_d2
  have hl := Real.log_two_gt_d9
  have hrs : (R : ℝ) * s ≤ 1 / 60 := by linarith
  have hq : Real.pi * (R : ℝ) ^ 2 * s ≤ 3.15 * R / 60 := by
    have h1 : Real.pi * R * (R * s) ≤ Real.pi * R * (1 / 60) :=
      mul_le_mul_of_nonneg_left hrs (by positivity)
    have h3 : Real.pi * R ≤ 3.15 * R := mul_le_mul_of_nonneg_right hpi.le hr0
    nlinarith
  have hc : ((2 * R : ℕ) : ℝ) = 2 * R := by push_cast; ring
  rw [hc]
  nlinarith

lemma exp_norm_eq_lem_42 (x : ℝ) : ‖MatrixLinearNs790.complexAnalyticDef_42 x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [MatrixLinearNs790.complexAnalyticDef_42, h, Complex.norm_exp_ofReal_mul_I]

lemma core_arithmetic_eq_of_matrix_lem_186 {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : MatrixLinearNs790.core_arithmetic_le_lem J (t : ℂ) w = t • w := by
  simp [MatrixLinearNs790.core_arithmetic_le_lem]

end OptimalSubvarieties.CombinatoricsGraphGenNs.CombinatoricsGraphNs636

namespace OptimalSubvarieties.CombinatoricsGraphGenNs

open MatrixLinearNs790 OptimalSubvarieties.CombinatoricsGraphGenNs.CombinatoricsGraphNs636

theorem core_arithmetic_eq_lem_10318 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs244 := by
  intro ι _ _ E J f β a q w R hf hb hs hR hz t ht
  have hβ : 0 ≤ β := le_trans (norm_nonneg _) (hb 0)
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => MatrixLinearNs790.SchemesCurvesNs116 E q f (MatrixLinearNs790.core_arithmetic_le_lem J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have h_diff_hyp_104 : Differentiable ℂ F := hF ▸ hf.artinGaloisDef_934 q w
  have h_step_hyp_11026 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * matrixNormSumDef E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [MatrixLinearNs790.SchemesCurvesNs116, norm_mul, exp_norm_eq_lem_42, one_mul]
    exact hb _
  have h_step_hyp_39358 : ∀ x : ℝ, ‖F x‖ = ‖f (q + x • w)‖ * Real.exp (Real.pi * x ^ 2 * matrixNormSumDef E J w / 2) := by
    intro x
    rw [hF]
    simp only [core_arithmetic_eq_of_matrix_lem_186, MatrixLinearNs790.SchemesCurvesNs116, norm_mul, exp_norm_eq_lem_42, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [add_comm (x • w) q]
  have val_fld_2826 : 1 ≤ Real.exp (Real.pi * t ^ 2 * matrixNormSumDef E J w / 2) := Real.one_le_exp (by positivity)
  suffices h_has_deriv_hyp_4 : ‖F t‖ ≤ β * Real.exp (-((R : ℝ) / 2)) by
    rw [h_step_hyp_39358] at h_has_deriv_hyp_4
    have := norm_nonneg (f (q + t • w))
    nlinarith
  rcases Nat.eq_zero_or_pos R with h_step_hyp_14068 | h_step_hyp_14068
  · have t0 : t = 0 := by
      rw [h_step_hyp_14068, Nat.cast_zero] at ht
      exact abs_nonpos_iff.mp ht
    have h := h_step_hyp_11026 ((t : ℝ) : ℂ)
    rw [t0, Complex.ofReal_zero, norm_zero] at h
    rw [t0, Complex.ofReal_zero, h_step_hyp_14068]
    simpa using h
  · have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast h_step_hyp_14068
    let T : Finset ℤ := Finset.Icc ⌈-(R : ℝ) - a⌉ ⌊(R : ℝ) - a⌋
    let S : Finset ℂ := T.image (fun j : ℤ => (((a + j : ℝ)) : ℂ))
    have h_mem_hyp_4026 : ∀ j ∈ T, |a + j| ≤ R := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have h1 := Int.ceil_le.mp hj.1
      have h2 := Int.le_floor.mp hj.2
      rw [abs_le]; constructor <;> linarith
    have h_finrank_hyp_70 : 2 * R ≤ T.card := by
      rw [Int.card_Icc]
      have h1 := Int.sub_one_lt_floor ((R : ℝ) - a)
      have h2 := Int.ceil_lt_add_one (-(R : ℝ) - a)
      have h3 : (((⌊(R : ℝ) - a⌋ - ⌈-(R : ℝ) - a⌉ : ℤ)) : ℝ) > 2 * (R : ℝ) - 2 := by
        push_cast; linarith
      have h4 : ⌊(R : ℝ) - a⌋ - ⌈-(R : ℝ) - a⌉ > 2 * (R : ℤ) - 2 := by exact_mod_cast h3
      omega
    have hcard : S.card = T.card := by
      apply Finset.card_image_of_injective
      intro j j' h
      have h' := Complex.ofReal_injective h
      have h'' : (j : ℝ) = j' := add_left_cancel h'
      exact_mod_cast h''
    have h_norm_le_hyp_124 : ∀ c ∈ S, ‖c‖ ≤ R := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact h_mem_hyp_4026 j hj
    have h_mem_hyp_4300 : ∀ c ∈ S, F c = 0 := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      rw [hF]
      simp only [core_arithmetic_eq_of_matrix_lem_186, MatrixLinearNs790.SchemesCurvesNs116]
      rw [add_comm _ q, hz j (h_mem_hyp_4026 j hj)]
      simp
    obtain ⟨G, hG, hFG⟩ := diff_prod_mem_lem_6 F h_diff_hyp_104 S h_mem_hyp_4300
    set A : ℝ := β * Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * matrixNormSumDef E J w / 2) with hA
    have h_mem_hyp_4036 : ∀ z ∈ Metric.sphere (0 : ℂ) (5 * R), ‖G z‖ ≤ A / (4 * R) ^ S.card := by
      intro z hzs
      rw [mem_sphere_zero_iff_norm] at hzs
      have hP : (4 * (R : ℝ)) ^ S.card ≤ ‖∏ c ∈ S, (z - c)‖ := by
        rw [norm_prod, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun c hc => ?_)
        have := norm_sub_norm_le z c
        have := h_norm_le_hyp_124 c hc
        linarith
      have h_step_hyp_10432 := h_step_hyp_11026 z
      rw [hzs] at h_step_hyp_10432
      rw [le_div_iff₀ (by positivity)]
      calc ‖G z‖ * (4 * (R : ℝ)) ^ S.card
          ≤ ‖G z‖ * ‖∏ c ∈ S, (z - c)‖ := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
        _ = ‖F z‖ := by rw [hFG z, norm_mul, mul_comm]
        _ ≤ A := h_step_hyp_10432
    have core_arithmetic_eq_lem_4152 : ‖((t : ℝ) : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ht
    have h_le_hyp_1668 : ‖G t‖ ≤ A / (4 * R) ^ S.card := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hG.diffContOnCl
        (fun z hz => h_mem_hyp_4036 z (Metric.frontier_ball_subset_sphere hz)) (subset_closure ?_)
      rw [mem_ball_zero_iff]
      linarith
    have h_step_hyp_29500 : ‖∏ c ∈ S, ((t : ℂ) - c)‖ ≤ (2 * (R : ℝ)) ^ S.card := by
      rw [norm_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun c hc => ?_)
      have := norm_sub_le (t : ℂ) c
      have := h_norm_le_hyp_124 c hc
      linarith
    have h_has_deriv_hyp_4 : ‖F t‖ ≤ A * (1 / 2) ^ S.card := by
      calc ‖F t‖ = ‖∏ c ∈ S, ((t : ℂ) - c)‖ * ‖G t‖ := by rw [hFG t, norm_mul]
        _ ≤ (2 * (R : ℝ)) ^ S.card * (A / (4 * R) ^ S.card) :=
            mul_le_mul h_step_hyp_29500 h_le_hyp_1668 (norm_nonneg _) (by positivity)
        _ = A * (1 / 2) ^ S.card := by
            have h4 : (4 * (R : ℝ)) ^ S.card = 2 ^ S.card * (2 * R) ^ S.card := by
              rw [← mul_pow]; ring
            rw [h4, one_div, inv_pow]
            field_simp
    have deriv_coeff_nat_deg_le_lem_6 : ((1 : ℝ) / 2) ^ S.card ≤ (1 / 2) ^ (2 * R) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcard ▸ h_finrank_hyp_70)
    have h_eq_hyp_322 := exp_le_lem_506 R (matrixNormSumDef E J w) hs hR
    calc ‖F t‖ ≤ A * (1 / 2) ^ S.card := h_has_deriv_hyp_4
      _ ≤ A * (1 / 2) ^ (2 * R) := mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (by positivity)
      _ = β * (Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * matrixNormSumDef E J w / 2) * (1 / 2) ^ (2 * R)) := by
          rw [hA]; ring
      _ ≤ β * Real.exp (-((R : ℝ) / 2)) := mul_le_mul_of_nonneg_left h_eq_hyp_322 hβ

end OptimalSubvarieties.CombinatoricsGraphGenNs

end
