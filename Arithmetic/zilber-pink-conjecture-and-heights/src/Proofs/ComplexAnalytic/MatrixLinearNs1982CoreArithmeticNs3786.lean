import Proofs.ComplexAnalytic.MatrixLinearNs1982ZmodZmod

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open Complex Filter Topology Metric
open MatrixLinearNs2372 (ex)
open PureShimura.CombinatoricsGraphNs1064.Y (exp_norm_ne_zero_lem_2 exp_norm_iff_lem)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} {M : ℕ} {F G φ : ℂ × E → ℂ}

variable (M Ω F) in
def CoreArithmeticNs3786 : Prop := ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ v ∈ Ω, AnalyticAt ℂ F (ζ, v) ∧ ∀ n : ℤ, F (2 * M * n + ζ, v) = F (ζ, v)
variable (Ω F) in
def IsNormExistsPred56 : Prop := ∀ v ∈ Ω, ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ᶠ w in 𝓝 v, ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F (ζ, w)‖ ≤ C * (1 + ‖ζ‖) ^ c
variable [FiniteDimensional ℂ E] (M0 : 0 < M) (o : IsOpen Ω)
include M0 o
theorem matrixLinearDef_20 (u : CoreArithmeticNs3786 Ω M F) (g : IsNormExistsPred56 Ω F) : ∃ Θ : ℂ × E → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * 1 / M)) ×ˢ Ω) ∧
    ∀ ζ : ℂ, 0 < ζ.im → ∀ v ∈ Ω, Θ (ex ((ζ - I) / (2 * M)), v) = F (ζ, v) := by
  have i : ∀ z : Fin 1 → ℂ, (∀ j, -1 < (z j).im) → 0 ≤ (z 0 + I).im := fun z h => by rw [add_im, I_im]; linarith [h 0]
  obtain ⟨Θ, a, b, -⟩ := CombinatoricsGraphNs1064.Y.ext M0 one_pos o (F := fun p : (Fin 1 → ℂ) × E => F (p.1 0 + I, p.2)) (fun z h v m =>
    AnalyticAt.comp (f := fun p : (Fin 1 → ℂ) × E => (p.1 0 + I, p.2)) (u _ (i z h) v m).1
      (((analyticAt_pi_iff.1 analyticAt_fst 0).add analyticAt_const).prod analyticAt_snd))
    (fun z h v m n => (congrArg (fun t => F (t, v)) (add_assoc _ _ _)).trans ((u _ (i z h) v m).2 (n 0))) fun v m => by
      obtain ⟨C, c, C0, h⟩ := g v m
      refine ⟨C * 2 ^ c, c, h.mono fun w k z hz => (k _ (i z hz)).trans ?_⟩
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ c) C0
      linarith [norm_add_le (z 0) I, norm_I, norm_le_pi_norm z 0, norm_nonneg z]
  refine ⟨fun p => Θ (fun _ => p.1, p.2), fun p m => AnalyticAt.comp (f := fun p : ℂ × E => (fun _ : Fin 1 => p.1, p.2))
    (a _ ⟨mem_ball_zero_iff.2 ((pi_norm_const _).trans_lt (mem_ball_zero_iff.1 m.1)), m.2⟩)
      ((analyticAt_pi_iff.2 fun _ => analyticAt_fst).prod analyticAt_snd), fun ζ h v m => ?_⟩
  exact (b (fun _ => ζ - I) (fun _ => by rw [sub_im, I_im]; linarith) v m).trans (congrArg (fun t => F (t, v)) (sub_add_cancel _ _))

theorem artin_galois_exists_lem_16 (c : IsPreconnected Ω) (h_step_hyp_43168 : CoreArithmeticNs3786 Ω M φ) (IsMvpolyPolyMatrixExistsPred80 : CoreArithmeticNs3786 Ω M F) (h_mem_hyp_1778 : CoreArithmeticNs3786 Ω M G) (diffOnDiffProdDef : IsNormExistsPred56 Ω F) (mvpolyPolyDef_250 : IsNormExistsPred56 Ω G)
    (e : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ v ∈ Ω, F (ζ, v) = φ (ζ, v) * G (ζ, v)) {v₀ : E} (m₀ : v₀ ∈ Ω) (n₀ : G (0, v₀) ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v ∈ Ω, ∀ S, (∀ s : ℝ, ‖φ (s, v)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖φ (I * t, v)‖ ≤ Real.exp (c * t) * S := by
  obtain ⟨A, a1, a2⟩ := matrixLinearDef_20 M0 o IsMvpolyPolyMatrixExistsPred80 diffOnDiffProdDef
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrixLinearDef_20 M0 o h_mem_hyp_1778 mvpolyPolyDef_250
  have P0 : (0 : ℝ) < 2 * M := by positivity
  have linear_recurrence_eq_lem_476 : 0 < Real.pi / M := by positivity
  have mvpolyPolyMvpolyDef_106 : ∀ ζ : ℂ, 0 < ζ.im → ex ((ζ - I) / (2 * M)) ∈ ball (0 : ℂ) (Real.exp (Real.pi * 1 / M)) := fun ζ h =>
    mem_ball_zero_iff.2 ((exp_norm_iff_lem M0 _).2 (by rw [sub_im, I_im]; linarith))
  have euclid_norm_eq_lem_8 : ∀ ζ : ℂ, ‖ex ((ζ - I) / (2 * M))‖ = Real.exp (-(Real.pi / M * (ζ.im - 1))) := fun ζ => exp_norm_ne_zero_lem_2 M0 _
  have it : ∀ t : ℝ, (I * t).im = t := fun t => by rw [I_mul_im, ofReal_re]
  obtain ⟨t₀, t1, t2⟩ := ((((h_mem_hyp_1778 0 le_rfl v₀ m₀).1.continuousAt.tendsto.comp (Continuous.tendsto' (f := fun t : ℝ => (I * t, v₀))
    (by fun_prop) 0 _ (by simp))).eventually_ne n₀)).exists_gt
  obtain ⟨r, H, h1, h2, v₁, m₁, n₁⟩ := val_abs_exists_lem_4 o mvpoly_poly_eq_lem_1986 (p := (_, v₀)) ⟨mvpolyPolyMvpolyDef_106 (I * t₀) (by rwa [it]), m₀⟩ ((polynomial_rings_eq_lem_4406 _ (by rwa [it]) v₀ m₀).trans_ne t2)
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) (Real.exp (Real.pi * 1 / M)) := mem_ball_self (Real.exp_pos _)
  have pr : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ v ∈ Ω, ∀ n : ℤ, φ ((2 * M * n : ℝ) + ζ, v) = φ (ζ, v) := fun ζ h v m n => by
    rw [← (h_step_hyp_43168 ζ h v m).2 n]; push_cast; rfl
  have good : ∀ v ∈ Ω, H (0, v) ≠ 0 → ∀ S, (∀ s : ℝ, ‖φ (s, v)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t →
      ‖φ (I * t, v)‖ ≤ Real.exp (r * (Real.pi / M) * t) * S := fun v m n S hS t t0 => by
    have l : Tendsto (fun q : ℂ => (q, v)) (𝓝 0) (𝓝 (0, v)) := Continuous.tendsto (by fun_prop) _
    have c1 := (h1 (0, v) ⟨z0, m⟩).continuousAt.tendsto.comp l
    have c2 := (((a1 (0, v) ⟨z0, m⟩).continuousAt.tendsto.comp l).div c1 n).norm
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((c1.eventually_ne n).and (c2.eventually_le_const (lt_add_one _)))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right atTop (-1)
      tendsto_id).const_mul_atTop linear_recurrence_eq_lem_476)).eventually_lt_const ε0).and (eventually_gt_atTop 0))
    have := matrix_linear_prop_of_diff_lem_2 (f := fun ζ => ex ((ζ - I) / (2 * M)) ^ r * φ (ζ, v)) (T := T) (S := Real.exp (-(Real.pi / M * (0 - 1))) ^ r * S) P0
      (fun ζ h => ⟨DifferentiableAt.mul (by unfold ex; fun_prop) (AnalyticAt.comp (f := fun ζ => (ζ, v)) (h_step_hyp_43168 ζ h v m).1
        (analyticAt_id.prod analyticAt_const)).differentiableAt, fun n => by
          simp only [norm_mul, norm_pow, euclid_norm_eq_lem_8, pr ζ h v m, add_im, ofReal_im, zero_add]⟩) (fun ζ h => by
        obtain ⟨d1, d2⟩ := hT _ h
        obtain ⟨d3, core_arithmetic_le_lem_3474⟩ := hε _ (mem_ball_zero_iff.2 ((euclid_norm_eq_lem_8 ζ).trans_lt d1))
        refine le_of_eq_of_le (congrArg norm ((eq_div_iff d3).2 ?_)) core_arithmetic_le_lem_3474
        have combinatorics_graph_eq_lem_3330 := h2 (ex ((ζ - I) / (2 * M)), v) ⟨mvpolyPolyMvpolyDef_106 ζ d2, m⟩
        rw [polynomial_rings_eq_lem_4406 ζ d2 v m] at combinatorics_graph_eq_lem_3330
        exact Eq.trans (by rw [combinatorics_graph_eq_lem_3330]; exact (mul_right_comm _ _ _).trans (mul_comm _ _)) ((a2 ζ d2 v m).trans (e ζ d2.le v m)).symm) (fun s => by
        rw [norm_mul, norm_pow, euclid_norm_eq_lem_8, ofReal_im]
        exact mul_le_mul_of_nonneg_left (hS s) (by positivity)) t0
    rw [norm_mul, norm_pow, euclid_norm_eq_lem_8, it, show -(Real.pi / M * (0 - 1)) = -(Real.pi / M * (t - 1)) + Real.pi / M * t by ring, Real.exp_add,
      mul_pow, mul_assoc, ← Real.exp_nat_mul (_ * t), ← mul_assoc (r : ℝ)] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨r * (Real.pi / M), by positivity, fun v m S hS t t0 => le_of_forall_pos_le_add fun ε ε0 => ?_⟩
  have x0 := Real.exp_pos (r * (Real.pi / M) * t)
  have fr : ∃ᶠ w in 𝓝 v, H (0, w) ≠ 0 := fun z => n₁ (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ)
    (f := fun w => H (0, w)) (fun w m => AnalyticAt.comp (f := fun w => ((0 : ℂ), w)) (h1 _ ⟨z0, m⟩) (analyticAt_const.prod analyticAt_id))
      c m (z.mono fun w h => not_not.1 h) m₁)
  have ev := (isCompact_Icc (a := 0) (b := (2 * M : ℝ))).eventually_forall_of_forall_eventually (x₀ := v)
    (P := fun w s => ‖φ (s, w)‖ ≤ S + ε / Real.exp (r * (Real.pi / M) * t)) fun s _ =>
      (((h_step_hyp_43168 s le_rfl v m).1.continuousAt.tendsto.comp (Continuous.tendsto (f := fun p : E × ℝ => ((p.2 : ℂ), p.1)) (by fun_prop)
        (v, s))).norm.eventually_le_const ((hS s).trans_lt (lt_add_of_pos_right S (div_pos ε0 x0))))
  refine isClosed_Iic.mem_of_frequently_of_tendsto ((fr.and_eventually (ev.and (o.mem_nhds m))).mono fun w ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ => ?_)
    (((h_step_hyp_43168 (I * t) (by rwa [it]) v m).1.continuousAt.tendsto.comp (Continuous.tendsto (f := fun w : E => (I * t, w)) (by fun_prop) v)).norm)
  refine (good w complexAnalyticDef_128 abelianHeightsDef_260 (S + ε / Real.exp (r * (Real.pi / M) * t)) (fun s => ?_) t t0).trans_eq (by rw [mul_add, mul_div_cancel₀ _ x0.ne'])
  obtain ⟨n, s', s0, s1, rfl⟩ := zmodZmodDef P0 s
  rw [ofReal_add, pr s' le_rfl w complexAnalyticDef_128]
  exact complexAnalyticDef_38 s' ⟨s0, s1⟩

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
