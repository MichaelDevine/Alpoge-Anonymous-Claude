import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs150ConvexMeasureEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs1092

namespace Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.ConvexMeasureNs1092.PolynomialRingsNs428

variable {N n : ℕ}

private theorem norm_sum_le_lem_132 {m : ℕ} (u v : Fin m → ℂ) : ‖u ⬝ᵥ v‖ ≤ m * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = m * (‖u‖ * ‖v‖) := by simp

theorem norm_exists_lem_170 (C : Pair N n) (T : ℝ) :
    ∃ r₀ > 0, ∀ (X : ℂ → Space2 N) c L, C.IsMatrixLinearMemPred36 T X c L → ∀ z ∈ closedBall (0 : ℂ) 1, r₀ ≤ ‖X z‖ := by
  set T₁ : ℝ := max T 1 with hT₁
  have h_lt_hyp_1774 : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set e : Space2 N → Space2 C.P := fun y a => MvPolynomial.eval y (C.euler a) with he
  have artin_galois_eq_lem_7246 : Continuous e := continuous_pi fun a => MvPolynomial.continuous_eval _
  have he0 : e 0 = 0 := by
    funext a
    show MvPolynomial.eval 0 (C.euler a) = 0
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (C.degrees.2.2 a).coeff_eq_zero (by simp)
  set A : ℝ := (C.P : ℝ) * T₁ + 1 with hA
  have h_ne_zero_hyp_1368 : 0 < A := by positivity
  obtain ⟨r₀, hr₀, hr⟩ := Metric.continuousAt_iff.1 (artin_galois_eq_lem_7246.continuousAt (x := 0)) (1 / A) (by positivity)
  refine ⟨r₀, hr₀, fun X c L hX z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have h_norm_hyp_18 : ‖e (X z)‖ < 1 / A := by
    have := hr (x := X z) (by rw [dist_zero_right]; exact hlt)
    rwa [he0, dist_zero_right] at this
  have h1 := (hX.1 z hz).2 0 0
  simp only [ite_true] at h1
  have core_arithmetic_eq_lem_15176 : C.mvpolyPolyCoeffDef (X z) (c z) 0 = e (X z) := by simp [Pair.mvpolyPolyCoeffDef, he]
  rw [core_arithmetic_eq_lem_15176] at h1
  have hL : ‖L z 0‖ ≤ T₁ := ((norm_le_pi_norm (L z) 0).trans (hX.2.2.2.2.1 z hz)).trans (le_max_left _ _)
  have h2 := norm_sum_le_lem_132 (L z 0) (e (X z))
  rw [h1, norm_one] at h2
  have h3 : (C.P : ℝ) * (‖L z 0‖ * ‖e (X z)‖) ≤ C.P * (T₁ * (1 / A)) := by
    gcongr
  have h4 : (C.P : ℝ) * (T₁ * (1 / A)) < 1 := by
    have : (C.P : ℝ) * (T₁ * (1 / A)) = (C.P * T₁) / A := by ring
    rw [this, div_lt_one h_ne_zero_hyp_1368, hA]; linarith
  linarith

theorem cont_eq_lem_218 (h_eq_hyp_9156 : CoreArithmeticStruct482) (C : Pair N n) (δ : ℝ) (φ : Space2 N → ℝ)
    (hφ : IsMatrixLinearNeZeroPred2 φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → Space2 N) (c : ℂ → Fin n → Space2 C.R)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hc : ContinuousOn (fun p : ℂ × ℂ => c p.2) S)
    (hb : ∀ p ∈ S, C.LinearRecurrenceNs4 (Y p.1 p.2) (c p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => C.logDef_16 δ φ (Y p.1 p.2) (c p.2)) S := by
  have zmodDef_48 : Continuous (fun q : Space2 N × (Fin n → Space2 C.R) => C.mvpolyPolyCoeffDef q.1 q.2) := by
    refine continuous_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_zero]
      exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
    · show Continuous fun q : Space2 N × (Fin n → Space2 C.R) => schemes_curves_prop_lem_8 C.value q.1 (q.2 j)
      unfold schemes_curves_prop_lem_8
      refine continuous_pi fun l => continuous_finsetSum _ fun i _ => ?_
      have h := MvPolynomial.continuous_eval (C.value i l)
      fun_prop
  intro p hp
  obtain ⟨hy, hli⟩ := hb p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (Y p.1 p.2) (c p.2)) ≠ 0 := ((((h_eq_hyp_9156 C.P (n + 1)).1 _).2.1).2 hli).ne'
  have hn : matrixNormSumDef (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold Pair.logDef_16
  have h_cont_hyp_132 : ContinuousOn (fun q : ℂ × ℂ => C.mvpolyPolyCoeffDef (Y q.1 q.2) (c q.2)) S :=
    zmodDef_48.comp_continuousOn (f := fun q : ℂ × ℂ => (Y q.1 q.2, c q.2)) (hY.prodMk hc)
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (Y q.1 q.2) (c q.2))) S p :=
    ((PolynomialRingsNs150.cont_matrix_det_ne_zero_lem (N := C.P) (k := n + 1)).comp_continuousOn h_cont_hyp_132) p hp
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => matrixNormSumDef (Y q.1 q.2)) S p :=
    PolynomialRingsNs150.cont_eq_lem_56.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem cont_eq_lem_304 (prop_fld_480 : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (T : ℝ)
    (hφ : IsMatrixLinearNeZeroPred2 φ) (X : ℂ → Space2 N) c L (V : ℂ → Space2 N) (hX : C.IsMatrixLinearMemPred36 T X c L) (hV : IsAnalyticDerivNormLePred T V) :
    ContinuousOn (fun z => C.sum_eq_lem_32 δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, h_ne_zero_hyp_124, hH⟩, -⟩ := prop_fld_480 N n C δ φ hφ
  have h_mem_hyp_2430 : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12 := fun z hz => (hX.1 z (sphere_subset_closedBall hz)).1
  have h_card_eq_hyp_30 : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have h_cont_hyp_184 : ContinuousOn (fun z => H (X z)) (sphere 0 1) := h_ne_zero_hyp_124.comp h_card_eq_hyp_30 h_mem_hyp_2430
  have hq : ContinuousOn (fun z => convexMeasureDef_116 (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    PolynomialRingsNs150.matrix_eq_of_cont_lem_2.comp_continuousOn (f := fun z => (H (X z), V z)) (h_cont_hyp_184.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact (hH (X z) (h_mem_hyp_2430 z hz)).2 (V z)

theorem deriv_exists_lem_22 (prop_fld_480 : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (ρ T : ℝ)
    (hφ : IsMatrixLinearNeZeroPred2 φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → Space2 N) c L (V : ℂ → Space2 N) Y, C.IsMatrixLinearMemPred36 T X c L → IsAnalyticDerivNormLePred T V →
      C.ComplexAnalyticStruct8 ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.sum_eq_lem_32 δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.sum_eq_lem_32 δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, h_ne_zero_hyp_124, hH⟩, -⟩ := prop_fld_480 N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have h_le_hyp_5366 : 1 ≤ T₁ := le_max_right _ _
  have h_lt_hyp_1774 : 0 < T₁ := by linarith
  have h_le_hyp_3586 : T ≤ T₁ := le_max_left _ _
  obtain ⟨r₀, h_lt_hyp_2164, hr₀⟩ := norm_exists_lem_170 C.toPair T
  set c₀ : ℝ := min (r₀ / 2) T₁ with hc₀
  have h_lt_hyp_1602 : 0 < c₀ := lt_min (by positivity) h_lt_hyp_1774
  have h_le_hyp_8882 : c₀ ≤ T₁ := min_le_right _ _
  set K : Set (Space2 N) := {y | (∀ j, MvPolynomial.eval y (C.eqn j) = 0) ∧ c₀ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * T₁} with hK
  have h_subset_hyp_146 : K ⊆ C.matrix_linear_nonempty_lem_12 := fun y hy => ⟨fun h0 => by
      have := hy.2.1; rw [h0, norm_zero] at this; linarith, hy.1⟩
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h_step_hyp_32 : K = (⋂ j, {y : Space2 N | MvPolynomial.eval y (C.eqn j) = 0}) ∩
          ({y | c₀ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 2 * T₁}) := by
        ext y; simp [hK]
      rw [h_step_hyp_32]
      exact (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    · exact (Metric.isBounded_closedBall (x := (0 : Space2 N)) (r := 2 * T₁)).subset fun y hy => by
        simpa using hy.2.2
  set S := K ×ˢ closedBall (0 : Space2 N) (T₁ + 1) with hS
  have hSc : IsCompact S := hKc.prod (isCompact_closedBall _ _)
  have h_cont_hyp_150 : ContinuousOn (fun p : Space2 N × Space2 N => convexMeasureDef_116 (Matrix.of (H p.1)) p.2) S :=
    PolynomialRingsNs150.matrix_eq_of_cont_lem_2.comp_continuousOn (f := fun p : Space2 N × Space2 N => (H p.1, p.2))
      (((h_ne_zero_hyp_124.mono h_subset_hyp_146).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ₀, hδ₀, hU⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous h_cont_hyp_150) η hη
  set K1 : ℝ := T₁ * (1 + ρ + ρ ^ 2) with h_step_hyp_40772
  set K0 : ℝ := T₁ * (1 + ρ) with h_step_hyp_31412
  have hK1 : 0 < K1 := by positivity
  have hK0 : 0 < K0 := by positivity
  set m : ℝ := min δ₀ (min c₀ 1) with h_finrank_le_hyp_74
  have hm : 0 < m := lt_min hδ₀ (lt_min h_lt_hyp_1602 one_pos)
  have h_step_hyp_45270 : m ≤ δ₀ := min_le_left _ _
  have matrix_eq_lem_588 : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ / 2) (m / (2 * (K1 + 4 * K0))), lt_min (by positivity) (by positivity), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  set s₀ := min (ρ / 2) (m / (2 * (K1 + 4 * K0))) with hs₀
  have h_le_hyp_14894 : s₀ ≤ ρ / 2 := min_le_left _ _
  have h_step_hyp_5596 : s₀ * (2 * (K1 + 4 * K0)) ≤ m := by
    have := min_le_right (ρ / 2) (m / (2 * (K1 + 4 * K0)))
    rwa [le_div_iff₀ (by positivity)] at this
  have h_lt_hyp_1524 : 0 < s₀ := lt_min (by positivity) (by positivity)
  have ht' : ‖t‖ < s₀ := by simpa using ht
  have h_norm_lt_hyp_54 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have matrix_linear_eq_lem_13028 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨h_mem_hyp_928, W, R, hW, hR⟩ := hY
  have h_eq_hyp_8498 : ‖X z‖ ≤ T := hX.2.1.2.1 z matrix_linear_eq_lem_13028
  have h_norm_le_hyp_4 : ‖V z‖ ≤ T := hV.2.1 z matrix_linear_eq_lem_13028
  have h_step_hyp_59616 : ‖W z‖ ≤ T := hW.2.1 z matrix_linear_eq_lem_13028
  have h_mem_hyp_210 : X z ∈ C.matrix_linear_nonempty_lem_12 := (hX.1 z matrix_linear_eq_lem_13028).1
  have h_mem_hyp_3746 : Y t z ∈ C.matrix_linear_nonempty_lem_12 := (h_mem_hyp_928 t h_norm_lt_hyp_54 z matrix_linear_eq_lem_13028).2
  have h_norm_le_hyp_84 : 2 * c₀ ≤ ‖X z‖ := by
    have := hr₀ X c L hX z matrix_linear_eq_lem_13028
    have : 2 * c₀ ≤ r₀ := by rw [hc₀]; linarith [min_le_left (r₀ / 2) T₁]
    linarith
  have h_step_hyp_46626 : ∀ w ∈ ball (0 : ℂ) ρ, ‖Y w z - X z - w • V z‖ ≤ ‖w‖ ^ 2 * K0 := by
    intro w hw
    obtain ⟨h_weighted_homog_hyp_12, h_step_hyp_40744, -⟩ := hR w hw
    have h_norm_le_hyp_36 : ‖R w z‖ ≤ T := h_weighted_homog_hyp_12.2.1 z matrix_linear_eq_lem_13028
    have h_norm_lt_hyp_30 : ‖w‖ < ρ := by simpa using hw
    rw [h_step_hyp_40744 z matrix_linear_eq_lem_13028]
    have heq : X z + w • V z + w ^ 2 • W z + w ^ 3 • R w z - X z - w • V z = w ^ 2 • W z + w ^ 3 • R w z := by
      abel
    rw [heq]
    calc ‖w ^ 2 • W z + w ^ 3 • R w z‖ ≤ ‖w‖ ^ 2 * T + ‖w‖ ^ 3 * T := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_step_hyp_59616 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_norm_le_hyp_36 (by positivity)
      _ ≤ ‖w‖ ^ 2 * K0 := by
          rw [h_step_hyp_31412]
          have h0 : 0 ≤ ‖w‖ := norm_nonneg _
          have h3 : ‖w‖ ^ 3 * T ≤ ‖w‖ ^ 3 * T₁ := mul_le_mul_of_nonneg_left h_le_hyp_3586 (by positivity)
          have h4 : ‖w‖ ^ 3 * T₁ ≤ ‖w‖ ^ 2 * (ρ * T₁) := by
            calc ‖w‖ ^ 3 * T₁ = ‖w‖ ^ 2 * (‖w‖ * T₁) := by ring
              _ ≤ ‖w‖ ^ 2 * (ρ * T₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_norm_lt_hyp_30.le h_lt_hyp_1774.le) (by positivity)
          have h5 : ‖w‖ ^ 2 * T ≤ ‖w‖ ^ 2 * T₁ := mul_le_mul_of_nonneg_left h_le_hyp_3586 (by positivity)
          nlinarith [pow_nonneg h0 2]
  have core_arithmetic_eq_lem_3242 : ‖Y t z - X z‖ ≤ ‖t‖ * K1 := by
    have h1 := h_step_hyp_46626 t h_norm_lt_hyp_54
    have h2 : ‖t • V z‖ ≤ ‖t‖ * T₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h_norm_le_hyp_4.trans h_le_hyp_3586) (norm_nonneg _)
    have h3 : ‖Y t z - X z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * K0 := by
      have : Y t z - X z = (Y t z - X z - t • V z) + t • V z := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have h_norm_le_hyp_106 : ‖t‖ ≤ ρ := by linarith
    refine h3.trans ?_
    rw [h_step_hyp_40772, h_step_hyp_31412]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_norm_le_hyp_106 (by positivity : (0 : ℝ) ≤ ‖t‖ * T₁ * (1 + ρ))]
  have h_tot_deg_le_hyp_96 : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun w => Y w z) w := fun w hw =>
    ((h_mem_hyp_928 w hw z matrix_linear_eq_lem_13028).1.comp (f := fun w : ℂ => (w, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hderiv : deriv (fun w => Y w z - X z - w • V z) t = deriv (fun w => Y w z) t - V z := by
    have := (((h_tot_deg_le_hyp_96 t h_norm_lt_hyp_54).hasDerivAt.sub_const (X z)).sub ((hasDerivAt_id t).smul_const (V z)))
    rw [one_smul] at this
    exact this.deriv
  have has_deriv_eq_lem_62 : ‖deriv (fun w => Y w z) t - V z‖ ≤ s₀ * (4 * K0) := by
    rw [← hderiv]
    have hdiff : DifferentiableOn ℂ (fun w => Y w z - X z - w • V z) (ball 0 ρ) := fun w hw =>
      (((h_tot_deg_le_hyp_96 w hw).sub_const (X z)).sub (differentiableAt_id.smul_const (V z))).differentiableWithinAt
    have hsub : closedBall t s₀ ⊆ ball (0 : ℂ) ρ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w t
      linarith [norm_sub_norm_le w t]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h_lt_hyp_1524 (hdiff.diffContOnCl_ball hsub)
      (C := (2 * s₀) ^ 2 * K0) (fun w hw => by
        have hwb := hsub (sphere_subset_closedBall hw)
        refine (h_step_hyp_46626 w hwb).trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [mem_sphere, dist_eq_norm] at hw
        have : ‖w‖ ≤ 2 * s₀ := by linarith [norm_le_insert' w t, norm_sub_norm_le w t]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2)
    refine hc.trans (le_of_eq ?_)
    field_simp
    ring
  have h_le_hyp_5182 : s₀ * K1 ≤ m / 2 := by nlinarith
  have h_step_hyp_61978 : s₀ * (4 * K0) ≤ m / 2 := by nlinarith
  have h_norm_le_hyp_74 : ‖t‖ * K1 ≤ m / 2 := (mul_le_mul_of_nonneg_right ht'.le hK1.le).trans h_le_hyp_5182
  have h_mem_hyp_2744 : (Y t z, deriv (fun w => Y w z) t) ∈ S := by
    refine ⟨⟨h_mem_hyp_3746.2, ?_, ?_⟩, ?_⟩
    · have := norm_sub_norm_le (X z) (Y t z)
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_insert' (Y t z) (X z)
      linarith
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' (deriv (fun w => Y w z) t) (V z)
      linarith
  have h_mem_hyp_668 : (X z, V z) ∈ S := by
    refine ⟨⟨h_mem_hyp_210.2, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [mem_closedBall, dist_zero_right]; linarith
  have hdist : dist (Y t z, deriv (fun w => Y w z) t) (X z, V z) < δ₀ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hlt := hU _ h_mem_hyp_2744 _ h_mem_hyp_668 hdist
  rw [Real.dist_eq] at hlt
  rw [(hH (Y t z) h_mem_hyp_3746).2, (hH (X z) h_mem_hyp_210).2]
  linarith [le_abs_self (convexMeasureDef_116 (Matrix.of (H (Y t z))) (deriv (fun w => Y w z) t) - convexMeasureDef_116 (Matrix.of (H (X z))) (V z))]


end Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.ConvexMeasureNs1092.PolynomialRingsNs428
