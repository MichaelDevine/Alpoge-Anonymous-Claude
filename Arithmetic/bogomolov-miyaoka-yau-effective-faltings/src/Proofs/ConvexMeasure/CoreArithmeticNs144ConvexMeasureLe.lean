import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

theorem convex_measure_le_lem_1912 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ Hyperbolic.matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem matrix_linear_eq_lem_2416 : IsSchemeEqPred8 := by
  classical
  intro matrix_linear_eq_lem_7804 primePrimeDef_28 val_fld_5296 density core_arithmetic_le_lem_5394 val_fld_6524 h_step_hyp_18256
  obtain ⟨c0, hc0⟩ := h_step_hyp_18256
  intro n
  refine ⟨c0, ?_⟩
  intro X _ U a ι _ g c m hU hΔ hg hc hm f hf
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨C, h_step_hyp_58940, hp, hbase, h_step_hyp_59684, h_sum_hyp_258⟩ := core_arithmetic_le_lem_5394 (n + 1) X U hU
  have mvpoly_poly_eventually_lem_40 := matrix_linear_eq_lem_7804.germ (n + 1) U.Ω C h_step_hyp_58940
  have hdom : ∀ x : U.Ω, x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := by
    intro x
    show C.p x ∈ C.base
    rw [hbase, hp]
    exact hU.2.1 x x.2
  have hcont : ∀ h : U.Ω → ℂ, C.ComplexAnalyticNs154 h → Continuous h := by
    intro h hh
    have h1 := (mvpoly_poly_eventually_lem_40.smooth ℂ h (mvpoly_poly_eventually_lem_40.artin_galois_prop_lem_1672 h hh).1).1
    have h2 : C.matrix_linear_prop_of_mvpoly_poly_lem_2 = Set.univ := Set.eq_univ_of_forall hdom
    rw [h2] at h1
    exact continuousOn_univ.1 h1
  have polynomial_rings_eq_lem_1442 : ∀ x : X, 0 ≤ cont_measurable_norm_eq_lem g x := fun x => convex_measure_le_lem_1912 _
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let φ : ℕ → U.Ω → ℝ := fun k x =>
    c * Real.log (((k : ℝ) + 1)⁻¹ + cont_measurable_norm_eq_lem g (x : X)) + ((m : ℝ) - 1) * C.α x
  set M : NNReal := ((U.slice a).mass_2 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).convexMeasureDef_24 g c m x).toNNReal
    with hM
  have h_step_hyp_57654 : ∀ k, C.AnalyticLogStruct (φ k) := by
    intro k
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have main : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∃ ψ : Hyperbolic.Space2 (n + 1) → ℝ,
        (φ k ∘ C.sec x =ᶠ[nhds (C.p x)] ψ) ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (C.p x) ∧ ∀ v, 0 ≤ Hyperbolic.derivDef_60 ψ (C.p x) v := by
      intro x hx
      let G : Hyperbolic.Space2 (n + 1) → ι → ℂ := fun z i => g i (C.sec x z : X)
      have hG : ∀ i, AnalyticAt ℂ (fun z => G z i) (C.p x) := fun i =>
        (mvpoly_poly_eventually_lem_40.artin_galois_prop_lem_1672 (fun y : U.Ω => g i y) ((h_step_hyp_59684 (g i)).1 (hg i))).2.1 x hx
      have L1 := (val_fld_5296 (n + 1) (C.p x) _ hδ).1 ι G hG
      have L2 := (val_fld_5296 (n + 1) (C.p x) 1 one_pos).1 (Fin (n + 1)) (fun z => z)
        (fun i =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt _)
      refine ⟨fun z => c * Real.log (((k : ℝ) + 1)⁻¹ + Hyperbolic.matrixNormSumDef (G z)) +
          ((m : ℝ) - 1) * Real.log (1 + Hyperbolic.matrixNormSumDef (fun i => z i)), ?_, ?_, ?_⟩
      · filter_upwards [mvpoly_poly_eventually_lem_40.prop_fld_126 x hx] with ξ hξ
        simp only [Function.comp_apply, φ, CoreArithmeticNs1474.α, hξ.2.1]
        try rfl
      · exact (contDiffAt_const.mul L1.1).add (contDiffAt_const.mul L2.1)
      · intro v
        have h1 : ContDiffAt ℝ 2
            (fun z => Real.log (((k : ℝ) + 1)⁻¹ + Hyperbolic.matrixNormSumDef (G z))) (C.p x) :=
          L1.1.of_le (by simp)
        have h2 : ContDiffAt ℝ 2 (fun z : Hyperbolic.Space2 (n + 1) =>
            Real.log (1 + Hyperbolic.matrixNormSumDef (fun i => z i))) (C.p x) :=
          L2.1.of_le (by simp)
        have e1 := (matrix_linear_eq_lem_7804.second.prop_fld_200 (n + 1) _ _ c (C.p x) v h1 h1).2.2.1
        have e2 := (matrix_linear_eq_lem_7804.second.prop_fld_200 (n + 1) _ _ ((m : ℝ) - 1) (C.p x) v h2 h2).2.2.1
        have matrix_linear_eq_lem_9940 := (matrix_linear_eq_lem_7804.second.prop_fld_200 (n + 1) _ _ 0 (C.p x) v
          ((contDiffAt_const (c := c)).mul h1)
          ((contDiffAt_const (c := (m : ℝ) - 1)).mul h2)).1
        beta_reduce at e1 e2 matrix_linear_eq_lem_9940
        rw [matrix_linear_eq_lem_9940, e1, e2]
        exact add_nonneg (mul_nonneg hc (L1.2 v)) (mul_nonneg hm1 (L2.2 v))
    refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
    · obtain ⟨ψ, he, hψ, -⟩ := main x hx
      exact hψ.congr_of_eventuallyEq he
    · obtain ⟨ψ, he, -, hl⟩ := main x hx
      show 0 ≤ Hyperbolic.derivDef_60 (φ k ∘ C.sec x) (C.p x) v
      rw [(matrix_linear_eq_lem_7804.second.prop_fld_138 (n + 1) _ _ (C.p x) v).2 he]
      exact hl v
  have hanti : Antitone φ := by
    intro k l artin_galois_exists_lem_838 x
    simp only [φ]
    have := polynomial_rings_eq_lem_1442 (x : X)
    gcongr
  have h_coeff_eq_hyp_48 : C.IsDiffOnDiffEqPred2 a fun x => f x := (val_fld_6524 n X U C a hp).1 f hf.1
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ k, C.sumIntegralDef_6 a (wt (fun x => f x) (φ k + C.α)) ≤ M := by
    intro k
    refine le_trans ((val_fld_6524 n X U C a hp).2 _ (fun x => ‖f x‖ₑ ^ 2 * (U.slice a).convexMeasureDef_24 g c m x)
      fun x => ?_) (le_of_eq (ENNReal.coe_toNNReal (ne_of_lt hf.2.2)).symm)
    have ht : (0 : ℝ) < 1 + Hyperbolic.matrixNormSumDef (C.p x) := by
      have := convex_measure_le_lem_1912 (C.p x); linarith
    have hd := density (f x) (cont_measurable_norm_eq_lem g (x : X)) c (1 + Hyperbolic.matrixNormSumDef (C.p x)) m (polynomial_rings_eq_lem_1442 x) hc ht
    calc wt (fun y : U.Ω => f y) (φ k + C.α) x
        = ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + cont_measurable_norm_eq_lem g (x : X)) +
            m * Real.log (1 + Hyperbolic.matrixNormSumDef (C.p x))))) := by
          simp only [wt, φ, Pi.add_apply, CoreArithmeticNs1474.α]
          congr 3
          ring_nf
      _ ≤ _ := le_iSup (fun k : ℕ => ENNReal.ofReal (‖f x‖ ^ 2 *
            Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + cont_measurable_norm_eq_lem g (x : X)) +
              m * Real.log (1 + Hyperbolic.matrixNormSumDef (C.p x)))))) k
      _ = _ := hd
      _ ≤ _ := by
          simp only [MatrixLinearNs626.convexMeasureDef_24, MatrixLinearNs626.slice]
          rw [← hp x]
          have h1 := (primePrimeDef_28 n a).1 (C.p x)
          have h2 := convex_measure_le_lem_1912 (Fin.tail (C.p x) : Hyperbolic.Space2 n)
          have h3 : Hyperbolic.matrixNormSumDef (Fin.tail (C.p x) : Hyperbolic.Space2 n) ≤
              Hyperbolic.matrixNormSumDef (C.p x) := by
            rw [h1.2.2.2]; nlinarith [norm_nonneg (C.p x 0)]
          gcongr
  obtain ⟨F', h_step_hyp_51032, h_step_hyp_30432, h_step_hyp_6122⟩ :=
    hc0 n U.Ω C a U.Δ φ (fun x => f x) M h_step_hyp_58940 hbase h_step_hyp_57654 hanti h_coeff_eq_hyp_48 polynomial_rings_eq_of_mvpoly_poly_lem_560
  let F : X → ℂ := fun x => if h : x ∈ U.Ω then F' ⟨x, h⟩ else 0
  have h_ne_zero_hyp_1302 : (fun x : U.Ω => F x) = F' := by
    funext x
    simp [F, x.2]
  have h_cont_hyp_196 := hcont F' h_step_hyp_51032
  have matrix_linear_mem_lem_2216 : ∀ i, Continuous fun x : U.Ω => g i x := fun i => hcont _ ((h_step_hyp_59684 (g i)).1 (hg i))
  have hqc : Continuous fun x : U.Ω => cont_measurable_norm_eq_lem g (x : X) := by
    simp only [cont_measurable_norm_eq_lem, Hyperbolic.matrixNormSumDef]
    exact continuous_finsetSum _ fun i _ => ((matrix_linear_mem_lem_2216 i).norm.pow 2)
  have hpc : Continuous fun x : U.Ω => U.p x := by
    have : (fun x : U.Ω => U.p x) = C.p := funext fun x => (hp x).symm
    rw [this]
    exact h_step_hyp_58940.cont
  have key : ∀ x : U.Ω, ⨆ k, wt F' (φ k + 2 • C.α) x = ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (m + 1) x := by
    intro x
    have ht : (0 : ℝ) < 1 + Hyperbolic.matrixNormSumDef (C.p x) := by
      have := convex_measure_le_lem_1912 (C.p x); linarith
    have hd := density (F' x) (cont_measurable_norm_eq_lem g (x : X)) c (1 + Hyperbolic.matrixNormSumDef (C.p x)) (m + 1) (polynomial_rings_eq_lem_1442 x) hc ht
    have h_has_sum_hyp_2 : F x = F' x := congrFun h_ne_zero_hyp_1302 x
    rw [h_has_sum_hyp_2]
    simp only [MatrixLinearNs626.convexMeasureDef_24]
    rw [← hp x, ← hd]
    have matrix_linear_eq_lem_5150 : ∀ k : ℕ, (φ k + 2 • C.α) x = c * Real.log (((k : ℝ) + 1)⁻¹ + cont_measurable_norm_eq_lem g (x : X)) +
        ((m + 1 : ℕ) : ℝ) * Real.log (1 + Hyperbolic.matrixNormSumDef (C.p x)) := by
      intro k
      simp only [φ, Pi.add_apply, Pi.smul_apply]
      simp only [CoreArithmeticNs1474.α, nsmul_eq_mul]
      push_cast
      ring
    simp only [wt, matrix_linear_eq_lem_5150]
  have hmeas : Measurable fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (m + 1) x := by
    rw [show (fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (m + 1) x) =
      fun x : U.Ω => ‖F' x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (m + 1) x from
        funext fun x => by rw [← congrFun h_ne_zero_hyp_1302 x]]
    simp only [MatrixLinearNs626.convexMeasureDef_24]
    have h1 : Measurable fun x : U.Ω => ENNReal.ofReal (cont_measurable_norm_eq_lem g (x : X)) ^ (-c) :=
      (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp hqc)).measurable
    have h2 : Measurable fun x : U.Ω =>
        ENNReal.ofReal ((1 + Hyperbolic.matrixNormSumDef (U.p x)) ^ (m + 1))⁻¹ := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.inv
      apply Continuous.measurable
      simp only [Hyperbolic.matrixNormSumDef]
      fun_prop
    exact (h_cont_hyp_196.measurable.enorm.pow_const 2).mul (h1.mul h2)
  have hbound : U.mass_2 (fun x => ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (m + 1) x) ≤
      c0 * ENNReal.ofReal (1 + Hyperbolic.matrixNormSumDef a) *
        (U.slice a).mass_2 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).convexMeasureDef_24 g c m x := by
    rw [h_sum_hyp_258 _ hmeas, ← ENNReal.coe_toNNReal (ne_of_lt hf.2.2), ← hM]
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (m + 1) x ∂C.μ
        = ∫⁻ x, ⨆ k, wt F' (φ k + 2 • C.α) x ∂C.μ :=
          MeasureTheory.lintegral_congr fun x => (key x).symm
      _ ≤ _ := h_step_hyp_6122
  refine ⟨F, ⟨(h_step_hyp_59684 F).2 (by rw [h_ne_zero_hyp_1302]; exact h_step_hyp_51032), fun x hx => by simp [F, hx],
    lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf.2.2)⟩,
    fun x hx => ?_, hbound⟩
  obtain ⟨h_mem_hyp_2324, hx0⟩ := hx
  have := h_step_hyp_30432 ⟨x, h_mem_hyp_2324⟩ (hdom _) (by
    rw [hp]
    simp only [coeffAbsSumDef]
    exact sub_eq_zero.mpr hx0)
  simp [F, h_mem_hyp_2324]
  exact this

end Arithmetic2.MilnorWood.CoreArithmeticNs144
