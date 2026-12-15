import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1650

open Hyperbolic (Space2 matrixNormSumDef)
open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

theorem norm_eq_lem_404 {n : ℕ} (z : Space2 (n + 1)) :
    matrixNormSumDef z = ‖z 0‖ ^ 2 + matrixNormSumDef (Fin.tail z : Space2 n) := by
  simp [matrixNormSumDef, Fin.sum_univ_succ, Fin.tail]

theorem cont_eq_lem_32 {n : ℕ} (a : Space2 (n + 1)) : Continuous (coeffAbsSumDef a) := by
  unfold coeffAbsSumDef; fun_prop

theorem convex_measure_eq_lem_852 {n : ℕ} (a z : Space2 (n + 1)) : AnalyticAt ℂ (coeffAbsSumDef a) z := by
  have hp : ∀ i : Fin (n + 1), AnalyticAt ℂ (fun w : Space2 (n + 1) => w i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hs : AnalyticAt ℂ (fun w : Space2 (n + 1) => ∑ i : Fin n, a i.succ * w i.succ) z := by
    have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) (Finset.univ : Finset (Fin n))
      (f := fun i (w : Space2 (n + 1)) => a i.succ * w i.succ)
      (fun i _ => analyticAt_const.mul (hp i.succ))
    convert this using 1
    ext w; simp
  exact (hp 0).sub (analyticAt_const.add hs)

theorem norm_le_lem_942 {n : ℕ} (a z : Space2 (n + 1)) :
    ‖coeffAbsSumDef a z‖ ^ 2 ≤ (1 + matrixNormSumDef a) * (1 + matrixNormSumDef z) := by
  rw [norm_eq_lem_404 a, norm_eq_lem_404 z]
  set p := ‖a 0‖
  set q := ‖z 0‖
  set S := ∑ i : Fin n, ‖a i.succ‖ * ‖z i.succ‖
  set A := matrixNormSumDef (Fin.tail a : Space2 n)
  set Z := matrixNormSumDef (Fin.tail z : Space2 n)
  have hA : A = ∑ i : Fin n, ‖a i.succ‖ ^ 2 := rfl
  have IsConvexMeasureExistsPred82 : Z = ∑ i : Fin n, ‖z i.succ‖ ^ 2 := rfl
  have hT : ‖coeffAbsSumDef a z‖ ≤ q + p + S := by
    unfold coeffAbsSumDef
    calc ‖z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)‖
        ≤ ‖z 0‖ + ‖a 0 + ∑ i : Fin n, a i.succ * z i.succ‖ := norm_sub_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ‖∑ i : Fin n, a i.succ * z i.succ‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ * z i.succ‖) := by
          gcongr; exact norm_sum_le _ _
      _ = q + p + S := by simp [S]; ring
  have hCS : S ^ 2 ≤ A * Z := by
    rw [hA, IsConvexMeasureExistsPred82]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h_ne_zero_hyp_1368 : 0 ≤ A := by rw [hA]; positivity
  have h_diff_hyp : 0 ≤ Z := by rw [IsConvexMeasureExistsPred82]; positivity
  have hS0 : 0 ≤ S := by positivity
  have hp0 : 0 ≤ p := norm_nonneg _
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := norm_nonneg _
  set coreArithmeticDef_2880 := Real.sqrt A
  set sZ := Real.sqrt Z
  have hsA : coreArithmeticDef_2880 ^ 2 = A := Real.sq_sqrt h_ne_zero_hyp_1368
  have h_ne_zero_hyp_1822 : sZ ^ 2 = Z := Real.sq_sqrt h_diff_hyp
  have h_le_hyp_1788 : 0 ≤ coreArithmeticDef_2880 := Real.sqrt_nonneg _
  have h_le_hyp_8784 : 0 ≤ sZ := Real.sqrt_nonneg _
  have hS : S ≤ coreArithmeticDef_2880 * sZ := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, hsA, h_ne_zero_hyp_1822]; exact hCS
  have h1 : ‖coeffAbsSumDef a z‖ ^ 2 ≤ (q + p + coreArithmeticDef_2880 * sZ) ^ 2 := by
    have := norm_nonneg (coeffAbsSumDef a z)
    gcongr
    linarith
  rw [← hsA, ← h_ne_zero_hyp_1822]
  nlinarith [sq_nonneg (1 - p * q), sq_nonneg (sZ - coreArithmeticDef_2880 * q), sq_nonneg (p * sZ - coreArithmeticDef_2880)]

theorem convex_measure_eq_zero_lem_1090 {n : ℕ} (a z : Space2 (n + 1)) : coeffAbsSumDef a z = 0 ↔ IsCoreArithmeticEqPred10 a (Fin.tail z) = z := by
  unfold coeffAbsSumDef IsCoreArithmeticEqPred10
  constructor
  · intro h
    rw [sub_eq_zero] at h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h, Fin.tail]
    · simp [Fin.tail]
  · intro h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero] at h0
    rw [← h0]
    simp [Fin.tail]

theorem diff_le_lem {n : ℕ} (a : Space2 (n + 1)) : Differentiable ℂ (IsCoreArithmeticEqPred10 a) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [IsCoreArithmeticEqPred10, Fin.cons_zero]; fun_prop
  · simp only [IsCoreArithmeticEqPred10, Fin.cons_succ]; fun_prop

theorem convex_measure_le_lem_3874 (c : ℂ) (ε : ℝ) :
    volume (ball c ε) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) := by
  rcases le_or_gt ε 0 with h | h
  · rw [ball_eq_empty.2 h, measure_empty]; exact zero_le
  · apply le_of_eq
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow h.le,
      mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem integral_le_lem_36 {n : ℕ} (a : Space2 (n + 1)) (G : Space2 n → ℝ≥0∞) (ε : ℝ) :
    ∫⁻ z in {z | ‖coeffAbsSumDef a z‖ < ε}, G (Fin.tail z) ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η := by
  set c : Space2 n → ℂ := fun η => a 0 + ∑ i : Fin n, a i.succ * η i with hc
  have hmeas : MeasurableSet {z : Space2 (n + 1) | ‖coeffAbsSumDef a z‖ < ε} :=
    (isOpen_lt (cont_eq_lem_32 a).norm continuous_const).measurableSet
  rw [← lintegral_indicator hmeas]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
  let f : ℂ × Space2 n → ℝ≥0∞ := fun p => (ball (c p.2) ε).indicator (fun _ => G p.2) p.1
  have hf : (fun z => {z | ‖coeffAbsSumDef a z‖ < ε}.indicator (fun z => G (Fin.tail z)) z) =
      fun z => f (e z) := by
    funext z
    have he : e z = (z 0, Fin.tail z) := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [he]
    simp only [f, Set.indicator, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, coeffAbsSumDef, hc, Fin.tail]
    split_ifs <;> rfl
  rw [hf, hmp.lintegral_comp_emb e.measurableEmbedding f, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  have core_arithmetic_prop_lem_2620 : ∀ η : Space2 n,
      ∫⁻ w : ℂ, f (η, w).swap ≤ G η * ENNReal.ofReal (Real.pi * ε ^ 2) := by
    intro η
    simp only [f, Prod.swap]
    rw [lintegral_indicator_const measurableSet_ball]
    gcongr
    exact convex_measure_le_lem_3874 _ _
  refine (lintegral_mono core_arithmetic_prop_lem_2620).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end ConvexMeasureNs1650

theorem ConvexMeasureNs1650 : IsLogExistsPred52 := by
  intro n a
  exact ⟨fun z => ⟨ConvexMeasureNs1650.convex_measure_eq_lem_852 a z, ConvexMeasureNs1650.norm_le_lem_942 a z,
    ConvexMeasureNs1650.convex_measure_eq_zero_lem_1090 a z, ConvexMeasureNs1650.norm_eq_lem_404 z⟩, ConvexMeasureNs1650.diff_le_lem a,
    fun G ε => ConvexMeasureNs1650.integral_le_lem_36 a G ε⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs144
