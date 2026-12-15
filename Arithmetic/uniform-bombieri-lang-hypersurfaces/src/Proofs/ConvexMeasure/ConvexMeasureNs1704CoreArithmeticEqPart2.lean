import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs2006FinrankIntegralLe
import Proofs.ConvexMeasure.ConvexMeasureNs1064DerivLePart2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1704

open Arithmetic2.Hyperbolic

private lemma core_arithmetic_eq_lem_14452 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (t : ℝ) :
    derivDef_60 f y (t • v) = t ^ 2 * derivDef_60 f y v := by
  unfold derivDef_60
  have h1 : (I • (t • v)) = t • (I • v) := smul_comm I t v
  rw [h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma convex_measure_eq_lem_3382 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (α β γ : ℝ) (v : E) :
    derivDef_60 (fun x => α * f x + β * g x + γ) y v = α * derivDef_60 f y v + β * derivDef_60 g y v := by
  have hfe : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have IsSumExistsPred28 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun x => α * f x + β * g x + γ) =ᶠ[𝓝 y]
      fun x => α • fderiv ℝ f x + β • fderiv ℝ g x := by
    filter_upwards [hfe, IsSumExistsPred28] with x hx1 hx2
    rw [fderiv_add_const]
    exact ((hx1.hasFDerivAt.const_mul α).add (hx2.hasFDerivAt.const_mul β)).fderiv
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold derivDef_60
  have h2 : HasFDerivAt (fun x => α • fderiv ℝ f x + β • fderiv ℝ g x)
      (α • fderiv ℝ (fderiv ℝ f) y + β • fderiv ℝ (fderiv ℝ g) y) y :=
    (hf1.hasFDerivAt.const_smul α).add (hg1.hasFDerivAt.const_smul β)
  rw [heq.fderiv_eq, h2.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma convex_measure_le_of_norm_lem {n : ℕ} (y : Space2 n) (t R : ℝ) (hy : ‖y‖ ≤ R) :
    matrixNormSumDef (t • y) ≤ t ^ 2 * (n * R ^ 2) := by
  unfold matrixNormSumDef
  have h : ∀ i, ‖(t • y) i‖ ^ 2 ≤ t ^ 2 * R ^ 2 := by
    intro i
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm y i).trans hy) 2) (sq_nonneg t)
  calc ∑ i, ‖(t • y) i‖ ^ 2 ≤ ∑ _i : Fin n, t ^ 2 * R ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = t ^ 2 * (n * R ^ 2) := by simp; ring

private lemma cont_eq_lem_50 {n : ℕ} : ContDiff ℝ 2 (matrixNormSumDef : Space2 n → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem convex_measure_prop_lem_1300 (hL : IsMatrixExistsPred148) (hP : IsConvexMeasureIffPred16) {n : ℕ} {κ : ℝ} {C : NNReal}
    (hE : ∀ k : Space2 n → ℝ, IsConvexMeasureLePred104 (ball 0 4) k → (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 →
      mass_2 (ball 0 1) 1 k ≤ C)
    {W S : Space2 n → ℝ} {a : Space2 n} {s L : ℝ} (hs : 0 < s) (h_le_hyp_4022 : 0 ≤ L)
    (hW : IsConvexMeasureLePred104 (ball a (8 * s)) W)
    (hS : ∀ z ∈ ball a (8 * s), ContDiffAt ℝ ∞ S z ∧ ∀ u, derivDef_60 S z u ≤ L * matrixNormSumDef u)
    (h_step_hyp_20798 : ∀ z ∈ ball a (8 * s), W z ≤ S z) (ha : S a - W a + 64 * n * L * s ^ 2 ≤ κ) :
    ∫⁻ z in ball a (2 * s), ENNReal.ofReal (Real.exp (S z - W z)) ≤
      ENNReal.ofReal ((2 * s) ^ (2 * n)) * C := by
  set t : ℝ := 2 * s with h_step_hyp_29808
  have ht : 0 < t := by positivity
  set c : ℝ := 64 * n * L * s ^ 2 with h_step_hyp_13634
  set mvpolyPolyIdealDef_66 : Space2 n → Space2 n := fun ζ => a + t • ζ with h_step_hyp_8476
  have h_cont_hyp_38 : Continuous mvpolyPolyIdealDef_66 := continuous_const.add (continuous_const_smul t)
  have h_mem_hyp_2306 : ∀ ζ ∈ ball (0 : Space2 n) 4, mvpolyPolyIdealDef_66 ζ ∈ ball a (8 * s) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ ⊢
    rw [sub_zero] at hζ
    simp only [mvpolyPolyIdealDef_66, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have h_step_hyp_48336 : mvpolyPolyIdealDef_66 = fun ζ => a + (t : ℂ) • ζ := by
    funext ζ; simp [mvpolyPolyIdealDef_66, Complex.coe_smul]
  have h_step_hyp_42804 : ∀ ζ, HasFDerivAt (𝕜 := ℂ) mvpolyPolyIdealDef_66 ((t : ℂ) • ContinuousLinearMap.id ℂ (Space2 n)) ζ := by
    intro ζ
    rw [h_step_hyp_48336]
    exact ((hasFDerivAt_id ζ).const_smul (t : ℂ)).const_add a
  have h_step_hyp_22176 : ∀ ζ, AnalyticAt ℂ mvpolyPolyIdealDef_66 ζ := by
    intro ζ
    rw [h_step_hyp_48336]
    exact analyticAt_const.add
      (((t : ℂ) • ContinuousLinearMap.id ℂ (Space2 n)).analyticAt ζ)
  have h_deriv_hyp_8 : ∀ ζ v, fderiv ℂ mvpolyPolyIdealDef_66 ζ v = t • v := by
    intro ζ v
    rw [(h_step_hyp_42804 ζ).fderiv]
    simp [Complex.coe_smul]
  set W' : Space2 n → ℝ := fun ζ => W (mvpolyPolyIdealDef_66 ζ) with h_step_hyp_18400
  have hW' : IsConvexMeasureLePred104 (ball 0 4) W' := by
    obtain ⟨⟨h_step_hyp_21888, hbdd⟩, h_eq_hyp_8354⟩ := hW
    refine ⟨⟨h_step_hyp_21888.comp h_cont_hyp_38.continuousOn h_mem_hyp_2306, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨b, hb⟩ := hbdd (mvpolyPolyIdealDef_66 y) (h_mem_hyp_2306 y hy)
      exact ⟨b, (h_cont_hyp_38.tendsto y).eventually hb⟩
    · intro y v core_arithmetic_eq_lem_15176
      have key : ∀ ζ : ℂ, mvpolyPolyIdealDef_66 (y + ζ • v) = mvpolyPolyIdealDef_66 y + ζ • (t • v) := by
        intro ζ
        simp only [mvpolyPolyIdealDef_66, smul_add, add_assoc, smul_comm t ζ v]
      have := h_eq_hyp_8354 (mvpolyPolyIdealDef_66 y) (t • v) (fun ζ hζ => by rw [← key]; exact h_mem_hyp_2306 _ (core_arithmetic_eq_lem_15176 ζ hζ))
      simpa only [W', key] using this
  set G : Space2 n → ℝ := fun x => -1 * S x + L * matrixNormSumDef (x - a) + -c with h_step_hyp_34592
  have h_step_hyp_46518 : ContDiff ℝ 2 (fun x : Space2 n => matrixNormSumDef (x - a)) :=
    cont_eq_lem_50.comp (contDiff_id.sub contDiff_const)
  have val_fld_4718 : ∀ x ∈ ball a (8 * s), ContDiffAt ℝ 2 G x := by
    intro x hx
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    exact ((contDiffAt_const.mul hS2).add (contDiffAt_const.mul h_step_hyp_46518.contDiffAt)).add contDiffAt_const
  have h_step_hyp_57342 : ∀ x u, derivDef_60 (fun x : Space2 n => matrixNormSumDef (x - a)) x u = matrixNormSumDef u := by
    intro x u
    have hfd : HasFDerivAt (𝕜 := ℂ) (fun x : Space2 n => x - a) (ContinuousLinearMap.id ℂ (Space2 n)) x :=
      (hasFDerivAt_id x).sub_const a
    have han : AnalyticAt ℂ (fun x : Space2 n => x - a) x :=
      (ContinuousLinearMap.id ℂ (Space2 n)).analyticAt x |>.sub analyticAt_const
    have := hL.2.1 (Space2 n) (Space2 n) matrixNormSumDef (fun x : Space2 n => x - a) x u
      cont_eq_lem_50.contDiffAt han
    rw [hfd.fderiv] at this
    simp only [ContinuousLinearMap.id_apply] at this
    rw [show (fun x : Space2 n => matrixNormSumDef (x - a)) = matrixNormSumDef ∘ (fun x : Space2 n => x - a) from rfl, this]
    exact (hL.2.2.2 n (x - a) u).1
  have h_mem_hyp_3856 : ∀ x ∈ ball a (8 * s), ∀ u, derivDef_60 G x u = -1 * derivDef_60 S x u + L * matrixNormSumDef u := by
    intro x hx u
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    rw [h_step_hyp_34592, convex_measure_eq_lem_3382 hS2 h_step_hyp_46518.contDiffAt (-1) L (-c) u, h_step_hyp_57342]
  set Q : Space2 n → ℝ := fun ζ => G (mvpolyPolyIdealDef_66 ζ) with h_step_hyp_17932
  have hQ : ∀ z ∈ ball (0 : Space2 n) 4, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ derivDef_60 Q z v := by
    intro z hz
    have hx := h_mem_hyp_2306 z hz
    have h_step_hyp_46640 : ContDiff ℝ 2 mvpolyPolyIdealDef_66 := contDiff_const.add (contDiff_id.const_smul t)
    refine ⟨(val_fld_4718 _ hx).comp z h_step_hyp_46640.contDiffAt, fun v => ?_⟩
    · have := hL.2.1 (Space2 n) (Space2 n) G mvpolyPolyIdealDef_66 z v (val_fld_4718 _ hx) (h_step_hyp_22176 z)
      rw [show Q = G ∘ mvpolyPolyIdealDef_66 from rfl, this, h_deriv_hyp_8, core_arithmetic_eq_lem_14452, h_mem_hyp_3856 _ hx]
      have h1 := (hS _ hx).2 v
      have : 0 ≤ -1 * derivDef_60 S (mvpolyPolyIdealDef_66 z) v + L * matrixNormSumDef v := by linarith
      positivity
  have hk := ConvexMeasureNs1064.convex_measure_prop_lem_1328 hP isOpen_ball hW' hQ
  have h_mem_hyp_262 : ∀ ζ ∈ ball (0 : Space2 n) 4, L * matrixNormSumDef (mvpolyPolyIdealDef_66 ζ - a) ≤ c := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    have h1 := convex_measure_le_of_norm_lem ζ t 4 hζ.le
    simp only [mvpolyPolyIdealDef_66, add_sub_cancel_left]
    calc L * matrixNormSumDef (t • ζ) ≤ L * (t ^ 2 * (n * 4 ^ 2)) := mul_le_mul_of_nonneg_left h1 h_le_hyp_4022
      _ = c := by rw [h_step_hyp_13634, h_step_hyp_29808]; ring
  have h_step_hyp_9254 : ∀ ζ, (W' + Q) ζ = W (mvpolyPolyIdealDef_66 ζ) - S (mvpolyPolyIdealDef_66 ζ) + L * matrixNormSumDef (mvpolyPolyIdealDef_66 ζ - a) - c := by
    intro ζ; simp only [Pi.add_apply, W', Q, G]; ring
  have h_sum_hyp_258 := hE (W' + Q) hk (fun y hy => by
      rw [h_step_hyp_9254]; have := h_step_hyp_20798 _ (h_mem_hyp_2306 y hy); have := h_mem_hyp_262 y hy; linarith)
    (by
      rw [h_step_hyp_9254]
      have h0 : mvpolyPolyIdealDef_66 0 = a := by simp [mvpolyPolyIdealDef_66]
      rw [h0, sub_self]
      have : matrixNormSumDef (0 : Space2 n) = 0 := by simp [matrixNormSumDef]
      rw [this]; linarith)
  rw [ConvexMeasureNs2006.integral_eq_lem_146 _ a ht]
  refine mul_le_mul' le_rfl (le_trans ?_ h_sum_hyp_258)
  unfold mass_2
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Pi.one_apply, one_mul, h_step_hyp_9254]
  apply Real.exp_le_exp.2
  have := h_mem_hyp_262 ζ (ball_subset_ball (by norm_num) hζ)
  simp only [mvpolyPolyIdealDef_66] at this ⊢
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1704
