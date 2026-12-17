import Proofs.Measure.MeasureIntegralMatrix

noncomputable section
open Metric Set Filter Topology
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.ComplexDerivNs12
open aux_sym_5167.AuxNs5459

private theorem sum_eq_lem_153 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι)
    (f : ι → E → ℝ) {y : E} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) (v : E) :
    aux_sym_3547 (fun z => ∑ i ∈ s, f i z) y v = ∑ i ∈ s, aux_sym_3547 (f i) y v := by
  have aux_sym_398 : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (f i) z := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(hf i hi).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) =ᶠ[𝓝 y] fun z => ∑ i ∈ s, fderiv ℝ (f i) z := by
    filter_upwards [aux_sym_398] with z hz
    exact fderiv_fun_sum hz
  have h2 : fderiv ℝ (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) y = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) y := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_sum fun i hi => ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  simp only [aux_sym_3547, h2, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

private def aux_sym_271 {n : ℕ} (j : Fin n) : AuxStruct22 n →L[ℂ] AuxStruct22 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj j

private theorem norm_eq_lem_134 {n : ℕ} (j : Fin n) (y : AuxStruct22 n) : aux_sym_1914 (aux_sym_271 j y) = ‖y j‖ ^ 2 := by
  simp [aux_sym_1914, aux_sym_271]

private theorem aux_lem_2878 (m : ℕ) : ContDiff ℝ ∞ (aux_sym_1914 : AuxStruct22 m → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem aux_sym_6697 {m : ℕ} (u : AuxStruct22 m) : 0 ≤ aux_sym_1914 u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem deriv_lem_4 {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => (R ^ 2 - s)⁻¹) ((R ^ 2 - t) ^ 2)⁻¹ t := by
  have h := ((hasDerivAt_id t).const_sub (R ^ 2)).inv (sub_ne_zero.2 (ne_of_gt ht))
  convert h using 1
  · ext s
    simp
  · simp

private theorem deriv_lem_9 {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => ((R ^ 2 - s) ^ 2)⁻¹) (2 * (R ^ 2 - t) / ((R ^ 2 - t) ^ 2) ^ 2) t := by
  have aux_sym_8036 : (R ^ 2 - t) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt ht))
  have h1 : HasDerivAt (fun s => R ^ 2 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (R ^ 2)
  have h3 := (h1.pow 2).inv aux_sym_8036
  convert h3 using 1
  norm_num

private theorem deriv_le_lem_3 {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (fun s => (R ^ 2 - s)⁻¹) t := by
  rw [(deriv_lem_4 ht).deriv]
  positivity

private theorem deriv_le_lem_5 {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (deriv fun s => (R ^ 2 - s)⁻¹) t := by
  have aux_sym_398 : deriv (fun s => (R ^ 2 - s)⁻¹) =ᶠ[𝓝 t] fun s => ((R ^ 2 - s) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (deriv_lem_4 hs).deriv
  rw [aux_sym_398.deriv_eq, (deriv_lem_9 ht).deriv]
  have : 0 < R ^ 2 - t := sub_pos.2 ht
  positivity

theorem dist_lem_8 (hL : matrixComplexAnalyticDef_2) {n : ℕ} {R : ℝ} (hR : 0 < R) :
    compactDef_5 (ball (0 : AuxStruct22 n) R) := by
  obtain ⟨-, hcomp, hchain, h_step_36865⟩ := hL
  set χ : ℝ → ℝ := fun s => (R ^ 2 - s)⁻¹ with hχ
  set f : Fin n → AuxStruct22 n → ℝ := fun j => aux_sym_1914 ∘ aux_sym_271 j with hf
  have h_step_5558 : ∀ j y, f j y = ‖y j‖ ^ 2 := fun j y => norm_eq_lem_134 j y
  have h_step_34808 : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    (aux_lem_2878 1).comp ((aux_sym_271 j).contDiff.restrict_scalars ℝ)
  have hlt : ∀ y ∈ ball (0 : AuxStruct22 n) R, ∀ j, f j y < R ^ 2 := by
    intro y hy j
    rw [h_step_5558]
    have h1 : ‖y j‖ < R := lt_of_le_of_lt (norm_le_pi_norm y j) (by simpa using hy)
    exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
  have h_step_19173 : ∀ t, t < R ^ 2 → ContDiffAt ℝ ∞ χ t := fun t ht =>
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (ne_of_gt ht))
  have h_step_12338 : ∀ y ∈ ball (0 : AuxStruct22 n) R, ∀ j, ContDiffAt ℝ ∞ (χ ∘ f j) y := fun y hy j =>
    (h_step_19173 _ (hlt y hy j)).comp y (h_step_34808 j).contDiffAt
  refine ⟨isOpen_ball, fun y => ∑ j, (χ ∘ f j) y, ?_, ?_, ?_⟩
  · intro y hy
    exact (ContDiffAt.sum fun j _ => h_step_12338 y hy j).contDiffWithinAt
  · intro y hy v
    rw [sum_eq_lem_153 Finset.univ (fun j => χ ∘ f j) (fun j _ => (h_step_12338 y hy j).of_le (by simp))]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hchain (AuxStruct22 n) χ (f j) y v ((h_step_34808 j).contDiffAt.of_le (by simp))
      ((h_step_19173 _ (hlt y hy j)).of_le (by simp))]
    have h_step_2902 : 0 ≤ aux_sym_3547 (f j) y v := by
      rw [hf, hcomp (AuxStruct22 n) (AuxStruct22 1) aux_sym_1914 (aux_sym_271 j) y v ((aux_lem_2878 1).contDiffAt.of_le (by simp))
        ((aux_sym_271 j).analyticAt y), (h_step_36865 1 _ _).1]
      exact aux_sym_6697 _
    have := deriv_le_lem_3 (hlt y hy j)
    have := deriv_le_lem_5 (hlt y hy j)
    positivity
  · intro a
    set A := max a 1 with hA
    set r := Real.sqrt (R ^ 2 - A⁻¹) with hr
    have h_step_51935 : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hrR : r < R := (Real.sqrt_lt' hR).2 (by have := inv_pos.2 h_step_51935; linarith)
    have hsub : {y ∈ ball (0 : AuxStruct22 n) R | ∑ j, (χ ∘ f j) y ≤ a} ⊆ closedBall 0 r := by
      rintro y ⟨hy, hya⟩
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      have hpos : ∀ k, 0 < R ^ 2 - f k y := fun k => sub_pos.2 (hlt y hy k)
      have hle : (χ ∘ f j) y ≤ A := by
        refine le_trans ?_ (le_trans hya (le_max_left _ _))
        exact Finset.single_le_sum (f := fun k => (χ ∘ f k) y)
          (fun k _ => inv_nonneg.2 (hpos k).le) (Finset.mem_univ j)
      have h2 : A⁻¹ ≤ R ^ 2 - f j y := by
        have := (inv_le_comm₀ (hpos j) h_step_51935).1 hle
        exact this
      rw [h_step_5558] at h2
      have h3 := Real.abs_le_sqrt (x := ‖y j‖) (y := R ^ 2 - A⁻¹) (by linarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at h3
    have hcont : ContinuousOn (fun y => ∑ j, (χ ∘ f j) y) (closedBall (0 : AuxStruct22 n) r) := by
      intro y hy
      have hy' : y ∈ ball (0 : AuxStruct22 n) R := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR)
      exact (ContDiffAt.sum fun j _ => h_step_12338 y hy' j).continuousAt.continuousWithinAt
    have hclosed := hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic (t := Iic a)
    refine (isCompact_closedBall (0 : AuxStruct22 n) r).of_isClosed_subset ?_ ?_
    · convert hclosed using 1
      ext y
      constructor
      · intro hy
        exact ⟨hsub hy, hy.2⟩
      · rintro ⟨hy, hya⟩
        exact ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR), hya⟩
    · exact hsub

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.ComplexDerivNs12
