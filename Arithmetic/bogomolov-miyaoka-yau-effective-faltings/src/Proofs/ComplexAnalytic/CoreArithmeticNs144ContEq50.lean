import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ComplexAnalyticNs138

open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 IsCompactAbsExistsPred)
open Filter Topology Metric
open scoped ContDiff

theorem cont_eq_lem_50 {ι : Type} [Fintype ι] {r : ℕ∞ω} : ContDiff ℝ r (matrixNormSumDef : (ι → ℂ) → ℝ) := by
  show ContDiff ℝ r (fun v : ι → ℂ => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem polynomial_rings_le_lem_1180 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem matrix_linear_eq_lem_13148 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    derivDef_60 (f + g) y v = derivDef_60 f y v + derivDef_60 g y v := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z matrix_linear_eq_lem_13028 hz2
    exact fderiv_add (matrix_linear_eq_lem_13028.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq]; exact fderiv_add hf1 hg1
  unfold derivDef_60
  rw [h2]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

theorem deriv_eq_lem_612 (hL : IsMatrixExistsPred148) {m j : ℕ} {H : Space2 m → Space2 j} {q : Space2 m}
    (hH : AnalyticAt ℂ H q)
    (v : Space2 m) : derivDef_60 (matrixNormSumDef ∘ H) q v = matrixNormSumDef (fderiv ℂ H q v) := by
  rw [hL.2.1 (Space2 m) (Space2 j) matrixNormSumDef H q v cont_eq_lem_50.contDiffAt hH]
  exact (hL.2.2.2 j (H q) (fderiv ℂ H q v)).1

theorem deriv_ne_zero_lem_12 {y : ℝ} (hy : y < 1) :
    deriv (fun x : ℝ => (1 - x)⁻¹) y = ((1 - y) ^ 2)⁻¹ := by
  have coeff_ne_zero_of_val_lem : (1 : ℝ) - y ≠ 0 := by linarith
  have h := ((hasDerivAt_id y).const_sub 1).inv coeff_ne_zero_of_val_lem
  rw [show (fun x : ℝ => (1 - x)⁻¹) = (fun x => 1 - id x)⁻¹ from rfl, h.deriv]
  simp

theorem deriv_le_lem_30 {y : ℝ} (hy : y < 1) :
    0 ≤ deriv (deriv fun x : ℝ => (1 - x)⁻¹) y := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : deriv (fun x : ℝ => (1 - x)⁻¹) =ᶠ[𝓝 y] fun x => ((1 - x) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds hy] with x hx using deriv_ne_zero_lem_12 hx
  have coeff_ne_zero_of_val_lem : ((1 : ℝ) - y) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have h := (((hasDerivAt_id y).const_sub 1).pow 2).inv coeff_ne_zero_of_val_lem
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq, show (fun x : ℝ => ((1 - x) ^ 2)⁻¹) = ((fun x => 1 - id x) ^ 2)⁻¹ from rfl,
    h.deriv]
  have hpos : 0 < 1 - y := by linarith
  simp only [id]
  apply div_nonneg _ (by positivity)
  norm_num
  nlinarith [hpos]

theorem abs_ne_zero_of_cont_lem (hL : IsMatrixExistsPred148) {m k : ℕ} {g : Space2 m → ℂ}
    {F : Space2 m → Space2 k}
    (hg : Continuous g) (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q)
    (h_mem_hyp_3406 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q) :
    IsCompactAbsExistsPred {q | g q ≠ 0 ∧ matrixNormSumDef (F q) < 1} := by
  set Ω := {q | g q ≠ 0 ∧ matrixNormSumDef (F q) < 1} with h_step_hyp_61992
  set G : Space2 m → Space2 (m + 1) := fun q => Fin.cons (g q)⁻¹ q with hG
  set χ : ℝ → ℝ := fun x => (1 - x)⁻¹ with hχ
  have h_mem_hyp_440 : ∀ q, g q ≠ 0 → AnalyticAt ℂ G q := by
    intro q hq
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact (hgA q hq).inv hq
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
  have h_step_hyp_18932 : ∀ x : ℝ, x < 1 → ContDiffAt ℝ ∞ χ x := fun x hx =>
    (contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith)
  have h_ne_zero_hyp_784 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (matrixNormSumDef ∘ G) q := fun q hq =>
    cont_eq_lem_50.contDiffAt.comp q (((h_mem_hyp_440 q hq).contDiffAt).restrict_scalars ℝ)
  have h_ne_zero_hyp_980 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (matrixNormSumDef ∘ F) q := fun q hq =>
    cont_eq_lem_50.contDiffAt.comp q (((h_mem_hyp_3406 q hq).contDiffAt).restrict_scalars ℝ)
  have hρ : ∀ q ∈ Ω, ContDiffAt ℝ ∞ (matrixNormSumDef ∘ G + χ ∘ (matrixNormSumDef ∘ F)) q := fun q hq =>
    (h_ne_zero_hyp_784 q hq.1).add ((h_step_hyp_18932 _ hq.2).comp q (h_ne_zero_hyp_980 q hq.1))
  have h_step_hyp_32214 : ∀ x : ℝ, x < 1 → 0 < χ x := fun x hx => inv_pos.mpr (by linarith)
  have h_step_hyp_50088 : ∀ q, matrixNormSumDef (G q) = ‖(g q)⁻¹‖ ^ 2 + matrixNormSumDef q := fun q => by
    simp only [hG, matrixNormSumDef, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hFc : ∀ q, g q ≠ 0 → ContinuousAt (fun z => matrixNormSumDef (F z)) q := fun q hq =>
    (cont_eq_lem_50 (r := 0)).continuous.continuousAt.comp (h_mem_hyp_3406 q hq).continuousAt
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have h1 : ∀ᶠ z in 𝓝 q, g z ≠ 0 := hg.continuousAt.eventually_ne hq.1
    have h2 : ∀ᶠ z in 𝓝 q, matrixNormSumDef (F z) < 1 := (hFc q hq.1).eventually_lt continuousAt_const hq.2
    filter_upwards [h1, h2] with z matrix_linear_eq_lem_13028 hz2
    exact ⟨matrix_linear_eq_lem_13028, hz2⟩
  refine ⟨hopen, matrixNormSumDef ∘ G + χ ∘ (matrixNormSumDef ∘ F), fun q hq => (hρ q hq).contDiffWithinAt, ?_, ?_⟩
  · intro q hq v
    have h_le_hyp_192 : (2 : ℕ∞ω) ≤ ∞ := by
      simp
    have norm_le_lem_26 : ContDiffAt ℝ 2 (χ ∘ (matrixNormSumDef ∘ F)) q :=
      ((h_step_hyp_18932 _ hq.2).comp q (h_ne_zero_hyp_980 q hq.1)).of_le h_le_hyp_192
    rw [matrix_linear_eq_lem_13148 ((h_ne_zero_hyp_784 q hq.1).of_le h_le_hyp_192) norm_le_lem_26,
      deriv_eq_lem_612 hL (h_mem_hyp_440 q hq.1),
      hL.2.2.1 (Space2 m) χ (matrixNormSumDef ∘ F) q v ((h_ne_zero_hyp_980 q hq.1).of_le h_le_hyp_192)
        ((h_step_hyp_18932 _ hq.2).of_le h_le_hyp_192),
      deriv_eq_lem_612 hL (h_mem_hyp_3406 q hq.1)]
    have core_arithmetic_eq_lem_3242 : 0 ≤ deriv χ ((matrixNormSumDef ∘ F) q) := by
      rw [Function.comp_apply, hχ, deriv_ne_zero_lem_12 hq.2]; positivity
    have has_deriv_eq_lem_62 := deriv_le_lem_30 hq.2
    have := polynomial_rings_le_lem_1180 (fderiv ℂ G q v)
    have := polynomial_rings_le_lem_1180 (fderiv ℂ F q v)
    have : 0 ≤ deriv χ ((matrixNormSumDef ∘ F) q) * matrixNormSumDef (fderiv ℂ F q v) := mul_nonneg core_arithmetic_eq_lem_3242 (polynomial_rings_le_lem_1180 _)
    have h_deriv_le_hyp_2 : 0 ≤ deriv (deriv χ) ((matrixNormSumDef ∘ F) q) := by
      rw [Function.comp_apply, hχ]; exact has_deriv_eq_lem_62
    exact add_nonneg (polynomial_rings_le_lem_1180 _)
      (add_nonneg (mul_nonneg core_arithmetic_eq_lem_3242 (polynomial_rings_le_lem_1180 _)) (mul_nonneg h_deriv_le_hyp_2 (sq_nonneg _)))
  · intro c
    have h_eq_hyp_6070 : ∀ y ∈ Ω, (matrixNormSumDef ∘ G + χ ∘ (matrixNormSumDef ∘ F)) y ≤ c →
        matrixNormSumDef y ≤ c ∧ 1 ≤ c * ‖g y‖ ^ 2 ∧ c * matrixNormSumDef (F y) ≤ c - 1 := by
      intro y hy h_mem_hyp_240
      simp only [Pi.add_apply, Function.comp_apply, h_step_hyp_50088] at h_mem_hyp_240
      have hx0 := polynomial_rings_le_lem_1180 (F y)
      have h1x : 0 < 1 - matrixNormSumDef (F y) := by linarith [hy.2]
      have h_step_hyp_14052 : χ (matrixNormSumDef (F y)) * (1 - matrixNormSumDef (F y)) = 1 := by
        simp only [hχ]; exact inv_mul_cancel₀ h1x.ne'
      have h_le_hyp_8654 := h_step_hyp_32214 _ hy.2
      have h_lt_hyp_1018 : 0 < ‖g y‖ ^ 2 := by have := norm_pos_iff.mpr hy.1; positivity
      have h_le_hyp_8646 : ‖(g y)⁻¹‖ ^ 2 * ‖g y‖ ^ 2 = 1 := by
        rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ h_lt_hyp_1018.ne'
      have h_norm_le_hyp_164 : 0 ≤ ‖(g y)⁻¹‖ ^ 2 := by positivity
      have hy0 := polynomial_rings_le_lem_1180 y
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    by_cases hc : c < 1
    · convert isCompact_empty
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      by_contra hle
      push Not at hle
      obtain ⟨h1, h2, h3⟩ := h_eq_hyp_6070 y hy hle
      nlinarith [polynomial_rings_le_lem_1180 (F y), polynomial_rings_le_lem_1180 y, sq_nonneg ‖g y‖]
    push Not at hc
    set K0 := {q : Space2 m | matrixNormSumDef q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with h_step_hyp_60462
    have hK0 : IsClosed K0 :=
      (isClosed_le (cont_eq_lem_50 (r := 0)).continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
    have h_ne_zero_hyp_502 : ∀ q ∈ K0, g q ≠ 0 := fun q hq h => by
      have := hq.2
      rw [h, norm_zero] at this
      norm_num at this
    set K := K0 ∩ (fun z => matrixNormSumDef (F z)) ⁻¹' {x | c * x ≤ c - 1} with h_step_hyp_26958
    have hK : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed
      (fun q hq => (hFc q (h_ne_zero_hyp_502 q hq)).continuousWithinAt) hK0
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    have h_subset_hyp_24 : K ⊆ Ω := fun q hq => ⟨h_ne_zero_hyp_502 q hq.1, by
      have h := hq.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h
      nlinarith⟩
    have hS : {y ∈ Ω | (matrixNormSumDef ∘ G + χ ∘ (matrixNormSumDef ∘ F)) y ≤ c} =
        K ∩ (matrixNormSumDef ∘ G + χ ∘ (matrixNormSumDef ∘ F)) ⁻¹' Set.Iic c := by
      ext y
      constructor
      · rintro ⟨hy, h_mem_hyp_240⟩
        obtain ⟨h1, h2, h3⟩ := h_eq_hyp_6070 y hy h_mem_hyp_240
        exact ⟨⟨⟨h1, h2⟩, h3⟩, h_mem_hyp_240⟩
      · rintro ⟨hy, h_mem_hyp_240⟩
        exact ⟨h_subset_hyp_24 hy, h_mem_hyp_240⟩
    rw [hS]
    have polynomial_rings_eq_lem_148 : IsClosed (K ∩ (matrixNormSumDef ∘ G + χ ∘ (matrixNormSumDef ∘ F)) ⁻¹' Set.Iic c) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun q hq => (hρ q (h_subset_hyp_24 hq)).continuousAt.continuousWithinAt) hK isClosed_Iic
    refine (isCompact_closedBall (0 : Space2 m) (c + 1)).of_isClosed_subset polynomial_rings_eq_lem_148 fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1.1.1
    have hi : ‖y i‖ ^ 2 ≤ matrixNormSumDef y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]


theorem norm_le_lem_182 {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem norm_eq_lem_278 {m : ℕ} (a : ℂ) (q : Space2 m) :
    matrixNormSumDef (Fin.cons a q : Space2 (m + 1)) = ‖a‖ ^ 2 + matrixNormSumDef q := by
  simp only [matrixNormSumDef, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def B {m : ℕ} (g : Space2 m → ℂ) (k : ℕ) : Set (Space2 m) :=
  {q | g q ≠ 0 ∧ matrixNormSumDef q + ‖(g q)⁻¹‖ ^ 2 < k + 1}

theorem complex_analytic_prop_of_cont_lem_4 (hL : Hyperbolic.IsMatrixExistsPred148) {m : ℕ} {g : Space2 m → ℂ} (hg : Continuous g)
    (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q) (k : ℕ) : IsCompactAbsExistsPred (B g k) := by
  set c : ℂ := Complex.ofReal (Real.sqrt ((k : ℝ) + 1))⁻¹ with hc
  set F : Space2 m → Space2 (m + 1) := fun q => c • (Fin.cons (g q)⁻¹ q : Space2 (m + 1)) with hF
  have h_mem_hyp_3406 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q := by
    intro q hq
    have hG : AnalyticAt ℂ (fun q => (Fin.cons (g q)⁻¹ q : Space2 (m + 1))) q := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact (hgA q hq).inv hq
      · simp only [Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
    exact hG.const_smul (c := c)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have norm_le_lem_26 : ‖c‖ ^ 2 = ((k : ℝ) + 1)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk.le]
  have h_closed_hyp_32 : B g k = {q | g q ≠ 0 ∧ matrixNormSumDef (F q) < 1} := by
    ext q
    simp only [B, Set.mem_ofPred_eq, hF, norm_le_lem_182, norm_eq_lem_278, norm_le_lem_26]
    refine and_congr_right fun _ => ?_
    rw [inv_mul_lt_iff₀ hk, mul_one, add_comm (matrixNormSumDef q)]
  rw [h_closed_hyp_32]
  exact abs_ne_zero_of_cont_lem hL hg hgA h_mem_hyp_3406

theorem compact_abs_ne_zero_of_cont_lem {m : ℕ} {g : Space2 m → ℂ} (hg : Continuous g) (k : ℕ) :
    IsCompact (closure (B g k)) ∧ closure (B g k) ⊆ {q | g q ≠ 0} := by
  set c : ℝ := (k : ℝ) + 1 with hc
  have hk : (0 : ℝ) < c := by positivity
  set K := {q : Space2 m | matrixNormSumDef q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with h_step_hyp_26958
  have hK : IsClosed K :=
    (isClosed_le (cont_eq_lem_50 (r := 0)).continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
  have hBK : B g k ⊆ K := by
    intro q hq
    obtain ⟨h1, h2⟩ := hq
    have h_lt_hyp_1018 : 0 < ‖g q‖ ^ 2 := by have := norm_pos_iff.mpr h1; positivity
    have h_le_hyp_8646 : ‖(g q)⁻¹‖ ^ 2 * ‖g q‖ ^ 2 = 1 := by
      rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ h_lt_hyp_1018.ne'
    have h_norm_le_hyp_164 : 0 ≤ ‖(g q)⁻¹‖ ^ 2 := by positivity
    have polynomial_rings_eq_lem_1442 := polynomial_rings_le_lem_1180 q
    refine ⟨by linarith, ?_⟩
    nlinarith
  have polynomial_rings_eq_lem_148 : closure (B g k) ⊆ K := closure_minimal hBK hK
  refine ⟨(isCompact_closedBall (0 : Space2 m) (c + 1)).of_isClosed_subset isClosed_closure
    (polynomial_rings_eq_lem_148.trans fun y hy => ?_), polynomial_rings_eq_lem_148.trans fun q hq h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1
    have hi : ‖y i‖ ^ 2 ≤ matrixNormSumDef y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]
  · have := hq.2
    rw [h, norm_zero] at this
    norm_num at this

end ComplexAnalyticNs138

theorem ComplexAnalyticNs138 : IsCoreArithmeticEqPred2954 := by
  intro matrix_linear_eq_lem_7804 n Δ
  have hg : Continuous fun ξ : Hyperbolic.Space2 n => MvPolynomial.eval ξ Δ :=
    MvPolynomial.continuous_eval Δ
  have hgA : ∀ q : Hyperbolic.Space2 n, MvPolynomial.eval q Δ ≠ 0 →
      AnalyticAt ℂ (fun ξ : Hyperbolic.Space2 n => MvPolynomial.eval ξ Δ) q :=
    fun q _ => AnalyticOnNhd.eval_mvPolynomial Δ q (Set.mem_univ q)
  refine ⟨ComplexAnalyticNs138.B (fun ξ => MvPolynomial.eval ξ Δ), ?_, ?_, fun k =>
    ⟨ComplexAnalyticNs138.complex_analytic_prop_of_cont_lem_4 matrix_linear_eq_lem_7804.derivDef_60 hg hgA k, ComplexAnalyticNs138.compact_abs_ne_zero_of_cont_lem hg k⟩⟩
  · intro a b hab q hq
    refine ⟨hq.1, lt_of_lt_of_le hq.2 ?_⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.1
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_gt (Hyperbolic.matrixNormSumDef ξ + ‖(MvPolynomial.eval ξ Δ)⁻¹‖ ^ 2)
      exact ⟨k, h, by linarith [ComplexAnalyticNs138.polynomial_rings_le_lem_1180 ξ]⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs144
