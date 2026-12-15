import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}

private lemma measurable_prop_lem_36 {s : Set (Space2 n)} {f : Space2 n → ℝ} (hs : IsOpen s)
    (hf : UpperSemicontinuousOn f s) : AEMeasurable f (volume.restrict s) := by
  classical
  have hopen : ∀ a : ℝ, IsOpen {x | x ∈ s ∧ f x < a} := by
    intro a
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxa⟩
    have h1 : ∀ᶠ x' in 𝓝[s] x, f x' < a := hf x hx a hxa
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at h1
    filter_upwards [h1, hs.mem_nhds hx] with x' h1 h2 using ⟨h2, h1⟩
  have hm : Measurable (s.piecewise f 0) := by
    refine measurable_of_Iio fun a => ?_
    have : s.piecewise f 0 ⁻¹' Iio a = {x | x ∈ s ∧ f x < a} ∪ (sᶜ ∩ {_x | (0 : ℝ) < a}) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [this]
    exact (hopen a).measurableSet.union (hs.measurableSet.compl.inter (MeasurableSet.const _))
  refine hm.aemeasurable.congr ?_
  exact (ae_restrict_iff' hs.measurableSet).mpr (Eventually.of_forall fun x hx => by simp [Set.piecewise, hx])

private lemma log_eq_lem_210 : ContDiff ℝ ∞ (fun ξ : Space2 n => Real.log (1 + matrixNormSumDef ξ)) := by
  have h : ContDiff ℝ ∞ (fun ξ : Space2 n => matrixNormSumDef ξ) := by
    unfold matrixNormSumDef
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  refine (contDiff_const.add h).log fun ξ => ?_
  have : 0 ≤ matrixNormSumDef ξ := Finset.sum_nonneg fun i _ => by positivity
  linarith

private lemma matrix_linear_eq_lem_3230 {f : Space2 n → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (y v : Space2 n) :
    derivDef_60 (fun x => c * f x) y v = c * derivDef_60 f y v := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have h_diff_on_diff_hyp_6 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : fderiv ℝ (fun x => c * f x) = fun x => c • fderiv ℝ f x :=
    funext fun x => fderiv_const_smul (hd x) c
  have h2 : fderiv ℝ (fun x => c • fderiv ℝ f x) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (h_diff_on_diff_hyp_6 y) c
  unfold derivDef_60
  rw [h1, h2]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma convex_measure_eq_lem_3604 {Z : CombinatoricsGraphNs30 n} {w : Space2 n × ℂ → ℝ} (hL : IsConvexMeasureLePred142)
    (hw : Z.IsMatrixLinearExistsPred520 w) {m : ℝ} (hm : 0 < m) : Z.IsMatrixLinearEqPred802 (fun p => m * w p) := by
  intro U t hU
  obtain ⟨hW, diff_det_eq_of_matrix_lem_6⟩ := hw U t hU
  refine ⟨⟨fun x hx y hy => ?_, fun y hy => ?_⟩, fun y hy ψ hψ hmax v => ?_⟩
  · have hlt : w (x, t x) < y / m := by rw [lt_div_iff₀ hm]; linarith
    filter_upwards [hW.1 x hx (y / m) hlt] with x' hx'
    have := (lt_div_iff₀ hm).mp hx'
    linarith
  · obtain ⟨b, hb⟩ := hW.2 y hy
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm.le⟩
  · obtain ⟨r, hr, c, hc, hT⟩ := diff_det_eq_of_matrix_lem_6 y hy
    have hψ' : ContDiff ℝ ∞ (fun x => m⁻¹ * ψ x) := contDiff_const.mul hψ
    have h_log_hyp_54 : IsLocalMax ((fun ξ => w (ξ, t ξ)) - fun x => m⁻¹ * ψ x) y := by
      filter_upwards [hmax] with z hz
      simp only [Pi.sub_apply] at hz ⊢
      have e : ∀ x, w (x, t x) - m⁻¹ * ψ x = m⁻¹ * (m * w (x, t x) - ψ x) := fun x => by
        field_simp
      rw [e, e]
      exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hm.le)
    have hD := hT y (mem_ball_self hr) _ hψ' h_log_hyp_54
    have h2 : ContDiffAt ℝ 2 (fun x => m⁻¹ * ψ x) y := (hψ'.of_le (by simp)).contDiffAt
    have h0 := ((hL n _ y c hc h2 hD).1 v).1
    rw [matrix_linear_eq_lem_3230 hψ] at h0
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hm)).mp h0

private lemma abs_le_lem_1512 {Z : CombinatoricsGraphNs30 n} {w : Space2 n × ℂ → ℝ} (hw : Z.IsMatrixLinearExistsPred520 w)
    {U : Set (Space2 n)} {t : Space2 n → ℂ} (hU : Z.IsDiffOnDiffMemPred U t) {y : Space2 n} (hy : y ∈ U) :
    ∃ r > 0, ∃ b c : ℝ, 0 < c ∧ closedBall y r ⊆ U ∧ ConvexMeasureNs1542 (ball y r) (fun ξ => w (ξ, t ξ)) ∧
      (∀ ξ ∈ ball y r, |w (ξ, t ξ)| ≤ b) ∧ IsConvexMeasureMemPred2 (ball y r) c (fun ξ => w (ξ, t ξ)) := by
  obtain ⟨hW, diff_det_eq_of_matrix_lem_6⟩ := hw U t hU
  obtain ⟨r₁, hr₁, c, hc, hT⟩ := diff_det_eq_of_matrix_lem_6 y hy
  obtain ⟨b, hb⟩ := hW.2 y hy
  have mvpoly_poly_ideal_exists_lem_42 : ∀ᶠ z in 𝓝 y, w (z, t z) < w (y, t y) + 1 := by
    have := hW.1 y hy (w (y, t y) + 1) (by linarith)
    rwa [nhdsWithin_eq_nhds.mpr (hU.1.mem_nhds hy)] at this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hb.and (mvpoly_poly_ideal_exists_lem_42.and (hU.1.mem_nhds hy)))
  set r := min ε r₁ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε r₁; linarith
  have h_le_hyp_6102 : r ≤ r₁ := by have := min_le_right ε r₁; linarith
  have hsub : closedBall y r ⊆ ball y ε := closedBall_subset_ball hrε
  have h_subset_hyp_30 : ball y r ⊆ U := fun z hz => (hball (hsub (ball_subset_closedBall hz))).2.2
  refine ⟨r, hr0, max |b| (|w (y, t y)| + 1), c, hc, fun z hz => (hball (hsub hz)).2.2,
    ⟨hW.1.mono h_subset_hyp_30, fun z hz => hW.2 z (h_subset_hyp_30 hz)⟩, fun ξ hξ => ?_,
    fun z hz ψ hψ hmax => hT z (ball_subset_ball h_le_hyp_6102 hz) ψ hψ hmax⟩
  obtain ⟨h1, h2, -⟩ := hball (hsub (ball_subset_closedBall hξ))
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := neg_abs_le b
    have := le_max_left |b| (|w (y, t y)| + 1)
    linarith
  · have := le_abs_self (w (y, t y))
    have := le_max_right |b| (|w (y, t y)| + 1)
    linarith

private lemma matrix_linear_eq_lem_13172 (hS : LinearRecurrenceNs140) (Z : CombinatoricsGraphNs30 n) :
    ∃ (U : Set (Space2 n)) (t : Space2 n → ℂ) (y : Space2 n), Z.IsDiffOnDiffMemPred U t ∧ y ∈ U := by
  obtain ⟨⟨p, hp⟩, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hS n 0 0 Z (fun i => i.elim0)
  obtain ⟨a, ha⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  obtain ⟨-, -, t, ht, -⟩ := ha p hp
  refine ⟨_, t, p.1, ht, mem_ball_self ?_⟩
  have h1 : 0 < ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ := norm_pos_iff.mpr hp.2
  have h2 : 0 < 2 + matrixNormSumDef p.1 := by
    have : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun i _ => by positivity
    linarith
  unfold CombinatoricsGraphNs30.abelian_heights_eq_lem_3072
  positivity

private lemma lin_indep_mem_of_submodule_lem_4 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set V) (k : ℕ)
    (h : ∀ d < k, ∀ b : Fin d → V, (∀ j, b j ∈ S) → ∃ s ∈ S, s ∉ Submodule.span ℂ (range b)) :
    ∃ v : Fin k → V, (∀ i, v i ∈ S) ∧ LinearIndependent ℂ v := by
  obtain ⟨b, h_le_hyp_6578, h_mem_hyp_2074, hli⟩ := exists_linearIndependent ℂ S
  suffices he : Nonempty (Fin k ↪ b) by
    obtain ⟨e⟩ := he
    exact ⟨fun i => (e i : V), fun i => h_le_hyp_6578 (e i).2, hli.comp e e.injective⟩
  by_contra coeff_ne_zero_of_val_lem
  have hfin : b.Finite := by
    by_contra hinf
    have : Infinite b := Set.infinite_coe_iff.mpr hinf
    exact coeff_ne_zero_of_val_lem ⟨Fin.valEmbedding.trans (Infinite.natEmbedding b)⟩
  have := hfin.fintype
  have hlt : Fintype.card b < k := by
    by_contra hle
    exact coeff_ne_zero_of_val_lem ⟨(Fin.castLEEmb (not_lt.mp hle)).trans (Fintype.equivFin b).symm.toEmbedding⟩
  obtain ⟨s, hs, hns⟩ := h _ hlt (fun j => ((Fintype.equivFin b).symm j : V)) (fun j => h_le_hyp_6578 (Subtype.prop _))
  apply hns
  have hr : range (fun j => ((Fintype.equivFin b).symm j : V)) = b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact Subtype.prop _
    · intro hx
      exact ⟨Fintype.equivFin b ⟨x, hx⟩, by simp⟩
  rw [hr, h_mem_hyp_2074]
  exact Submodule.subset_span hs

private lemma sum_ne_zero_lem_64 {d k : ℕ} (hdk : d < k) (A : Fin k → Fin d → ℂ) :
    ∃ c : Fin k → ℂ, c ≠ 0 ∧ ∀ j, ∑ i, c i * A i j = 0 := by
  let f : (Fin k → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun c j => ∑ i, c i * A i j
      map_add' := fun c c' => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext j; simp [Finset.mul_sum, mul_assoc] }
  have det_exists_lem_30 : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hdk)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot det_exists_lem_30
  exact ⟨c, hc0, fun j => congrFun (LinearMap.mem_ker.mp hc) j⟩

private lemma norm_integral_le_of_measurable_lem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g r : X → ℂ} {K : ℝ} (hg : AEStronglyMeasurable g μ)
    (hr : AEStronglyMeasurable r μ) (h_step_hyp_21130 : ∀ᵐ x ∂μ, ‖g x‖ ≤ K) (h_norm_le_hyp_162 : ∀ᵐ x ∂μ, ‖r x‖ ≤ K)
    (h0 : ∫ x, g x * starRingEnd ℂ (r x) ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (‖g x - r x‖ ^ 2) ∂μ := by
  have hK : ∀ᵐ x ∂μ, ‖g x‖ ≤ K ∧ ‖r x‖ ≤ K := h_step_hyp_21130.and h_norm_le_hyp_162
  have polynomial_rings_eq_lem_4404 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hg.norm.pow 2) (K ^ 2) (h_step_hyp_21130.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have ir : Integrable (fun x => ‖r x‖ ^ 2) μ :=
    Integrable.of_bound (hr.norm.pow 2) (K ^ 2) (h_norm_le_hyp_162.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have h_integrable_hyp_46 : Integrable (fun x => g x * starRingEnd ℂ (r x)) μ :=
    Integrable.of_bound (hg.mul hr.star) (K * K) (hK.mono fun x hx => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul hx.1 hx.2 (norm_nonneg _) ((norm_nonneg _).trans hx.1))
  have matrix_linear_exists_lem_288 : ∀ x, ‖g x - r x‖ ^ 2 = ‖g x‖ ^ 2 + ‖r x‖ ^ 2 - 2 * (g x * starRingEnd ℂ (r x)).re := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  have h_integrable_hyp_16 : Integrable (fun x => (g x * starRingEnd ℂ (r x)).re) μ := h_integrable_hyp_46.re
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∫ x, (g x * starRingEnd ℂ (r x)).re ∂μ = 0 := by
    exact (integral_re h_integrable_hyp_46).trans (by rw [h0]; simp)
  have h_integrable_hyp_136 : Integrable (fun x => ‖g x - r x‖ ^ 2) μ := by
    simp_rw [matrix_linear_exists_lem_288]
    exact (polynomial_rings_eq_lem_4404.add ir).sub (h_integrable_hyp_16.const_mul 2)
  have hint : ∫ x, ‖g x - r x‖ ^ 2 ∂μ = ∫ x, ‖g x‖ ^ 2 ∂μ + ∫ x, ‖r x‖ ^ 2 ∂μ := by
    have h_integrable_hyp_2 : Integrable (fun x => ‖g x‖ ^ 2 + ‖r x‖ ^ 2) μ := polynomial_rings_eq_lem_4404.add ir
    simp_rw [matrix_linear_exists_lem_288]
    rw [integral_sub h_integrable_hyp_2 (h_integrable_hyp_16.const_mul 2), integral_add polynomial_rings_eq_lem_4404 ir, integral_const_mul, core_arithmetic_eq_of_has_deriv_lem_2]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal polynomial_rings_eq_lem_4404 (Eventually.of_forall fun x => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal h_integrable_hyp_136 (Eventually.of_forall fun x => by positivity), hint]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (integral_nonneg fun x => by positivity))

private lemma exp_integral_eq_of_measurable_lem {B : Set (Space2 n)} {φ f : Space2 n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hf : AEMeasurable f (volume.restrict B)) (core_arithmetic_eq_zero_lem_46 : ∀ ξ, 0 ≤ f ξ) :
    mass_2 B f φ = ∫⁻ ξ, ENNReal.ofReal (f ξ)
      ∂((volume.restrict B).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  have hd : AEMeasurable (fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) (volume.restrict B) :=
    (Real.measurable_exp.comp_aemeasurable hφ.neg).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd hf.ennreal_ofReal, mass_2]
  refine lintegral_congr fun ξ => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (core_arithmetic_eq_zero_lem_46 ξ), mul_comm]

private lemma exp_eq_lem {y : Space2 n} {r : ℝ} {φ : Space2 n → ℝ} {b : ℝ}
    (hφ : ∀ ξ ∈ ball y r, b ≤ φ ξ) :
    IsFiniteMeasure ((volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (-φ ξ)) ∂volume.restrict (ball y r)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-b)) ∂volume.restrict (ball y r) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ξ hξ => ?_))
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hφ ξ hξ)))
    _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

private lemma norm_sum_eq_lem_20 {k : ℕ} (a : Fin k → ℂ) (h : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  by_cases hj : ∃ j, a j ≠ 0
  · obtain ⟨j, hj⟩ := hj
    have hz : ∀ i, i ≠ j → a i = 0 := fun i hij => (h i j hij).resolve_right hj
    rw [Finset.sum_eq_single j (fun i _ hij => hz i hij) (by simp),
      Finset.sum_eq_single j (fun i _ hij => by simp [hz i hij]) (by simp)]
  · simp only [not_exists, not_not] at hj
    simp [hj]

private lemma sum_eq_of_cont_measurable_lem {B : Set (Space2 n)} {k : ℕ} (f : Fin k → Space2 n → ℝ) (a : Fin k → ℝ) {φ : Space2 n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (ha : ∀ i, 0 ≤ a i) (core_arithmetic_eq_zero_lem_46 : ∀ i ξ, 0 ≤ f i ξ)
    (hf : ∀ i, Continuous (f i)) :
    mass_2 B (fun ξ => ∑ i, a i * f i ξ) φ = ∑ i, ENNReal.ofReal (a i) * mass_2 B (f i) φ := by
  have he : AEMeasurable (fun ξ => Real.exp (-φ ξ)) (volume.restrict B) :=
    Real.measurable_exp.comp_aemeasurable hφ.neg
  unfold mass_2
  have matrix_linear_exists_lem_288 : ∀ ξ, ENNReal.ofReal ((∑ i, a i * f i ξ) * Real.exp (-φ ξ)) =
      ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (f i ξ * Real.exp (-φ ξ)) := by
    intro ξ
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (ha i) (core_arithmetic_eq_zero_lem_46 i ξ)) (Real.exp_pos _).le]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (ha i)]
  simp_rw [matrix_linear_exists_lem_288]
  refine (lintegral_finsetSum' (f := fun i y => ENNReal.ofReal (a i) * ENNReal.ofReal (f i y * Real.exp (-φ y)))
    _ fun i _ => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · exact (((hf i).aemeasurable.mul he).ennreal_ofReal).const_mul _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma norm_sum_eq_of_measurable_disjoint_lem {B : Set (Space2 n)} {k : ℕ} {g : Fin k → Space2 n → ℂ} {φ : Space2 n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hg : ∀ i, IsSuppSubsetPred4 B (g i))
    (hd : Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) (c : Fin k → ℂ) :
    IsSuppSubsetPred4 B (fun ξ => ∑ i, c i * g i ξ) ∧
    mass_2 B (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) φ = ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * mass_2 B (fun ξ => ‖g i ξ‖ ^ 2) φ ∧
    mass_2 B (fun ξ => matrixNormSumDef fun j => derivDef_32 (fun z => ∑ i, c i * g i z) ξ (convexMeasureDef_898 j)) φ =
      ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * mass_2 B (fun ξ => matrixNormSumDef fun j => derivDef_32 (g i) ξ (convexMeasureDef_898 j)) φ := by
  have hout : ∀ ξ i j, i ≠ j → ξ ∉ tsupport (g i) ∨ ξ ∉ tsupport (g j) := by
    intro ξ i j hij
    by_contra hc
    simp only [not_or, not_not] at hc
    exact Set.disjoint_left.mp (hd hij) hc.1 hc.2
  have hdiff : ∀ i ξ, DifferentiableAt ℝ (g i) ξ := fun i ξ =>
    ((hg i).1.differentiable (by simp)) ξ
  have h_step_hyp_45396 : ∀ ξ v, derivDef_32 (fun z => ∑ i, c i * g i z) ξ v = ∑ i, c i * derivDef_32 (g i) ξ v := by
    intro ξ v
    have hf : fderiv ℝ (fun z => ∑ i, c i * g i z) ξ = ∑ i, c i • fderiv ℝ (g i) ξ := by
      rw [fderiv_fun_sum fun i _ => (hdiff i ξ).const_mul (c i)]
      exact Finset.sum_congr rfl fun i _ => fderiv_const_mul (hdiff i ξ) (c i)
    simp only [derivDef_32, hf, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h_step_hyp_24234 : ∀ i ξ v, ξ ∉ tsupport (g i) → derivDef_32 (g i) ξ v = 0 := by
    intro i ξ v hξ
    simp [derivDef_32, fderiv_of_notMem_tsupport ℝ hξ]
  have hcont : ∀ i, Continuous (g i) := fun i => (hg i).1.continuous
  have h_cont_hyp_190 : ∀ i v, Continuous fun ξ => derivDef_32 (g i) ξ v := by
    intro i v
    have h1 : Continuous (fderiv ℝ (g i)) := (hg i).1.continuous_fderiv (by simp)
    unfold derivDef_32
    fun_prop
  have hsub : tsupport (fun ξ => ∑ i, c i * g i ξ) ⊆ ⋃ i, tsupport (g i) := by
    refine closure_minimal (fun ξ hξ => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ (right_ne_zero_of_mul hi)⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hg i).1
  · exact IsCompact.of_isClosed_subset (isCompact_iUnion fun i => (hg i).2.1) (isClosed_tsupport _) hsub
  · exact hsub.trans (Set.iUnion_subset fun i => (hg i).2.2)
  · have h_eq_hyp_9734 : (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) = fun ξ => ∑ i, ‖c i‖ ^ 2 * ‖g i ξ‖ ^ 2 := by
      funext ξ
      rw [norm_sum_eq_lem_20]
      · simp [mul_pow]
      · intro i j hij
        rcases hout ξ i j hij with h | h
        · exact Or.inl (by simp [image_eq_zero_of_notMem_tsupport h])
        · exact Or.inr (by simp [image_eq_zero_of_notMem_tsupport h])
    rw [h_eq_hyp_9734, sum_eq_of_cont_measurable_lem _ _ hφ (fun i => sq_nonneg _) (fun i ξ => sq_nonneg _)
      (fun i => ((hcont i).norm.pow 2))]
  · have h_eq_hyp_9734 : (fun ξ => matrixNormSumDef fun j => derivDef_32 (fun z => ∑ i, c i * g i z) ξ (convexMeasureDef_898 j)) =
        fun ξ => ∑ i, ‖c i‖ ^ 2 * matrixNormSumDef fun j => derivDef_32 (g i) ξ (convexMeasureDef_898 j) := by
      funext ξ
      simp only [matrixNormSumDef, h_step_hyp_45396, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sum_eq_lem_20]
      · simp [mul_pow]
      · intro i i' hii
        rcases hout ξ i i' hii with h | h
        · exact Or.inl (by simp [h_step_hyp_24234 i ξ _ h])
        · exact Or.inr (by simp [h_step_hyp_24234 i' ξ _ h])
    have core_arithmetic_mem_lem_832 : ∀ i, Continuous fun ξ => matrixNormSumDef fun j => derivDef_32 (g i) ξ (convexMeasureDef_898 j) := fun i => by
      unfold matrixNormSumDef
      exact continuous_finsetSum _ fun j _ => (h_cont_hyp_190 i _).norm.pow 2
    have core_arithmetic_le_lem_1142 : ∀ i ξ, 0 ≤ matrixNormSumDef fun j => derivDef_32 (g i) ξ (convexMeasureDef_898 j) := fun i ξ => by
      unfold matrixNormSumDef
      positivity
    rw [h_eq_hyp_9734, sum_eq_of_cont_measurable_lem (fun i ξ => matrixNormSumDef fun j => derivDef_32 (g i) ξ (convexMeasureDef_898 j)) (fun i => ‖c i‖ ^ 2) hφ
      (fun i => sq_nonneg _) core_arithmetic_le_lem_1142 core_arithmetic_mem_lem_832]

theorem convex_measure_eq_lem_1644 : IsCoreArithmeticEqPred796 := by
  intro hL h_le_hyp_6798 h_step_hyp_15638 hS h_le_hyp_9776 n Z w hn hw
  obtain ⟨a, ha⟩ := h_le_hyp_9776 n Z
  refine ⟨a, fun C => ?_⟩
  obtain ⟨U, t, y, hU, hy⟩ := matrix_linear_eq_lem_13172 hS Z
  obtain ⟨r, hr, b, c, hc, h_le_hyp_1910, hwr, h_step_hyp_47926, hdr⟩ := abs_le_lem_1512 hw hU hy
  obtain ⟨PolynomialRingsMapsNs, h_step_hyp_62670⟩ := ha U t y r hU h_le_hyp_1910
  obtain ⟨τ, hτ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_step_hyp_15638 n y r (fun ξ => w (ξ, t ξ)) (fun ξ => Real.log (1 + matrixNormSumDef ξ))
    log_eq_lem_210 (h_le_hyp_6798 n y r b c _ hn hr hc hwr h_step_hyp_47926 hdr) (C + 2 * PolynomialRingsMapsNs)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, eventually_ge_atTop 1] with m h_step_hyp_53292 hm1
  obtain ⟨k, g, hk, hgt, hgd, hgm⟩ := h_step_hyp_53292
  have hm : (0 : ℝ) < m := by exact_mod_cast hm1
  have h_step_hyp_49116 : 0 < τ * m := mul_pos hτ.1 hm
  set φ : Space2 n → ℝ := fun ξ => m * w (ξ, t ξ) + τ * m * Real.log (1 + matrixNormSumDef ξ) with hφ
  have h_log_eq_hyp_18 : (m : ℝ) • ((fun ξ => w (ξ, t ξ)) + τ • fun ξ => Real.log (1 + matrixNormSumDef ξ)) = φ := by
    funext ξ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hφ]; ring
  simp only [h_log_eq_hyp_18] at hgm
  have h_measurable_hyp_72 : AEMeasurable φ (volume.restrict (ball y r)) :=
    ((measurable_prop_lem_36 isOpen_ball hwr.1).const_mul _).add
      (log_eq_lem_210.continuous.aemeasurable.const_mul _)
  have h_step_hyp_20040 : ∀ ξ ∈ ball y r, -(m * b) ≤ φ ξ := by
    intro ξ hξ
    have h1 := (abs_le.mp (h_step_hyp_47926 ξ hξ)).1
    have h0 : 0 ≤ matrixNormSumDef ξ := Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ τ * m * Real.log (1 + matrixNormSumDef ξ) := mul_nonneg h_step_hyp_49116.le (Real.log_nonneg (by linarith))
    simp only [hφ]; nlinarith
  set μ := (volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ)) with hμ
  have : IsFiniteMeasure μ := exp_eq_lem h_step_hyp_20040
  have hac : μ ≪ volume.restrict (ball y r) := withDensity_absolutelyContinuous _ _
  have hint : ∀ f : Space2 n → ℂ, ContinuousOn f (ball y r) → (∃ K, ∀ ξ ∈ ball y r, ‖f ξ‖ ≤ K) →
      Integrable f μ := by
    rintro f hf ⟨K, hK⟩
    exact Integrable.of_bound ((hf.aestronglyMeasurable measurableSet_ball).mono_ac hac) K
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball hK))
  have hball : ball y r ⊆ U := ball_subset_closedBall.trans h_le_hyp_1910
  have h_cont_hyp_52 : ∀ h, Z.IsDiffOnDiffEqPred h → ContinuousOn (fun ξ => h (ξ, t ξ)) (ball y r) ∧
      ∃ K, ∀ ξ ∈ ball y r, ‖h (ξ, t ξ)‖ ≤ K := by
    intro h hh
    obtain ⟨K, hK⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn ((hh U t hU).continuousOn.mono h_le_hyp_1910)
    exact ⟨(hh U t hU).continuousOn.mono hball, K, fun ξ hξ => hK ξ (ball_subset_closedBall hξ)⟩
  have matrix_linear_mem_lem_2216 : ∀ i, Continuous (g i) := fun i => (hgt i).1.1.continuous
  have hgb : ∀ i, ∃ K, ∀ ξ, ‖g i ξ‖ ≤ K := fun i => (matrix_linear_mem_lem_2216 i).bounded_above_of_compact_support (hgt i).1.2.1
  set P : (Space2 n × ℂ → ℂ) → Prop := fun h => Z.IsDiffOnDiffEqPred h ∧
    Z.IsMvpolyPolyNormExistsPred a (fun p => m * w p + τ * m * Real.log (1 + matrixNormSumDef p.1)) h with hP
  let res : (Space2 n × ℂ → ℂ) → (Z.matrix_linear_nonempty_lem_12 → ℂ) := fun h p => h p
  have key : ∀ d < k, ∀ v : Fin d → (Z.matrix_linear_nonempty_lem_12 → ℂ), (∀ j, v j ∈ res '' {h | P h}) →
      ∃ s ∈ res '' {h | P h}, s ∉ Submodule.span ℂ (range v) := by
    intro d hdk v core_arithmetic_eq_lem_15176
    choose h' hh' hv' using core_arithmetic_eq_lem_15176
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ i j, Integrable (fun ξ => g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) μ := by
      intro i j
      obtain ⟨K1, hK1⟩ := hgb i
      obtain ⟨hcj, K2, hK2⟩ := h_cont_hyp_52 (h' j) (hh' j).1
      refine hint _ ((matrix_linear_mem_lem_2216 i).continuousOn.mul (Complex.continuous_conj.comp_continuousOn hcj)) ⟨K1 * K2, ?_⟩
      intro ξ hξ
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hK1 ξ) (hK2 ξ hξ) (norm_nonneg _) ((norm_nonneg _).trans (hK1 ξ))
    obtain ⟨cf, h_eq_hyp_2478, hcf⟩ := sum_ne_zero_lem_64 hdk
      (fun i j => ∫ ξ, g i ξ * starRingEnd ℂ (h' j (ξ, t ξ)) ∂μ)
    obtain ⟨h_le_hyp_1668, h_measurable_hyp_90, h_eq_hyp_7670⟩ := norm_sum_eq_of_measurable_disjoint_lem h_measurable_hyp_72 (fun i => (hgt i).1) hgd cf
    set G : Space2 n → ℂ := fun ξ => ∑ i, cf i * g i ξ with hG
    obtain ⟨h0, infPlaceFinPlaceDiscrDef, h_le_hyp_7788, hest⟩ := h_step_hyp_62670 (fun p => (m : ℝ) * w p) (τ * m) G
      (convex_measure_eq_lem_3604 hL hw hm) h_step_hyp_49116 h_le_hyp_1668
    refine ⟨res h0, ⟨h0, ⟨infPlaceFinPlaceDiscrDef, h_le_hyp_7788⟩, rfl⟩, fun hmem => ?_⟩
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    simp only [← hv'] at he
    have h_step_hyp_57016 : ∀ ξ ∈ ball y r, h0 (ξ, t ξ) = ∑ j, e j * h' j (ξ, t ξ) := by
      intro ξ hξ
      have hp : (ξ, t ξ) ∈ Z.matrix_linear_nonempty_lem_12 := hU.2.2 ξ (hball hξ)
      have := congrFun he ⟨_, hp⟩
      simpa [res] using this.symm
    have h_step_hyp_7524 : ∫ ξ, G ξ * starRingEnd ℂ (h0 (ξ, t ξ)) ∂μ = 0 := by
      have hae : (fun ξ => G ξ * starRingEnd ℂ (h0 (ξ, t ξ))) =ᵐ[μ]
          fun ξ => ∑ j, starRingEnd ℂ (e j) * ∑ i, cf i * (g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) := by
        refine hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ => ?_)
        simp only [hG, h_step_hyp_57016 ξ hξ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [integral_congr_ae hae, integral_finsetSum _ fun j _ =>
        (integrable_finsetSum _ fun i _ => (mvpoly_poly_tot_deg_le_lem_206 i j).const_mul _).const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (mvpoly_poly_tot_deg_le_lem_206 i j).const_mul _]
      simp only [integral_const_mul]
      rw [hcf j, mul_zero]
    obtain ⟨h_step_hyp_32024, K0, hK0⟩ := h_cont_hyp_52 h0 infPlaceFinPlaceDiscrDef
    obtain ⟨IdealClosedMatrixStruct, hKG⟩ := h_le_hyp_1668.1.continuous.bounded_above_of_compact_support h_le_hyp_1668.2.1
    have h_eq_hyp_6820 := norm_integral_le_of_measurable_lem (μ := μ) (K := max IdealClosedMatrixStruct K0)
      h_le_hyp_1668.1.continuous.aestronglyMeasurable ((h_step_hyp_32024.aestronglyMeasurable measurableSet_ball).mono_ac hac)
      (Eventually.of_forall fun ξ => (hKG ξ).trans (le_max_left _ _))
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ =>
        (hK0 ξ hξ).trans (le_max_right _ _))) h_step_hyp_7524
    have h_measurable_hyp_80 : AEMeasurable (fun ξ => ‖G ξ‖ ^ 2) (volume.restrict (ball y r)) :=
      (h_le_hyp_1668.1.continuous.norm.pow 2).aemeasurable
    have h_step_hyp_9604 : mass_2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≤
        mass_2 (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ := by
      rw [exp_integral_eq_of_measurable_lem h_measurable_hyp_72 h_measurable_hyp_80 (fun _ => by positivity),
        exp_integral_eq_of_measurable_lem h_measurable_hyp_72 (f := fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2)
          (((h_le_hyp_1668.1.continuous.continuousOn.sub h_step_hyp_32024).norm.pow 2).aestronglyMeasurable
            measurableSet_ball).aemeasurable (fun _ => by positivity)]
      exact h_eq_hyp_6820
    have h_step_hyp_59948 : ENNReal.ofReal (τ * m) * mass_2 (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ ≤
        PolynomialRingsMapsNs * mass_2 (ball y r) (fun ξ => matrixNormSumDef fun j => derivDef_32 G ξ (convexMeasureDef_898 j)) φ := hest
    have hpk : ((C + 2 * PolynomialRingsMapsNs : NNReal) : ENNReal) * mass_2 (ball y r) (fun ξ => matrixNormSumDef fun j => derivDef_32 G ξ (convexMeasureDef_898 j)) φ ≤
        ENNReal.ofReal (τ * m) * mass_2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ := by
      rw [h_eq_hyp_7670, h_measurable_hyp_90, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (τ * m))]
      exact mul_le_mul_of_nonneg_left (hgm i).le (by positivity)
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.mp h_eq_hyp_2478
    have h_sum_le_hyp_108 : mass_2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ 0 := by
      rw [h_measurable_hyp_90]
      refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i0)))
      refine ENNReal.mul_pos (by simpa using matrix_linear_eq_zero_lem_1390) fun h => ?_
      have := (hgm i0)
      rw [h, mul_zero] at this
      exact (ENNReal.not_lt_zero this)
    have h_step_hyp_5764 : mass_2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ ⊤ := by
      rw [exp_integral_eq_of_measurable_lem h_measurable_hyp_72 h_measurable_hyp_80 (fun _ => by positivity)]
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hKG ξ) 2)) ?_)
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
    set x := ENNReal.ofReal (τ * m) * mass_2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ with hx
    have hx0 : x ≠ 0 := mul_ne_zero (by simpa using h_step_hyp_49116) h_sum_le_hyp_108
    have h_ne_hyp_106 : x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_step_hyp_5764
    have hchain : 2 * x ≤ x := by
      calc 2 * x ≤ 2 * (ENNReal.ofReal (τ * m) * mass_2 (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ) := by
            gcongr; exact mul_le_mul_of_nonneg_left h_step_hyp_9604 (by positivity)
        _ ≤ 2 * (PolynomialRingsMapsNs * mass_2 (ball y r) (fun ξ => matrixNormSumDef fun j => derivDef_32 G ξ (convexMeasureDef_898 j)) φ) := by gcongr
        _ ≤ ((C + 2 * PolynomialRingsMapsNs : NNReal) : ENNReal) * mass_2 (ball y r) (fun ξ => matrixNormSumDef fun j => derivDef_32 G ξ (convexMeasureDef_898 j)) φ := by
            rw [← mul_assoc]; gcongr; push_cast; exact le_add_self
        _ ≤ x := hpk
    rw [two_mul] at hchain
    exact (not_le.mpr (ENNReal.lt_add_right h_ne_hyp_106 hx0)) hchain
  obtain ⟨v, h_mem_hyp_2832, h_lin_indep_hyp_134⟩ := lin_indep_mem_of_submodule_lem_4 (res '' {h | P h}) k key
  choose h hh hres using h_mem_hyp_2832
  refine ⟨k, h, le_trans ?_ hk, fun i => hh i, fun cc hcc => ?_⟩
  · have : (0 : ℝ) ≤ τ * m ^ n := by have := hτ.1; positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add) this
  · have := Fintype.linearIndependent_iff.mp h_lin_indep_hyp_134 cc (by
      funext p
      simp only [← hres, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hcc p p.2)
    exact funext this

end Arithmetic2.Hyperbolic
