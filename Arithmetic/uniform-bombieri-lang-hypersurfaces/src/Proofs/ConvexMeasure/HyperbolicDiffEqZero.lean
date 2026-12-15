import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs102ConvexMeasureSupp
import Proofs.MatrixLinear.MatrixLinearNs2000NormLeSubmodule
import Proofs.ConvexMeasure.ConvexMeasureNs812ContCompact

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}


private lemma diff_eq_zero_lem (y v : Space2 n) : derivDef_32 (fun _ : Space2 n => (0 : ℂ)) y v = 0 := by
  simp [derivDef_32]

private lemma convex_measure_eq_of_diff_lem_46 {θ θ' : Space2 n → ℂ} {y : Space2 n} (h : DifferentiableAt ℝ θ y)
    (h' : DifferentiableAt ℝ θ' y) (v : Space2 n) :
    derivDef_32 (fun z => θ z + θ' z) y v = derivDef_32 θ y v + derivDef_32 θ' y v := by
  have := fderiv_add h h'
  simp only [derivDef_32, show (fun z => θ z + θ' z) = θ + θ' from rfl, this, ContinuousLinearMap.add_apply]
  ring

private lemma convex_measure_eq_of_diff_lem_44 (c : ℂ) {θ : Space2 n → ℂ} {y : Space2 n} (h : DifferentiableAt ℝ θ y)
    (v : Space2 n) : derivDef_32 (fun z => c * θ z) y v = c * derivDef_32 θ y v := by
  simp only [derivDef_32, show (fun z => c * θ z) = c • θ from rfl, fderiv_const_smul h c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma cont_eq_lem_390 {θ : Space2 n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : Space2 n) :
    Continuous fun y => derivDef_32 θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  exact ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

private lemma convex_measure_eq_zero_of_supp_lem {θ : Space2 n → ℂ} {y : Space2 n} (hy : y ∉ tsupport θ) (v : Space2 n) :
    derivDef_32 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := by
    have h := mt (fun h => tsupport_fderiv_subset (𝕜 := ℝ) h) hy
    exact image_eq_zero_of_notMem_tsupport h
  simp [derivDef_32, this]

private lemma convex_measure_eq_of_cont_supp_lem {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {u w : Space2 n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω) :
    MemLp (fun y => u y * w y) 2 (volume.restrict Ω) := by
  have hc : Continuous fun y => u y * w y := by
    refine continuous_of_tsupport fun y hy => ?_
    have h_mem_hyp_2760 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
    exact ((hu y h_mem_hyp_2760).continuousAt (h_step_hyp_61992.mem_nhds h_mem_hyp_2760)).mul hw.continuousAt
  exact (hc.memLp_of_hasCompactSupport hwc.mul_left).restrict _

private def IsExpLtPred (φ ψ : Space2 n → ℝ) (y : Space2 n) : ℝ := Real.exp ((φ y - 2 * ψ y) / 2)

private lemma cont_exp_lt_lem (φ ψ : Space2 n → ℝ) (y : Space2 n) : 0 < IsExpLtPred φ ψ y := Real.exp_pos _

private lemma cont_prop_lem_46 {Ω : Set (Space2 n)} {φ ψ : Space2 n → ℝ} (hφ : ContinuousOn φ Ω)
    (hψ : ContinuousOn ψ Ω) : ContinuousOn (IsExpLtPred φ ψ) Ω :=
  ((hφ.sub (continuousOn_const.mul hψ)).div_const 2).rexp

private def suppSumDef_2 (φ ψ : Space2 n → ℝ) (θ : Fin n → Space2 n → ℂ) (y : Space2 n) : ℂ :=
  (IsExpLtPred φ ψ y : ℂ) * conj (∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j))

private lemma sum_eq_zero_of_supp_lem {θ : Fin n → Space2 n → ℂ} {y : Space2 n} (hy : y ∉ ⋃ j, tsupport (θ j)) :
    ∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j) = 0 :=
  Finset.sum_eq_zero fun j _ => convex_measure_eq_zero_of_supp_lem (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _

private lemma convex_measure_prop_of_cont_lem_8 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {φ ψ : Space2 n → ℝ}
    (hφ : ContinuousOn φ Ω) (hψ : ContinuousOn ψ Ω) {θ : Fin n → Space2 n → ℂ} (hθ : ∀ j, IsSuppSubsetPred4 Ω (θ j)) :
    MemLp (suppSumDef_2 φ ψ θ) 2 (volume.restrict Ω) := by
  have hK : IsCompact (⋃ j, tsupport (θ j)) := isCompact_iUnion fun j => (hθ j).2.1
  have hKc : IsClosed (⋃ j, tsupport (θ j)) := isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  have h_subset_hyp_24 : (⋃ j, tsupport (θ j)) ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  have hw : Continuous fun y => conj (∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j)) :=
    continuous_conj.comp (continuous_finsetSum _ fun j _ => cont_eq_lem_390 (hθ j).1 _)
  have hsupp : tsupport (fun y => conj (∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j))) ⊆ ⋃ j, tsupport (θ j) :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (by simp [sum_eq_zero_of_supp_lem h])) hKc
  exact convex_measure_eq_of_cont_supp_lem h_step_hyp_61992 (continuous_ofReal.comp_continuousOn
    (cont_prop_lem_46 hφ hψ)) hw (hK.of_isClosed_subset (isClosed_tsupport _) hsupp)
    (hsupp.trans h_subset_hyp_24)

private lemma convex_measure_eq_lem_6732 {Ω : Set (Space2 n)} : IsSuppSubsetPred4 Ω (0 : Space2 n → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private lemma convex_measure_eq_lem_2062 {Ω : Set (Space2 n)} {θ θ' : Space2 n → ℂ} (h : IsSuppSubsetPred4 Ω θ) (h' : IsSuppSubsetPred4 Ω θ') :
    IsSuppSubsetPred4 Ω fun z => θ z + θ' z :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add θ θ').trans (union_subset h.2.2 h'.2.2)⟩

private lemma convex_measure_eq_lem_1040 {Ω : Set (Space2 n)} (c : ℂ) {θ : Space2 n → ℂ} (h : IsSuppSubsetPred4 Ω θ) :
    IsSuppSubsetPred4 Ω fun z => c * θ z :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right).trans h.2.2⟩

private lemma convex_measure_eq_lem_3246 (φ ψ : Space2 n → ℝ) {θ θ' : Fin n → Space2 n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (h' : ∀ j, ContDiff ℝ ∞ (θ' j)) (y : Space2 n) :
    suppSumDef_2 φ ψ (fun j z => θ j z + θ' j z) y = suppSumDef_2 φ ψ θ y + suppSumDef_2 φ ψ θ' y := by
  simp only [suppSumDef_2, convex_measure_eq_of_diff_lem_46 ((h _).differentiable (by simp) y) ((h' _).differentiable (by simp) y),
    Finset.sum_add_distrib, map_add, mul_add]

private lemma convex_measure_eq_lem_5284 (φ ψ : Space2 n → ℝ) (c : ℂ) {θ : Fin n → Space2 n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (y : Space2 n) :
    suppSumDef_2 φ ψ (fun j z => conj c * θ j z) y = c * suppSumDef_2 φ ψ θ y := by
  simp only [suppSumDef_2, convex_measure_eq_of_diff_lem_44 _ ((h _).differentiable (by simp) y), ← Finset.mul_sum, map_mul,
    conj_conj]
  ring

private lemma cont_eq_of_supp_lem_2 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {u w : Space2 n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hws : tsupport w ⊆ Ω) : Continuous fun y => u y * w y := by
  refine continuous_of_tsupport fun y hy => ?_
  have h_mem_hyp_2760 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
  exact ((hu y h_mem_hyp_2760).continuousAt (h_step_hyp_61992.mem_nhds h_mem_hyp_2760)).mul hw.continuousAt

private lemma norm_integral_eq_lem_22 {Ω : Set (Space2 n)} (X : Lp ℂ 2 (volume.restrict Ω)) :
    ∫ a in Ω, ‖X a‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner X X)]
  exact integral_congr_ae (ae_of_all _ fun a => (inner_self_eq_norm_sq (𝕜 := ℂ) (X a)).symm)

private lemma supp_subset_lem_58 {θ : Space2 n → ℂ} (v : Space2 n) :
    tsupport (fun y => derivDef_32 θ y v) ⊆ tsupport θ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (convex_measure_eq_zero_of_supp_lem h v)) (isClosed_tsupport _)

private lemma integrable_eq_lem_22 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {u θ : Space2 n → ℂ}
    (hu : ContinuousOn u Ω) (hθ : IsSuppSubsetPred4 Ω θ) (v : Space2 n) : Integrable fun y => u y * derivDef_32 θ y v :=
  (cont_eq_of_supp_lem_2 h_step_hyp_61992 hu (cont_eq_lem_390 hθ.1 v) ((supp_subset_lem_58 v).trans hθ.2.2)
    ).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun y => derivDef_32 θ y v) from
      hθ.2.1.of_isClosed_subset (isClosed_tsupport _) (supp_subset_lem_58 v)).mul_left

theorem convex_measure_eq_lem_520 : IsCoreArithmeticEqPred1110 := by
  intro _ hW h_step_hyp_19226 n Ω g F φ₀ φ ψ h_step_hyp_61992 hD hφ hψ h_le_hyp_790 hη hg hf
  obtain ⟨η, b, h_step_hyp_27462, h_mem_hyp_1806, h_deg_mem_hyp_2⟩ := hη
  by_cases hM : mass_2 Ω F (φ - 2 • ψ) = ⊤
  · exact ⟨fun _ => 0, differentiableOn_const _, by rw [hM]; simp⟩
  have hM' : mass_2 Ω F (φ - 2 • ψ) < ⊤ := lt_top_iff_ne_top.2 hM
  have h_measurable_hyp_74 : MeasurableSet Ω := h_step_hyp_61992.measurableSet
  have hφc : ContinuousOn φ Ω := hφ.continuousOn
  have h_step_hyp_23174 : ContinuousOn ψ Ω := hψ.continuousOn
  have matrix_linear_mem_lem_2216 : ContinuousOn g Ω := hD.1.continuousOn
  have hwc : ContinuousOn (IsExpLtPred φ ψ) Ω := cont_prop_lem_46 hφc h_step_hyp_23174
  have h_step_hyp_44462 : ∀ y, ((IsExpLtPred φ ψ y)⁻¹) ^ 2 = Real.exp (-(φ - 2 • ψ) y) := fun y => by
    simp only [IsExpLtPred, Pi.sub_apply, Pi.smul_apply, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h_cont_hyp_236 : ContinuousOn (fun y => (IsExpLtPred φ ψ y : ℂ)⁻¹) Ω :=
    (continuous_ofReal.comp_continuousOn hwc).inv₀ fun y _ => Complex.ofReal_ne_zero.2 (cont_exp_lt_lem φ ψ y).ne'
  have h_norm_hyp_80 : ∀ y, ‖(IsExpLtPred φ ψ y : ℂ)⁻¹‖ = (IsExpLtPred φ ψ y)⁻¹ := fun y => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cont_exp_lt_lem φ ψ y)]
  have h_measurable_hyp_90 : MemLp (fun y => g y * (IsExpLtPred φ ψ y : ℂ)⁻¹) 2 (volume.restrict Ω) := by
    have hcont : ContinuousOn (fun y => g y * (IsExpLtPred φ ψ y : ℂ)⁻¹) Ω := matrix_linear_mem_lem_2216.mul h_cont_hyp_236
    have hmeas : AEStronglyMeasurable (fun y => g y * (IsExpLtPred φ ψ y : ℂ)⁻¹) (volume.restrict Ω) :=
      hcont.aestronglyMeasurable h_measurable_hyp_74
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    have : ∫⁻ y in Ω, ENNReal.ofReal (‖g y * (IsExpLtPred φ ψ y : ℂ)⁻¹‖ ^ 2) =
        mass_2 Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) := by
      unfold mass_2
      refine lintegral_congr fun y => ?_
      rw [norm_mul, mul_pow, h_norm_hyp_80, h_step_hyp_44462]
    rw [this]; exact hg
  set μ := volume.restrict Ω with hμ
  set G : Lp ℂ 2 μ := h_measurable_hyp_90.toLp _ with hG
  have h_step_hyp_42908 : ∀ θ : Fin n → Space2 n → ℂ, (∀ j, IsSuppSubsetPred4 Ω (θ j)) → MemLp (suppSumDef_2 φ ψ θ) 2 μ :=
    fun θ hθ => convex_measure_prop_of_cont_lem_8 h_step_hyp_61992 hφc h_step_hyp_23174 hθ
  let V : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {x | ∃ θ : Fin n → Space2 n → ℂ, ∃ hθ : ∀ j, IsSuppSubsetPred4 Ω (θ j), x = (h_step_hyp_42908 θ hθ).toLp _}
      add_mem' := by
        rintro x x' ⟨θ, hθ, rfl⟩ ⟨θ', h_step_hyp_27092, rfl⟩
        refine ⟨fun j z => θ j z + θ' j z, fun j => convex_measure_eq_lem_2062 (hθ j) (h_step_hyp_27092 j), ?_⟩
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y =>
          (convex_measure_eq_lem_3246 φ ψ (fun j => (hθ j).1) (fun j => (h_step_hyp_27092 j).1) y).symm)
      zero_mem' := by
        refine ⟨fun _ => 0, fun _ => convex_measure_eq_lem_6732, ?_⟩
        rw [← MemLp.toLp_zero]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by
          simp [suppSumDef_2, show (0 : Space2 n → ℂ) = fun _ => 0 from rfl, diff_eq_zero_lem])
        exact MemLp.zero
      smul_mem' := by
        rintro c x ⟨θ, hθ, rfl⟩
        refine ⟨fun j z => conj c * θ j z, fun j => convex_measure_eq_lem_1040 _ (hθ j), ?_⟩
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => (convex_measure_eq_lem_5284 φ ψ c (fun j => (hθ j).1) y).symm) }
  have hgd : ContDiffOn ℝ 1 g Ω := hD.1.of_le (by simp)
  have h_eq_hyp_322 : ∀ x ∈ V, ‖⟪x, G⟫_ℂ‖ ^ 2 ≤ 2 * (mass_2 Ω F (φ - 2 • ψ)).toReal * ‖x‖ ^ 2 := by
    rintro x ⟨θ, hθ, rfl⟩
    have hinner : ⟪(h_step_hyp_42908 θ hθ).toLp _, G⟫_ℂ = -∑ j, ∫ y, derivDef_32 g y (convexMeasureDef_898 j) * θ j y := by
      rw [MeasureTheory.L2.inner_def]
      calc ∫ y, ⟪((h_step_hyp_42908 θ hθ).toLp _ : Lp ℂ 2 μ) y, G y⟫_ℂ ∂μ
          = ∫ y in Ω, ∑ j, g y * derivDef_32 (θ j) y (convexMeasureDef_898 j) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (h_step_hyp_42908 θ hθ), MemLp.coeFn_toLp h_measurable_hyp_90] with y h1 h2
            rw [h1, h2, RCLike.inner_apply', suppSumDef_2, map_mul, conj_conj, Complex.conj_ofReal]
            have hc : (IsExpLtPred φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (cont_exp_lt_lem φ ψ y).ne'
            rw [show ∀ a b c : ℂ, c * a * (b * c⁻¹) = b * a * c * c⁻¹ from fun a b c => by ring,
              mul_inv_cancel_right₀ hc, Finset.mul_sum]
        _ = ∑ j, ∫ y in Ω, g y * derivDef_32 (θ j) y (convexMeasureDef_898 j) :=
            integral_finsetSum _ fun j _ => (integrable_eq_lem_22 h_step_hyp_61992 matrix_linear_mem_lem_2216 (hθ j) _).restrict
        _ = ∑ j, ∫ y, g y * derivDef_32 (θ j) y (convexMeasureDef_898 j) := Finset.sum_congr rfl fun j _ =>
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              rw [convex_measure_eq_zero_of_supp_lem (fun h => hy ((hθ j).2.2 h)), mul_zero]
        _ = -∑ j, ∫ y, derivDef_32 g y (convexMeasureDef_898 j) * θ j y := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ =>
              ConvexMeasureNs102.integral_eq_lem_348 h_step_hyp_61992 hgd (hθ j) _
    have hnorm : ‖((h_step_hyp_42908 θ hθ).toLp _ : Lp ℂ 2 μ)‖ ^ 2 =
        ∫ y in Ω, ‖∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
      rw [← norm_integral_eq_lem_22]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (h_step_hyp_42908 θ hθ)] with y h1
      rw [h1, suppSumDef_2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cont_exp_lt_lem φ ψ y),
        Complex.norm_conj, mul_pow, IsExpLtPred, ← Real.exp_nat_mul, mul_comm]
      congr 2; push_cast; ring
    rw [hinner, norm_neg, hnorm]
    exact ConvexMeasureNs812.convex_measure_prop_lem_1204 hW h_step_hyp_61992 hD hφ hψ h_le_hyp_790 η b h_step_hyp_27462 h_mem_hyp_1806 h_deg_mem_hyp_2 hf hM' θ hθ
  set hL := Vᗮ.starProjection G with h_step_hyp_1130
  have h_mem_hyp_1512 : hL ∈ Vᗮ := Vᗮ.starProjection_apply_mem G
  have hbound : ‖G - hL‖ ^ 2 ≤ 2 * (mass_2 Ω F (φ - 2 • ψ)).toReal :=
    MatrixLinearNs2000.norm_le_of_submodule_lem V G _ (by positivity) h_eq_hyp_322
  have h_integral_hyp_28 : ∀ θ, IsSuppSubsetPred4 Ω θ → ∀ j, ∫ y in Ω, (IsExpLtPred φ ψ y : ℂ) * hL y * derivDef_32 θ y (convexMeasureDef_898 j) = 0 := by
    intro θ hθ j
    have hθs : ∀ i, IsSuppSubsetPred4 Ω (if i = j then θ else 0) := fun i => by
      split_ifs
      · exact hθ
      · exact convex_measure_eq_lem_6732
    have hsum : ∀ y, ∑ i, derivDef_32 (if i = j then θ else 0) y (convexMeasureDef_898 i) = derivDef_32 θ y (convexMeasureDef_898 j) := fun y => by
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right_iff.2 (fun h => absurd h hij), show (0 : Space2 n → ℂ) = fun _ => 0 from rfl, diff_eq_zero_lem]) (by simp)]
      simp
    have h0 := (Submodule.mem_orthogonal V hL).1 h_mem_hyp_1512 _ ⟨_, hθs, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (h_step_hyp_42908 _ hθs)] with y h1
    rw [h1, RCLike.inner_apply', suppSumDef_2, hsum, map_mul, conj_conj, Complex.conj_ofReal]
    ring
  have hloc : LocallyIntegrableOn (fun y => (IsExpLtPred φ ψ y : ℂ) * hL y) Ω :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp hL).locallyIntegrable
      (by norm_num))).continuousOn_mul (continuous_ofReal.comp_continuousOn hwc) h_step_hyp_61992.isLocallyClosed
  obtain ⟨h, hdiff, hae⟩ := h_step_hyp_19226 n Ω _ h_step_hyp_61992 hloc h_integral_hyp_28
  refine ⟨h, hdiff, ?_⟩
  have hfin : mass_2 Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal (‖G - hL‖ ^ 2) := by
    rw [← norm_integral_eq_lem_22, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
      (ae_of_all _ fun _ => by positivity)]
    unfold mass_2
    refine lintegral_congr_ae ?_
    filter_upwards [hae, Lp.coeFn_sub G hL, MemLp.coeFn_toLp h_measurable_hyp_90] with y h1 h2 h3
    have hc : (IsExpLtPred φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (cont_exp_lt_lem φ ψ y).ne'
    have h_step_hyp_60178 : hL y = h y * (IsExpLtPred φ ψ y : ℂ)⁻¹ := by
      rw [← h1]; field_simp
    have h_eq_hyp_9622 : G y = g y * (IsExpLtPred φ ψ y : ℂ)⁻¹ := h3
    rw [h2]
    simp only [Pi.sub_apply]
    rw [h_eq_hyp_9622, h_step_hyp_60178, ← sub_mul, norm_mul, mul_pow, h_norm_hyp_80, h_step_hyp_44462]
    rfl
  rw [hfin]
  calc ENNReal.ofReal (‖G - hL‖ ^ 2) ≤ ENNReal.ofReal (2 * (mass_2 Ω F (φ - 2 • ψ)).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = 2 * mass_2 Ω F (φ - 2 • ψ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hM]; simp

end Arithmetic2.Hyperbolic
