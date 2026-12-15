import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs548
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem convex_measure_prop_of_measurable_sum_lem_2 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {g : X → ℝ≥0∞} (hg : Measurable (U.Ω.domRestrict g)) : Measurable fun ξ => ∑' x : U.abs_le_lem_6 ξ, g x := by
  obtain ⟨c, r, h_step_hyp_41694⟩ := complex_analytic_exists_lem_70 (mvpoly_poly_abs_exists_lem_8 U.Δ)
  set T : Space2 n → ℝ≥0∞ := fun ξ => ∑' x : U.abs_le_lem_6 ξ, g x with hT
  have hball : ∀ k, Measurable fun ξ : ball (c k) (r k) => T ξ := fun k => by
    obtain ⟨σ, hσ, hbij⟩ := (sh n X U hU).2.2.1 (ball (c k) (r k)) isOpen_ball (convex_ball _ _)
      fun ξ hξ => (h_step_hyp_41694.subset (mem_iUnion_of_mem k hξ) :)
    have e : (fun ξ : ball (c k) (r k) => T ξ) =
        fun ξ : ball (c k) (r k) => ∑ i, U.Ω.domRestrict g ⟨σ i ξ, ((hσ i).2.2 ξ ξ.2).1⟩ :=
      funext fun ξ => mvpoly_poly_sum_eq_zero_lem (hbij ξ ξ.2) g
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      hg.comp ((continuousOn_iff_continuous_domRestrict.1 (hσ i).2.1).subtype_mk _).measurable
  have witt_subspace_eq_zero_lem_174 : Measurable fun ξ : ↥{ξ : Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ := by
    have e : (fun ξ : ↥{ξ : Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ) = fun _ => 0 := funext fun ξ => by
      have : IsEmpty (U.abs_le_lem_6 ξ) := isEmpty_coe_sort.2 (mvpoly_poly_exists_lem_96 hU (not_not.1 ξ.2))
      exact tsum_empty
    rw [e]
    exact measurable_const
  intro u hu
  have abs_exists_lem_108 : ∀ {s : Set (Space2 n)}, MeasurableSet s → Measurable (fun ξ : s => T ξ) → MeasurableSet (s ∩ T ⁻¹' u) :=
    fun hs h => by
      rw [← Subtype.image_preimage_coe]
      exact hs.subtype_image (h hu)
  rw [← univ_inter (T ⁻¹' u), ← union_compl_self {ξ : Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0},
    union_inter_distrib_right]
  refine .union ?_ (abs_exists_lem_108 (mvpoly_poly_abs_exists_lem_8 U.Δ).measurableSet.compl witt_subspace_eq_zero_lem_174)
  rw [← h_step_hyp_41694, iUnion_inter]
  exact .iUnion fun k => abs_exists_lem_108 measurableSet_ball (hball k)

theorem integral_le_lem_160 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (u : Space2 n → ℝ≥0∞) :
    U.mass_2 (fun x => u (U.p x)) ≤ U.deg_ne_lem * ∫⁻ ξ, u ξ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · have : IsEmpty (U.abs_le_lem_6 ξ) := isEmpty_coe_sort.2 (mvpoly_poly_exists_lem_96 hU hξ)
    simp
  · obtain ⟨r, hr, σ, -, hσ, hbij⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hξ
    have h_mem_hyp_2520 := mem_ball_self (x := ξ) hr
    simp [mvpoly_poly_sum_eq_zero_lem (hbij ξ h_mem_hyp_2520) fun x => u (U.p x), fun i => ((hσ i).2.2 ξ h_mem_hyp_2520).2]

omit [TopologicalSpace X] in
private theorem convex_measure_eq_lem_4714 (A : Set U.Ω) :
    U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞)) = A.indicator 1 :=
  funext fun _ => indicator_image Subtype.val_injective

omit [TopologicalSpace X] in
private theorem convex_measure_eq_of_measurable_integral_lem [MeasurableSpace U.Ω] {μ : Measure U.Ω}
    (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.mass_2 g = ∫⁻ x, g x.1 ∂μ) {A : Set U.Ω}
    (hA : MeasurableSet A) : μ A = U.mass_2 ((Subtype.val '' A).indicator 1) := by
  rw [hμ _ (convex_measure_eq_lem_4714 A ▸ measurable_one.indicator hA), ← lintegral_indicator_one hA,
    ← convex_measure_eq_lem_4714 A]
  rfl

theorem integrable_integral_eq_of_convex_tendsto_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) [MeasurableSpace U.Ω] [BorelSpace U.Ω] :
    ∃ μ : Measure U.Ω, ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.mass_2 g = ∫⁻ x, g x.1 ∂μ := by
  let κ : Space2 n → Measure U.Ω := fun ξ => Measure.sum fun x : U.abs_le_lem_6 ξ => Measure.dirac ⟨x.1, x.2.1⟩
  have hκ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → ∀ ξ, ∫⁻ x, g x.1 ∂κ ξ = ∑' x : U.abs_le_lem_6 ξ, g x :=
    fun g hg ξ => by
      rw [lintegral_sum_measure]
      exact tsum_congr fun x => lintegral_dirac' _ hg
  have hm : Measurable κ := Measure.measurable_of_measurable_coe _ fun A hA => by
    have hA' : Measurable (U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞))) :=
      convex_measure_eq_lem_4714 A ▸ measurable_one.indicator hA
    convert convex_measure_prop_of_measurable_sum_lem_2 sh hU hA' using 2 with ξ
    rw [← hκ _ hA', ← lintegral_indicator_one hA, ← convex_measure_eq_lem_4714 A]
    rfl
  refine ⟨Measure.bind volume κ, fun g hg => ?_⟩
  exact (lintegral_congr fun ξ => (hκ g hg ξ).symm).trans
    (Measure.lintegral_bind hm.aemeasurable hg.aemeasurable).symm

theorem convex_measure_finite_of_measurable_integral_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.mass_2 g = ∫⁻ x, g x.1 ∂μ) :
    IsLocallyFiniteMeasure μ := by
  have hp : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.1 (sh n X U hU).1
  refine ⟨fun x => ⟨U.Ω.domRestrict U.p ⁻¹' ball (U.p x) 1,
    (isOpen_ball.preimage hp).mem_nhds (mem_ball_self one_pos), ?_⟩⟩
  have hu : Measurable ((ball (U.p x) 1).indicator (1 : Space2 n → ℝ≥0∞)) := measurable_one.indicator measurableSet_ball
  have key := integral_le_lem_160 sh hU ((ball (U.p x) 1).indicator 1)
  rw [hμ (fun y => (ball (U.p x) 1).indicator 1 (U.p y)) (hu.comp hp.measurable),
    lintegral_indicator_one measurableSet_ball] at key
  rw [← lintegral_indicator_one (hp.measurable measurableSet_ball)]
  exact lt_of_le_of_lt key (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)

theorem convex_measure_prop_of_measurable_integral_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.mass_2 g = ∫⁻ x, g x.1 ∂μ) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun W hW ⟨x, hx⟩ => ?_⟩
  obtain ⟨r, hr, σ, hσ, h_step_hyp_32424⟩ := convex_measure_exists_lem_188 sh hU x.2
  have hnhds : σ ⁻¹' (Subtype.val '' W) ∈ 𝓝 (U.p x) := by
    rw [← mem_map, convex_measure_eq_lem_6402 sh hU hσ (mem_ball_self hr), h_step_hyp_32424, ← map_nhds_subtype_val]
    exact image_mem_map (hW.mem_nhds hx)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hnhds (ball_mem_nhds _ hr))
  rw [convex_measure_eq_of_measurable_integral_lem hμ hW.measurableSet]
  refine ((measure_ball_pos volume (U.p x) hε).trans_le ?_).ne'
  rw [← lintegral_indicator_one measurableSet_ball]
  refine lintegral_mono fun ξ => indicator_apply_le' (fun hξ => ?_) fun _ => zero_le
  refine le_trans ?_ (ENNReal.le_tsum (⟨σ ξ, hσ.2.2 ξ (hsub hξ).2⟩ : U.abs_le_lem_6 ξ))
  exact (indicator_of_mem (show σ ξ ∈ Subtype.val '' W from (hsub hξ).1) (1 : X → ℝ≥0∞)).ge

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs548
