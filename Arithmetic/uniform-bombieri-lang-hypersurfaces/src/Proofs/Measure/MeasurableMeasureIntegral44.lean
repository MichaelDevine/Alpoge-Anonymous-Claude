import Proofs.Convex.ConvexMeasureMvpolyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1835
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem measurable_sum_of_ennreal_lem (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {g : X → ℝ≥0∞} (hg : Measurable (U.Ω.domRestrict g)) : Measurable fun ξ => ∑' x : U.aux_sym_124 ξ, g x := by
  obtain ⟨c, r, h_step_36781⟩ := dist_i_union_eq_lem (mvpoly_eval_ne_zero_of_complex_lem_9 U.Δ)
  set T : AuxStruct22 n → ℝ≥0∞ := fun ξ => ∑' x : U.aux_sym_124 ξ, g x with hT
  have hball : ∀ k, Measurable fun ξ : ball (c k) (r k) => T ξ := fun k => by
    obtain ⟨σ, hσ, hbij⟩ := (sh n X U hU).2.2.1 (ball (c k) (r k)) isOpen_ball (convex_ball _ _)
      fun ξ hξ => (h_step_36781.subset (mem_iUnion_of_mem k hξ) :)
    have e : (fun ξ : ball (c k) (r k) => T ξ) =
        fun ξ : ball (c k) (r k) => ∑ i, U.Ω.domRestrict g ⟨σ i ξ, ((hσ i).2.2 ξ ξ.2).1⟩ :=
      funext fun ξ => sum_eq_of_ennreal_nnreal_lem_8 (hbij ξ ξ.2) g
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      hg.comp ((continuousOn_iff_continuous_domRestrict.1 (hσ i).2.1).subtype_mk _).measurable
  have aux_sym_6647 : Measurable fun ξ : ↥{ξ : AuxStruct22 n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ := by
    have e : (fun ξ : ↥{ξ : AuxStruct22 n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ) = fun _ => 0 := funext fun ξ => by
      have : IsEmpty (U.aux_sym_124 ξ) := isEmpty_coe_sort.2 (eq_of_mvpoly_eval_lem_2 hU (not_not.1 ξ.2))
      exact tsum_empty
    rw [e]
    exact measurable_const
  intro u hu
  have aux_sym_2433 : ∀ {s : Set (AuxStruct22 n)}, MeasurableSet s → Measurable (fun ξ : s => T ξ) → MeasurableSet (s ∩ T ⁻¹' u) :=
    fun hs h => by
      rw [← Subtype.image_preimage_coe]
      exact hs.subtype_image (h hu)
  rw [← univ_inter (T ⁻¹' u), ← union_compl_self {ξ : AuxStruct22 n | MvPolynomial.eval ξ U.Δ ≠ 0},
    union_inter_distrib_right]
  refine .union ?_ (aux_sym_2433 (mvpoly_eval_ne_zero_of_complex_lem_9 U.Δ).measurableSet.compl aux_sym_6647)
  rw [← h_step_36781, iUnion_inter]
  exact .iUnion fun k => aux_sym_2433 measurableSet_ball (hball k)

theorem integral_le_of_ennreal_nnreal_lem (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (u : AuxStruct22 n → ℝ≥0∞) :
    U.aux_sym_127 (fun x => u (U.p x)) ≤ U.aux_sym_377 * ∫⁻ ξ, u ξ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · have : IsEmpty (U.aux_sym_124 ξ) := isEmpty_coe_sort.2 (eq_of_mvpoly_eval_lem_2 hU hξ)
    simp
  · obtain ⟨r, hr, σ, -, hσ, hbij⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hξ
    have h_step_32563 := mem_ball_self (x := ξ) hr
    simp [sum_eq_of_ennreal_nnreal_lem_8 (hbij ξ h_step_32563) fun x => u (U.p x), fun i => ((hσ i).2.2 ξ h_step_32563).2]

omit [TopologicalSpace X] in
private theorem ennreal_nnreal_eq_lem_9 (A : Set U.Ω) :
    U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞)) = A.indicator 1 :=
  funext fun _ => indicator_image Subtype.val_injective

omit [TopologicalSpace X] in
private theorem indicator_eq_of_measurable_measure_lem [MeasurableSpace U.Ω] {μ : Measure U.Ω}
    (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.aux_sym_127 g = ∫⁻ x, g x.1 ∂μ) {A : Set U.Ω}
    (hA : MeasurableSet A) : μ A = U.aux_sym_127 ((Subtype.val '' A).indicator 1) := by
  rw [hμ _ (ennreal_nnreal_eq_lem_9 A ▸ measurable_one.indicator hA), ← lintegral_indicator_one hA,
    ← ennreal_nnreal_eq_lem_9 A]
  rfl

theorem measure_eq_lem_13 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) [MeasurableSpace U.Ω] [BorelSpace U.Ω] :
    ∃ μ : Measure U.Ω, ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.aux_sym_127 g = ∫⁻ x, g x.1 ∂μ := by
  let κ : AuxStruct22 n → Measure U.Ω := fun ξ => Measure.sum fun x : U.aux_sym_124 ξ => Measure.dirac ⟨x.1, x.2.1⟩
  have hκ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → ∀ ξ, ∫⁻ x, g x.1 ∂κ ξ = ∑' x : U.aux_sym_124 ξ, g x :=
    fun g hg ξ => by
      rw [lintegral_sum_measure]
      exact tsum_congr fun x => lintegral_dirac' _ hg
  have hm : Measurable κ := Measure.measurable_of_measurable_coe _ fun A hA => by
    have hA' : Measurable (U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞))) :=
      ennreal_nnreal_eq_lem_9 A ▸ measurable_one.indicator hA
    convert measurable_sum_of_ennreal_lem sh hU hA' using 2 with ξ
    rw [← hκ _ hA', ← lintegral_indicator_one hA, ← ennreal_nnreal_eq_lem_9 A]
    rfl
  refine ⟨Measure.bind volume κ, fun g hg => ?_⟩
  exact (lintegral_congr fun ξ => (hκ g hg ξ).symm).trans
    (Measure.lintegral_bind hm.aemeasurable hg.aemeasurable).symm

theorem of_measurable_measure_lem (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.aux_sym_127 g = ∫⁻ x, g x.1 ∂μ) :
    IsLocallyFiniteMeasure μ := by
  have hp : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.1 (sh n X U hU).1
  refine ⟨fun x => ⟨U.Ω.domRestrict U.p ⁻¹' ball (U.p x) 1,
    (isOpen_ball.preimage hp).mem_nhds (mem_ball_self one_pos), ?_⟩⟩
  have hu : Measurable ((ball (U.p x) 1).indicator (1 : AuxStruct22 n → ℝ≥0∞)) := measurable_one.indicator measurableSet_ball
  have key := integral_le_of_ennreal_nnreal_lem sh hU ((ball (U.p x) 1).indicator 1)
  rw [hμ (fun y => (ball (U.p x) 1).indicator 1 (U.p y)) (hu.comp hp.measurable),
    lintegral_indicator_one measurableSet_ball] at key
  rw [← lintegral_indicator_one (hp.measurable measurableSet_ball)]
  exact lt_of_le_of_lt key (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)

theorem of_measurable_measure_lem_5 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.aux_sym_127 g = ∫⁻ x, g x.1 ∂μ) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun W hW ⟨x, hx⟩ => ?_⟩
  obtain ⟨r, hr, σ, hσ, h_step_28580⟩ := dist_eq_lem_52 sh hU x.2
  have hnhds : σ ⁻¹' (Subtype.val '' W) ∈ 𝓝 (U.p x) := by
    rw [← mem_map, nhds_eq_lem_4 sh hU hσ (mem_ball_self hr), h_step_28580, ← map_nhds_subtype_val]
    exact image_mem_map (hW.mem_nhds hx)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hnhds (ball_mem_nhds _ hr))
  rw [indicator_eq_of_measurable_measure_lem hμ hW.measurableSet]
  refine ((measure_ball_pos volume (U.p x) hε).trans_le ?_).ne'
  rw [← lintegral_indicator_one measurableSet_ball]
  refine lintegral_mono fun ξ => indicator_apply_le' (fun hξ => ?_) fun _ => zero_le
  refine le_trans ?_ (ENNReal.le_tsum (⟨σ ξ, hσ.2.2 ξ (hsub hξ).2⟩ : U.aux_sym_124 ξ))
  exact (indicator_of_mem (show σ ξ ∈ Subtype.val '' W from (hsub hξ).1) (1 : X → ℝ≥0∞)).ge

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1835
