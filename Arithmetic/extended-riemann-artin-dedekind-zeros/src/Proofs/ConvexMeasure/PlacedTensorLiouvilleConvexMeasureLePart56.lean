module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart39

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_le_lem_1100 (x : FilteredRingGrading L) :
    (fun a => val (x.step a) - if a ≤ 0 then mass_2 L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then mass_2 L else 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
  simp only [ha.le_iff_lt]

theorem integrable_integral_lt_lem (x : FilteredRingGrading L) :
    Integrable fun a => val (x.step a) - if a < 0 then mass_2 L else 0 := by
  have h := integrable_le_lem_4 (⊤ : L) x
  simp only [top_inf_eq] at h
  exact h.congr (convex_measure_le_lem_1100 x)

theorem integral_le_lem_112 (x : FilteredRingGrading L) :
    x.integrable_integral_eq_of_tendsto_lem = ∫ a, (val (x.step a) - if a < 0 then mass_2 L else 0) := by
  have h := integral_le_lem_134 (⊤ : L) x
  rw [abs_eq_zero_lem_96, convex_measure_eq_lem_1096, one_mul] at h
  rw [h, ← integral_congr_ae (convex_measure_le_lem_1100 x)]
  simp only [top_inf_eq, mass_2]

theorem integrable_le_lem_14 {x y : FilteredRingGrading L} (h : ∀ a, x.step a ≤ y.step a) : x.integrable_integral_eq_of_tendsto_lem ≤ y.integrable_integral_eq_of_tendsto_lem := by
  rw [integral_le_lem_112, integral_le_lem_112]
  exact integral_mono (integrable_integral_lt_lem x) (integrable_integral_lt_lem y) fun a =>
    sub_le_sub_right (FilteredRingGrading.convex_measure_le_lem_2072 (h a)) _

theorem integrable_eq_lem_178 (x y : FilteredRingGrading L) : Integrable fun a => rel (x.step a) (y.step a) := by
  refine ((integrable_integral_lt_lem x).norm.add (integrable_integral_lt_lem y).norm).mono'
    ((Antitone.measurable fun _ _ h => FilteredRingGrading.convex_measure_le_lem_2072 (x.anti h)).sub (Antitone.measurable
      fun _ _ h => FilteredRingGrading.convex_measure_le_lem_2072 (inf_le_inf (x.anti h) (y.anti h)))).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (convex_measure_le_lem_3808 _ _)]
  split_ifs
  · rw [convex_measure_eq_zero_lem_872]
    linarith [neg_abs_le (val (y.step a) - mass_2 L), abs_nonneg (val (x.step a) - mass_2 L),
      FilteredRingGrading.convex_measure_le_lem_156 (x.step a ⊔ y.step a)]
  · unfold ConvexMeasureNs2062.rel
    linarith [le_abs_self (val (x.step a) - 0), abs_nonneg (val (y.step a) - 0),
      FilteredRingGrading.convex_measure_le_lem_4022 (x.step a ⊓ y.step a)]

theorem integral_le_lem_114 (hm : mass_2 L = 1) (x y : FilteredRingGrading L) :
    ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  rw [← integral_eq_lem_412]
  have hf2 : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (complex_analytic_eq_lem_698 x y) :=
    ((convex_measure_eq_lem_2558 x y).sub (convex_measure_eq_lem_464 x y)).integrable_sq
  have bound : ∀ t > 0, ∫ p, max (p.1 - p.2) 0 ∂complex_analytic_eq_lem_698 x y ≤ (dist x y ^ 2 / t + t) / 2 := by
    intro t ht
    have hg : Integrable (fun p : ℝ × ℝ => ((p.1 - p.2) ^ 2 / t + t) / 2) (complex_analytic_eq_lem_698 x y) :=
      ((hf2.div_const t).add (integrable_const t)).div_const 2
    calc ∫ p, max (p.1 - p.2) 0 ∂complex_analytic_eq_lem_698 x y ≤ ∫ p, ((p.1 - p.2) ^ 2 / t + t) / 2 ∂complex_analytic_eq_lem_698 x y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun p => le_max_right _ _) hg
            (Eventually.of_forall fun p => ?_)
          refine max_le ?_ (by positivity)
          rw [le_div_iff₀ two_pos, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
          nlinarith [sq_nonneg (p.1 - p.2 - t)]
      _ = (dist x y ^ 2 / t + t) / 2 := by
          rw [integral_div, integral_add (hf2.div_const t) (integrable_const t), integral_div,
            integral_const, ← integral_eq_lem_174, measurable_eq_lem_174, hm, one_smul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 ≤ dist x y := dist_nonneg
  have : dist x y ^ 2 / (dist x y + ε) ≤ dist x y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith [bound (dist x y + ε) (by positivity)]

theorem cont_eq_lem_342 (x : FilteredRingGrading L) {a : ℝ} (ha : x.schemes_curves_eq_lem_2 {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨continuousWithinAt_Iio_iff_Iic.mp (tendsto_lt_lem_12 x a), ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hI : (⋂ r > a, Iio r) = Iic a := by ext; simp [forall_gt_iff_le]
  have key := tendsto_measure_biInter_gt (μ := x.schemes_curves_eq_lem_2) (s := Iio) (a := a)
    (fun r _ => measurableSet_Iio.nullMeasurableSet) (fun i j _ hij => Iio_subset_Iio hij)
    ⟨a + 1, by linarith, measure_ne_top _ _⟩
  rw [hI, ← measure_congr (Iio_ae_eq_Iic' ha)] at key
  simpa only [ContinuousWithinAt, Function.comp_def, ← measureReal_def, integrable_integral_lt_lem_4, sub_sub_cancel]
    using (tendsto_const_nhds (x := mass_2 L)).sub
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key)

theorem tendsto_eq_lem_144 (y : FilteredRingGrading L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  obtain ⟨b, hb, lim⟩ :=
    ConvexMeasureNs2062.down (fun n : ℕ => y.step n) (fun m n h => y.anti (Nat.cast_le.mpr h))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact FilteredRingGrading.convex_measure_le_lem_4022 _⟩
  have : b = ⊥ := by
    rw [eq_bot_iff, ← y.bot]
    exact le_iInf fun a => (hb ⌈a⌉₊).trans (y.anti (Nat.le_ceil a))
  rwa [this, CoreArithmeticExtendNs4.val_bot] at lim

private theorem convex_measure_eq_of_tendsto_lem_4 {M : Type*} [Lattice M] [ConvexMeasureNs2062 M] {P Q : M} (h : P ≤ Q) {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → ℝ} (hu : Tendsto u l (𝓝 0))
    (hb : ∀ᶠ i in l, val Q - val P ≤ u i) : P = Q :=
  ConvexMeasureNs2062.convex_measure_le_lem_460 h (by linarith [ge_of_tendsto hu hb])

theorem convex_measure_eq_of_mono_sum_lem {L' : Type*} [CoreArithmeticExtendNs4 L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'}
    (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → FilteredRingGrading L) :
    ConvexMeasureRingNs fun a => f fun i => (y i).step a := by
  have hs : Antitone fun a => f fun i => (y i).step a := fun a b hab => mono fun i => (y i).anti hab
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun _ _ hab => FilteredRingGrading.convex_measure_le_lem_2072 (hs hab)
  have hlo : ∀ U, val (f U) ≤ ∑ i, val (U i) := fun U => by
    simpa only [bot, Pi.bot_apply, CoreArithmeticExtendNs4.val_bot, sub_zero] using short U ⊥ bot_le
  have hhi : ∀ U, mass_2 L' - val (f U) ≤ ∑ i, (mass_2 L - val (U i)) := fun U => by
    simpa only [top, Pi.top_apply, mass_2] using short ⊤ U le_top
  refine ⟨hs, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine convex_measure_eq_of_tendsto_lem_4 (le_iInf₂ fun b hb => hs (le_of_lt hb)) (l := 𝓝[<] a)
      (u := fun b => ∑ i, (val ((y i).step b) - val ((y i).step a))) ?_
      (eventually_nhdsWithin_of_forall fun b hb => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_lt_lem_12 (y i) a).sub_const (val ((y i).step a))
    · linarith [FilteredRingGrading.convex_measure_le_lem_2072 (iInf₂_le b hb : (⨅ c ∈ Iio a, f fun i => (y i).step c) ≤ _),
        short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)]
  · refine convex_measure_eq_of_tendsto_lem_4 le_top (l := atTop)
      (u := fun n : ℕ => ∑ i, (mass_2 L - val ((y i).step (-n)))) ?_
      (Eventually.of_forall fun n => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_const_nhds (x := mass_2 L)).sub (tendsto_mono_eq_lem (y i))
    · have := hhi fun i => (y i).step (-n)
      unfold mass_2 at *
      linarith [FilteredRingGrading.convex_measure_le_lem_2072 (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · refine (convex_measure_eq_of_tendsto_lem_4 bot_le (l := atTop)
      (u := fun n : ℕ => ∑ i, val ((y i).step n)) ?_ (Eventually.of_forall fun n => ?_)).symm
    · simpa using tendsto_finsetSum Finset.univ fun i _ => tendsto_eq_lem_144 (y i)
    · rw [CoreArithmeticExtendNs4.val_bot]
      linarith [FilteredRingGrading.convex_measure_le_lem_2072 (iInf_le (fun a => f fun i => (y i).step a) n),
        hlo fun i => (y i).step n]
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_eq_fld.norm)
      (measurable_id'.mul polynomial_rings_eq_of_mvpoly_poly_lem_560).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (FilteredRingGrading.convex_measure_le_lem_4022 _)]
    exact mul_le_mul_of_nonneg_left ((hlo _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_eq_fld_6.norm)
      (measurable_id'.mul (measurable_const.sub polynomial_rings_eq_of_mvpoly_poly_lem_560)).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (FilteredRingGrading.convex_measure_le_lem_156 _))]
    exact mul_le_mul_of_nonneg_left ((hhi _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)

end FilteredRingGrading
end PlacedTensorLiouville
