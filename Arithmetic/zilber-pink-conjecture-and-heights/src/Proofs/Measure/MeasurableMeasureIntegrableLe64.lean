module

public import Proofs.Measure.MeasurableMeasureIntegrable148
public import Proofs.Measure.MeasureIntegrableIntegralLe41

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

private theorem measure_le_lem_5 (x : aux_sym_6440 L) :
    (fun a => val (x.step a) - if a ≤ 0 then aux_sym_127 L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then aux_sym_127 L else 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
  simp only [ha.le_iff_lt]

theorem integrable_lt_lem (x : aux_sym_6440 L) :
    Integrable fun a => val (x.step a) - if a < 0 then aux_sym_127 L else 0 := by
  have h := integrable_le_lem_2 (⊤ : L) x
  simp only [top_inf_eq] at h
  exact h.congr (measure_le_lem_5 x)

theorem integral_lt_lem_2 (x : aux_sym_6440 L) :
    x.aux_sym_181 = ∫ a, (val (x.step a) - if a < 0 then aux_sym_127 L else 0) := by
  have h := integral_le_lem_47 (⊤ : L) x
  rw [aux_eq_lem_4087, aux_eq_lem_2372, one_mul] at h
  rw [h, ← integral_congr_ae (measure_le_lem_5 x)]
  simp only [top_inf_eq, aux_sym_127]

theorem aux_le_lem_7189 {x y : aux_sym_6440 L} (h : ∀ a, x.step a ≤ y.step a) : x.aux_sym_181 ≤ y.aux_sym_181 := by
  rw [integral_lt_lem_2, integral_lt_lem_2]
  exact integral_mono (integrable_lt_lem x) (integrable_lt_lem y) fun a =>
    sub_le_sub_right (aux_sym_6440.aux_sym_5520 (h a)) _

theorem integrable_lem_73 (x y : aux_sym_6440 L) : Integrable fun a => rel (x.step a) (y.step a) := by
  refine ((integrable_lt_lem x).norm.add (integrable_lt_lem y).norm).mono'
    ((Antitone.measurable fun _ _ h => aux_sym_6440.aux_sym_5520 (x.anti h)).sub (Antitone.measurable
      fun _ _ h => aux_sym_6440.aux_sym_5520 (inf_le_inf (x.anti h) (y.anti h)))).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (aux_le_lem_9282 _ _)]
  split_ifs
  · rw [aux_eq_lem_12754]
    linarith [neg_abs_le (val (y.step a) - aux_sym_127 L), abs_nonneg (val (x.step a) - aux_sym_127 L),
      aux_sym_6440.aux_sym_630 (x.step a ⊔ y.step a)]
  · unfold AuxStruct315.rel
    linarith [le_abs_self (val (x.step a) - 0), abs_nonneg (val (y.step a) - 0),
      aux_sym_6440.aux_sym_10201 (x.step a ⊓ y.step a)]

theorem integral_dist_le_lem_6 (hm : aux_sym_127 L = 1) (x y : aux_sym_6440 L) :
    ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  rw [← integral_eq_lem_107]
  have hf2 : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (aux_decl_825 x y) :=
    ((aux_lem_11108 x y).sub (aux_lem_1879 x y)).integrable_sq
  have bound : ∀ t > 0, ∫ p, max (p.1 - p.2) 0 ∂aux_decl_825 x y ≤ (dist x y ^ 2 / t + t) / 2 := by
    intro t ht
    have hg : Integrable (fun p : ℝ × ℝ => ((p.1 - p.2) ^ 2 / t + t) / 2) (aux_decl_825 x y) :=
      ((hf2.div_const t).add (integrable_const t)).div_const 2
    calc ∫ p, max (p.1 - p.2) 0 ∂aux_decl_825 x y ≤ ∫ p, ((p.1 - p.2) ^ 2 / t + t) / 2 ∂aux_decl_825 x y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun p => le_max_right _ _) hg
            (Eventually.of_forall fun p => ?_)
          refine max_le ?_ (by positivity)
          rw [le_div_iff₀ two_pos, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
          nlinarith [sq_nonneg (p.1 - p.2 - t)]
      _ = (dist x y ^ 2 / t + t) / 2 := by
          rw [integral_div, integral_add (hf2.div_const t) (integrable_const t), integral_div,
            integral_const, ← aux_sym_4449, aux_eq_lem_11026, hm, one_smul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 ≤ dist x y := dist_nonneg
  have : dist x y ^ 2 / (dist x y + ε) ≤ dist x y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith [bound (dist x y + ε) (by positivity)]

theorem continuous_lem_199 (x : aux_sym_6440 L) {a : ℝ} (ha : x.aux_decl_3 {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨continuousWithinAt_Iio_iff_Iic.mp (tendsto_nhds_lem_297 x a), ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hI : (⋂ r > a, Iio r) = Iic a := by ext; simp [forall_gt_iff_le]
  have key := tendsto_measure_biInter_gt (μ := x.aux_decl_3) (s := Iio) (a := a)
    (fun r _ => measurableSet_Iio.nullMeasurableSet) (fun i j _ hij => Iio_subset_Iio hij)
    ⟨a + 1, by linarith, measure_ne_top _ _⟩
  rw [hI, ← measure_congr (Iio_ae_eq_Iic' ha)] at key
  simpa only [ContinuousWithinAt, Function.comp_def, ← measureReal_def, aux_eq_lem_10225, sub_sub_cancel]
    using (tendsto_const_nhds (x := aux_sym_127 L)).sub
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key)

theorem tendsto_nhds_lem_78 (y : aux_sym_6440 L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  obtain ⟨b, hb, lim⟩ :=
    AuxStruct315.down (fun n : ℕ => y.step n) (fun m n h => y.anti (Nat.cast_le.mpr h))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact aux_sym_6440.aux_sym_10201 _⟩
  have : b = ⊥ := by
    rw [eq_bot_iff, ← y.bot]
    exact le_iInf fun a => (hb ⌈a⌉₊).trans (y.anti (Nat.le_ceil a))
  rwa [this, aux_sym_7861.val_bot] at lim

private theorem eq_of_tendsto_eventually_lem_4 {M : Type*} [Lattice M] [AuxStruct315 M] {P Q : M} (h : P ≤ Q) {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → ℝ} (hu : Tendsto u l (𝓝 0))
    (hb : ∀ᶠ i in l, val Q - val P ≤ u i) : P = Q :=
  AuxStruct315.aux_eq_lem_1841 h (by linarith [ge_of_tendsto hu hb])

theorem of_sum_lem_3 {L' : Type*} [aux_sym_7861 L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'}
    (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → aux_sym_6440 L) :
    AuxNs639 fun a => f fun i => (y i).step a := by
  have hs : Antitone fun a => f fun i => (y i).step a := fun a b hab => mono fun i => (y i).anti hab
  have aux_sym_4595 : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun _ _ hab => aux_sym_6440.aux_sym_5520 (hs hab)
  have hlo : ∀ U, val (f U) ≤ ∑ i, val (U i) := fun U => by
    simpa only [bot, Pi.bot_apply, aux_sym_7861.val_bot, sub_zero] using short U ⊥ bot_le
  have hhi : ∀ U, aux_sym_127 L' - val (f U) ≤ ∑ i, (aux_sym_127 L - val (U i)) := fun U => by
    simpa only [top, Pi.top_apply, aux_sym_127] using short ⊤ U le_top
  refine ⟨hs, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_of_tendsto_eventually_lem_4 (le_iInf₂ fun b hb => hs (le_of_lt hb)) (l := 𝓝[<] a)
      (u := fun b => ∑ i, (val ((y i).step b) - val ((y i).step a))) ?_
      (eventually_nhdsWithin_of_forall fun b hb => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_nhds_lem_297 (y i) a).sub_const (val ((y i).step a))
    · linarith [aux_sym_6440.aux_sym_5520 (iInf₂_le b hb : (⨅ c ∈ Iio a, f fun i => (y i).step c) ≤ _),
        short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)]
  · refine eq_of_tendsto_eventually_lem_4 le_top (l := atTop)
      (u := fun n : ℕ => ∑ i, (aux_sym_127 L - val ((y i).step (-n)))) ?_
      (Eventually.of_forall fun n => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_const_nhds (x := aux_sym_127 L)).sub (tendsto_nhds_lem_126 (y i))
    · have := hhi fun i => (y i).step (-n)
      unfold aux_sym_127 at *
      linarith [aux_sym_6440.aux_sym_5520 (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · refine (eq_of_tendsto_eventually_lem_4 bot_le (l := atTop)
      (u := fun n : ℕ => ∑ i, val ((y i).step n)) ?_ (Eventually.of_forall fun n => ?_)).symm
    · simpa using tendsto_finsetSum Finset.univ fun i _ => tendsto_nhds_lem_78 (y i)
    · rw [aux_sym_7861.val_bot]
      linarith [aux_sym_6440.aux_sym_5520 (iInf_le (fun a => f fun i => (y i).step a) n),
        hlo fun i => (y i).step n]
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_fld.norm)
      (measurable_id'.mul aux_sym_4595).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (aux_sym_6440.aux_sym_10201 _)]
    exact mul_le_mul_of_nonneg_left ((hlo _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_fld_2.norm)
      (measurable_id'.mul (measurable_const.sub aux_sym_4595)).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (aux_sym_6440.aux_sym_630 _))]
    exact mul_le_mul_of_nonneg_left ((hhi _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)

end aux_sym_6440
end aux_sym_4249
