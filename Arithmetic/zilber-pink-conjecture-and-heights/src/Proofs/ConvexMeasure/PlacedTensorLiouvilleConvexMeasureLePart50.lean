module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart74
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace Chain2
open ConvexMeasureNs1242 ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

theorem convex_measure_le_lem_4006 (F G : Chain2 L) (r : ℝ) : 0 ≤ coeffAbsSumDef F G r := convex_measure_le_lem_3808 _ _

theorem integral_eq_lem_276 (F G : Chain2 L) : Antitone (coeffAbsSumDef F G) :=
  fun _ _ h => convex_measure_le_lem_3936 _ (G.mono_eq_lem_100 h)

theorem integral_eq_lem_174 (F G : Chain2 L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (coeffAbsSumDef F G r + coeffAbsSumDef G F r) := by
  rw [integral_eq_lem_128, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (convex_measure_le_lem_4006 F G r) (convex_measure_le_lem_4006 G F r)))]

theorem mono_eq_lem_70 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ConvexMeasureNs1242.shift s a) :
    Monotone fun s => ConvexMeasureNs1242.shift s a := fun s t h => by
  simpa [← ConvexMeasureNs1242.shift_add] using (ConvexMeasureNs1242.shift s).monotone (ha (t - s) (sub_nonneg.2 h))

theorem integrable_eq_lem_190 (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ConvexMeasureNs1242.shift s a)
    {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ConvexMeasureNs1242.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ConvexMeasureNs1242.shift r a)) (Ioi 0) :=
  hf.mono' (Antitone.measurable fun _ _ h =>
    convex_measure_le_lem_3936 x (mono_eq_lem_70 ha h)).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (convex_measure_le_lem_3808 _ _)).trans_le (h r))

theorem convex_measure_le_lem_552 (F G : Chain2 L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊓ G.pt ≤ ConvexMeasureNs1242.shift s (F.pt ⊓ G.pt) :=
  (inf_le_inf (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_inf _ _ _).symm

theorem convex_measure_le_lem_890 (F G : Chain2 L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊔ G.pt ≤ ConvexMeasureNs1242.shift s (F.pt ⊔ G.pt) :=
  (sup_le_sup (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_sup _ _ _).symm

def convex_measure_prop_lem_8 (F G : Chain2 L) : Chain2 L where
  pt := F.pt ⊓ G.pt
  chain := convex_measure_le_lem_552 F G
  integrable_eq_fld_4 := integrable_eq_lem_190 _ ConvexMeasureNs1242.prop_fld_2278 F.integrable_eq_fld_4 fun _ => convex_measure_le_lem_2076 inf_le_left _
  integrable_eq_fld_2 := integrable_eq_lem_190 _ (convex_measure_le_lem_552 F G) (Integrable.add F.integrable_eq_fld_2 G.integrable_eq_fld_2) fun _ =>
    (congrArg (rel _) (OrderIso.map_inf _ _ _)).trans_le (core_arithmetic_le_lem_3182 _ _ _)

def abs_eq_lem_14 (F G : Chain2 L) : Chain2 L where
  pt := F.pt ⊔ G.pt
  chain := convex_measure_le_lem_890 F G
  integrable_eq_fld_4 := integrable_eq_lem_190 _ ConvexMeasureNs1242.prop_fld_2278 (Integrable.add F.integrable_eq_fld_4 G.integrable_eq_fld_4)
    fun _ => convex_measure_le_lem_306 _ _ _
  integrable_eq_fld_2 := integrable_eq_lem_190 _ (convex_measure_le_lem_890 F G) F.integrable_eq_fld_2
    fun r => convex_measure_le_lem_3936 _ ((ConvexMeasureNs1242.shift r).monotone le_sup_left)

@[simp] theorem convex_measure_eq_lem_3744 (F G : Chain2 L) : (F.convex_measure_prop_lem_8 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem convex_measure_le_lem_2934 (F G : Chain2 L) : (F.abs_eq_lem_14 G).pt = F.pt ⊔ G.pt := rfl

private theorem convex_measure_le_lem_1538 (H A B : Chain2 L) (r : ℝ) :
    coeffAbsSumDef H (A.abs_eq_lem_14 B) r + coeffAbsSumDef (A.abs_eq_lem_14 B) H r + (coeffAbsSumDef H (A.convex_measure_prop_lem_8 B) r + coeffAbsSumDef (A.convex_measure_prop_lem_8 B) H r) ≤
      coeffAbsSumDef H A r + coeffAbsSumDef A H r + (coeffAbsSumDef H B r + coeffAbsSumDef B H r) := by
  simp only [coeffAbsSumDef, rel, convex_measure_le_lem_2934, convex_measure_eq_lem_3744, OrderIso.map_sup, OrderIso.map_inf,
    inf_comm _ (ConvexMeasureNs1242.shift r H.pt)]
  linarith [core_arithmetic_le_lem_6748 H.pt (ConvexMeasureNs1242.shift r A.pt) (ConvexMeasureNs1242.shift r B.pt),
    core_arithmetic_le_lem_6748 (ConvexMeasureNs1242.shift r H.pt) A.pt B.pt, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 A.pt B.pt]

private theorem integrable_eq_lem_98 (F G : Chain2 L) :
    IntegrableOn (fun r => coeffAbsSumDef F G r + coeffAbsSumDef G F r) (Ioi 0) :=
  Integrable.add (integrable_eq_lem_38 F G) (integrable_eq_lem_38 G F)

theorem convex_measure_le_lem_1992 (H A B : Chain2 L) :
    dist H (A.abs_eq_lem_14 B) ^ 2 + dist H (A.convex_measure_prop_lem_8 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  simp only [integral_eq_lem_174, ← mul_add]
  rw [← integral_add (integrable_eq_lem_98 H _) (integrable_eq_lem_98 H _),
    ← integral_add (integrable_eq_lem_98 H _) (integrable_eq_lem_98 H _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((integrable_eq_lem_98 H _).add
    (integrable_eq_lem_98 H _)) ((integrable_eq_lem_98 H _).add (integrable_eq_lem_98 H _))
    measurableSet_Ioi fun r _ => convex_measure_le_lem_1538 H A B r) zero_le_two

theorem abs_le_lem_154 (F : Chain2 L) (s t : ℝ) :
    rel (ConvexMeasureNs1242.shift s F.pt) (ConvexMeasureNs1242.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · exact (convex_measure_eq_zero_lem_766 (F.mono_eq_lem_100 h)).trans_le (mul_nonneg (abs_nonneg _) ConvexMeasureNs1242.convex_measure_le_lem_3202)
  · rw [rel, inf_eq_right.2 (F.mono_eq_lem_100 h), ConvexMeasureNs1242.polynomial_rings_lt_lem_128, ConvexMeasureNs1242.polynomial_rings_lt_lem_128,
      abs_of_nonneg (sub_nonneg.2 h)]
    linarith

theorem abs_le_lem_80 (F G : Chain2 L) (s t : ℝ) :
    dist ((F.shift s).convex_measure_prop_lem_8 G) ((F.shift t).convex_measure_prop_lem_8 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ,
      ((F.shift s).convex_measure_prop_lem_8 G).pt ≤ ConvexMeasureNs1242.shift |s - t| ((F.shift t).convex_measure_prop_lem_8 G).pt := fun s t => by
    simpa [← ConvexMeasureNs1242.shift_add] using inf_le_inf (F.mono_eq_lem_100
      (by linarith [le_abs_self (s - t)] : s ≤ |s - t| + t)) (G.chain _ (abs_nonneg _))
  exact convex_measure_le_lem_4300 (abs_nonneg _) (key s t) (abs_sub_comm s t ▸ key t s)

theorem cont_eq_lem_120 (F G : Chain2 L) : Continuous fun s => (F.shift s).convex_measure_prop_lem_8 G :=
  (LipschitzWith.of_dist_le' fun s t =>
    (abs_le_lem_80 F G s t).trans_eq (by rw [Real.dist_eq, mul_comm])).continuous

private theorem integral_eq_lem_94 (F G : Chain2 L) (s : ℝ) :
    ∫ r in Ioi (0:ℝ), coeffAbsSumDef G (F.shift s) r = ∫ u in Ioi s, coeffAbsSumDef G F u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  congr 1 with r
  simp [Set.indicator, coeffAbsSumDef, ← ConvexMeasureNs1242.shift_add]

theorem tendsto_integral_eq_lem_2 (F G : Chain2 L) : Tendsto (fun s => (F.shift s).convex_measure_prop_lem_8 G) atTop (𝓝 G) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := ((tendsto_setIntegral_of_antitone (μ := volume) (f := coeffAbsSumDef G F)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0, integrable_eq_lem_38 G F⟩).const_mul 2).sqrt
  simp only [(iInter_eq_empty_iff (f := (Ioi : ℝ → Set ℝ))).2 fun x => ⟨x, lt_irrefl x⟩,
    Measure.restrict_empty, integral_zero_measure, mul_zero, Real.sqrt_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hg
  rw [← integral_eq_lem_94 F G s]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((integral_eq_lem_174 _ _).trans_le ?_))
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_eq_lem_98 _ _)
    (integrable_eq_lem_38 _ _) measurableSet_Ioi fun r hr => ?_) zero_le_two
  have h := core_arithmetic_le_lem_3182 G.pt (ConvexMeasureNs1242.shift r (F.shift s).pt) (ConvexMeasureNs1242.shift r G.pt)
  rw [convex_measure_eq_zero_lem_766 (G.chain r hr.le)] at h
  simp only [coeffAbsSumDef, convex_measure_eq_lem_3744, OrderIso.map_inf, convex_measure_eq_zero_lem_766 (inf_le_right.trans (G.chain r hr.le))]
  linarith

end Chain2
end PlacedTensorLiouville
