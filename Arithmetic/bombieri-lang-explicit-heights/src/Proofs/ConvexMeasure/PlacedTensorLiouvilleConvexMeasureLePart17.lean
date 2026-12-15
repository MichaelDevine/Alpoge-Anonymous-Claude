module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart30
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace Chain2
open ConvexMeasureNs1242 ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

theorem convex_measure_le_lem_4006 (F G : Chain2 L) (r : ℝ) : 0 ≤ coeffAbsSumDef F G r := convex_measure_le_lem_3808 ..

theorem integral_eq_lem_276 (F G : Chain2 L) : Antitone (coeffAbsSumDef F G) := fun _ _ h => convex_measure_le_lem_3936 _ (G.mono_eq_lem_100 h)

theorem integral_eq_lem_174 (F G : Chain2 L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (coeffAbsSumDef F G r + coeffAbsSumDef G F r) := by
  rw [integral_eq_lem_128, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (convex_measure_le_lem_4006 ..) (convex_measure_le_lem_4006 ..))

theorem mono_eq_lem_70 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ConvexMeasureNs1242.shift s a) :
    Monotone fun s => ConvexMeasureNs1242.shift s a := fun s t h => by
  have := (ConvexMeasureNs1242.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem integrable_eq_lem_190 (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ConvexMeasureNs1242.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ConvexMeasureNs1242.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ConvexMeasureNs1242.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (ConvexMeasureNs1242.shift r a) := fun _ _ h => convex_measure_le_lem_3936 _ (mono_eq_lem_70 ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (convex_measure_le_lem_3808 ..)]; exact h r)

theorem convex_measure_le_lem_552 (F G : Chain2 L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ ConvexMeasureNs1242.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem convex_measure_le_lem_890 (F G : Chain2 L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ ConvexMeasureNs1242.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def convex_measure_prop_lem_8 (F G : Chain2 L) : Chain2 L where
  pt := F.pt ⊓ G.pt
  chain := convex_measure_le_lem_552 F G
  integrable_eq_fld_4 := integrable_eq_lem_190 _ prop_fld_2278 F.integrable_eq_fld_4 fun _ => convex_measure_le_lem_2076 inf_le_left _
  integrable_eq_fld_2 := integrable_eq_lem_190 _ (convex_measure_le_lem_552 F G) (F.integrable_eq_fld_2.add G.integrable_eq_fld_2) fun _ => by
    rw [OrderIso.map_inf]; exact core_arithmetic_le_lem_3182 ..

def abs_eq_lem_14 (F G : Chain2 L) : Chain2 L where
  pt := F.pt ⊔ G.pt
  chain := convex_measure_le_lem_890 F G
  integrable_eq_fld_4 := integrable_eq_lem_190 _ prop_fld_2278 (F.integrable_eq_fld_4.add G.integrable_eq_fld_4) fun _ => convex_measure_le_lem_306 ..
  integrable_eq_fld_2 := integrable_eq_lem_190 _ (convex_measure_le_lem_890 F G) F.integrable_eq_fld_2 fun r =>
    convex_measure_le_lem_3936 _ ((ConvexMeasureNs1242.shift r).monotone le_sup_left)

@[simp] theorem convex_measure_eq_lem_3744 (F G : Chain2 L) : (F.convex_measure_prop_lem_8 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem convex_measure_le_lem_2934 (F G : Chain2 L) : (F.abs_eq_lem_14 G).pt = F.pt ⊔ G.pt := rfl

theorem convex_measure_le_lem_1992 (H A B : Chain2 L) :
    dist H (A.abs_eq_lem_14 B) ^ 2 + dist H (A.convex_measure_prop_lem_8 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : Chain2 L, IntegrableOn (fun r => coeffAbsSumDef H C r + coeffAbsSumDef C H r) (Ioi 0) :=
    fun C => (integrable_eq_lem_38 H C).add (integrable_eq_lem_38 C H)
  simp only [integral_eq_lem_174, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := core_arithmetic_le_lem_6748 H.pt (ConvexMeasureNs1242.shift r A.pt) (ConvexMeasureNs1242.shift r B.pt)
  have h₂ := core_arithmetic_le_lem_6748 (ConvexMeasureNs1242.shift r H.pt) A.pt B.pt
  have h₃ := matrix_linear_exists_of_matrix_lem_30 A.pt B.pt
  simp only [inf_comm (ConvexMeasureNs1242.shift r H.pt)] at h₂
  simp only [coeffAbsSumDef, rel, convex_measure_le_lem_2934, convex_measure_eq_lem_3744, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem abs_le_lem_154 (F : Chain2 L) (s t : ℝ) :
    rel (ConvexMeasureNs1242.shift s F.pt) (ConvexMeasureNs1242.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [convex_measure_eq_zero_lem_766 (F.mono_eq_lem_100 h)]; exact mul_nonneg (abs_nonneg _) convex_measure_le_lem_3202
  · rw [rel, inf_eq_right.2 (F.mono_eq_lem_100 h), polynomial_rings_lt_lem_128, polynomial_rings_lt_lem_128, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem abs_le_lem_80 (F G : Chain2 L) (s t : ℝ) :
    dist ((F.shift s).convex_measure_prop_lem_8 G) ((F.shift t).convex_measure_prop_lem_8 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).convex_measure_prop_lem_8 G).pt ≤ ConvexMeasureNs1242.shift |s - t| ((F.shift t).convex_measure_prop_lem_8 G).pt := fun s t => by
    simp only [convex_measure_eq_lem_3744, convex_measure_mem_lem_274, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.mono_eq_lem_100 (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact convex_measure_le_lem_4300 (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem cont_eq_lem_120 (F G : Chain2 L) : Continuous fun s => (F.shift s).convex_measure_prop_lem_8 G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact abs_le_lem_80 F G s t).continuous

theorem tendsto_integral_eq_lem_2 (F G : Chain2 L) : Tendsto (fun s => (F.shift s).convex_measure_prop_lem_8 G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).convex_measure_prop_lem_8 G) G ^ 2 = 2 * ∫ r in Ioi s, coeffAbsSumDef G F r := fun s => by
    have e : EqOn (fun r => coeffAbsSumDef ((F.shift s).convex_measure_prop_lem_8 G) G r + coeffAbsSumDef G ((F.shift s).convex_measure_prop_lem_8 G) r) (fun r => coeffAbsSumDef G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [coeffAbsSumDef, convex_measure_eq_lem_3744, convex_measure_mem_lem_274, OrderIso.map_inf, ← shift_add]
      rw [convex_measure_eq_zero_lem_766 (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (coeffAbsSumDef G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [integral_eq_lem_174, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := coeffAbsSumDef G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end Chain2
end PlacedTensorLiouville
