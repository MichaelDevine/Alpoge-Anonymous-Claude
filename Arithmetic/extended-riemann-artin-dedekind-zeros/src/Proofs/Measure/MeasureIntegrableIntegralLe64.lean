module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero9
public import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace AuxNs423
open AuxNs3889 AuxStruct315
variable {L : Type*} [Lattice L] [AuxNs3889 L]

theorem aux_le_lem_9860 (F G : AuxNs423 L) (r : ℝ) : 0 ≤ aux_sym_3447 F G r := aux_le_lem_9282 _ _

theorem aux_lem_19822 (F G : AuxNs423 L) : Antitone (aux_sym_3447 F G) :=
  fun _ _ h => aux_le_lem_9646 _ (G.aux_mono_lem_124 h)

theorem aux_sym_4449 (F G : AuxNs423 L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (aux_sym_3447 F G r + aux_sym_3447 G F r) := by
  rw [integral_dist_eq_lem_3, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (aux_le_lem_9860 F G r) (aux_le_lem_9860 G F r)))]

theorem aux_mono_lem_89 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ AuxNs3889.shift s a) :
    Monotone fun s => AuxNs3889.shift s a := fun s t h => by
  simpa [← AuxNs3889.shift_add] using (AuxNs3889.shift s).monotone (ha (t - s) (sub_nonneg.2 h))

theorem integrable_lem_79 (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ AuxNs3889.shift s a)
    {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (AuxNs3889.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (AuxNs3889.shift r a)) (Ioi 0) :=
  hf.mono' (Antitone.measurable fun _ _ h =>
    aux_le_lem_9646 x (aux_mono_lem_89 ha h)).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (aux_le_lem_9282 _ _)).trans_le (h r))

theorem aux_le_lem_1313 (F G : AuxNs423 L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊓ G.pt ≤ AuxNs3889.shift s (F.pt ⊓ G.pt) :=
  (inf_le_inf (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_inf _ _ _).symm

theorem aux_le_lem_2101 (F G : AuxNs423 L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊔ G.pt ≤ AuxNs3889.shift s (F.pt ⊔ G.pt) :=
  (sup_le_sup (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_sup _ _ _).symm

def aux_decl_208 (F G : AuxNs423 L) : AuxNs423 L where
  pt := F.pt ⊓ G.pt
  chain := aux_le_lem_1313 F G
  aux_sym_4056 := integrable_lem_79 _ AuxNs3889.fld_2838 F.aux_sym_4056 fun _ => aux_le_lem_5168 inf_le_left _
  aux_sym_2722 := integrable_lem_79 _ (aux_le_lem_1313 F G) (Integrable.add F.aux_sym_2722 G.aux_sym_2722) fun _ =>
    (congrArg (rel _) (OrderIso.map_inf _ _ _)).trans_le (aux_le_lem_4895 _ _ _)

def aux_decl_213 (F G : AuxNs423 L) : AuxNs423 L where
  pt := F.pt ⊔ G.pt
  chain := aux_le_lem_2101 F G
  aux_sym_4056 := integrable_lem_79 _ AuxNs3889.fld_2838 (Integrable.add F.aux_sym_4056 G.aux_sym_4056)
    fun _ => aux_le_lem_717 _ _ _
  aux_sym_2722 := integrable_lem_79 _ (aux_le_lem_2101 F G) F.aux_sym_2722
    fun r => aux_le_lem_9646 _ ((AuxNs3889.shift r).monotone le_sup_left)

@[simp] theorem aux_eq_lem_8303 (F G : AuxNs423 L) : (F.aux_decl_208 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem aux_eq_lem_11158 (F G : AuxNs423 L) : (F.aux_decl_213 G).pt = F.pt ⊔ G.pt := rfl

private theorem aux_le_lem_3804 (H A B : AuxNs423 L) (r : ℝ) :
    aux_sym_3447 H (A.aux_decl_213 B) r + aux_sym_3447 (A.aux_decl_213 B) H r + (aux_sym_3447 H (A.aux_decl_208 B) r + aux_sym_3447 (A.aux_decl_208 B) H r) ≤
      aux_sym_3447 H A r + aux_sym_3447 A H r + (aux_sym_3447 H B r + aux_sym_3447 B H r) := by
  simp only [aux_sym_3447, rel, aux_eq_lem_11158, aux_eq_lem_8303, OrderIso.map_sup, OrderIso.map_inf,
    inf_comm _ (AuxNs3889.shift r H.pt)]
  linarith [aux_le_lem_10552 H.pt (AuxNs3889.shift r A.pt) (AuxNs3889.shift r B.pt),
    aux_le_lem_10552 (AuxNs3889.shift r H.pt) A.pt B.pt, AuxStruct315.aux_sym_4634 A.pt B.pt]

private theorem integrable_lem_42 (F G : AuxNs423 L) :
    IntegrableOn (fun r => aux_sym_3447 F G r + aux_sym_3447 G F r) (Ioi 0) :=
  Integrable.add (integrable_lem_15 F G) (integrable_lem_15 G F)

theorem dist_le_lem_169 (H A B : AuxNs423 L) :
    dist H (A.aux_decl_213 B) ^ 2 + dist H (A.aux_decl_208 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  simp only [aux_sym_4449, ← mul_add]
  rw [← integral_add (integrable_lem_42 H _) (integrable_lem_42 H _),
    ← integral_add (integrable_lem_42 H _) (integrable_lem_42 H _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((integrable_lem_42 H _).add
    (integrable_lem_42 H _)) ((integrable_lem_42 H _).add (integrable_lem_42 H _))
    measurableSet_Ioi fun r _ => aux_le_lem_3804 H A B r) zero_le_two

theorem aux_le_lem_661 (F : AuxNs423 L) (s t : ℝ) :
    rel (AuxNs3889.shift s F.pt) (AuxNs3889.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · exact (aux_sym_7315 (F.aux_mono_lem_124 h)).trans_le (mul_nonneg (abs_nonneg _) AuxNs3889.aux_le_lem_7854)
  · rw [rel, inf_eq_right.2 (F.aux_mono_lem_124 h), AuxNs3889.aux_sym_5165, AuxNs3889.aux_sym_5165,
      abs_of_nonneg (sub_nonneg.2 h)]
    linarith

theorem dist_le_lem_14 (F G : AuxNs423 L) (s t : ℝ) :
    dist ((F.shift s).aux_decl_208 G) ((F.shift t).aux_decl_208 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ,
      ((F.shift s).aux_decl_208 G).pt ≤ AuxNs3889.shift |s - t| ((F.shift t).aux_decl_208 G).pt := fun s t => by
    simpa [← AuxNs3889.shift_add] using inf_le_inf (F.aux_mono_lem_124
      (by linarith [le_abs_self (s - t)] : s ≤ |s - t| + t)) (G.chain _ (abs_nonneg _))
  exact dist_le_lem_375 (abs_nonneg _) (key s t) (abs_sub_comm s t ▸ key t s)

theorem continuous_lem_57 (F G : AuxNs423 L) : Continuous fun s => (F.shift s).aux_decl_208 G :=
  (LipschitzWith.of_dist_le' fun s t =>
    (dist_le_lem_14 F G s t).trans_eq (by rw [Real.dist_eq, mul_comm])).continuous

private theorem integral_eq_lem_27 (F G : AuxNs423 L) (s : ℝ) :
    ∫ r in Ioi (0:ℝ), aux_sym_3447 G (F.shift s) r = ∫ u in Ioi s, aux_sym_3447 G F u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  congr 1 with r
  simp [Set.indicator, aux_sym_3447, ← AuxNs3889.shift_add]

theorem tendsto_nhds_lem_58 (F G : AuxNs423 L) : Tendsto (fun s => (F.shift s).aux_decl_208 G) atTop (𝓝 G) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := ((tendsto_setIntegral_of_antitone (μ := volume) (f := aux_sym_3447 G F)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0, integrable_lem_15 G F⟩).const_mul 2).sqrt
  simp only [(iInter_eq_empty_iff (f := (Ioi : ℝ → Set ℝ))).2 fun x => ⟨x, lt_irrefl x⟩,
    Measure.restrict_empty, integral_zero_measure, mul_zero, Real.sqrt_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hg
  rw [← integral_eq_lem_27 F G s]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((aux_sym_4449 _ _).trans_le ?_))
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_lem_42 _ _)
    (integrable_lem_15 _ _) measurableSet_Ioi fun r hr => ?_) zero_le_two
  have h := aux_le_lem_4895 G.pt (AuxNs3889.shift r (F.shift s).pt) (AuxNs3889.shift r G.pt)
  rw [aux_sym_7315 (G.chain r hr.le)] at h
  simp only [aux_sym_3447, aux_eq_lem_8303, OrderIso.map_inf, aux_sym_7315 (inf_le_right.trans (G.chain r hr.le))]
  linarith

end AuxNs423
end aux_sym_4249
