module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero5
public import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace AuxNs423
open AuxNs3889 AuxStruct315
variable {L : Type*} [Lattice L] [AuxNs3889 L]

theorem aux_le_lem_9860 (F G : AuxNs423 L) (r : ℝ) : 0 ≤ aux_sym_3447 F G r := aux_le_lem_9282 ..

theorem aux_lem_19822 (F G : AuxNs423 L) : Antitone (aux_sym_3447 F G) := fun _ _ h => aux_le_lem_9646 _ (G.aux_mono_lem_124 h)

theorem aux_sym_4449 (F G : AuxNs423 L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (aux_sym_3447 F G r + aux_sym_3447 G F r) := by
  rw [integral_dist_eq_lem_3, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (aux_le_lem_9860 ..) (aux_le_lem_9860 ..))

theorem aux_mono_lem_89 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ AuxNs3889.shift s a) :
    Monotone fun s => AuxNs3889.shift s a := fun s t h => by
  have := (AuxNs3889.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem integrable_lem_79 (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ AuxNs3889.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (AuxNs3889.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (AuxNs3889.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (AuxNs3889.shift r a) := fun _ _ h => aux_le_lem_9646 _ (aux_mono_lem_89 ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (aux_le_lem_9282 ..)]; exact h r)

theorem aux_le_lem_1313 (F G : AuxNs423 L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ AuxNs3889.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem aux_le_lem_2101 (F G : AuxNs423 L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ AuxNs3889.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def aux_decl_208 (F G : AuxNs423 L) : AuxNs423 L where
  pt := F.pt ⊓ G.pt
  chain := aux_le_lem_1313 F G
  aux_sym_4056 := integrable_lem_79 _ fld_2838 F.aux_sym_4056 fun _ => aux_le_lem_5168 inf_le_left _
  aux_sym_2722 := integrable_lem_79 _ (aux_le_lem_1313 F G) (F.aux_sym_2722.add G.aux_sym_2722) fun _ => by
    rw [OrderIso.map_inf]; exact aux_le_lem_4895 ..

def aux_decl_213 (F G : AuxNs423 L) : AuxNs423 L where
  pt := F.pt ⊔ G.pt
  chain := aux_le_lem_2101 F G
  aux_sym_4056 := integrable_lem_79 _ fld_2838 (F.aux_sym_4056.add G.aux_sym_4056) fun _ => aux_le_lem_717 ..
  aux_sym_2722 := integrable_lem_79 _ (aux_le_lem_2101 F G) F.aux_sym_2722 fun r =>
    aux_le_lem_9646 _ ((AuxNs3889.shift r).monotone le_sup_left)

@[simp] theorem aux_eq_lem_8303 (F G : AuxNs423 L) : (F.aux_decl_208 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem aux_eq_lem_11158 (F G : AuxNs423 L) : (F.aux_decl_213 G).pt = F.pt ⊔ G.pt := rfl

theorem dist_le_lem_169 (H A B : AuxNs423 L) :
    dist H (A.aux_decl_213 B) ^ 2 + dist H (A.aux_decl_208 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : AuxNs423 L, IntegrableOn (fun r => aux_sym_3447 H C r + aux_sym_3447 C H r) (Ioi 0) :=
    fun C => (integrable_lem_15 H C).add (integrable_lem_15 C H)
  simp only [aux_sym_4449, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := aux_le_lem_10552 H.pt (AuxNs3889.shift r A.pt) (AuxNs3889.shift r B.pt)
  have h₂ := aux_le_lem_10552 (AuxNs3889.shift r H.pt) A.pt B.pt
  have h₃ := aux_sym_4634 A.pt B.pt
  simp only [inf_comm (AuxNs3889.shift r H.pt)] at h₂
  simp only [aux_sym_3447, rel, aux_eq_lem_11158, aux_eq_lem_8303, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem aux_le_lem_661 (F : AuxNs423 L) (s t : ℝ) :
    rel (AuxNs3889.shift s F.pt) (AuxNs3889.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [aux_sym_7315 (F.aux_mono_lem_124 h)]; exact mul_nonneg (abs_nonneg _) aux_le_lem_7854
  · rw [rel, inf_eq_right.2 (F.aux_mono_lem_124 h), aux_sym_5165, aux_sym_5165, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem dist_le_lem_14 (F G : AuxNs423 L) (s t : ℝ) :
    dist ((F.shift s).aux_decl_208 G) ((F.shift t).aux_decl_208 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).aux_decl_208 G).pt ≤ AuxNs3889.shift |s - t| ((F.shift t).aux_decl_208 G).pt := fun s t => by
    simp only [aux_eq_lem_8303, aux_eq_lem_8339, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.aux_mono_lem_124 (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact dist_le_lem_375 (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem continuous_lem_57 (F G : AuxNs423 L) : Continuous fun s => (F.shift s).aux_decl_208 G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact dist_le_lem_14 F G s t).continuous

theorem tendsto_nhds_lem_58 (F G : AuxNs423 L) : Tendsto (fun s => (F.shift s).aux_decl_208 G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).aux_decl_208 G) G ^ 2 = 2 * ∫ r in Ioi s, aux_sym_3447 G F r := fun s => by
    have e : EqOn (fun r => aux_sym_3447 ((F.shift s).aux_decl_208 G) G r + aux_sym_3447 G ((F.shift s).aux_decl_208 G) r) (fun r => aux_sym_3447 G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [aux_sym_3447, aux_eq_lem_8303, aux_eq_lem_8339, OrderIso.map_inf, ← shift_add]
      rw [aux_sym_7315 (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (aux_sym_3447 G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [aux_sym_4449, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := aux_sym_3447 G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end AuxNs423
end aux_sym_4249
