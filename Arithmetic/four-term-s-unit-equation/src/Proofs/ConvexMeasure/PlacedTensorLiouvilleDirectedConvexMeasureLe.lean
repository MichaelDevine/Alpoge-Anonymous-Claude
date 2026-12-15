module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs2062
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs506MatrixCoeffMatrix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs2062 L]
theorem convex_measure_le_lem_4174 : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := matrix_linear_exists_of_matrix_lem_30 (x ⊔ y) z
  have e₂ := matrix_linear_exists_of_matrix_lem_30 y z
  have e₃ := matrix_linear_exists_of_matrix_lem_30 x (y ⊓ z)
  have e₄ := matrix_linear_exists_of_matrix_lem_30 x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) h_step_hyp_10 : IsModularLattice L := convex_measure_le_lem_4174
theorem convex_measure_le_lem_2072 {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem convex_measure_le_lem_460 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem convex_measure_le_lem_3808 (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (convex_measure_le_lem_2072 inf_le_left)
theorem convex_measure_eq_zero_lem_872 (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [matrix_linear_exists_of_matrix_lem_30 a b]
theorem convex_measure_eq_zero_lem_766 {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem convex_measure_le_lem_1886 {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (convex_measure_le_lem_460 inf_le_left (sub_nonpos.1 h))
theorem convex_measure_le_lem_2076 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [convex_measure_eq_zero_lem_872, convex_measure_eq_zero_lem_872]; exact sub_le_sub_right (convex_measure_le_lem_2072 (sup_le_sup_right h b)) _
theorem convex_measure_le_lem_3936 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (convex_measure_le_lem_2072 (inf_le_inf_left a h)) _
theorem convex_measure_le_lem_3536 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := convex_measure_le_lem_2076 (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem convex_measure_le_lem_2880 (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := convex_measure_le_lem_3936 a (le_sup_left : b ≤ b ⊔ c)
  rwa [convex_measure_eq_zero_lem_872, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← convex_measure_eq_zero_lem_872] at this
theorem convex_measure_le_lem_2974 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := convex_measure_le_lem_3536 b c a
  have h₂ := convex_measure_le_lem_2072 (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem convex_measure_le_lem_306 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := convex_measure_le_lem_2974 (a ⊔ a') (b ⊔ a') b
  have h₁ := convex_measure_le_lem_2880 a b a'
  have h₂ := convex_measure_le_lem_2880 a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem core_arithmetic_le_lem_3182 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := convex_measure_le_lem_2974 a (a ⊓ b') (b ⊓ b')
  have h₁ := convex_measure_le_lem_3536 a b b'
  have h₂ := convex_measure_le_lem_3536 a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem convex_measure_le_lem_906 (a b : L) : convexMeasureDef_34 a b = rel a b + rel b a := by
  rw [convex_measure_eq_zero_lem_872 a b, rel, convexMeasureDef_34, inf_comm b a]; ring
theorem convex_measure_le_lem_3026 (a b : L) : 0 ≤ convexMeasureDef_34 a b := sub_nonneg.2 (convex_measure_le_lem_2072 inf_le_sup)
theorem convex_measure_eq_lem_1834 {a b : L} (h : a ≤ b) : convexMeasureDef_34 a b = val b - val a := by rw [convexMeasureDef_34, sup_eq_right.2 h, inf_eq_left.2 h]
theorem abs_le_lem_1380 (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem abs_le_lem_772 (a b : L) : |val a - val b| ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, abs_le_lem_1380, abs_le]; constructor <;> linarith [convex_measure_le_lem_3808 a b, convex_measure_le_lem_3808 b a]
theorem convex_measure_le_lem_3904 (a b c : L) : convexMeasureDef_34 (a ⊔ c) (b ⊔ c) ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906]; exact add_le_add (convex_measure_le_lem_2880 ..) (convex_measure_le_lem_2880 ..)
theorem mono_le_lem_122 (a b c : L) : convexMeasureDef_34 (a ⊓ c) (b ⊓ c) ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906]; exact add_le_add (convex_measure_le_lem_3536 ..) (convex_measure_le_lem_3536 ..)
theorem convex_measure_le_of_mono_lem {L' : Type*} [Lattice L'] [ConvexMeasureNs2062 L'] {f : L → L'} (hf : Monotone f)
    (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, core_arithmetic_eq_lem_15176, ← core_arithmetic_eq_lem_15176 (a ⊓ b)]; exact sub_le_sub_left (convex_measure_le_lem_2072 (hf.map_inf_le a b)) _
theorem core_arithmetic_le_of_matrix_lem_52 {L' : Type*} [Lattice L'] [ConvexMeasureNs2062 L'] {f : L → L'} (hf : Monotone f)
    (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (a b : L) : convexMeasureDef_34 (f a) (f b) ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906]; exact add_le_add (convex_measure_le_of_mono_lem hf core_arithmetic_eq_lem_15176 a b) (convex_measure_le_of_mono_lem hf core_arithmetic_eq_lem_15176 b a)
theorem convex_measure_eq_zero_lem_548 (a : L) : convexMeasureDef_34 a a = 0 := by simp [convexMeasureDef_34]
theorem convex_measure_le_lem_2826 (a b : L) : convexMeasureDef_34 a b = convexMeasureDef_34 b a := by rw [convexMeasureDef_34, convexMeasureDef_34, sup_comm, inf_comm]
theorem convex_measure_eq_zero_lem_780 (a b c : L) : convexMeasureDef_34 a c ≤ convexMeasureDef_34 a b + convexMeasureDef_34 b c := by
  simp only [convex_measure_le_lem_906]; linarith [convex_measure_le_lem_2974 a b c, convex_measure_le_lem_2974 c b a]
theorem convex_measure_eq_lem_270 {a b : L} (h : convexMeasureDef_34 a b = 0) : a = b := by
  rw [convex_measure_le_lem_906] at h
  exact le_antisymm (convex_measure_le_lem_1886 (by linarith [convex_measure_le_lem_3808 b a])) (convex_measure_le_lem_1886 (by linarith [convex_measure_le_lem_3808 a b]))
@[reducible] def convexMeasureDef_22 : MetricSpace L where
  dist := convexMeasureDef_34
  dist_self := convex_measure_eq_zero_lem_548
  dist_comm := convex_measure_le_lem_2826
  dist_triangle := convex_measure_eq_zero_lem_780
  eq_of_dist_eq_zero := convex_measure_eq_lem_270
private theorem convex_measure_le_lem_2904 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem tendsto_le_lem_20 (a b : L) : rel a b ≤ convexMeasureDef_34 a b := by linarith [convex_measure_le_lem_906 a b, convex_measure_le_lem_3808 b a]
private theorem convex_measure_exists_lem_528 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a convex_measure_prop_lem_1812 hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, convex_measure_prop_lem_1812 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', matrix_linear_eq_zero_lem_1192, h₁, h₂⟩ := hs e he _ (convex_measure_prop_lem_1812 (n + 1))
      exact ⟨e', matrix_linear_eq_zero_lem_1192, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (convex_measure_le_lem_2072 hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have h_step_hyp_49306 : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => convex_measure_le_lem_2072 (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => convex_measure_le_lem_1886 (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => convex_measure_le_lem_1886 (ge_of_tendsto' h0 fun n => ?_)⟩, h_step_hyp_49306 ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (convex_measure_prop_lem_1812 n)
    calc rel x b ≤ rel e (a n) := (convex_measure_le_lem_3936 x (hab n)).trans (convex_measure_le_lem_2076 h₁ _)
      _ ≤ M - val (a n) := (convex_measure_le_lem_2904 h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (convex_measure_le_lem_3936 b (hy (convex_measure_prop_lem_1812 n))).trans (by rw [convex_measure_le_lem_2904 (hab n), h_step_hyp_49306])
private theorem convex_measure_exists_lem_282 (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (convex_measure_le_lem_3936 (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [convex_measure_eq_zero_lem_872, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have combinatoricsGraphDef_132 : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_528 (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, combinatoricsGraphDef_132⟩
  refine ⟨b, ?_, core_arithmetic_eq_lem_15176.2 combinatoricsGraphDef_132⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem tendsto_exists_lem_60 (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → convexMeasureDef_34 (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => convexMeasureDef_34 (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    convex_measure_exists_lem_282 _ (by positivity) fun k =>
      (tendsto_le_lem_20 ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb core_arithmetic_eq_lem_15176 using hb
  have combinatoricsGraphDef_132 : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((abs_le_lem_772 (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [convex_measure_le_lem_2072 (combinatoricsGraphDef_132 n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => convex_measure_le_lem_3026 ..) (fun n => ?_) h0⟩
  have h₁ := convex_measure_eq_zero_lem_780 (u n) (b n) x
  rw [convex_measure_eq_lem_1834 (combinatoricsGraphDef_132 n), convex_measure_le_lem_2826 (b n), convex_measure_eq_lem_1834 (hx n)] at h₁
  linarith [core_arithmetic_eq_lem_15176 n]
theorem matrix_exists_of_lin_indep_lem : @CompleteSpace L (convexMeasureDef_22 (L := L)).toUniformSpace := by
  let := convexMeasureDef_22 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := tendsto_exists_lem_60 u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem core_arithmetic_exists_lem_18 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := convex_measure_exists_lem_528 hs ne hb
@[reducible] private def det_sum_exists_lem : ConvexMeasureNs2062 Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  matrix_linear_exists_of_matrix_lem_30 a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [matrix_linear_exists_of_matrix_lem_30 (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem convex_measure_exists_lem_416 {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := @core_arithmetic_exists_lem_18 Lᵒᵈ _ det_sum_exists_lem s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => convex_measure_le_lem_2072 (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (core_arithmetic_eq_lem_15176.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem tendsto_eq_lem_416 (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, convexMeasureDef_34 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => convexMeasureDef_34 (a n) b) atTop (𝓝 0) := by
  let := convexMeasureDef_22 (L := L)
  have := matrix_exists_of_lin_indep_lem (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem convex_measure_le_of_tendsto_lem_22 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => convexMeasureDef_34 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => convexMeasureDef_34 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine convex_measure_le_lem_1886 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := convex_measure_le_lem_2974 x (a i) y
  have h₂ := (convex_measure_le_lem_2076 hi y).trans (tendsto_le_lem_20 ..)
  linarith [tendsto_le_lem_20 x (a i), convex_measure_le_lem_2826 x (a i)]
theorem mono_exists_lem_12 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := core_arithmetic_exists_lem_18 mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => convex_measure_le_lem_2072 le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem convex_measure_exists_lem_86 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @mono_exists_lem_12 Lᵒᵈ _ det_sum_exists_lem _ s
def core_arithmetic_eq_lem_154 (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, convexMeasureDef_34 a b < ε}
theorem convex_measure_subset_lem_38 (s : Set L) : s ⊆ core_arithmetic_eq_lem_154 s := fun a ha ε hε => ⟨a, ha, by rwa [convex_measure_eq_zero_lem_548]⟩
theorem convex_measure_eq_lem_5974 (s : Set L) : core_arithmetic_eq_lem_154 (core_arithmetic_eq_lem_154 s) = core_arithmetic_eq_lem_154 s := by
  refine (convex_measure_subset_lem_38 _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [convex_measure_eq_zero_lem_780 a b c]⟩
theorem convex_measure_eq_lem_7398 {s : Set L} (h : SupClosed s) : SupClosed (core_arithmetic_eq_lem_154 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := convex_measure_le_lem_3904 b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [convex_measure_eq_zero_lem_780 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), convex_measure_le_lem_3904 a a' b]
theorem convex_measure_eq_lem_2614 {s : Set L} (h : InfClosed s) : InfClosed (core_arithmetic_eq_lem_154 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := mono_le_lem_122 b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [convex_measure_eq_zero_lem_780 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), mono_le_lem_122 a a' b]
end ConvexMeasureNs2062

namespace CoreArithmeticExtendNs4
@[reducible] def convexMeasureDef_262 (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : ConvexMeasureNs2062 L] (h : val (⊥ : L) = 0) :
    CoreArithmeticExtendNs4 L where
  __ := i
  __ := j
  sSup s := (ConvexMeasureNs2062.mono_exists_lem_12 s).choose
  sInf s := (ConvexMeasureNs2062.convex_measure_exists_lem_86 s).choose
  isLUB_sSup s := (ConvexMeasureNs2062.mono_exists_lem_12 s).choose_spec
  isGLB_sInf s := (ConvexMeasureNs2062.convex_measure_exists_lem_86 s).choose_spec
  toConvexMeasureNs2062 := v
  val_bot := h
variable {L : Type*} [CoreArithmeticExtendNs4 L]
theorem convex_measure_le_lem_4022 (a : L) : 0 ≤ val a := val_bot (L := L) ▸ ConvexMeasureNs2062.convex_measure_le_lem_2072 bot_le
theorem convex_measure_le_lem_156 (a : L) : val a ≤ mass_2 L := ConvexMeasureNs2062.convex_measure_le_lem_2072 le_top
theorem fin_place_log_le_lem : 0 ≤ mass_2 L := convex_measure_le_lem_4022 ⊤
theorem convex_measure_le_lem_4276 {a : L} (h : val a ≤ 0) : a = ⊥ := (ConvexMeasureNs2062.convex_measure_le_lem_460 bot_le (by rwa [val_bot])).symm
theorem convex_measure_le_lem_2720 {a : L} (h : mass_2 L ≤ val a) : a = ⊤ := ConvexMeasureNs2062.convex_measure_le_lem_460 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem convex_measure_eq_lem_2968 (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs2062.core_arithmetic_exists_lem_18 h.directedOn_range (Set.range_nonempty a)
    ⟨mass_2 L, Set.forall_mem_image.2 fun x _ => convex_measure_le_lem_156 x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at core_arithmetic_eq_lem_15176
theorem convex_measure_eq_lem_1810 (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs2062.convex_measure_exists_lem_416 h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => convex_measure_le_lem_4022 x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at core_arithmetic_eq_lem_15176
omit [Nonempty ι] in
private theorem convex_measure_le_lem_3258 {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem convex_measure_eq_of_mono_lem_30 {L' : Type*} [CoreArithmeticExtendNs4 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (core_arithmetic_eq_lem_15176 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := convex_measure_eq_lem_2968 h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 hf.le_map_iSup (sub_nonpos.1 (convex_measure_le_lem_3258 hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_iSup (fun i => f (a i)) i)) _).trans (core_arithmetic_eq_lem_15176 _ _ (le_iSup a i))
private theorem convex_measure_eq_of_mono_lem_10 {L' : Type*} [CoreArithmeticExtendNs4 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (core_arithmetic_eq_lem_15176 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := convex_measure_eq_lem_1810 h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 hf.map_iInf_le (sub_nonpos.1 (convex_measure_le_lem_3258 hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (ConvexMeasureNs2062.convex_measure_le_lem_2072 (iInf_le (fun i => f (a i)) i)) _).trans (core_arithmetic_eq_lem_15176 _ _ (iInf_le a i))
theorem convex_measure_eq_lem_1236 (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine convex_measure_eq_of_mono_lem_30 (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ConvexMeasureNs2062.convex_measure_le_lem_3536 x y b
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2904 (inf_le_inf_right b hxy), ConvexMeasureNs2062.convex_measure_le_lem_2904 hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem convex_measure_eq_lem_2212 (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine convex_measure_eq_of_mono_lem_10 (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ConvexMeasureNs2062.convex_measure_le_lem_2880 x y b
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2904 (sup_le_sup_right hxy b), ConvexMeasureNs2062.convex_measure_le_lem_2904 hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem convex_measure_eq_of_mono_lem_8 {L' : Type*} [CoreArithmeticExtendNs4 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (core_arithmetic_eq_lem_15176 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := convex_measure_eq_of_mono_lem_30 hf core_arithmetic_eq_lem_15176 h
theorem convex_measure_eq_of_mono_lem_6 {L' : Type*} [CoreArithmeticExtendNs4 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (core_arithmetic_eq_lem_15176 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := convex_measure_eq_of_mono_lem_10 hf core_arithmetic_eq_lem_15176 h
end Directed
theorem tendsto_eq_of_mono_lem_2 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => ConvexMeasureNs2062.convex_measure_le_lem_2072 (h hij)) (convex_measure_eq_lem_2968 h.directed_le)
theorem tendsto_eq_lem_404 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => ConvexMeasureNs2062.convex_measure_le_lem_2072 (h hij)) (convex_measure_eq_lem_1810 h.directed_ge)
theorem convex_measure_lt_lem_64 {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (convex_measure_eq_lem_2968 mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [ConvexMeasureNs2062.convex_measure_le_lem_2072 hle]⟩
theorem convex_measure_lt_lem_398 {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (convex_measure_eq_lem_1810 anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [ConvexMeasureNs2062.convex_measure_le_lem_2072 hle]⟩
theorem tendsto_le_of_mono_lem_2 {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendsto_eq_of_mono_lem_2 (a := fun n => (c n).1) h).sub_const _⟩
theorem tendsto_le_lem_28 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendsto_eq_lem_404 (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def convexMeasureDef_314 (b a : L) : ConvexMeasureNs2062 (Set.Icc b a) where
  val c := val c.1 - val b
  matrix_linear_exists_of_matrix_lem_30 c d := by
    have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (ConvexMeasureNs2062.strict (L := L) h) _
  up c h _ := tendsto_le_of_mono_lem_2 c h
  down c h _ := tendsto_le_lem_28 c h
instance h_step_hyp_59560 (b a : L) [Fact (b ≤ a)] : CoreArithmeticExtendNs4 (Set.Icc b a) :=
  @convexMeasureDef_262 (Set.Icc b a) _ _ (convexMeasureDef_314 b a) (sub_self (val b))
theorem convex_measure_eq_lem_496 {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CoreArithmeticExtendNs4

theorem convex_measure_eq_lem_4058 {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := CombinatoricsGraphNs506.combinatorics_graph_eq_lem_4484 hx hy s t

end PlacedTensorLiouville
