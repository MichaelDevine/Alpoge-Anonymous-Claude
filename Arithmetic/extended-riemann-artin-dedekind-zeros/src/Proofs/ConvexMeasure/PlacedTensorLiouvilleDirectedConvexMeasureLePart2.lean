module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs2062
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs506MatrixCoeffMatrixPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
namespace ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs2062 L]
theorem convex_measure_le_lem_2072 {a b : L} (h : a ≤ b) : val a ≤ val b := ConvexMeasureNs2062.strict.monotone h
theorem convex_measure_le_lem_460 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hlt => absurd h' (not_le.mpr (ConvexMeasureNs2062.strict hlt))
private theorem matrix_linear_le_lem_318 {x y z : L} (h : z ≤ x ⊓ y) : val (x ⊔ y) + val z ≤ val x + val y := by
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 x y, convex_measure_le_lem_2072 h]
private theorem convex_measure_le_lem_3042 {x y w : L} (h : x ⊔ y ≤ w) : val x + val y ≤ val w + val (x ⊓ y) := by
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 x y, convex_measure_le_lem_2072 h]
theorem convex_measure_le_lem_4174 : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  refine (convex_measure_le_lem_460 (by order : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z) ?_).ge
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (x ⊔ y) z, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 x (y ⊓ z), ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 x y,
    ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 y z, convex_measure_le_lem_2072 (by order : x ⊓ (y ⊓ z) ≤ x ⊓ y),
    convex_measure_le_lem_2072 (by order : y ⊔ z ≤ x ⊔ y ⊔ z)]
instance (priority := 100) h_step_hyp_10 : IsModularLattice L := convex_measure_le_lem_4174
theorem convex_measure_le_lem_3808 (a b : L) : 0 ≤ rel a b := by
  unfold rel; linarith [convex_measure_le_lem_2072 (inf_le_left : a ⊓ b ≤ a)]
theorem convex_measure_eq_zero_lem_872 (a b : L) : rel a b = val (a ⊔ b) - val b := by
  unfold rel; linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b]
theorem convex_measure_eq_zero_lem_766 {a b : L} (h : a ≤ b) : rel a b = 0 := by
  unfold rel; rw [inf_eq_left.mpr h, sub_self]
theorem convex_measure_le_lem_1886 {a b : L} (h : rel a b ≤ 0) : a ≤ b := by
  unfold rel at h
  exact inf_eq_left.mp (convex_measure_le_lem_460 inf_le_left (by linarith))
theorem convex_measure_le_lem_2076 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [convex_measure_eq_zero_lem_872, convex_measure_eq_zero_lem_872]; linarith [convex_measure_le_lem_2072 (sup_le_sup_right h b)]
theorem convex_measure_le_lem_3936 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := by
  unfold rel; linarith [convex_measure_le_lem_2072 (inf_le_inf_left a h)]
theorem convex_measure_le_lem_3536 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  unfold rel
  linarith [convex_measure_le_lem_3042 (by order : (a ⊓ c) ⊔ (a ⊓ b) ≤ a),
    convex_measure_le_lem_2072 (by order : (a ⊓ c) ⊓ (a ⊓ b) ≤ (a ⊓ c) ⊓ (b ⊓ c))]
theorem convex_measure_le_lem_2880 (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  rw [convex_measure_eq_zero_lem_872, convex_measure_eq_zero_lem_872]
  linarith [matrix_linear_le_lem_318 (by order : b ≤ (a ⊔ b) ⊓ (b ⊔ c)),
    convex_measure_le_lem_2072 (by order : (a ⊔ c) ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ (b ⊔ c))]
theorem convex_measure_le_lem_2974 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  unfold rel
  linarith [convex_measure_le_lem_3042 (by order : (a ⊓ b) ⊔ (b ⊓ c) ≤ b),
    convex_measure_le_lem_2072 (by order : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c)]
theorem convex_measure_le_lem_306 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  rw [convex_measure_eq_zero_lem_872, convex_measure_eq_zero_lem_872, convex_measure_eq_zero_lem_872]
  linarith [matrix_linear_le_lem_318 (by order : b ≤ (a ⊔ b) ⊓ (a' ⊔ b)),
    convex_measure_le_lem_2072 (by order : a ⊔ a' ⊔ b ≤ (a ⊔ b) ⊔ (a' ⊔ b))]
theorem core_arithmetic_le_lem_3182 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  unfold rel
  linarith [convex_measure_le_lem_3042 (by order : (a ⊓ b) ⊔ (a ⊓ b') ≤ a),
    convex_measure_le_lem_2072 (by order : (a ⊓ b) ⊓ (a ⊓ b') ≤ a ⊓ (b ⊓ b'))]
theorem convex_measure_le_lem_906 (a b : L) : convexMeasureDef_34 a b = rel a b + rel b a := by
  unfold convexMeasureDef_34 rel; rw [inf_comm b a]; linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b]
theorem convex_measure_le_lem_3026 (a b : L) : 0 ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906]; linarith [convex_measure_le_lem_3808 a b, convex_measure_le_lem_3808 b a]
theorem convex_measure_eq_lem_1834 {a b : L} (h : a ≤ b) : convexMeasureDef_34 a b = val b - val a := by
  unfold convexMeasureDef_34; rw [sup_eq_right.mpr h, inf_eq_left.mpr h]
theorem abs_le_lem_1380 (a b : L) : val a - val b = rel a b - rel b a := by
  unfold rel; rw [inf_comm b a]; ring
theorem abs_le_lem_772 (a b : L) : |val a - val b| ≤ convexMeasureDef_34 a b := by
  rw [abs_le, convex_measure_le_lem_906, abs_le_lem_1380]
  constructor <;> linarith [convex_measure_le_lem_3808 a b, convex_measure_le_lem_3808 b a]
theorem convex_measure_le_lem_3904 (a b c : L) : convexMeasureDef_34 (a ⊔ c) (b ⊔ c) ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906]; linarith [convex_measure_le_lem_2880 a b c, convex_measure_le_lem_2880 b a c]
theorem mono_le_lem_122 (a b c : L) : convexMeasureDef_34 (a ⊓ c) (b ⊓ c) ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906]; linarith [convex_measure_le_lem_3536 a b c, convex_measure_le_lem_3536 b a c]
theorem convex_measure_le_of_mono_lem {L' : Type*} [Lattice L'] [ConvexMeasureNs2062 L'] {f : L → L'} (hf : Monotone f)
    (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  unfold rel
  linarith [core_arithmetic_eq_lem_15176 a, core_arithmetic_eq_lem_15176 (a ⊓ b), convex_measure_le_lem_2072 (le_inf (hf inf_le_left) (hf inf_le_right) :
    f (a ⊓ b) ≤ f a ⊓ f b)]
theorem core_arithmetic_le_of_matrix_lem_52 {L' : Type*} [Lattice L'] [ConvexMeasureNs2062 L'] {f : L → L'} (hf : Monotone f)
    (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (a b : L) : convexMeasureDef_34 (f a) (f b) ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906]; linarith [convex_measure_le_of_mono_lem hf core_arithmetic_eq_lem_15176 a b, convex_measure_le_of_mono_lem hf core_arithmetic_eq_lem_15176 b a]
theorem convex_measure_eq_zero_lem_548 (a : L) : convexMeasureDef_34 a a = 0 := by simp [convexMeasureDef_34]
theorem convex_measure_le_lem_2826 (a b : L) : convexMeasureDef_34 a b = convexMeasureDef_34 b a := by unfold convexMeasureDef_34; rw [sup_comm, inf_comm]
theorem convex_measure_eq_zero_lem_780 (a b c : L) : convexMeasureDef_34 a c ≤ convexMeasureDef_34 a b + convexMeasureDef_34 b c := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906, convex_measure_le_lem_906]; linarith [convex_measure_le_lem_2974 a b c, convex_measure_le_lem_2974 c b a]
theorem convex_measure_eq_lem_270 {a b : L} (h : convexMeasureDef_34 a b = 0) : a = b := by
  rw [convex_measure_le_lem_906] at h
  exact le_antisymm (convex_measure_le_lem_1886 (by linarith [convex_measure_le_lem_3808 b a]))
    (convex_measure_le_lem_1886 (by linarith [convex_measure_le_lem_3808 a b]))
@[reducible] def convexMeasureDef_22 : MetricSpace L where
  dist := convexMeasureDef_34
  dist_self := convex_measure_eq_zero_lem_548
  dist_comm := convex_measure_le_lem_2826
  dist_triangle := convex_measure_eq_zero_lem_780
  eq_of_dist_eq_zero := fun h => convex_measure_eq_lem_270 h
private theorem convex_measure_le_lem_2904 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by
  unfold rel; rw [inf_eq_right.mpr h]
private theorem tendsto_le_lem_20 (a b : L) : rel a b ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906]; linarith [convex_measure_le_lem_3808 b a]
private theorem convex_measure_prop_lem_326 {S : ℕ → L} {b c : L} (h_nat_deg_hyp_62 : ∀ k, S k ≤ b)
    (core_arithmetic_eq_lem_15176 : Tendsto (fun k => val (S k)) atTop (𝓝 (val b))) (hc : ∀ k, S k ≤ c) : b ≤ c := by
  suffices h : ∀ k, val (S k) ≤ val b - rel b c from convex_measure_le_lem_1886 (by linarith [le_of_tendsto' core_arithmetic_eq_lem_15176 h])
  exact fun k => by linarith [convex_measure_le_lem_3936 b (hc k), convex_measure_le_lem_2904 (h_nat_deg_hyp_62 k)]
private theorem log_card_sum_le_lem {s : Set L} (hs : DirectedOn (· ≤ ·) s) {w : ℕ → L} (hw : ∀ n, w n ∈ s) :
    ∃ t : ℕ → L, (∀ n, t n ∈ s) ∧ (∀ n, t n ≤ t (n + 1)) ∧ ∀ n, w n ≤ t n := by
  choose! g hgs hgl hgr using hs
  let t : ℕ → L := fun n => Nat.rec (w 0) (fun n p => g p (w (n + 1))) n
  have ht : ∀ n, t n ∈ s := fun n => by
    induction n with
    | zero => exact hw 0
    | succ n ih => exact hgs _ ih _ (hw _)
  exact ⟨t, ht, fun n => hgl _ (ht n) _ (hw _),
    fun n => n.casesOn le_rfl fun n => hgr _ (ht n) _ (hw _)⟩
theorem core_arithmetic_exists_lem_18 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  obtain ⟨w, -, hwt, hws⟩ := exists_seq_tendsto_sSup (ne.image val) hb
  choose w' h_step_hyp_9588 h_step_hyp_21632 using hws
  obtain ⟨t, primeSpectrumIdealPrimeDef, h_ne_hyp_304, h_le_hyp_1834⟩ := log_card_sum_le_lem hs h_step_hyp_9588
  have mvpoly_poly_ideal_exists_lem_42 : ∀ n, val (t n) ≤ sSup (val '' s) := fun n => hM.1 ⟨_, primeSpectrumIdealPrimeDef n, rfl⟩
  have hvt : Tendsto (fun n => val (t n)) atTop (𝓝 (sSup (val '' s))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hwt tendsto_const_nhds
      (fun n => (h_step_hyp_21632 n) ▸ convex_measure_le_lem_2072 (h_le_hyp_1834 n)) mvpoly_poly_ideal_exists_lem_42
  obtain ⟨b, val_prod_le_lem_4, hvb⟩ := ConvexMeasureNs2062.up t (monotone_nat_of_le_succ h_ne_hyp_304)
    ⟨_, by rintro _ ⟨n, rfl⟩; exact mvpoly_poly_ideal_exists_lem_42 n⟩
  refine ⟨b, ⟨fun x hx => ?_, fun c hc => convex_measure_prop_lem_326 val_prod_le_lem_4 hvb fun n => hc (primeSpectrumIdealPrimeDef n)⟩,
    by rwa [tendsto_nhds_unique hvb hvt]⟩
  suffices h : ∀ n, val (t n) ≤ sSup (val '' s) - rel x b from
    convex_measure_le_lem_1886 (by linarith [le_of_tendsto' hvt h])
  intro n
  obtain ⟨u, hu, hxu, htu⟩ := hs x hx (t n) (primeSpectrumIdealPrimeDef n)
  linarith [convex_measure_le_lem_3936 x (val_prod_le_lem_4 n), convex_measure_eq_zero_lem_872 x (t n), convex_measure_le_lem_2072 (sup_le hxu htu),
    hM.1 ⟨u, hu, rfl⟩]
@[reducible] private def coreArithmeticDef_2556 : ConvexMeasureNs2062 Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  matrix_linear_exists_of_matrix_lem_30 a b := (neg_add_rev _ _).symm.trans <|
    (congrArg Neg.neg (ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (L := L) a b)).trans (neg_add _ _)
  strict a b h := neg_lt_neg (ConvexMeasureNs2062.strict (L := L) h)
  up a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs2062.down (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, core_arithmetic_eq_lem_15176.neg⟩
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs2062.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, core_arithmetic_eq_lem_15176.neg⟩
theorem convex_measure_exists_lem_416 {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty)
    (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  let _ := coreArithmeticDef_2556 (L := L)
  obtain ⟨c, hc⟩ := hb
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_exists_lem_18 (L := Lᵒᵈ) (s := OrderDual.ofDual ⁻¹' s) hs ne
    ⟨-c, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hc ⟨x, hx, rfl⟩)⟩
  exact ⟨OrderDual.ofDual b, hb, fun _ ⟨x, hx, e⟩ => e ▸ convex_measure_le_lem_2072 (hb.1 hx), fun d hd =>
    neg_le_neg_iff.mp (core_arithmetic_eq_lem_15176.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hd ⟨x, hx, rfl⟩)))⟩
private theorem convex_measure_exists_lem_282 (v : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (v (k + 1)) (v k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range v) b ∧ val b ≤ val (v 0) + 2 * ε := by
  have bound : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := convex_measure_le_lem_3936 (v (k + 1)) (le_partialSups v k)
      rw [convex_measure_eq_zero_lem_872, sup_comm] at h1
      rw [show partialSups v (k + 1) = partialSups v k ⊔ v (k + 1) from partialSups_succ v k,
        pow_succ]
      linarith [h k]
  have bound' : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε := fun k => by
    linarith [bound k, (by positivity : 0 ≤ 2 * ε * (1 / 2 : ℝ) ^ k)]
  obtain ⟨b, h_step_hyp_15650, hvb⟩ := ConvexMeasureNs2062.up (partialSups v) (partialSups v).monotone
    ⟨_, by rintro _ ⟨k, rfl⟩; exact bound' k⟩
  refine ⟨b, ⟨?_, fun c hc => convex_measure_prop_lem_326 h_step_hyp_15650 hvb fun k =>
    partialSups_le v k c fun j _ => hc ⟨j, rfl⟩⟩, le_of_tendsto' hvb bound'⟩
  rintro _ ⟨k, rfl⟩
  exact (le_partialSups v k).trans (h_step_hyp_15650 k)
theorem matrix_exists_of_lin_indep_lem : @CompleteSpace L (convexMeasureDef_22 (L := L)).toUniformSpace := by
  let _ := convexMeasureDef_22 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) fun u hu => ?_
  change ∀ N n m, N ≤ n → N ≤ m → convexMeasureDef_34 (u n) (u m) < _ at hu
  have tail : ∀ N, ∃ j, IsLUB (Set.range fun k => u (N + k)) j ∧
      val j ≤ val (u N) + 2 * (1 / 2) ^ N := fun N =>
    convex_measure_exists_lem_282 (fun k => u (N + k)) (by positivity) fun k => by
      refine (tendsto_le_lem_20 _ _).trans (le_of_lt ?_)
      rw [← pow_add]
      exact hu (N + k) _ _ (by omega) le_rfl
  choose j hj using tail
  have hanti : Antitone j := antitone_nat_of_succ_le fun N => (hj (N + 1)).1.2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj N).1.1 ⟨k + 1, by dsimp only; congr 1; omega⟩)
  have h_val_hyp_190 : ∀ n, u n ≤ j n := fun n => by simpa using (hj n).1.1 ⟨0, rfl⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n, val (u 0) - 1 ≤ val (j n) := fun n => by
    linarith [hu 0 n 0 n.zero_le le_rfl, pow_zero (1 / 2 : ℝ),
      (abs_le.mp (abs_le_lem_772 (u n) (u 0))).1, convex_measure_le_lem_2072 (h_val_hyp_190 n)]
  obtain ⟨x, hxj, hvx⟩ := ConvexMeasureNs2062.down j hanti ⟨_, by rintro _ ⟨n, rfl⟩; exact polynomial_rings_le_of_mvpoly_poly_lem_152 n⟩
  have hg : Tendsto (fun n => 2 * (1 / 2 : ℝ) ^ n + (val (j n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).add (hvx.sub_const (val x))
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun n => convex_measure_le_lem_3026 _ _) (fun n => ?_) hg⟩
  change convexMeasureDef_34 _ _ ≤ _
  linarith [convex_measure_eq_zero_lem_780 (u n) (j n) x, convex_measure_eq_lem_1834 (h_val_hyp_190 n), convex_measure_le_lem_2826 (j n) x, convex_measure_eq_lem_1834 (hxj n),
    (hj n).2]
theorem tendsto_eq_lem_416 (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, convexMeasureDef_34 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => convexMeasureDef_34 (a n) b) atTop (𝓝 0) := by
  let _ := convexMeasureDef_22 (L := L)
  have _ : CompleteSpace L := matrix_exists_of_lin_indep_lem
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr h : CauchySeq a)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.mp hb⟩
theorem convex_measure_le_of_tendsto_lem_22 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => convexMeasureDef_34 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => convexMeasureDef_34 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine convex_measure_le_lem_1886 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  linarith [convex_measure_le_lem_2974 x (a i) y, convex_measure_le_lem_2974 (a i) (b i) y, convex_measure_eq_zero_lem_766 hi, tendsto_le_lem_20 x (a i),
    convex_measure_le_lem_2826 x (a i), tendsto_le_lem_20 (b i) y]
theorem mono_exists_lem_12 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  classical
  have hm : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := core_arithmetic_exists_lem_18 (directedOn_range.mpr hm.directed_le) (Set.range_nonempty _)
    ⟨val ⊤, by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact convex_measure_le_lem_2072 le_top⟩
  refine ⟨b, fun x hx => hb.1 ⟨{⟨x, hx⟩}, by simp⟩, fun c hc => hb.2 ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sup_le fun i _ => hc i.2
theorem convex_measure_exists_lem_86 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b := by
  obtain ⟨b, hb⟩ := mono_exists_lem_12 (lowerBounds s)
  exact ⟨b, isLUB_lowerBounds.mp hb⟩
def core_arithmetic_eq_lem_154 (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, convexMeasureDef_34 a b < ε}
theorem convex_measure_subset_lem_38 (s : Set L) : s ⊆ core_arithmetic_eq_lem_154 s := by
  intro a ha ε hε
  exact ⟨a, ha, by rw [convex_measure_eq_zero_lem_548]; exact hε⟩
theorem convex_measure_eq_lem_5974 (s : Set L) : core_arithmetic_eq_lem_154 (core_arithmetic_eq_lem_154 s) = core_arithmetic_eq_lem_154 s := by
  refine Set.Subset.antisymm (fun a ha ε hε => ?_) (convex_measure_subset_lem_38 _)
  obtain ⟨b, hb, hab⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb (ε / 2) (half_pos hε)
  exact ⟨c, hc, by linarith [convex_measure_eq_zero_lem_780 a b c]⟩
theorem convex_measure_eq_lem_7398 {s : Set L} (h : SupClosed s) : SupClosed (core_arithmetic_eq_lem_154 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊔ b', h ha' hb', ?_⟩
  have e2 := convex_measure_le_lem_3904 b b' a'
  rw [sup_comm b a', sup_comm b' a'] at e2
  linarith [convex_measure_eq_zero_lem_780 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), convex_measure_le_lem_3904 a a' b]
theorem convex_measure_eq_lem_2614 {s : Set L} (h : InfClosed s) : InfClosed (core_arithmetic_eq_lem_154 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊓ b', h ha' hb', ?_⟩
  have e2 := mono_le_lem_122 b b' a'
  rw [inf_comm b a', inf_comm b' a'] at e2
  linarith [convex_measure_eq_zero_lem_780 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), mono_le_lem_122 a a' b]
end ConvexMeasureNs2062
namespace CoreArithmeticExtendNs4
@[reducible] def convexMeasureDef_262 (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : ConvexMeasureNs2062 L]
    (h : val (⊥ : L) = 0) :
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
theorem convex_measure_le_lem_4276 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (ConvexMeasureNs2062.convex_measure_le_lem_460 bot_le (by rw [val_bot]; exact h)).symm
theorem convex_measure_le_lem_2720 {a : L} (h : mass_2 L ≤ val a) : a = ⊤ := ConvexMeasureNs2062.convex_measure_le_lem_460 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem convex_measure_eq_lem_2968 (h : Directed (· ≤ ·) a) :
    IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := ConvexMeasureNs2062.core_arithmetic_exists_lem_18 (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨mass_2 L, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact convex_measure_le_lem_156 _⟩
  obtain rfl : b = ⨆ i, a i := hb.unique isLUB_iSup
  rwa [← Set.range_comp] at hvb
theorem convex_measure_eq_lem_1810 (h : Directed (· ≥ ·) a) :
    IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := ConvexMeasureNs2062.convex_measure_exists_lem_416 (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact convex_measure_le_lem_4022 _⟩
  obtain rfl : b = ⨅ i, a i := hb.unique isGLB_iInf
  rwa [← Set.range_comp] at hvb
omit [Nonempty ι] in
private theorem convex_measure_le_lem_3258 {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i)
    (hs : ∀ δ > 0, ∃ i, d i < δ) {r C : ℝ} (h : ∀ i, r ≤ C * d i) : r ≤ 0 := by
  refine le_of_not_gt fun hr => ?_
  obtain ⟨i, hi⟩ := hs (r / (|C| + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) (h0 i), h0 i, abs_nonneg C]
theorem convex_measure_eq_of_mono_lem_8 {L' : Type*} [CoreArithmeticExtendNs4 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (core_arithmetic_eq_lem_15176 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (iSup_le fun i => hf (le_iSup a i))
    (sub_nonpos.mp ?_)).symm
  have hl := convex_measure_eq_lem_2968 h
  refine convex_measure_le_lem_3258 (d := fun i => val (⨆ i, a i) - val (a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ := hl.exists_between (sub_lt_self _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [core_arithmetic_eq_lem_15176 _ _ (le_iSup a i), ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_iSup (fun i => f (a i)) i)]
theorem convex_measure_eq_of_mono_lem_6 {L' : Type*} [CoreArithmeticExtendNs4 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (core_arithmetic_eq_lem_15176 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 (le_iInf fun i => hf (iInf_le a i)) (sub_nonpos.mp ?_)
  have hl := convex_measure_eq_lem_1810 h
  refine convex_measure_le_lem_3258 (d := fun i => val (a i) - val (⨅ i, a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, -, hi⟩ := hl.exists_between (lt_add_of_pos_right _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [core_arithmetic_eq_lem_15176 _ _ (iInf_le a i), ConvexMeasureNs2062.convex_measure_le_lem_2072 (iInf_le (fun i => f (a i)) i)]
theorem convex_measure_eq_lem_1236 (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i :=
  convex_measure_eq_of_mono_lem_8 (f := (b ⊓ ·)) (C := 1) (fun _ _ hxy => inf_le_inf_left b hxy)
    (fun x y hyx => by
      have := ConvexMeasureNs2062.mono_le_lem_122 y x b
      rw [inf_comm y, inf_comm x, ConvexMeasureNs2062.convex_measure_eq_lem_1834 hyx,
        ConvexMeasureNs2062.convex_measure_eq_lem_1834 (inf_le_inf_left b hyx)] at this
      linarith) h
theorem convex_measure_eq_lem_2212 (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i :=
  convex_measure_eq_of_mono_lem_6 (f := (b ⊔ ·)) (C := 1) (fun _ _ hxy => sup_le_sup_left hxy b)
    (fun x y hyx => by
      have := ConvexMeasureNs2062.convex_measure_le_lem_3904 y x b
      rw [sup_comm y, sup_comm x, ConvexMeasureNs2062.convex_measure_eq_lem_1834 hyx,
        ConvexMeasureNs2062.convex_measure_eq_lem_1834 (sup_le_sup_left hyx b)] at this
      linarith) h
end Directed
theorem tendsto_eq_of_mono_lem_2 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Monotone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => ConvexMeasureNs2062.convex_measure_le_lem_2072 (h hij)) (convex_measure_eq_lem_2968 h.directed_le)
theorem tendsto_eq_lem_404 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Antitone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => ConvexMeasureNs2062.convex_measure_le_lem_2072 (h hij)) (convex_measure_eq_lem_1810 h.directed_ge)
theorem convex_measure_lt_lem_64 {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  classical
  have hm : Monotone fun t : Finset ι => t.sup a := fun _ _ h => Finset.sup_mono h
  have e : (⨆ t : Finset ι, t.sup a) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset]
  obtain ⟨_, ⟨t, rfl⟩, ht, -⟩ :=
    (convex_measure_eq_lem_2968 hm.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨t, by rw [← e]; linarith⟩
theorem convex_measure_lt_lem_398 {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  classical
  have hm : Antitone fun t : Finset ι => t.inf a := fun _ _ h => Finset.inf_mono h
  have e : (⨅ t : Finset ι, t.inf a) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf, ← iInf_eq_iInf_finset]
  obtain ⟨_, ⟨t, rfl⟩, -, ht⟩ :=
    (convex_measure_eq_lem_1810 hm.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨t, by rwa [e] at ht⟩
theorem tendsto_le_of_mono_lem_2 {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩,
    fun n => le_iSup (fun n => (c n).1) n,
    (tendsto_eq_of_mono_lem_2 (fun _ _ hij => h hij)).sub_const (val b)⟩
theorem tendsto_le_lem_28 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩,
    fun n => iInf_le (fun n => (c n).1) n,
    (tendsto_eq_lem_404 (fun _ _ hij => h hij)).sub_const (val b)⟩
@[reducible] def convexMeasureDef_314 (b a : L) : ConvexMeasureNs2062 (Set.Icc b a) where
  val c := val c.1 - val b
  matrix_linear_exists_of_matrix_lem_30 c d := by
    show val (_ ⊔ _) - val b + (val (_ ⊓ _) - val b) = val _ - val b + (val _ - val b)
    linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 c.1 d.1]
  strict _ _ h := sub_lt_sub_right (ConvexMeasureNs2062.strict (L := L) h) _
  up c h _ := tendsto_le_of_mono_lem_2 c h
  down c h _ := tendsto_le_lem_28 c h
instance h_step_hyp_59560 (b a : L) [Fact (b ≤ a)] : CoreArithmeticExtendNs4 (Set.Icc b a) :=
  @convexMeasureDef_262 (Set.Icc b a) _ _ (convexMeasureDef_314 b a) (sub_self (val b))
theorem convex_measure_eq_lem_496 {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CoreArithmeticExtendNs4
theorem convex_measure_eq_lem_4058 {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
    [LinearOrder β] {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y)
    (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) :=
  CombinatoricsGraphNs506.combinatorics_graph_eq_lem_4484 hx hy s t
end PlacedTensorLiouville
