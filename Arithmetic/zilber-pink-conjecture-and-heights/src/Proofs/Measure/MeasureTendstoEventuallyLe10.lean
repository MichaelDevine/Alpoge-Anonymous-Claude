module

public import Proofs.Measure.MeasureTendstoNhdsDefs
import Proofs.Finset.FinsetCard37

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
namespace AuxStruct315
variable {L : Type*} [Lattice L] [AuxStruct315 L]
theorem aux_sym_5520 {a b : L} (h : a ≤ b) : val a ≤ val b := AuxStruct315.strict.monotone h
theorem aux_eq_lem_1841 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hlt => absurd h' (not_le.mpr (AuxStruct315.strict hlt))
private theorem aux_le_lem_1333 {x y z : L} (h : z ≤ x ⊓ y) : val (x ⊔ y) + val z ≤ val x + val y := by
  linarith [AuxStruct315.aux_sym_4634 x y, aux_sym_5520 h]
private theorem aux_le_lem_7399 {x y w : L} (h : x ⊔ y ≤ w) : val x + val y ≤ val w + val (x ⊓ y) := by
  linarith [AuxStruct315.aux_sym_4634 x y, aux_sym_5520 h]
theorem aux_lem_31852 : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  refine (aux_eq_lem_1841 (by order : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z) ?_).ge
  linarith [AuxStruct315.aux_sym_4634 (x ⊔ y) z, AuxStruct315.aux_sym_4634 x (y ⊓ z), AuxStruct315.aux_sym_4634 x y,
    AuxStruct315.aux_sym_4634 y z, aux_sym_5520 (by order : x ⊓ (y ⊓ z) ≤ x ⊓ y),
    aux_sym_5520 (by order : y ⊔ z ≤ x ⊔ y ⊔ z)]
instance (priority := 100) h_step_10 : IsModularLattice L := aux_lem_31852
theorem aux_le_lem_9282 (a b : L) : 0 ≤ rel a b := by
  unfold rel; linarith [aux_sym_5520 (inf_le_left : a ⊓ b ≤ a)]
theorem aux_eq_lem_12754 (a b : L) : rel a b = val (a ⊔ b) - val b := by
  unfold rel; linarith [AuxStruct315.aux_sym_4634 a b]
theorem aux_sym_7315 {a b : L} (h : a ≤ b) : rel a b = 0 := by
  unfold rel; rw [inf_eq_left.mpr h, sub_self]
theorem aux_le_lem_4638 {a b : L} (h : rel a b ≤ 0) : a ≤ b := by
  unfold rel at h
  exact inf_eq_left.mp (aux_eq_lem_1841 inf_le_left (by linarith))
theorem aux_le_lem_5168 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [aux_eq_lem_12754, aux_eq_lem_12754]; linarith [aux_sym_5520 (sup_le_sup_right h b)]
theorem aux_le_lem_9646 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := by
  unfold rel; linarith [aux_sym_5520 (inf_le_inf_left a h)]
theorem aux_le_lem_8682 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  unfold rel
  linarith [aux_le_lem_7399 (by order : (a ⊓ c) ⊔ (a ⊓ b) ≤ a),
    aux_sym_5520 (by order : (a ⊓ c) ⊓ (a ⊓ b) ≤ (a ⊓ c) ⊓ (b ⊓ c))]
theorem aux_le_lem_7067 (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  rw [aux_eq_lem_12754, aux_eq_lem_12754]
  linarith [aux_le_lem_1333 (by order : b ≤ (a ⊔ b) ⊓ (b ⊔ c)),
    aux_sym_5520 (by order : (a ⊔ c) ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ (b ⊔ c))]
theorem aux_le_lem_7259 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  unfold rel
  linarith [aux_le_lem_7399 (by order : (a ⊓ b) ⊔ (b ⊓ c) ≤ b),
    aux_sym_5520 (by order : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c)]
theorem aux_le_lem_717 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  rw [aux_eq_lem_12754, aux_eq_lem_12754, aux_eq_lem_12754]
  linarith [aux_le_lem_1333 (by order : b ≤ (a ⊔ b) ⊓ (a' ⊔ b)),
    aux_sym_5520 (by order : a ⊔ a' ⊔ b ≤ (a ⊔ b) ⊔ (a' ⊔ b))]
theorem aux_le_lem_4895 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  unfold rel
  linarith [aux_le_lem_7399 (by order : (a ⊓ b) ⊔ (a ⊓ b') ≤ a),
    aux_sym_5520 (by order : (a ⊓ b) ⊓ (a ⊓ b') ≤ a ⊓ (b ⊓ b'))]
theorem aux_eq_lem_3486 (a b : L) : aux_decl_247 a b = rel a b + rel b a := by
  unfold aux_decl_247 rel; rw [inf_comm b a]; linarith [AuxStruct315.aux_sym_4634 a b]
theorem aux_le_lem_7355 (a b : L) : 0 ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486]; linarith [aux_le_lem_9282 a b, aux_le_lem_9282 b a]
theorem aux_eq_lem_3923 {a b : L} (h : a ≤ b) : aux_decl_247 a b = val b - val a := by
  unfold aux_decl_247; rw [sup_eq_right.mpr h, inf_eq_left.mpr h]
theorem aux_eq_lem_9494 (a b : L) : val a - val b = rel a b - rel b a := by
  unfold rel; rw [inf_comm b a]; ring
theorem aux_le_lem_3476 (a b : L) : |val a - val b| ≤ aux_decl_247 a b := by
  rw [abs_le, aux_eq_lem_3486, aux_eq_lem_9494]
  constructor <;> linarith [aux_le_lem_9282 a b, aux_le_lem_9282 b a]
theorem aux_le_lem_9554 (a b c : L) : aux_decl_247 (a ⊔ c) (b ⊔ c) ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486]; linarith [aux_le_lem_7067 a b c, aux_le_lem_7067 b a c]
theorem aux_le_lem_9678 (a b c : L) : aux_decl_247 (a ⊓ c) (b ⊓ c) ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486]; linarith [aux_le_lem_8682 a b c, aux_le_lem_8682 b a c]
theorem aux_le_lem_1306 {L' : Type*} [Lattice L'] [AuxStruct315 L'] {f : L → L'} (hf : Monotone f)
    (aux_sym_6589 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  unfold rel
  linarith [aux_sym_6589 a, aux_sym_6589 (a ⊓ b), aux_sym_5520 (le_inf (hf inf_le_left) (hf inf_le_right) :
    f (a ⊓ b) ≤ f a ⊓ f b)]
theorem aux_le_lem_4863 {L' : Type*} [Lattice L'] [AuxStruct315 L'] {f : L → L'} (hf : Monotone f)
    (aux_sym_6589 : ∀ a, val (f a) = val a) (a b : L) : aux_decl_247 (f a) (f b) ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486]; linarith [aux_le_lem_1306 hf aux_sym_6589 a b, aux_le_lem_1306 hf aux_sym_6589 b a]
theorem aux_sym_5233 (a : L) : aux_decl_247 a a = 0 := by simp [aux_decl_247]
theorem aux_eq_lem_10867 (a b : L) : aux_decl_247 a b = aux_decl_247 b a := by unfold aux_decl_247; rw [sup_comm, inf_comm]
theorem aux_le_lem_7107 (a b c : L) : aux_decl_247 a c ≤ aux_decl_247 a b + aux_decl_247 b c := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486, aux_eq_lem_3486]; linarith [aux_le_lem_7259 a b c, aux_le_lem_7259 c b a]
theorem aux_eq_lem_553 {a b : L} (h : aux_decl_247 a b = 0) : a = b := by
  rw [aux_eq_lem_3486] at h
  exact le_antisymm (aux_le_lem_4638 (by linarith [aux_le_lem_9282 b a]))
    (aux_le_lem_4638 (by linarith [aux_le_lem_9282 a b]))
@[reducible] def distDef_2 : MetricSpace L where
  dist := aux_decl_247
  dist_self := aux_sym_5233
  dist_comm := aux_eq_lem_10867
  dist_triangle := aux_le_lem_7107
  eq_of_dist_eq_zero := fun h => aux_eq_lem_553 h
private theorem aux_eq_lem_11093 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by
  unfold rel; rw [inf_eq_right.mpr h]
private theorem aux_le_lem_4192 (a b : L) : rel a b ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486]; linarith [aux_le_lem_9282 b a]
private theorem of_filter_lem_2 {S : ℕ → L} {b c : L} (h_step_43592 : ∀ k, S k ≤ b)
    (aux_sym_6589 : Tendsto (fun k => val (S k)) atTop (𝓝 (val b))) (hc : ∀ k, S k ≤ c) : b ≤ c := by
  suffices h : ∀ k, val (S k) ≤ val b - rel b c from aux_le_lem_4638 (by linarith [le_of_tendsto' aux_sym_6589 h])
  exact fun k => by linarith [aux_le_lem_9646 b (hc k), aux_eq_lem_11093 (h_step_43592 k)]
private theorem aux_decl_49 {s : Set L} (hs : DirectedOn (· ≤ ·) s) {w : ℕ → L} (hw : ∀ n, w n ∈ s) :
    ∃ t : ℕ → L, (∀ n, t n ∈ s) ∧ (∀ n, t n ≤ t (n + 1)) ∧ ∀ n, w n ≤ t n := by
  choose! g hgs hgl hgr using hs
  let t : ℕ → L := fun n => Nat.rec (w 0) (fun n p => g p (w (n + 1))) n
  have ht : ∀ n, t n ∈ s := fun n => by
    induction n with
    | zero => exact hw 0
    | succ n ih => exact hgs _ ih _ (hw _)
  exact ⟨t, ht, fun n => hgl _ (ht n) _ (hw _),
    fun n => n.casesOn le_rfl fun n => hgr _ (ht n) _ (hw _)⟩
theorem aux_lem_298 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  obtain ⟨w, -, hwt, hws⟩ := exists_seq_tendsto_sSup (ne.image val) hb
  choose w' h_step_8428 h_step_19140 using hws
  obtain ⟨t, aux_sym_1270, h_step_36891, h_step_6816⟩ := aux_decl_49 hs h_step_8428
  have aux_sym_10764 : ∀ n, val (t n) ≤ sSup (val '' s) := fun n => hM.1 ⟨_, aux_sym_1270 n, rfl⟩
  have hvt : Tendsto (fun n => val (t n)) atTop (𝓝 (sSup (val '' s))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hwt tendsto_const_nhds
      (fun n => (h_step_19140 n) ▸ aux_sym_5520 (h_step_6816 n)) aux_sym_10764
  obtain ⟨b, aux_sym_8993, hvb⟩ := AuxStruct315.up t (monotone_nat_of_le_succ h_step_36891)
    ⟨_, by rintro _ ⟨n, rfl⟩; exact aux_sym_10764 n⟩
  refine ⟨b, ⟨fun x hx => ?_, fun c hc => of_filter_lem_2 aux_sym_8993 hvb fun n => hc (aux_sym_1270 n)⟩,
    by rwa [tendsto_nhds_unique hvb hvt]⟩
  suffices h : ∀ n, val (t n) ≤ sSup (val '' s) - rel x b from
    aux_le_lem_4638 (by linarith [le_of_tendsto' hvt h])
  intro n
  obtain ⟨u, hu, hxu, htu⟩ := hs x hx (t n) (aux_sym_1270 n)
  linarith [aux_le_lem_9646 x (aux_sym_8993 n), aux_eq_lem_12754 x (t n), aux_sym_5520 (sup_le hxu htu),
    hM.1 ⟨u, hu, rfl⟩]
@[reducible] private def auxDef_12435 : AuxStruct315 Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  aux_sym_4634 a b := (neg_add_rev _ _).symm.trans <|
    (congrArg Neg.neg (AuxStruct315.aux_sym_4634 (L := L) a b)).trans (neg_add _ _)
  strict a b h := neg_lt_neg (AuxStruct315.strict (L := L) h)
  up a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, aux_sym_6589⟩ := AuxStruct315.down (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, aux_sym_6589.neg⟩
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, aux_sym_6589⟩ := AuxStruct315.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, aux_sym_6589.neg⟩
theorem aux_exists_lem_416 {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty)
    (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  let _ := auxDef_12435 (L := L)
  obtain ⟨c, hc⟩ := hb
  obtain ⟨b, hb, aux_sym_6589⟩ := aux_lem_298 (L := Lᵒᵈ) (s := OrderDual.ofDual ⁻¹' s) hs ne
    ⟨-c, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hc ⟨x, hx, rfl⟩)⟩
  exact ⟨OrderDual.ofDual b, hb, fun _ ⟨x, hx, e⟩ => e ▸ aux_sym_5520 (hb.1 hx), fun d hd =>
    neg_le_neg_iff.mp (aux_sym_6589.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hd ⟨x, hx, rfl⟩)))⟩
private theorem aux_le_lem_5414 (v : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (v (k + 1)) (v k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range v) b ∧ val b ≤ val (v 0) + 2 * ε := by
  have bound : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := aux_le_lem_9646 (v (k + 1)) (le_partialSups v k)
      rw [aux_eq_lem_12754, sup_comm] at h1
      rw [show partialSups v (k + 1) = partialSups v k ⊔ v (k + 1) from partialSups_succ v k,
        pow_succ]
      linarith [h k]
  have bound' : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε := fun k => by
    linarith [bound k, (by positivity : 0 ≤ 2 * ε * (1 / 2 : ℝ) ^ k)]
  obtain ⟨b, h_step_13812, hvb⟩ := AuxStruct315.up (partialSups v) (partialSups v).monotone
    ⟨_, by rintro _ ⟨k, rfl⟩; exact bound' k⟩
  refine ⟨b, ⟨?_, fun c hc => of_filter_lem_2 h_step_13812 hvb fun k =>
    partialSups_le v k c fun j _ => hc ⟨j, rfl⟩⟩, le_of_tendsto' hvb bound'⟩
  rintro _ ⟨k, rfl⟩
  exact (le_partialSups v k).trans (h_step_13812 k)
theorem aux_lem_277 : @CompleteSpace L (distDef_2 (L := L)).toUniformSpace := by
  let _ := distDef_2 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) fun u hu => ?_
  change ∀ N n m, N ≤ n → N ≤ m → aux_decl_247 (u n) (u m) < _ at hu
  have tail : ∀ N, ∃ j, IsLUB (Set.range fun k => u (N + k)) j ∧
      val j ≤ val (u N) + 2 * (1 / 2) ^ N := fun N =>
    aux_le_lem_5414 (fun k => u (N + k)) (by positivity) fun k => by
      refine (aux_le_lem_4192 _ _).trans (le_of_lt ?_)
      rw [← pow_add]
      exact hu (N + k) _ _ (by omega) le_rfl
  choose j hj using tail
  have hanti : Antitone j := antitone_nat_of_succ_le fun N => (hj (N + 1)).1.2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj N).1.1 ⟨k + 1, by dsimp only; congr 1; omega⟩)
  have h_step_32457 : ∀ n, u n ≤ j n := fun n => by simpa using (hj n).1.1 ⟨0, rfl⟩
  have aux_sym_8976 : ∀ n, val (u 0) - 1 ≤ val (j n) := fun n => by
    linarith [hu 0 n 0 n.zero_le le_rfl, pow_zero (1 / 2 : ℝ),
      (abs_le.mp (aux_le_lem_3476 (u n) (u 0))).1, aux_sym_5520 (h_step_32457 n)]
  obtain ⟨x, hxj, hvx⟩ := AuxStruct315.down j hanti ⟨_, by rintro _ ⟨n, rfl⟩; exact aux_sym_8976 n⟩
  have hg : Tendsto (fun n => 2 * (1 / 2 : ℝ) ^ n + (val (j n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).add (hvx.sub_const (val x))
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun n => aux_le_lem_7355 _ _) (fun n => ?_) hg⟩
  change aux_decl_247 _ _ ≤ _
  linarith [aux_le_lem_7107 (u n) (j n) x, aux_eq_lem_3923 (h_step_32457 n), aux_eq_lem_10867 (j n) x, aux_eq_lem_3923 (hxj n),
    (hj n).2]
theorem aux_lem_21994 (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, aux_decl_247 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => aux_decl_247 (a n) b) atTop (𝓝 0) := by
  let _ := distDef_2 (L := L)
  have _ : CompleteSpace L := aux_lem_277
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr h : CauchySeq a)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.mp hb⟩
theorem le_of_tendsto_eventually_lem_5 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => aux_decl_247 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => aux_decl_247 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine aux_le_lem_4638 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  linarith [aux_le_lem_7259 x (a i) y, aux_le_lem_7259 (a i) (b i) y, aux_sym_7315 hi, aux_le_lem_4192 x (a i),
    aux_eq_lem_10867 x (a i), aux_le_lem_4192 (b i) y]
theorem aux_exists_lem_511 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  classical
  have hm : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := aux_lem_298 (directedOn_range.mpr hm.directed_le) (Set.range_nonempty _)
    ⟨val ⊤, by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact aux_sym_5520 le_top⟩
  refine ⟨b, fun x hx => hb.1 ⟨{⟨x, hx⟩}, by simp⟩, fun c hc => hb.2 ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sup_le fun i _ => hc i.2
theorem aux_exists_lem_90 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b := by
  obtain ⟨b, hb⟩ := aux_exists_lem_511 (lowerBounds s)
  exact ⟨b, isLUB_lowerBounds.mp hb⟩
def aux_decl_224 (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, aux_decl_247 a b < ε}
theorem aux_subset_lem_206 (s : Set L) : s ⊆ aux_decl_224 s := by
  intro a ha ε hε
  exact ⟨a, ha, by rw [aux_sym_5233]; exact hε⟩
theorem aux_eq_lem_13020 (s : Set L) : aux_decl_224 (aux_decl_224 s) = aux_decl_224 s := by
  refine Set.Subset.antisymm (fun a ha ε hε => ?_) (aux_subset_lem_206 _)
  obtain ⟨b, hb, hab⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb (ε / 2) (half_pos hε)
  exact ⟨c, hc, by linarith [aux_le_lem_7107 a b c]⟩
theorem aux_lem_32012 {s : Set L} (h : SupClosed s) : SupClosed (aux_decl_224 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊔ b', h ha' hb', ?_⟩
  have e2 := aux_le_lem_9554 b b' a'
  rw [sup_comm b a', sup_comm b' a'] at e2
  linarith [aux_le_lem_7107 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), aux_le_lem_9554 a a' b]
theorem aux_lem_11337 {s : Set L} (h : InfClosed s) : InfClosed (aux_decl_224 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊓ b', h ha' hb', ?_⟩
  have e2 := aux_le_lem_9678 b b' a'
  rw [inf_comm b a', inf_comm b' a'] at e2
  linarith [aux_le_lem_7107 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), aux_le_lem_9678 a a' b]
end AuxStruct315
namespace aux_sym_7861
@[reducible] def auxDef_4069 (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : AuxStruct315 L]
    (h : val (⊥ : L) = 0) :
    aux_sym_7861 L where
  __ := i
  __ := j
  sSup s := (AuxStruct315.aux_exists_lem_511 s).choose
  sInf s := (AuxStruct315.aux_exists_lem_90 s).choose
  isLUB_sSup s := (AuxStruct315.aux_exists_lem_511 s).choose_spec
  isGLB_sInf s := (AuxStruct315.aux_exists_lem_90 s).choose_spec
  toAuxStruct315 := v
  val_bot := h
variable {L : Type*} [aux_sym_7861 L]
theorem aux_sym_10201 (a : L) : 0 ≤ val a := val_bot (L := L) ▸ AuxStruct315.aux_sym_5520 bot_le
theorem aux_sym_630 (a : L) : val a ≤ aux_sym_127 L := AuxStruct315.aux_sym_5520 le_top
theorem aux_sym_505 : 0 ≤ aux_sym_127 L := aux_sym_10201 ⊤
theorem aux_eq_lem_16269 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (AuxStruct315.aux_eq_lem_1841 bot_le (by rw [val_bot]; exact h)).symm
theorem aux_eq_lem_10454 {a : L} (h : aux_sym_127 L ≤ val a) : a = ⊤ := AuxStruct315.aux_eq_lem_1841 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem i_sup_lem_6 (h : Directed (· ≤ ·) a) :
    IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := AuxStruct315.aux_lem_298 (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨aux_sym_127 L, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact aux_sym_630 _⟩
  obtain rfl : b = ⨆ i, a i := hb.unique isLUB_iSup
  rwa [← Set.range_comp] at hvb
theorem i_inf_lem_3 (h : Directed (· ≥ ·) a) :
    IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := AuxStruct315.aux_exists_lem_416 (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact aux_sym_10201 _⟩
  obtain rfl : b = ⨅ i, a i := hb.unique isGLB_iInf
  rwa [← Set.range_comp] at hvb
omit [Nonempty ι] in
private theorem aux_le_lem_8034 {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i)
    (hs : ∀ δ > 0, ∃ i, d i < δ) {r C : ℝ} (h : ∀ i, r ≤ C * d i) : r ≤ 0 := by
  refine le_of_not_gt fun hr => ?_
  obtain ⟨i, hi⟩ := hs (r / (|C| + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) (h0 i), h0 i, abs_nonneg C]
theorem i_sup_eq_lem_24 {L' : Type*} [aux_sym_7861 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (aux_sym_6589 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine (AuxStruct315.aux_eq_lem_1841 (iSup_le fun i => hf (le_iSup a i))
    (sub_nonpos.mp ?_)).symm
  have hl := i_sup_lem_6 h
  refine aux_le_lem_8034 (d := fun i => val (⨆ i, a i) - val (a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ := hl.exists_between (sub_lt_self _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [aux_sym_6589 _ _ (le_iSup a i), AuxStruct315.aux_sym_5520 (le_iSup (fun i => f (a i)) i)]
theorem i_inf_eq_lem_5 {L' : Type*} [aux_sym_7861 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (aux_sym_6589 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine AuxStruct315.aux_eq_lem_1841 (le_iInf fun i => hf (iInf_le a i)) (sub_nonpos.mp ?_)
  have hl := i_inf_lem_3 h
  refine aux_le_lem_8034 (d := fun i => val (a i) - val (⨅ i, a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, -, hi⟩ := hl.exists_between (lt_add_of_pos_right _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [aux_sym_6589 _ _ (iInf_le a i), AuxStruct315.aux_sym_5520 (iInf_le (fun i => f (a i)) i)]
theorem i_sup_eq_lem_11 (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i :=
  i_sup_eq_lem_24 (f := (b ⊓ ·)) (C := 1) (fun _ _ hxy => inf_le_inf_left b hxy)
    (fun x y hyx => by
      have := AuxStruct315.aux_le_lem_9678 y x b
      rw [inf_comm y, inf_comm x, AuxStruct315.aux_eq_lem_3923 hyx,
        AuxStruct315.aux_eq_lem_3923 (inf_le_inf_left b hyx)] at this
      linarith) h
theorem i_inf_eq_lem_11 (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i :=
  i_inf_eq_lem_5 (f := (b ⊔ ·)) (C := 1) (fun _ _ hxy => sup_le_sup_left hxy b)
    (fun x y hyx => by
      have := AuxStruct315.aux_le_lem_9554 y x b
      rw [sup_comm y, sup_comm x, AuxStruct315.aux_eq_lem_3923 hyx,
        AuxStruct315.aux_eq_lem_3923 (sup_le_sup_left hyx b)] at this
      linarith) h
end Directed
theorem tendsto_nhds_lem_146 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Monotone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => AuxStruct315.aux_sym_5520 (h hij)) (i_sup_lem_6 h.directed_le)
theorem tendsto_nhds_lem_204 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Antitone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => AuxStruct315.aux_sym_5520 (h hij)) (i_inf_lem_3 h.directed_ge)
theorem finset_i_sup_lt_lem {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  classical
  have hm : Monotone fun t : Finset ι => t.sup a := fun _ _ h => Finset.sup_mono h
  have e : (⨆ t : Finset ι, t.sup a) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset]
  obtain ⟨_, ⟨t, rfl⟩, ht, -⟩ :=
    (i_sup_lem_6 hm.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨t, by rw [← e]; linarith⟩
theorem finset_i_inf_lt_lem {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  classical
  have hm : Antitone fun t : Finset ι => t.inf a := fun _ _ h => Finset.inf_mono h
  have e : (⨅ t : Finset ι, t.inf a) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf, ← iInf_eq_iInf_finset]
  obtain ⟨_, ⟨t, rfl⟩, -, ht⟩ :=
    (i_inf_lem_3 hm.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨t, by rwa [e] at ht⟩
theorem tendsto_nhds_le_lem_19 {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩,
    fun n => le_iSup (fun n => (c n).1) n,
    (tendsto_nhds_lem_146 (fun _ _ hij => h hij)).sub_const (val b)⟩
theorem tendsto_nhds_le_lem_10 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩,
    fun n => iInf_le (fun n => (c n).1) n,
    (tendsto_nhds_lem_204 (fun _ _ hij => h hij)).sub_const (val b)⟩
@[reducible] def auxDef_4973 (b a : L) : AuxStruct315 (Set.Icc b a) where
  val c := val c.1 - val b
  aux_sym_4634 c d := by
    show val (_ ⊔ _) - val b + (val (_ ⊓ _) - val b) = val _ - val b + (val _ - val b)
    linarith [AuxStruct315.aux_sym_4634 c.1 d.1]
  strict _ _ h := sub_lt_sub_right (AuxStruct315.strict (L := L) h) _
  up c h _ := tendsto_nhds_le_lem_19 c h
  down c h _ := tendsto_nhds_le_lem_10 c h
instance h_step_52712 (b a : L) [Fact (b ≤ a)] : aux_sym_7861 (Set.Icc b a) :=
  @auxDef_4069 (Set.Icc b a) _ _ (auxDef_4973 b a) (sub_self (val b))
theorem aux_eq_lem_1032 {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end aux_sym_7861
theorem of_finset_lem_206 {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
    [LinearOrder β] {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y)
    (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) :=
  AuxNs3307.of_finset_lem_279 hx hy s t
end aux_sym_4249
