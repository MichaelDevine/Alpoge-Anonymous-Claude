module

public import Proofs.Measure.MeasureTendstoNhdsDefs
import Proofs.Finset.FinsetCard11

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct315
variable {L : Type*} [Lattice L] [AuxStruct315 L]
theorem aux_lem_31852 : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := aux_sym_4634 (x ⊔ y) z
  have e₂ := aux_sym_4634 y z
  have e₃ := aux_sym_4634 x (y ⊓ z)
  have e₄ := aux_sym_4634 x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) h_step_10 : IsModularLattice L := aux_lem_31852
theorem aux_sym_5520 {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem aux_eq_lem_1841 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem aux_le_lem_9282 (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (aux_sym_5520 inf_le_left)
theorem aux_eq_lem_12754 (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [aux_sym_4634 a b]
theorem aux_sym_7315 {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem aux_le_lem_4638 {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (aux_eq_lem_1841 inf_le_left (sub_nonpos.1 h))
theorem aux_le_lem_5168 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [aux_eq_lem_12754, aux_eq_lem_12754]; exact sub_le_sub_right (aux_sym_5520 (sup_le_sup_right h b)) _
theorem aux_le_lem_9646 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (aux_sym_5520 (inf_le_inf_left a h)) _
theorem aux_le_lem_8682 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := aux_le_lem_5168 (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem aux_le_lem_7067 (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := aux_le_lem_9646 a (le_sup_left : b ≤ b ⊔ c)
  rwa [aux_eq_lem_12754, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← aux_eq_lem_12754] at this
theorem aux_le_lem_7259 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := aux_le_lem_8682 b c a
  have h₂ := aux_sym_5520 (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem aux_le_lem_717 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := aux_le_lem_7259 (a ⊔ a') (b ⊔ a') b
  have h₁ := aux_le_lem_7067 a b a'
  have h₂ := aux_le_lem_7067 a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem aux_le_lem_4895 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := aux_le_lem_7259 a (a ⊓ b') (b ⊓ b')
  have h₁ := aux_le_lem_8682 a b b'
  have h₂ := aux_le_lem_8682 a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem aux_eq_lem_3486 (a b : L) : aux_decl_247 a b = rel a b + rel b a := by
  rw [aux_eq_lem_12754 a b, rel, aux_decl_247, inf_comm b a]; ring
theorem aux_le_lem_7355 (a b : L) : 0 ≤ aux_decl_247 a b := sub_nonneg.2 (aux_sym_5520 inf_le_sup)
theorem aux_eq_lem_3923 {a b : L} (h : a ≤ b) : aux_decl_247 a b = val b - val a := by rw [aux_decl_247, sup_eq_right.2 h, inf_eq_left.2 h]
theorem aux_eq_lem_9494 (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem aux_le_lem_3476 (a b : L) : |val a - val b| ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_9494, abs_le]; constructor <;> linarith [aux_le_lem_9282 a b, aux_le_lem_9282 b a]
theorem aux_le_lem_9554 (a b c : L) : aux_decl_247 (a ⊔ c) (b ⊔ c) ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486]; exact add_le_add (aux_le_lem_7067 ..) (aux_le_lem_7067 ..)
theorem aux_le_lem_9678 (a b c : L) : aux_decl_247 (a ⊓ c) (b ⊓ c) ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486]; exact add_le_add (aux_le_lem_8682 ..) (aux_le_lem_8682 ..)
theorem aux_le_lem_1306 {L' : Type*} [Lattice L'] [AuxStruct315 L'] {f : L → L'} (hf : Monotone f)
    (aux_sym_6589 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, aux_sym_6589, ← aux_sym_6589 (a ⊓ b)]; exact sub_le_sub_left (aux_sym_5520 (hf.map_inf_le a b)) _
theorem aux_le_lem_4863 {L' : Type*} [Lattice L'] [AuxStruct315 L'] {f : L → L'} (hf : Monotone f)
    (aux_sym_6589 : ∀ a, val (f a) = val a) (a b : L) : aux_decl_247 (f a) (f b) ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486]; exact add_le_add (aux_le_lem_1306 hf aux_sym_6589 a b) (aux_le_lem_1306 hf aux_sym_6589 b a)
theorem aux_sym_5233 (a : L) : aux_decl_247 a a = 0 := by simp [aux_decl_247]
theorem aux_eq_lem_10867 (a b : L) : aux_decl_247 a b = aux_decl_247 b a := by rw [aux_decl_247, aux_decl_247, sup_comm, inf_comm]
theorem aux_le_lem_7107 (a b c : L) : aux_decl_247 a c ≤ aux_decl_247 a b + aux_decl_247 b c := by
  simp only [aux_eq_lem_3486]; linarith [aux_le_lem_7259 a b c, aux_le_lem_7259 c b a]
theorem aux_eq_lem_553 {a b : L} (h : aux_decl_247 a b = 0) : a = b := by
  rw [aux_eq_lem_3486] at h
  exact le_antisymm (aux_le_lem_4638 (by linarith [aux_le_lem_9282 b a])) (aux_le_lem_4638 (by linarith [aux_le_lem_9282 a b]))
@[reducible] def distDef_2 : MetricSpace L where
  dist := aux_decl_247
  dist_self := aux_sym_5233
  dist_comm := aux_eq_lem_10867
  dist_triangle := aux_le_lem_7107
  eq_of_dist_eq_zero := aux_eq_lem_553
private theorem aux_eq_lem_11093 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem aux_le_lem_4192 (a b : L) : rel a b ≤ aux_decl_247 a b := by linarith [aux_eq_lem_3486 a b, aux_le_lem_9282 b a]
private theorem aux_exists_lem_563 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a aux_sym_10975 hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, aux_sym_10975 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', aux_sym_7719, h₁, h₂⟩ := hs e he _ (aux_sym_10975 (n + 1))
      exact ⟨e', aux_sym_7719, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (aux_sym_5520 hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have h_step_43635 : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => aux_sym_5520 (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => aux_le_lem_4638 (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => aux_le_lem_4638 (ge_of_tendsto' h0 fun n => ?_)⟩, h_step_43635 ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (aux_sym_10975 n)
    calc rel x b ≤ rel e (a n) := (aux_le_lem_9646 x (hab n)).trans (aux_le_lem_5168 h₁ _)
      _ ≤ M - val (a n) := (aux_eq_lem_11093 h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (aux_le_lem_9646 b (hy (aux_sym_10975 n))).trans (by rw [aux_eq_lem_11093 (hab n), h_step_43635])
private theorem aux_le_lem_5414 (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (aux_le_lem_9646 (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [aux_eq_lem_12754, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have aux_sym_1520 : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, aux_sym_6589⟩ := aux_exists_lem_563 (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, aux_sym_1520⟩
  refine ⟨b, ?_, aux_sym_6589.2 aux_sym_1520⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem tendsto_nhds_exists_lem_19 (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → aux_decl_247 (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => aux_decl_247 (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    aux_le_lem_5414 _ (by positivity) fun k =>
      (aux_le_lem_4192 ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb aux_sym_6589 using hb
  have aux_sym_1520 : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((aux_le_lem_3476 (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [aux_sym_5520 (aux_sym_1520 n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => aux_le_lem_7355 ..) (fun n => ?_) h0⟩
  have h₁ := aux_le_lem_7107 (u n) (b n) x
  rw [aux_eq_lem_3923 (aux_sym_1520 n), aux_eq_lem_10867 (b n), aux_eq_lem_3923 (hx n)] at h₁
  linarith [aux_sym_6589 n]
theorem aux_lem_277 : @CompleteSpace L (distDef_2 (L := L)).toUniformSpace := by
  let := distDef_2 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := tendsto_nhds_exists_lem_19 u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem aux_lem_298 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := aux_exists_lem_563 hs ne hb
@[reducible] private def aux_decl_343 : AuxStruct315 Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  aux_sym_4634 a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [aux_sym_4634 (OrderDual.ofDual a) (OrderDual.ofDual b)]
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
theorem aux_exists_lem_416 {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, aux_sym_6589⟩ := @aux_lem_298 Lᵒᵈ _ aux_decl_343 s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => aux_sym_5520 (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (aux_sym_6589.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem aux_lem_21994 (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, aux_decl_247 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => aux_decl_247 (a n) b) atTop (𝓝 0) := by
  let := distDef_2 (L := L)
  have := aux_lem_277 (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem le_of_tendsto_eventually_lem_5 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => aux_decl_247 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => aux_decl_247 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine aux_le_lem_4638 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := aux_le_lem_7259 x (a i) y
  have h₂ := (aux_le_lem_5168 hi y).trans (aux_le_lem_4192 ..)
  linarith [aux_le_lem_4192 x (a i), aux_eq_lem_10867 x (a i)]
theorem aux_exists_lem_511 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := aux_lem_298 mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => aux_sym_5520 le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem aux_exists_lem_90 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @aux_exists_lem_511 Lᵒᵈ _ aux_decl_343 _ s
def aux_decl_224 (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, aux_decl_247 a b < ε}
theorem aux_subset_lem_206 (s : Set L) : s ⊆ aux_decl_224 s := fun a ha ε hε => ⟨a, ha, by rwa [aux_sym_5233]⟩
theorem aux_eq_lem_13020 (s : Set L) : aux_decl_224 (aux_decl_224 s) = aux_decl_224 s := by
  refine (aux_subset_lem_206 _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [aux_le_lem_7107 a b c]⟩
theorem aux_lem_32012 {s : Set L} (h : SupClosed s) : SupClosed (aux_decl_224 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := aux_le_lem_9554 b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [aux_le_lem_7107 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), aux_le_lem_9554 a a' b]
theorem aux_lem_11337 {s : Set L} (h : InfClosed s) : InfClosed (aux_decl_224 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := aux_le_lem_9678 b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [aux_le_lem_7107 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), aux_le_lem_9678 a a' b]
end AuxStruct315

namespace aux_sym_7861
@[reducible] def auxDef_4069 (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : AuxStruct315 L] (h : val (⊥ : L) = 0) :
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
theorem aux_eq_lem_16269 {a : L} (h : val a ≤ 0) : a = ⊥ := (AuxStruct315.aux_eq_lem_1841 bot_le (by rwa [val_bot])).symm
theorem aux_eq_lem_10454 {a : L} (h : aux_sym_127 L ≤ val a) : a = ⊤ := AuxStruct315.aux_eq_lem_1841 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem i_sup_lem_6 (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, aux_sym_6589⟩ := AuxStruct315.aux_lem_298 h.directedOn_range (Set.range_nonempty a)
    ⟨aux_sym_127 L, Set.forall_mem_image.2 fun x _ => aux_sym_630 x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at aux_sym_6589
theorem i_inf_lem_3 (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, aux_sym_6589⟩ := AuxStruct315.aux_exists_lem_416 h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => aux_sym_10201 x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at aux_sym_6589
omit [Nonempty ι] in
private theorem aux_le_lem_8034 {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem i_sup_eq_lem_65 {L' : Type*} [aux_sym_7861 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (aux_sym_6589 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := i_sup_lem_6 h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (AuxStruct315.aux_eq_lem_1841 hf.le_map_iSup (sub_nonpos.1 (aux_le_lem_8034 hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (AuxStruct315.aux_sym_5520 (le_iSup (fun i => f (a i)) i)) _).trans (aux_sym_6589 _ _ (le_iSup a i))
private theorem i_inf_eq_lem_14 {L' : Type*} [aux_sym_7861 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (aux_sym_6589 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := i_inf_lem_3 h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine AuxStruct315.aux_eq_lem_1841 hf.map_iInf_le (sub_nonpos.1 (aux_le_lem_8034 hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (AuxStruct315.aux_sym_5520 (iInf_le (fun i => f (a i)) i)) _).trans (aux_sym_6589 _ _ (iInf_le a i))
theorem i_sup_eq_lem_11 (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine i_sup_eq_lem_65 (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := AuxStruct315.aux_le_lem_8682 x y b
  rw [AuxStruct315.aux_eq_lem_11093 (inf_le_inf_right b hxy), AuxStruct315.aux_eq_lem_11093 hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem i_inf_eq_lem_11 (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine i_inf_eq_lem_14 (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := AuxStruct315.aux_le_lem_7067 x y b
  rw [AuxStruct315.aux_eq_lem_11093 (sup_le_sup_right hxy b), AuxStruct315.aux_eq_lem_11093 hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem i_sup_eq_lem_24 {L' : Type*} [aux_sym_7861 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (aux_sym_6589 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := i_sup_eq_lem_65 hf aux_sym_6589 h
theorem i_inf_eq_lem_5 {L' : Type*} [aux_sym_7861 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (aux_sym_6589 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := i_inf_eq_lem_14 hf aux_sym_6589 h
end Directed
theorem tendsto_nhds_lem_146 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => AuxStruct315.aux_sym_5520 (h hij)) (i_sup_lem_6 h.directed_le)
theorem tendsto_nhds_lem_204 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => AuxStruct315.aux_sym_5520 (h hij)) (i_inf_lem_3 h.directed_ge)
theorem finset_i_sup_lt_lem {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (i_sup_lem_6 mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [AuxStruct315.aux_sym_5520 hle]⟩
theorem finset_i_inf_lt_lem {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (i_inf_lem_3 anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [AuxStruct315.aux_sym_5520 hle]⟩
theorem tendsto_nhds_le_lem_19 {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendsto_nhds_lem_146 (a := fun n => (c n).1) h).sub_const _⟩
theorem tendsto_nhds_le_lem_10 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendsto_nhds_lem_204 (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def auxDef_4973 (b a : L) : AuxStruct315 (Set.Icc b a) where
  val c := val c.1 - val b
  aux_sym_4634 c d := by
    have := AuxStruct315.aux_sym_4634 c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (AuxStruct315.strict (L := L) h) _
  up c h _ := tendsto_nhds_le_lem_19 c h
  down c h _ := tendsto_nhds_le_lem_10 c h
instance h_step_52712 (b a : L) [Fact (b ≤ a)] : aux_sym_7861 (Set.Icc b a) :=
  @auxDef_4069 (Set.Icc b a) _ _ (auxDef_4973 b a) (sub_self (val b))
theorem aux_eq_lem_1032 {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end aux_sym_7861

theorem of_finset_lem_206 {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := AuxNs3307.of_finset_lem_279 hx hy s t

end aux_sym_4249
