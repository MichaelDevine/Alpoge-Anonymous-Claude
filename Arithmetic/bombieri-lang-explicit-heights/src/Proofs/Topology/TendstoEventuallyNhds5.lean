module

public import Proofs.Measure.MeasureTendstoEventually7
public import Proofs.Measure.MeasureTendstoEventually12

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs3307
open AuxStruct315
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, aux_sym_7861 (L i)]

def aux_sym_7087 (a b : ∀ i, L i) : Prop := Tendsto (fun i => aux_decl_247 (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem aux_sym_7087.aux_sym_224 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, aux_decl_247 (a i) (b i) ≤ f i) :
    aux_sym_7087 𝒰 L a b := squeeze_zero (fun _ => aux_le_lem_7355 ..) h hf

theorem aux_sym_7087.of_eventually_filter_lem {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : aux_sym_7087 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, aux_sym_5233])

theorem aux_sym_7087.symm {a b : ∀ i, L i} (h : aux_sym_7087 𝒰 L a b) : aux_sym_7087 𝒰 L b a := .aux_sym_224 h fun _ => (aux_eq_lem_10867 ..).le

theorem aux_sym_7087.trans {a b c : ∀ i, L i} (h : aux_sym_7087 𝒰 L a b) (h' : aux_sym_7087 𝒰 L b c) : aux_sym_7087 𝒰 L a c :=
  .aux_sym_224 (by simpa using Tendsto.add h h') fun i => aux_le_lem_7107 _ (b i) _

theorem aux_sym_7087.aux_decl_213 {a a' b b' : ∀ i, L i} (h : aux_sym_7087 𝒰 L a a') (h' : aux_sym_7087 𝒰 L b b') : aux_sym_7087 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : aux_sym_7087 𝒰 L (a ⊔ b) (a' ⊔ b) := .aux_sym_224 h fun _ => aux_le_lem_9554 ..
  have h₂ : aux_sym_7087 𝒰 L (b ⊔ a') (b' ⊔ a') := .aux_sym_224 h' fun _ => aux_le_lem_9554 ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem aux_sym_7087.aux_decl_208 {a a' b b' : ∀ i, L i} (h : aux_sym_7087 𝒰 L a a') (h' : aux_sym_7087 𝒰 L b b') : aux_sym_7087 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : aux_sym_7087 𝒰 L (a ⊓ b) (a' ⊓ b) := .aux_sym_224 h fun _ => aux_le_lem_9678 ..
  have h₂ : aux_sym_7087 𝒰 L (b ⊓ a') (b' ⊓ a') := .aux_sym_224 h' fun _ => aux_le_lem_9678 ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def auxDef_1874 : Setoid (∀ i, L i) := ⟨aux_sym_7087 𝒰 L, fun _ => .of_eventually_filter_lem (.of_forall fun _ => rfl), .symm, .trans⟩

def aux_sym_9228 : Type u := Quotient (auxDef_1874 𝒰 L)

variable {L}

def aux_sym_9228.mk (a : ∀ i, L i) : aux_sym_9228 𝒰 L := Quotient.mk (auxDef_1874 𝒰 L) a

variable {𝒰}

theorem aux_sym_9228.aux_surjective_lem_12 : Function.Surjective (aux_sym_9228.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem aux_sym_9228.aux_lem_29374 {a b : ∀ i, L i} : aux_sym_9228.mk 𝒰 a = aux_sym_9228.mk 𝒰 b ↔ aux_sym_7087 𝒰 L a b := Quotient.eq

instance : Max (aux_sym_9228 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => aux_sym_7087.aux_decl_213 h h'⟩
instance : Min (aux_sym_9228 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => aux_sym_7087.aux_decl_208 h h'⟩

theorem aux_sym_9228.aux_eq_lem_5529 (a b : ∀ i, L i) : aux_sym_9228.mk 𝒰 (a ⊔ b) = aux_sym_9228.mk 𝒰 a ⊔ aux_sym_9228.mk 𝒰 b := rfl
theorem aux_sym_9228.aux_eq_lem_15882 (a b : ∀ i, L i) : aux_sym_9228.mk 𝒰 (a ⊓ b) = aux_sym_9228.mk 𝒰 a ⊓ aux_sym_9228.mk 𝒰 b := rfl

instance : Lattice (aux_sym_9228 𝒰 L) :=
  Lattice.mk'
    (aux_sym_9228.aux_surjective_lem_12.forall₂.2 fun a b => congrArg (aux_sym_9228.mk 𝒰) (sup_comm a b))
    (aux_sym_9228.aux_surjective_lem_12.forall₃.2 fun a b c => congrArg (aux_sym_9228.mk 𝒰) (sup_assoc a b c))
    (aux_sym_9228.aux_surjective_lem_12.forall₂.2 fun a b => congrArg (aux_sym_9228.mk 𝒰) (inf_comm a b))
    (aux_sym_9228.aux_surjective_lem_12.forall₃.2 fun a b c => congrArg (aux_sym_9228.mk 𝒰) (inf_assoc a b c))
    (aux_sym_9228.aux_surjective_lem_12.forall₂.2 fun _ _ => congrArg (aux_sym_9228.mk 𝒰) sup_inf_self)
    (aux_sym_9228.aux_surjective_lem_12.forall₂.2 fun _ _ => congrArg (aux_sym_9228.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def aux_sym_9228.aux_sym_205 : LatticeHom (∀ i, L i) (aux_sym_9228 𝒰 L) := ⟨⟨aux_sym_9228.mk 𝒰, aux_sym_9228.aux_eq_lem_5529⟩, aux_sym_9228.aux_eq_lem_15882⟩

theorem aux_sym_9228.aux_mono_lem_77 : Monotone (aux_sym_9228.mk 𝒰 (L := L)) := OrderHomClass.mono (aux_sym_9228.aux_sym_205 𝒰 L)

theorem aux_sym_9228.le_of_eventually_filter_lem_19 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    aux_sym_9228.mk 𝒰 a ≤ aux_sym_9228.mk 𝒰 b :=
  sup_eq_right.1 (aux_sym_9228.aux_lem_29374.2 (.of_eventually_filter_lem (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (aux_sym_9228 𝒰 L) where
  top := aux_sym_9228.mk 𝒰 ⊤
  le_top := aux_sym_9228.aux_surjective_lem_12.forall.2 fun _ => aux_sym_9228.aux_mono_lem_77 le_top
  bot := aux_sym_9228.mk 𝒰 ⊥
  bot_le := aux_sym_9228.aux_surjective_lem_12.forall.2 fun _ => aux_sym_9228.aux_mono_lem_77 bot_le

theorem eventually_filter_le_of_tendsto_lem_6 {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := eventually_filter_le_lem_102 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (aux_sym_7861.i_sup_lem_6 mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (aux_sym_5520 (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem aux_le_lem_2731 {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := eventually_filter_le_lem_102 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (aux_sym_7861.i_inf_lem_3 anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (aux_sym_5520 (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem aux_sym_9228.aux_eq_lem_13011 {A : ℕ → aux_sym_9228 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, aux_sym_9228.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => aux_sym_9228.aux_surjective_lem_12 (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, aux_sym_9228.aux_eq_lem_5529, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem aux_sym_9228.aux_eq_lem_14663 {A : ℕ → aux_sym_9228 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, aux_sym_9228.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => aux_sym_9228.aux_surjective_lem_12 (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [aux_sym_9228.aux_eq_lem_15882, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), aux_sym_127 (L i) ≤ C)
include hC

theorem tendsto_nhds_lem_50 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (aux_sym_10758 𝒰 fun i => val (a i))) :=
  tendsto_nhds_lem_109 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (aux_sym_7861.aux_sym_10201 _)).trans_le ((aux_sym_7861.aux_sym_630 _).trans hi))

theorem aux_sym_7087.aux_eq_lem_6276 {a b : ∀ i, L i} (h : aux_sym_7087 𝒰 L a b) :
    (aux_sym_10758 𝒰 fun i => val (a i)) = aux_sym_10758 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendsto_nhds_lem_50 hC a).sub (tendsto_nhds_lem_50 hC b)).abs h fun _ => aux_le_lem_3476 ..

def aux_sym_9228.val : aux_sym_9228 𝒰 L → ℝ := Quotient.lift (fun a => aux_sym_10758 𝒰 fun i => aux_sym_4249.val (a i)) fun _ _ h => aux_sym_7087.aux_eq_lem_6276 hC h

theorem aux_sym_9228.tendsto_nhds_lem_153 (a : ∀ i, L i) : Tendsto (fun i => aux_sym_4249.val (a i)) 𝒰 (𝓝 (aux_sym_9228.val hC (aux_sym_9228.mk 𝒰 a))) :=
  tendsto_nhds_lem_50 hC a

theorem aux_sym_9228.aux_sym_4634 (A B : aux_sym_9228 𝒰 L) : aux_sym_9228.val hC (A ⊔ B) + aux_sym_9228.val hC (A ⊓ B) = aux_sym_9228.val hC A + aux_sym_9228.val hC B := by
  obtain ⟨a, rfl⟩ := aux_sym_9228.aux_surjective_lem_12 A
  obtain ⟨b, rfl⟩ := aux_sym_9228.aux_surjective_lem_12 B
  exact tendsto_nhds_unique ((aux_sym_9228.tendsto_nhds_lem_153 hC (a ⊔ b)).add (aux_sym_9228.tendsto_nhds_lem_153 hC (a ⊓ b)))
    (((aux_sym_9228.tendsto_nhds_lem_153 hC a).add (aux_sym_9228.tendsto_nhds_lem_153 hC b)).congr fun i => (AuxStruct315.aux_sym_4634 (a i) (b i)).symm)

theorem aux_sym_9228.strict : StrictMono (aux_sym_9228.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := aux_sym_9228.aux_surjective_lem_12 A
  obtain ⟨b, rfl⟩ := aux_sym_9228.aux_surjective_lem_12 B
  have hb : aux_sym_9228.mk 𝒰 (a ⊔ b) = aux_sym_9228.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => aux_decl_247 (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (aux_sym_9228.val hC (aux_sym_9228.mk 𝒰 (a ⊔ b)) - aux_sym_9228.val hC (aux_sym_9228.mk 𝒰 a))) :=
    ((aux_sym_9228.tendsto_nhds_lem_153 hC (a ⊔ b)).sub (aux_sym_9228.tendsto_nhds_lem_153 hC a)).congr fun i => (aux_eq_lem_3923 le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => aux_le_lem_7355 ..).lt_of_ne fun h => hAB.ne (aux_sym_9228.aux_lem_29374.2 ?_))
  rwa [← h] at hd

theorem aux_sym_9228.up (A : ℕ → aux_sym_9228 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => aux_sym_9228.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => aux_sym_9228.val hC (A n)) atTop (𝓝 (aux_sym_9228.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := aux_sym_9228.aux_eq_lem_13011 hA
  obtain rfl : A = fun n => aux_sym_9228.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, aux_sym_6589⟩ := eventually_filter_le_of_tendsto_lem_6 ha (fun n => aux_sym_9228.tendsto_nhds_lem_153 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, aux_sym_9228.mk 𝒰 (a n) ≤ aux_sym_9228.mk 𝒰 b := fun n => aux_sym_9228.le_of_eventually_filter_lem_19 (hab n)
  refine ⟨aux_sym_9228.mk 𝒰 b, hle, ?_⟩
  suffices h : aux_sym_9228.val hC (aux_sym_9228.mk 𝒰 b) = ⨆ n, aux_sym_9228.val hC (aux_sym_9228.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((aux_sym_9228.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (aux_sym_9228.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (aux_sym_9228.tendsto_nhds_lem_153 hC b) (aux_sym_6589 k)).trans (add_le_add_right hk.le _)

theorem aux_sym_9228.aux_decl_44 (A : ℕ → aux_sym_9228 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => aux_sym_9228.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => aux_sym_9228.val hC (A n)) atTop (𝓝 (aux_sym_9228.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := aux_sym_9228.aux_eq_lem_14663 hA
  obtain rfl : A = fun n => aux_sym_9228.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, aux_sym_6589⟩ := aux_le_lem_2731 ha (fun n => aux_sym_9228.tendsto_nhds_lem_153 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, aux_sym_9228.mk 𝒰 b ≤ aux_sym_9228.mk 𝒰 (a n) := fun n => aux_sym_9228.le_of_eventually_filter_lem_19 (hab n)
  refine ⟨aux_sym_9228.mk 𝒰 b, hle, ?_⟩
  suffices h : aux_sym_9228.val hC (aux_sym_9228.mk 𝒰 b) = ⨅ n, aux_sym_9228.val hC (aux_sym_9228.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((aux_sym_9228.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (aux_sym_9228.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (aux_sym_9228.tendsto_nhds_lem_153 hC b) (aux_sym_6589 k))

@[reducible] def aux_sym_9228.auxDef_10384 : AuxStruct315 (aux_sym_9228 𝒰 L) where
  val := aux_sym_9228.val hC
  aux_sym_4634 := aux_sym_9228.aux_sym_4634 hC
  strict := aux_sym_9228.strict hC
  up := aux_sym_9228.up hC
  down := aux_sym_9228.aux_decl_44 hC

theorem aux_sym_9228.aux_lem_360 : aux_sym_9228.val hC ⊥ = 0 :=
  aux_eq_lem_6276 (tendsto_const_nhds.congr fun _ => aux_sym_7861.val_bot.symm)

@[reducible] def aux_sym_9228.auxDef_4264 : aux_sym_7861 (aux_sym_9228 𝒰 L) := @aux_sym_7861.auxDef_4069 _ _ _ (aux_sym_9228.auxDef_10384 hC) (aux_sym_9228.aux_lem_360 hC)

end aux_sym_4249.AuxNs3307
