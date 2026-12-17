module

public import Proofs.Measure.MeasureTendstoEventuallyLe10
public import Proofs.Measure.MeasureTendstoEventually19

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs3307
open AuxStruct315
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, aux_sym_7861 (L i)]

def aux_sym_7087 (a b : ∀ i, L i) : Prop := Tendsto (fun i => aux_decl_247 (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem aux_sym_7087.aux_sym_224 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0))
    (h : ∀ i, aux_decl_247 (a i) (b i) ≤ f i) :
    aux_sym_7087 𝒰 L a b :=
  squeeze_zero (fun _ => aux_le_lem_7355 _ _) h hf

theorem aux_sym_7087.of_eventually_filter_lem {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) :
    aux_sym_7087 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => by simp only [hi, aux_sym_5233])

theorem aux_sym_7087.symm {a b : ∀ i, L i} (h : aux_sym_7087 𝒰 L a b) : aux_sym_7087 𝒰 L b a :=
  Tendsto.congr (fun _ => aux_eq_lem_10867 _ _) h

theorem aux_sym_7087.trans {a b c : ∀ i, L i} (h : aux_sym_7087 𝒰 L a b) (h' : aux_sym_7087 𝒰 L b c) : aux_sym_7087 𝒰 L a c :=
  aux_sym_7087.aux_sym_224 (by simpa using Tendsto.add h h') fun i => aux_le_lem_7107 (a i) (b i) (c i)

theorem aux_sym_7087.aux_decl_213 {a a' b b' : ∀ i, L i} (h : aux_sym_7087 𝒰 L a a') (h' : aux_sym_7087 𝒰 L b b') :
    aux_sym_7087 𝒰 L (a ⊔ b) (a' ⊔ b') :=
  aux_sym_7087.aux_sym_224 (by simpa using Tendsto.add h h') fun i =>
    (aux_le_lem_7107 (a i ⊔ b i) (a' i ⊔ b i) (a' i ⊔ b' i)).trans (add_le_add (aux_le_lem_9554 ..)
      (by rw [sup_comm (a' i), sup_comm (a' i)]; exact aux_le_lem_9554 ..))

theorem aux_sym_7087.aux_decl_208 {a a' b b' : ∀ i, L i} (h : aux_sym_7087 𝒰 L a a') (h' : aux_sym_7087 𝒰 L b b') :
    aux_sym_7087 𝒰 L (a ⊓ b) (a' ⊓ b') :=
  aux_sym_7087.aux_sym_224 (by simpa using Tendsto.add h h') fun i =>
    (aux_le_lem_7107 (a i ⊓ b i) (a' i ⊓ b i) (a' i ⊓ b' i)).trans (add_le_add (aux_le_lem_9678 ..)
      (by rw [inf_comm (a' i), inf_comm (a' i)]; exact aux_le_lem_9678 ..))

variable (𝒰 L)

def auxDef_1874 : Setoid (∀ i, L i) :=
  ⟨aux_sym_7087 𝒰 L, fun _ => .of_eventually_filter_lem (.of_forall fun _ => rfl), .symm, .trans⟩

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

theorem aux_sym_9228.aux_mono_lem_77 : Monotone (aux_sym_9228.mk 𝒰 (L := L)) := fun _ _ h =>
  sup_eq_right.1 (congrArg (aux_sym_9228.mk 𝒰) (sup_eq_right.2 h))

theorem aux_sym_9228.le_of_eventually_filter_lem_19 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    aux_sym_9228.mk 𝒰 a ≤ aux_sym_9228.mk 𝒰 b :=
  inf_eq_left.1 <| aux_sym_9228.aux_lem_29374.2 (.of_eventually_filter_lem (h.mono fun _ => inf_eq_left.2))

instance : BoundedOrder (aux_sym_9228 𝒰 L) where
  top := aux_sym_9228.mk 𝒰 ⊤
  le_top := aux_sym_9228.aux_surjective_lem_12.forall.2 fun _ => aux_sym_9228.aux_mono_lem_77 le_top
  bot := aux_sym_9228.mk 𝒰 ⊥
  bot_le := aux_sym_9228.aux_surjective_lem_12.forall.2 fun _ => aux_sym_9228.aux_mono_lem_77 bot_le

theorem eventually_filter_le_of_tendsto_lem_6 {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm1, aux_sym_3668⟩ := eventually_filter_le_lem_102 𝒰 (fun n i => val (a n i) ≤ M + 1 / (n + 1))
    fun n => ((hw n).eventually (gt_mem_nhds (lt_add_of_le_of_pos (hM n)
      Nat.one_div_pos_of_nat))).mono fun _ h => h.le
  refine ⟨fun i => ⨆ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      le_iSup_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (aux_sym_7861.i_sup_lem_6 ?_).2 ?_
  · exact Monotone.directed_le fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (aux_sym_3668 i n hn).trans ((add_le_add_iff_left M).2 (Nat.one_div_le_one_div h))
  · exact (aux_sym_5520 (ha h i)).trans (aux_sym_3668 i k hk)

theorem aux_le_lem_2731 {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm1, aux_sym_3668⟩ := eventually_filter_le_lem_102 𝒰 (fun n i => M - 1 / (n + 1) ≤ val (a n i))
    fun n => ((hw n).eventually (lt_mem_nhds ((sub_lt_self M
      Nat.one_div_pos_of_nat).trans_le (hM n)))).mono fun _ h => h.le
  refine ⟨fun i => ⨅ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      iInf_le_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (aux_sym_7861.i_inf_lem_3 ?_).2 ?_
  · exact Antitone.directed_ge fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (aux_sym_3668 i n hn)
  · exact (aux_sym_3668 i k hk).trans (aux_sym_5520 (ha h i))

theorem aux_sym_9228.aux_eq_lem_13011 {A : ℕ → aux_sym_9228 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, aux_sym_9228.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => aux_sym_9228.aux_surjective_lem_12 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊔ r (k + 1)) n,
    monotone_nat_of_le_succ fun n => le_sup_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊔ ·) ih (hr _)).trans (sup_eq_right.2 (hA n.le_succ))

theorem aux_sym_9228.aux_eq_lem_14663 {A : ℕ → aux_sym_9228 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, aux_sym_9228.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => aux_sym_9228.aux_surjective_lem_12 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊓ r (k + 1)) n,
    antitone_nat_of_succ_le fun n => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊓ ·) ih (hr _)).trans (inf_eq_right.2 (hA n.le_succ))

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), aux_sym_127 (L i) ≤ C)
include hC

theorem tendsto_nhds_lem_50 (a : ∀ i, L i) :
    Tendsto (fun i => val (a i)) 𝒰 (𝓝 (aux_sym_10758 𝒰 fun i => val (a i))) :=
  tendsto_nhds_lem_109 𝒰 (hC.mono fun _ hi =>
    (abs_of_nonneg (aux_sym_7861.aux_sym_10201 _)).trans_le ((aux_sym_7861.aux_sym_630 _).trans hi))

theorem aux_sym_7087.aux_eq_lem_6276 {a b : ∀ i, L i} (h : aux_sym_7087 𝒰 L a b) :
    (aux_sym_10758 𝒰 fun i => val (a i)) = aux_sym_10758 𝒰 fun i => val (b i) := by
  refine (aux_sym_4249.aux_eq_lem_6276 ?_).symm
  simpa using (tendsto_nhds_lem_50 hC a).sub (squeeze_zero_norm (fun i => aux_le_lem_3476 _ _) h)

def aux_sym_9228.val : aux_sym_9228 𝒰 L → ℝ :=
  Quotient.lift (fun a => aux_sym_10758 𝒰 fun i => aux_sym_4249.val (a i)) fun _ _ h => aux_sym_7087.aux_eq_lem_6276 hC h

theorem aux_sym_9228.tendsto_nhds_lem_153 (a : ∀ i, L i) :
    Tendsto (fun i => aux_sym_4249.val (a i)) 𝒰 (𝓝 (aux_sym_9228.val hC (aux_sym_9228.mk 𝒰 a))) :=
  tendsto_nhds_lem_50 hC a

theorem aux_sym_9228.aux_sym_4634 (A B : aux_sym_9228 𝒰 L) :
    aux_sym_9228.val hC (A ⊔ B) + aux_sym_9228.val hC (A ⊓ B) = aux_sym_9228.val hC A + aux_sym_9228.val hC B := by
  induction A, B using Quotient.inductionOn₂ with | _ a b
  exact tendsto_nhds_unique (((aux_sym_9228.tendsto_nhds_lem_153 hC (a ⊔ b)).add (aux_sym_9228.tendsto_nhds_lem_153 hC (a ⊓ b))).congr
    fun i => AuxStruct315.aux_sym_4634 (a i) (b i)) ((aux_sym_9228.tendsto_nhds_lem_153 hC a).add (aux_sym_9228.tendsto_nhds_lem_153 hC b))

theorem aux_sym_9228.strict : StrictMono (aux_sym_9228.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := aux_sym_9228.aux_surjective_lem_12 A
  obtain ⟨b, rfl⟩ := aux_sym_9228.aux_surjective_lem_12 B
  have e := (inf_eq_left.2 hAB.le).symm
  rw [e] at hAB ⊢
  have hd := ((aux_sym_9228.tendsto_nhds_lem_153 hC b).sub (aux_sym_9228.tendsto_nhds_lem_153 hC (a ⊓ b))).congr fun i =>
    (aux_eq_lem_3923 (inf_le_right : a i ⊓ b i ≤ b i)).symm
  exact (sub_nonneg.1 (ge_of_tendsto' hd fun i => aux_le_lem_7355 _ _)).lt_of_ne fun h =>
    hAB.ne (aux_sym_9228.aux_lem_29374.2 (by rwa [h, sub_self] at hd))

theorem aux_sym_9228.up (A : ℕ → aux_sym_9228 𝒰 L) (hA : Monotone A)
    (hb : BddAbove (Set.range fun n => aux_sym_9228.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => aux_sym_9228.val hC (A n)) atTop (𝓝 (aux_sym_9228.val hC B)) := by
  obtain ⟨a, ha, h_step_43564⟩ := aux_sym_9228.aux_eq_lem_13011 hA
  obtain ⟨b, hab, h_step_43635⟩ := eventually_filter_le_of_tendsto_lem_6 (w := fun n => aux_sym_9228.val hC (A n)) ha
    (fun n => by simpa only [h_step_43564 n] using aux_sym_9228.tendsto_nhds_lem_153 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, A n ≤ aux_sym_9228.mk 𝒰 b := fun n => h_step_43564 n ▸ aux_sym_9228.le_of_eventually_filter_lem_19 (hab n)
  refine ⟨aux_sym_9228.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
      sub_le_iff_le_add'.2 (le_of_tendsto (aux_sym_9228.tendsto_nhds_lem_153 hC b) (h_step_43635 k))))
      (ciSup_le fun n => (aux_sym_9228.strict hC).monotone (hle n))]
  exact tendsto_atTop_ciSup ((aux_sym_9228.strict hC).monotone.comp hA) hb

theorem aux_sym_9228.aux_decl_44 (A : ℕ → aux_sym_9228 𝒰 L) (hA : Antitone A)
    (hb : BddBelow (Set.range fun n => aux_sym_9228.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => aux_sym_9228.val hC (A n)) atTop (𝓝 (aux_sym_9228.val hC B)) := by
  obtain ⟨a, ha, h_step_43564⟩ := aux_sym_9228.aux_eq_lem_14663 hA
  obtain ⟨b, hab, h_step_43635⟩ := aux_le_lem_2731 (w := fun n => aux_sym_9228.val hC (A n)) ha
    (fun n => by simpa only [h_step_43564 n] using aux_sym_9228.tendsto_nhds_lem_153 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, aux_sym_9228.mk 𝒰 b ≤ A n := fun n => h_step_43564 n ▸ aux_sym_9228.le_of_eventually_filter_lem_19 (hab n)
  refine ⟨aux_sym_9228.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (le_ciInf fun n => (aux_sym_9228.strict hC).monotone (hle n))
      (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
        sub_le_comm.1 (ge_of_tendsto (aux_sym_9228.tendsto_nhds_lem_153 hC b) (h_step_43635 k))))]
  exact tendsto_atTop_ciInf ((aux_sym_9228.strict hC).monotone.comp_antitone hA) hb

@[reducible] def aux_sym_9228.auxDef_10384 : AuxStruct315 (aux_sym_9228 𝒰 L) where
  val := aux_sym_9228.val hC
  aux_sym_4634 := aux_sym_9228.aux_sym_4634 hC
  strict := aux_sym_9228.strict hC
  up := aux_sym_9228.up hC
  down := aux_sym_9228.aux_decl_44 hC

theorem aux_sym_9228.aux_lem_360 : aux_sym_9228.val hC ⊥ = 0 :=
  tendsto_nhds_unique (aux_sym_9228.tendsto_nhds_lem_153 hC ⊥)
    (tendsto_const_nhds.congr fun i => (aux_sym_7861.val_bot (L := L i)).symm)

@[reducible] def aux_sym_9228.auxDef_4264 : aux_sym_7861 (aux_sym_9228 𝒰 L) := @aux_sym_7861.auxDef_4069 _ _ _ (aux_sym_9228.auxDef_10384 hC) (aux_sym_9228.aux_lem_360 hC)

end aux_sym_4249.AuxNs3307
