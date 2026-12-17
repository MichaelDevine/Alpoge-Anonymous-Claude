module

public import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace AuxNs6445
open AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

structure AuxNs5174 (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  aux_sym_9726 : ∀ T c, (∀ ε > 0, ∃ S ∈ P, aux_decl_247 S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def AuxNs3272 (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def aux_decl_470 (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem AuxNs3272.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ}
    (h : a < a') {S S' : L}
    (hS : AuxNs3272 P d a S) (hS' : AuxNs3272 P d a' S') : S' ≤ S := by
  have h1 := hS.2 _ (P.sup_mem hS.1 hS'.1)
  have h2 := hS'.2 _ (P.inf_mem hS.1 hS'.1)
  rw [show val (S ⊔ S') = val S + val S' - val (S ⊓ S') by linarith [AuxStruct315.aux_sym_4634 S S']] at h1
  have key : (a' - a) * val S' ≤ (a' - a) * val (S ⊓ S') := by linarith [sup S hS.1 S' hS'.1]
  exact AuxStruct315.aux_eq_lem_1841 inf_le_right (le_of_mul_le_mul_left key (sub_pos.2 h)) ▸
    inf_le_left

private theorem aux_le_lem_9694 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  linarith [h n, (div_lt_iff₀ (not_le.1 hx)).1 hn]

namespace AuxNs5174
variable (hd : AuxNs5174 P d)
include hd

theorem le_of_tendsto_eventually_lem {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => aux_decl_247 (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.aux_sym_9726 T c fun ε hε => ?_
  have h1 := lim.eventually (gt_mem_nhds hε)
  have h2 := hu.eventually (lt_mem_nhds (show c - ε < c by linarith))
  obtain ⟨i, hi, h_step_36359, h2i⟩ := (hS.and (h1.and h2)).exists
  exact ⟨S i, hi.1, h_step_36359, h2i.trans_le hi.2⟩

theorem aux_lem_66 (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * aux_sym_127 L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  show d S - a * val S ≤ _
  nlinarith [hC S hS, neg_le_abs a, abs_nonneg a, aux_sym_7861.aux_sym_10201 S, aux_sym_7861.aux_sym_630 S]

private theorem aux_nonempty_lem_2 (a : ℝ) : ((fun S => d S - a * val S) '' (P : Set L)).Nonempty :=
  ⟨_, ⊥, hd.bot_mem, rfl⟩

theorem aux_le_lem_3114 (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ aux_decl_470 P d a :=
  le_csSup (hd.aux_lem_66 a) ⟨S, hS, rfl⟩

private theorem aux_le_lem_8049 {a : ℝ} {S : L} (hS : AuxNs3272 P d a S) :
    aux_decl_470 P d a ≤ d S - a * val S :=
  csSup_le (aux_nonempty_lem_2 hd a) (by rintro _ ⟨U, hU, rfl⟩; exact hS.2 U hU)

theorem aux_lem_14106 (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ P, aux_decl_470 P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (aux_nonempty_lem_2 hd a) (show aux_decl_470 P d a - ε < aux_decl_470 P d a by linarith)
  exact ⟨S, hS, h⟩

theorem aux_lem_5603 : Antitone (aux_decl_470 P d) := fun a b hab ↦
  csSup_le (aux_nonempty_lem_2 hd b) <| by
    rintro _ ⟨S, hS, rfl⟩
    show d S - b * val S ≤ _
    linarith [hd.aux_le_lem_3114 a hS, mul_le_mul_of_nonneg_right hab (aux_sym_7861.aux_sym_10201 S)]

theorem aux_lem_23087 {a r : ℝ} (h : HasDerivAt (aux_decl_470 P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, aux_decl_470 P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def (half_pos hη))
  have ht : 0 < δ / 2 := half_pos hδ
  have e1 := hball (y := δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith)
  have e2 := hball (y := -(δ / 2)) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos ht]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos ht] at e1 e2
  refine ⟨η / 2 * (δ / 2), by positivity, fun S hS hSn => abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [hd.aux_le_lem_3114 (a + δ / 2) hS, hd.aux_le_lem_3114 (a + -(δ / 2)) hS, (abs_le.1 e1).2,
      (abs_le.1 e2).2]

theorem aux_lem_20987 {a : ℝ} (h : DifferentiableAt ℝ (aux_decl_470 P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, aux_decl_470 P d a - ε < d S - a * val S →
      aux_decl_470 P d a - ε < d T - a * val T → aux_decl_247 S T < η := by
  obtain ⟨ε, hε, aux_sym_6589⟩ := hd.aux_lem_23087 (a := a) (r := -deriv (aux_decl_470 P d) a)
    (by simpa using h.hasDerivAt) (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT hSn h_step_30236 => ?_⟩
  have hu := P.sup_mem hS hT
  have hi := P.inf_mem hS hT
  have hm : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by
    rw [← mul_add, ← mul_add, AuxStruct315.aux_sym_4634]
  have aux_sym_7407 := abs_le.1 (aux_sym_6589 _ hu (by linarith [hd.aux_le_lem_3114 a hi, hd.sup S hS T hT]))
  have aux_sym_6371 := abs_le.1 (aux_sym_6589 _ hi (by linarith [hd.aux_le_lem_3114 a hu, hd.sup S hS T hT]))
  show val (S ⊔ T) - val (S ⊓ T) < η
  linarith [aux_sym_7407.1, aux_sym_7407.2, aux_sym_6371.1, aux_sym_6371.2]

theorem exists_of_deriv_lem {a : ℝ} (h : DifferentiableAt ℝ (aux_decl_470 P d) a) : ∃ S, AuxNs3272 P d a S := by
  have hex : ∀ n : ℕ, ∃ S ∈ P, aux_decl_470 P d a - 1 / ((n : ℝ) + 1) < d S - a * val S :=
    fun n => hd.aux_lem_14106 a (by positivity)
  choose S hSP hSn using hex
  have hc : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, aux_decl_247 (S m) (S n) < ε := by
    intro η hη
    obtain ⟨ε, hε, h_step_42453⟩ := hd.aux_lem_20987 h hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun m hm n hn => h_step_42453 _ (hSP m) _ (hSP n) ?_ ?_⟩
    · linarith [hSn m, Nat.one_div_le_one_div (α := ℝ) hm]
    · linarith [hSn n, Nat.one_div_le_one_div (α := ℝ) hn]
  obtain ⟨T, hT⟩ := AuxStruct315.aux_lem_21994 S hc
  have aux_sym_1515 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => AuxStruct315.aux_le_lem_3476 (S n) T) hT)
  obtain ⟨h_step_13802, h_step_23456⟩ := hd.le_of_tendsto_eventually_lem (.of_forall fun n => ⟨hSP n, by linarith [hSn n]⟩) hT
    (((tendsto_const_nhds (x := aux_decl_470 P d a)).sub tendsto_one_div_add_atTop_nhds_zero_nat).add
      (aux_sym_1515.const_mul a))
  exact ⟨T, h_step_13802, fun U hU => by linarith [hd.aux_le_lem_3114 a hU]⟩

theorem aux_exists_lem_18 : Dense {a | ∃ S, AuxNs3272 P d a S} := by
  have hmono : Monotone fun a => -aux_decl_470 P d a := fun a b hab => neg_le_neg (hd.aux_lem_5603 hab)
  refine Dense.mono ?_ (Measure.dense_of_ae (μ := volume) hmono.ae_differentiableAt)
  exact fun a ha => hd.exists_of_deriv_lem (by simpa using ha.neg)

theorem i_inf_mem_lem_2 {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, AuxNs3272 P d b (m b))
    (a : ℝ) : AuxNs3272 P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have aux_sym_8036 : Nonempty {b // b ∈ G ∩ Iio a} := by
    obtain ⟨b, hb, hb'⟩ := hG.exists_between (show a - 1 < a by linarith)
    exact ⟨⟨b, hb, hb'.2⟩⟩
  have hanti : Antitone fun i : {b // b ∈ G ∩ Iio a} => m i.1 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    exacts [AuxNs3272.le hd.sup (show (i : ℝ) < j from hlt) (hm _ i.2.1) (hm _ j.2.1), le_rfl]
  rw [iInf_subtype']
  have hcoe : Tendsto (fun i : {b // b ∈ G ∩ Iio a} => (i : ℝ)) atTop (𝓝 a) := by
    refine tendsto_order.2
      ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun i => i.2.2.trans hx⟩
    obtain ⟨b, hb, hb'⟩ := hG.exists_between hx
    exact (eventually_ge_atTop (⟨b, hb, hb'.2⟩ : {b // b ∈ G ∩ Iio a})).mono
      fun i hi => hb'.1.trans_le (Subtype.coe_le_coe.2 hi)
  have aux_sym_1515 := aux_sym_7861.tendsto_nhds_lem_204 hanti
  have aux_sym_1538 : Tendsto (fun i : {b // b ∈ G ∩ Iio a} =>
      aux_decl_247 (m i.1) (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) atTop (𝓝 0) :=
    (sub_self (val (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) ▸ aux_sym_1515.sub_const _).congr
    fun i => by rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (iInf_le _ i)]
  obtain ⟨h_step_13802, h_step_23456⟩ := hd.le_of_tendsto_eventually_lem (.of_forall fun i => ⟨(hm _ i.2.1).1, by
    linarith [aux_le_lem_8049 hd (hm _ i.2.1), hd.aux_lem_5603 (le_of_lt i.2.2)]⟩) aux_sym_1538
    ((tendsto_const_nhds (x := aux_decl_470 P d a)).add (hcoe.mul aux_sym_1515))
  exact ⟨h_step_13802, fun U hU => by linarith [hd.aux_le_lem_3114 a hU]⟩

theorem aux_lem_292 : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧
    ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧ ∀ a, AuxNs3272 P d a (s a) := by
  have hG := hd.aux_exists_lem_18
  have hex : ∀ b ∈ {a | ∃ S, AuxNs3272 P d a S}, ∃ S, AuxNs3272 P d b S := fun b hb => hb
  choose! m hm using hex
  obtain ⟨s, hs⟩ : ∃ s : ℝ → L, ∀ a, s a = ⨅ b ∈ {a | ∃ S, AuxNs3272 P d a S} ∩ Iio a, m b :=
    ⟨_, fun _ => rfl⟩
  have hmax : ∀ a, AuxNs3272 P d a (s a) := fun a => by rw [hs]; exact hd.i_inf_mem_lem_2 hG hm a
  have hanti : Antitone s := by
    intro a a' h
    rw [hs, hs]
    exact le_iInf₂ fun b hb => iInf₂_le b ⟨hb.1, hb.2.trans_le h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨s, hanti, fun a => le_antisymm (le_iInf₂ fun b hb => hanti (le_of_lt hb)) ?_, ?_, ?_,
    hmax⟩
  · conv_rhs => rw [hs a]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    calc ⨅ b ∈ Iio a, s b ≤ s b := iInf₂_le b hba
      _ ≤ m c := by rw [hs b]; exact iInf₂_le c ⟨hc.1, hcb⟩
  · apply aux_sym_7861.aux_eq_lem_10454
    show val (⊤ : L) ≤ _
    refine sub_nonpos.1 (aux_le_lem_9694 (C := C - d ⊤) fun n => ?_)
    have h4 := mul_le_mul_of_nonneg_left (AuxStruct315.aux_sym_5520 (le_iSup s (-(n : ℝ)))) n.cast_nonneg
    linarith [(hmax (-n)).2 ⊤ hd.top_mem, hC _ (hmax (-n)).1]
  · apply aux_sym_7861.aux_eq_lem_16269
    refine aux_le_lem_9694 (C := C) fun n => ?_
    have h1 := (hmax n).2 ⊥ hd.bot_mem
    rw [hd.bot, aux_sym_7861.val_bot] at h1
    have h4 := mul_le_mul_of_nonneg_left (AuxStruct315.aux_sym_5520 (iInf_le s (n : ℝ))) n.cast_nonneg
    linarith [hC _ (hmax n).1]

end AuxNs5174
end AuxNs6445
end aux_sym_4249
