module

public import Proofs.Measure.MeasureIntegrableIntegralDefs6
import Proofs.Measure.MeasurableMeasureTendstoEq3
import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2919
open AuxStruct315 aux_sym_7861
variable {L : Type*} [aux_sym_7861 L]

theorem aux_lem_12034 (S : L) (x : aux_sym_6440 L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => aux_sym_5520 (inf_le_inf_left S (x.anti h))

theorem aux_lt_lem_124 (x : aux_sym_6440 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := nonempty_Iio_subtype
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have aux_sym_7911 := i_inf_lem_3 dir
  rw [iInf_subtype'', ← x.left] at aux_sym_7911
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := aux_sym_7911.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩

theorem aux_lem_2077 (S : L) (x : aux_sym_6440 L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (aux_lem_12034 S x hb)
  · obtain ⟨c, hc, lt⟩ := aux_lt_lem_124 x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [aux_lem_12034 S x hb, aux_le_lem_2061 S (x.anti hc.le)]

theorem tendsto_nhds_lem_209 (S : L) (x : aux_sym_6440 L) : Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := tendsto_nhds_lem_204 x.anti
  rw [x.bot, val_bot] at lim
  exact squeeze_zero (fun _ => aux_sym_10201 _) (fun _ => aux_sym_5520 inf_le_right) lim

theorem tendsto_nhds_lem_194 (S : L) (x : aux_sym_6440 L) : Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := tendsto_nhds_lem_146 (a := fun a : ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim' : Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low : Tendsto (fun a => val S - (val (⊤ : L) - val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => aux_sym_5520 inf_le_left
  have := aux_le_lem_2061 S (le_top : x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith

theorem aux_lem_31119 (x : aux_sym_6440 L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  refine aux_lem_7111 (M := aux_sym_127 L) (fun a b hab => ?_)
    (fun a => (aux_lem_2077 S x a).sub (aux_lem_2077 T x a))
    (by simpa using (tendsto_nhds_lem_209 S x).sub (tendsto_nhds_lem_209 T x)) fun a => ?_
  · have mod := aux_sym_4634 (S ⊓ x.step b) (T ⊓ x.step a)
    have meet : S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join : val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      aux_sym_5520 (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [aux_sym_630 (S ⊓ x.step a), aux_sym_10201 (T ⊓ x.step a)]

def slice (x : aux_sym_6440 L) (S : L) : Measure ℝ := (aux_lem_31119 x (bot_le : ⊥ ≤ S)).choose

instance (x : aux_sym_6440 L) (S : L) : IsFiniteMeasure (slice x S) := (aux_lem_31119 x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem aux_eq_lem_4227 (x : aux_sym_6440 L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (aux_lem_31119 x (bot_le : ⊥ ≤ S)).choose_spec.2, bot_inf_eq, val_bot, sub_zero]

theorem aux_le_lem_6856 (x : aux_sym_6440 L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := aux_lem_31119 x h
  have : slice x S = slice x T + ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, aux_eq_lem_4227, aux_eq_lem_4227, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl

theorem ennreal_eq_lem_3 (x : aux_sym_6440 L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), aux_eq_lem_4227] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (tendsto_nhds_lem_194 S x))

theorem aux_lem_8969 (x y : aux_sym_6440 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := aux_lem_4759 (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => aux_le_lem_6856 x le_top) (fun b c h => aux_le_lem_6856 x (y.anti h))
    (fun t ht => by
      simp only [ennreal_eq_lem_3] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_nhds_lem_194 ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [ennreal_eq_lem_3] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_nhds_lem_209 ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read : ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [aux_eq_lem_4227, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((aux_lem_2077 (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le

end aux_sym_4249.AuxNs2919
