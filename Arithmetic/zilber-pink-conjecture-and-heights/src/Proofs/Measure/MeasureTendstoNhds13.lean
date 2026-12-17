module

public import Proofs.Measure.MeasureIntegrableIntegralDefs13
import Proofs.Measure.MeasurableMeasureTendstoEq7
import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2919
open AuxStruct315 aux_sym_7861
variable {L : Type*} [aux_sym_7861 L]

theorem aux_lem_12034 (S : L) (x : aux_sym_6440 L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => AuxStruct315.aux_sym_5520 (inf_le_inf_left S (x.anti h))

theorem aux_lt_lem_124 (x : aux_sym_6440 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := aux_sym_7861.tendsto_nhds_lem_204 (a := fun b : Iio a => x.step b) fun _ _ h => x.anti h
  rw [iInf_subtype'', ← x.left] at h
  obtain ⟨b, hb⟩ := (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩

theorem aux_lem_2077 (S : L) (x : aux_sym_6440 L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, aux_sym_6589⟩ := aux_lt_lem_124 x a hε
  refine ⟨a - b, sub_pos.2 hb, fun {c} hc hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h2 := AuxStruct315.aux_le_lem_2061 S (x.anti (mem_Iic.1 hc))
  have h3 := AuxStruct315.aux_sym_5520 (x.anti (show b ≤ c by linarith))
  constructor <;> linarith [aux_lem_12034 S x (mem_Iic.1 hc)]

theorem tendsto_nhds_lem_209 (S : L) (x : aux_sym_6440 L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := aux_sym_7861.tendsto_nhds_lem_204 (a := fun a => S ⊓ x.step a)
    fun _ _ h => inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a => inf_le_right).trans x.bot.le), aux_sym_7861.val_bot] at h

theorem tendsto_nhds_lem_194 (S : L) (x : aux_sym_6440 L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := aux_sym_7861.i_sup_lem_6
    (Antitone.directed_le fun _ _ h => inf_le_inf_left S (x.anti h))
  rw [← aux_sym_7861.i_sup_eq_lem_11 x.anti.directed_le, x.top, inf_top_eq] at hl
  exact hl.ciSup_eq ▸ tendsto_atBot_ciSup (aux_lem_12034 S x) hl.bddAbove

theorem aux_lem_31119 (x : aux_sym_6440 L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a => val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab => by
    have := AuxStruct315.aux_le_lem_2061 T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  refine aux_lem_7111 (M := val S) anti
    (fun a => (aux_lem_2077 S x a).sub (aux_lem_2077 T x a))
    (by simpa using (tendsto_nhds_lem_209 S x).sub (tendsto_nhds_lem_209 T x)) fun a => ?_
  linarith [aux_sym_7861.aux_sym_10201 (T ⊓ x.step a), AuxStruct315.aux_sym_5520 (inf_le_left : S ⊓ x.step a ≤ S)]

def slice (x : aux_sym_6440 L) (S : L) : Measure ℝ := (aux_lem_31119 x (bot_le : ⊥ ≤ S)).choose

instance (x : aux_sym_6440 L) (S : L) : IsFiniteMeasure (slice x S) :=
  (aux_lem_31119 x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem aux_eq_lem_4227 (x : aux_sym_6440 L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  have := (aux_lem_31119 x (bot_le : ⊥ ≤ S)).choose_spec.2 a
  rwa [bot_inf_eq, aux_sym_7861.val_bot, sub_zero] at this

private theorem ennreal_eq_lem_21 (x : aux_sym_6440 L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  rw [← aux_eq_lem_4227, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem aux_le_lem_6856 (x : aux_sym_6440 L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, h_step_30364⟩ := aux_lem_31119 x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a => ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, aux_eq_lem_4227, h_step_30364]
  ring

theorem ennreal_eq_lem_3 (x : aux_sym_6440 L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  refine tendsto_nhds_unique (tendsto_measure_Ici_atBot _) ?_
  simpa only [ennreal_eq_lem_21] using ENNReal.tendsto_ofReal (tendsto_nhds_lem_194 S x)

theorem aux_lem_8969 (x y : aux_sym_6440 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  have top := tendsto_nhds_lem_194 ⊤ y
  have zero := tendsto_nhds_lem_209 ⊤ y
  simp only [top_inf_eq] at top zero
  obtain ⟨ν, hν, h_step_25479⟩ := aux_lem_4759 (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun _ => aux_le_lem_6856 x le_top) (fun _ _ h => aux_le_lem_6856 x (y.anti h))
    (fun t ht => (ennreal_eq_lem_3 x ⊤).trans_le <| le_of_tendsto' (ENNReal.tendsto_ofReal top)
      fun b => by simpa [ennreal_eq_lem_3] using ht b)
    fun t ht => le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal zero)
        fun b => by simpa [ennreal_eq_lem_3] using ht b
  refine ⟨ν, hν, fun a b => ?_⟩
  obtain ⟨h1, h2⟩ := h_step_25479 (Ici a) measurableSet_Ici b
  simp only [ennreal_eq_lem_21, inf_comm (y.step _)] at h1 h2
  have hc := (aux_lem_2077 (x.step a) y b).mono Iio_subset_Iic_self
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal hc)
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (aux_sym_7861.aux_sym_10201 _)]

end aux_sym_4249.AuxNs2919
