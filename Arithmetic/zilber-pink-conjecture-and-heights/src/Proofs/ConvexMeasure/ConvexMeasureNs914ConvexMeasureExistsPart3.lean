module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleFilteredRingGradingPart2
import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureExistsPart4
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs914
open ConvexMeasureNs2062 CoreArithmeticExtendNs4
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_exists_lem_194 (S : L) (x : FilteredRingGrading L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left S (x.anti h))

theorem convex_measure_exists_lem_40 (x : FilteredRingGrading L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := CoreArithmeticExtendNs4.tendsto_eq_lem_404 (a := fun b : Iio a => x.step b) fun _ _ h => x.anti h
  rw [iInf_subtype'', ← x.left] at h
  obtain ⟨b, hb⟩ := (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩

theorem cont_eq_lem_36 (S : L) (x : FilteredRingGrading L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_40 x a hε
  refine ⟨a - b, sub_pos.2 hb, fun {c} hc hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h2 := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 S (x.anti (mem_Iic.1 hc))
  have h3 := ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti (show b ≤ c by linarith))
  constructor <;> linarith [convex_measure_exists_lem_194 S x (mem_Iic.1 hc)]

theorem tendsto_eq_lem_420 (S : L) (x : FilteredRingGrading L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := CoreArithmeticExtendNs4.tendsto_eq_lem_404 (a := fun a => S ⊓ x.step a)
    fun _ _ h => inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a => inf_le_right).trans x.bot.le), CoreArithmeticExtendNs4.val_bot] at h

theorem tendsto_eq_lem_380 (S : L) (x : FilteredRingGrading L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := CoreArithmeticExtendNs4.convex_measure_eq_lem_2968
    (Antitone.directed_le fun _ _ h => inf_le_inf_left S (x.anti h))
  rw [← CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 x.anti.directed_le, x.top, inf_top_eq] at hl
  exact hl.ciSup_eq ▸ tendsto_atBot_ciSup (convex_measure_exists_lem_194 S x) hl.bddAbove

theorem polynomial_rings_exists_lem_798 (x : FilteredRingGrading L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a => val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab => by
    have := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  refine convex_measure_exists_lem_116 (M := val S) anti
    (fun a => (cont_eq_lem_36 S x a).sub (cont_eq_lem_36 T x a))
    (by simpa using (tendsto_eq_lem_420 S x).sub (tendsto_eq_lem_420 T x)) fun a => ?_
  linarith [CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (T ⊓ x.step a), ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_left : S ⊓ x.step a ≤ S)]

def slice (x : FilteredRingGrading L) (S : L) : Measure ℝ := (polynomial_rings_exists_lem_798 x (bot_le : ⊥ ≤ S)).choose

instance (x : FilteredRingGrading L) (S : L) : IsFiniteMeasure (slice x S) :=
  (polynomial_rings_exists_lem_798 x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem convex_measure_le_lem_1090 (x : FilteredRingGrading L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  have := (polynomial_rings_exists_lem_798 x (bot_le : ⊥ ≤ S)).choose_spec.2 a
  rwa [bot_inf_eq, CoreArithmeticExtendNs4.val_bot, sub_zero] at this

private theorem convex_measure_eq_lem_4852 (x : FilteredRingGrading L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  rw [← convex_measure_le_lem_1090, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem convex_measure_le_lem_2772 (x : FilteredRingGrading L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, h_supp_subset_hyp_14⟩ := polynomial_rings_exists_lem_798 x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a => ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, convex_measure_le_lem_1090, h_supp_subset_hyp_14]
  ring

theorem convex_measure_eq_lem_486 (x : FilteredRingGrading L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  refine tendsto_nhds_unique (tendsto_measure_Ici_atBot _) ?_
  simpa only [convex_measure_eq_lem_4852] using ENNReal.tendsto_ofReal (tendsto_eq_lem_380 S x)

theorem core_arithmetic_mem_lem_374 (x y : FilteredRingGrading L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  have top := tendsto_eq_lem_380 ⊤ y
  have zero := tendsto_eq_lem_420 ⊤ y
  simp only [top_inf_eq] at top zero
  obtain ⟨ν, hν, h_step_hyp_28838⟩ := core_arithmetic_mem_lem_204 (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun _ => convex_measure_le_lem_2772 x le_top) (fun _ _ h => convex_measure_le_lem_2772 x (y.anti h))
    (fun t ht => (convex_measure_eq_lem_486 x ⊤).trans_le <| le_of_tendsto' (ENNReal.tendsto_ofReal top)
      fun b => by simpa [convex_measure_eq_lem_486] using ht b)
    fun t ht => le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal zero)
        fun b => by simpa [convex_measure_eq_lem_486] using ht b
  refine ⟨ν, hν, fun a b => ?_⟩
  obtain ⟨h1, h2⟩ := h_step_hyp_28838 (Ici a) measurableSet_Ici b
  simp only [convex_measure_eq_lem_4852, inf_comm (y.step _)] at h1 h2
  have hc := (cont_eq_lem_36 (x.step a) y b).mono Iio_subset_Iic_self
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal hc)
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _)]

end PlacedTensorLiouville.ConvexMeasureNs914
