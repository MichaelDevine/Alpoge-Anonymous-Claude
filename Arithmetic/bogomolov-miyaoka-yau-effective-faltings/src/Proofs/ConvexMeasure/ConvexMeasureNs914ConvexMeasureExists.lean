module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleFilteredRingGrading
import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureExistsPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs914
open ConvexMeasureNs2062 CoreArithmeticExtendNs4
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_exists_lem_194 (S : L) (x : FilteredRingGrading L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => convex_measure_le_lem_2072 (inf_le_inf_left S (x.anti h))

theorem convex_measure_exists_lem_40 (x : FilteredRingGrading L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := nonempty_Iio_subtype
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have cont_mem_lem_26 := convex_measure_eq_lem_1810 dir
  rw [iInf_subtype'', ← x.left] at cont_mem_lem_26
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := cont_mem_lem_26.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩

theorem cont_eq_lem_36 (S : L) (x : FilteredRingGrading L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (convex_measure_exists_lem_194 S x hb)
  · obtain ⟨c, hc, lt⟩ := convex_measure_exists_lem_40 x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [convex_measure_exists_lem_194 S x hb, core_arithmetic_le_lem_1416 S (x.anti hc.le)]

theorem tendsto_eq_lem_420 (S : L) (x : FilteredRingGrading L) : Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := tendsto_eq_lem_404 x.anti
  rw [x.bot, val_bot] at lim
  exact squeeze_zero (fun _ => convex_measure_le_lem_4022 _) (fun _ => convex_measure_le_lem_2072 inf_le_right) lim

theorem tendsto_eq_lem_380 (S : L) (x : FilteredRingGrading L) : Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := tendsto_eq_of_mono_lem_2 (a := fun a : ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim' : Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low : Tendsto (fun a => val S - (val (⊤ : L) - val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => convex_measure_le_lem_2072 inf_le_left
  have := core_arithmetic_le_lem_1416 S (le_top : x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith

theorem polynomial_rings_exists_lem_798 (x : FilteredRingGrading L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  refine convex_measure_exists_lem_116 (M := mass_2 L) (fun a b hab => ?_)
    (fun a => (cont_eq_lem_36 S x a).sub (cont_eq_lem_36 T x a))
    (by simpa using (tendsto_eq_lem_420 S x).sub (tendsto_eq_lem_420 T x)) fun a => ?_
  · have mod := matrix_linear_exists_of_matrix_lem_30 (S ⊓ x.step b) (T ⊓ x.step a)
    have meet : S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join : val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      convex_measure_le_lem_2072 (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [convex_measure_le_lem_156 (S ⊓ x.step a), convex_measure_le_lem_4022 (T ⊓ x.step a)]

def slice (x : FilteredRingGrading L) (S : L) : Measure ℝ := (polynomial_rings_exists_lem_798 x (bot_le : ⊥ ≤ S)).choose

instance (x : FilteredRingGrading L) (S : L) : IsFiniteMeasure (slice x S) := (polynomial_rings_exists_lem_798 x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem convex_measure_le_lem_1090 (x : FilteredRingGrading L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (polynomial_rings_exists_lem_798 x (bot_le : ⊥ ≤ S)).choose_spec.2, bot_inf_eq, val_bot, sub_zero]

theorem convex_measure_le_lem_2772 (x : FilteredRingGrading L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := polynomial_rings_exists_lem_798 x h
  have : slice x S = slice x T + ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, convex_measure_le_lem_1090, convex_measure_le_lem_1090, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl

theorem convex_measure_eq_lem_486 (x : FilteredRingGrading L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), convex_measure_le_lem_1090] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (tendsto_eq_lem_380 S x))

theorem core_arithmetic_mem_lem_374 (x y : FilteredRingGrading L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := core_arithmetic_mem_lem_204 (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => convex_measure_le_lem_2772 x le_top) (fun b c h => convex_measure_le_lem_2772 x (y.anti h))
    (fun t ht => by
      simp only [convex_measure_eq_lem_486] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_eq_lem_380 ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [convex_measure_eq_lem_486] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_eq_lem_420 ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read : ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [convex_measure_le_lem_1090, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((cont_eq_lem_36 (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le

end PlacedTensorLiouville.ConvexMeasureNs914
