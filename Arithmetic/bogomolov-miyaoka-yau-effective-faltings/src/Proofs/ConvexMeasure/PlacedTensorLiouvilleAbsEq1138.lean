module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992

@[expose] public section

open MeasureTheory
noncomputable section
namespace PlacedTensorLiouville
variable {L : Type*} [CoreArithmeticExtendNs4 L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem FilteredRingGrading.ConvexMeasureShiftNs.abs_eq_lem_1138 {x x' : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') : ConvexMeasureNs1130 {S | FilteredRingGrading.ConvexMeasureShiftNs2 x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.abs_subset_lem_22
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace ConvexMeasureNs1130
variable (h : ConvexMeasureNs1130 𝒟) (C : ConvexMeasureNs992 Ω L)

@[reducible] def measurableDef_4 : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.measurable_le_lem_26 ▸ h.bot, by rw [Set.compl_empty, C.prop_fld_1436]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.measurable_eq_lem_168 fun i => (hE i).1]
      exact h.convex_measure_mem_lem_18 fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.measurable_eq_lem_28 fun i => (hE i).1.compl]
      exact h.convex_measure_mem_lem_20 fun i => (hE i).2.2

theorem measurable_prop_of_abs_lem {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (deriv_norm_integral_le_lem_2 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.measurableDef_4 C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.measurableDef_4 C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.measurable_eq_lem_168 fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.convex_measure_mem_lem_18 fun n => deriv_norm_integral_le_lem_2 _

include h in
theorem convex_measure_mem_of_measurable_abs_lem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (deriv_norm_integral_le_lem_2 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have measurable_exp_eq_of_cont_lem_2 : Measurable[h.measurableDef_4 C] g := @Measurable.of_eval _ _ _ (h.measurableDef_4 C) _ g fun i =>
    h.measurable_prop_of_abs_lem C ((measurable_pi_apply i).comp hg) (up i) (deriv_norm_integral_le_lem_2 i)
  exact (measurable_exp_eq_of_cont_lem_2 hF).2.1
end ConvexMeasureNs1130

end PlacedTensorLiouville
