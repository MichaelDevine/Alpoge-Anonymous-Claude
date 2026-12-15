module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992Part2

@[expose] public section

open MeasureTheory
noncomputable section
namespace PlacedTensorLiouville
variable {L : Type*} [CoreArithmeticExtendNs4 L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem FilteredRingGrading.ConvexMeasureShiftNs.abs_eq_lem_1138 {x x' : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') :
    ConvexMeasureNs1130 {S | FilteredRingGrading.ConvexMeasureShiftNs2 x x' S} := by
  obtain ⟨hb, ht, hs, hi, hc⟩ := h.abs_subset_lem_22
  exact ⟨ht, hb, fun a ha b hb => hs ha hb, fun a ha b hb => hi ha hb, fun a ha => hc ha⟩

namespace ConvexMeasureNs1130
variable (h : ConvexMeasureNs1130 𝒟) (C : ConvexMeasureNs992 Ω L)

@[reducible] def measurableDef_4 : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [C.measurable_le_lem_26]; exact h.bot,
    by rw [Set.compl_empty, C.prop_fld_1436]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := ⟨MeasurableSet.iUnion fun n => (hE n).1,
    by rw [C.measurable_eq_lem_168 fun n => (hE n).1]; exact h.convex_measure_mem_lem_18 fun n => (hE n).2.1,
    by rw [Set.compl_iUnion, C.measurable_eq_lem_28 fun n => (hE n).1.compl]
       exact h.convex_measure_mem_lem_20 fun n => (hE n).2.2⟩

theorem measurable_prop_of_abs_lem {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (deriv_norm_integral_le_lem_2 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.measurableDef_4 C] g := by
  refine @measurable_of_Ici ℝ Ω _ _ _ (h.measurableDef_4 C) _ _ _ g fun a => ?_
  have hlt : {ω | a ≤ g ω}ᶜ = ⋃ n : ℕ, {ω | -(a - 1 / (n + 1)) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, neg_le_neg_iff]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  change MeasurableSet {ω | a ≤ g ω} ∧ C.cell {ω | a ≤ g ω} ∈ 𝒟 ∧ C.cell {ω | a ≤ g ω}ᶜ ∈ 𝒟
  refine ⟨measurableSet_le measurable_const hg, up a, ?_⟩
  rw [hlt, C.measurable_eq_lem_168 (E := fun n : ℕ => {ω | -(a - 1 / (n + 1)) ≤ -g ω})
    fun n => measurableSet_le measurable_const hg.neg]
  exact h.convex_measure_mem_lem_18 fun n => deriv_norm_integral_le_lem_2 _

include h in
theorem convex_measure_mem_of_measurable_abs_lem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (deriv_norm_integral_le_lem_2 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟)
    {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have hm : Measurable[h.measurableDef_4 C] g :=
    (@measurable_pi_iff Ω J (fun _ => ℝ) (h.measurableDef_4 C) _ g).2 fun i =>
      h.measurable_prop_of_abs_lem C (measurable_pi_iff.1 hg i) (up i) (deriv_norm_integral_le_lem_2 i)
  obtain ⟨-, hc, -⟩ := hm hF
  exact hc
end ConvexMeasureNs1130

end PlacedTensorLiouville
