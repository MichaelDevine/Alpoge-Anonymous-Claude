module

public import Proofs.Measure.MeasureIntegrableFilterDefs
public import Proofs.Measure.MeasurableMeasureIntegralDefs2

@[expose] public section

open MeasureTheory
noncomputable section
namespace aux_sym_4249
variable {L : Type*} [aux_sym_7861 L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem aux_sym_6440.aux_sym_9799.aux_lem_24622 {x x' : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 x x') : AuxNs3635 {S | aux_sym_6440.AuxNs6352 x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.aux_subset_lem_98
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace AuxNs3635
variable (h : AuxNs3635 𝒟) (C : AuxNs3234 Ω L)

@[reducible] def measurableIUnionDef : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.aux_eq_lem_8136 ▸ h.bot, by rw [Set.compl_empty, C.fld_1812]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.i_sup_i_union_eq_of_measurable_lem_3 fun i => (hE i).1]
      exact h.i_sup_mem_lem fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.i_inf_i_inter_eq_of_measurable_lem fun i => (hE i).1.compl]
      exact h.i_inf_mem_lem fun i => (hE i).2.2

theorem measurable_lem_35 {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (aux_sym_9054 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.measurableIUnionDef C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.measurableIUnionDef C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.i_sup_i_union_eq_of_measurable_lem_3 fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.i_sup_mem_lem fun n => aux_sym_9054 _

include h in
theorem mem_of_measurable_lem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (aux_sym_9054 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have aux_sym_8596 : Measurable[h.measurableIUnionDef C] g := @Measurable.of_eval _ _ _ (h.measurableIUnionDef C) _ g fun i =>
    h.measurable_lem_35 C ((measurable_pi_apply i).comp hg) (up i) (aux_sym_9054 i)
  exact (aux_sym_8596 hF).2.1
end AuxNs3635

end aux_sym_4249
