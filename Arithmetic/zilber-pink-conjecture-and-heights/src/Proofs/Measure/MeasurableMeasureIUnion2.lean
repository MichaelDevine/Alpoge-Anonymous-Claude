module

public import Proofs.Measure.MeasureIntegrableEventuallyDefs
public import Proofs.Measure.MeasurableMeasureIntegrableDefs5

@[expose] public section

open MeasureTheory
noncomputable section
namespace aux_sym_4249
variable {L : Type*} [aux_sym_7861 L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem aux_sym_6440.aux_sym_9799.aux_lem_24622 {x x' : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 x x') :
    AuxNs3635 {S | aux_sym_6440.AuxNs6352 x x' S} := by
  obtain ⟨hb, ht, hs, hi, hc⟩ := h.aux_subset_lem_98
  exact ⟨ht, hb, fun a ha b hb => hs ha hb, fun a ha b hb => hi ha hb, fun a ha => hc ha⟩

namespace AuxNs3635
variable (h : AuxNs3635 𝒟) (C : AuxNs3234 Ω L)

@[reducible] def measurableIUnionDef : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [C.aux_eq_lem_8136]; exact h.bot,
    by rw [Set.compl_empty, C.fld_1812]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := ⟨MeasurableSet.iUnion fun n => (hE n).1,
    by rw [C.i_sup_i_union_eq_of_measurable_lem_3 fun n => (hE n).1]; exact h.i_sup_mem_lem fun n => (hE n).2.1,
    by rw [Set.compl_iUnion, C.i_inf_i_inter_eq_of_measurable_lem fun n => (hE n).1.compl]
       exact h.i_inf_mem_lem fun n => (hE n).2.2⟩

theorem measurable_lem_35 {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (aux_sym_9054 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.measurableIUnionDef C] g := by
  refine @measurable_of_Ici ℝ Ω _ _ _ (h.measurableIUnionDef C) _ _ _ g fun a => ?_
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
  rw [hlt, C.i_sup_i_union_eq_of_measurable_lem_3 (E := fun n : ℕ => {ω | -(a - 1 / (n + 1)) ≤ -g ω})
    fun n => measurableSet_le measurable_const hg.neg]
  exact h.i_sup_mem_lem fun n => aux_sym_9054 _

include h in
theorem mem_of_measurable_lem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (aux_sym_9054 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟)
    {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have hm : Measurable[h.measurableIUnionDef C] g :=
    (@measurable_pi_iff Ω J (fun _ => ℝ) (h.measurableIUnionDef C) _ g).2 fun i =>
      h.measurable_lem_35 C (measurable_pi_iff.1 hg i) (up i) (aux_sym_9054 i)
  obtain ⟨-, hc, -⟩ := hm hF
  exact hc
end AuxNs3635

end aux_sym_4249
