module

public import Proofs.Matrix.MatrixIdealFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824.MeasurableMeasureNs119

open aux_sym_4249

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem aux_lem_21736 {y : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ a, ∀ β ≤ a, y.step β = ⊤ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨a, ha⟩ : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  refine ⟨a, fun β hβ => top_unique ?_⟩
  rw [← y.aux_sym_6511.top]
  refine iSup_le fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step c = y.step (f ⟨_, hc⟩) := (hf ⟨_, hc⟩).symm
    _ ≤ y.step β := y.aux_sym_6511.anti (hβ.trans (ha ⟨⟨_, hc⟩, rfl⟩))

theorem aux_eq_lem_9386 {y : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ b, ∀ β ≥ b, y.step β = ⊥ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨b, hb⟩ : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine ⟨b, fun β hβ => bot_unique ?_⟩
  rw [← y.aux_sym_6511.bot]
  refine le_iInf fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step β ≤ y.step (f ⟨_, hc⟩) := y.aux_sym_6511.anti ((hb ⟨⟨_, hc⟩, rfl⟩).trans hβ)
    _ = y.step c := hf ⟨_, hc⟩

theorem measurable_lem_9 (y : aux_sym_6440 𝔏) (S : 𝔏) : MeasurableSet (y.step ⁻¹' {S}) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx z hz c hc => ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  have h1 : y.step c ≤ y.step x := y.aux_sym_6511.anti hc.1
  have h2 : y.step z ≤ y.step c := y.aux_sym_6511.anti hc.2
  rw [hx] at h1
  rw [hz] at h2
  exact le_antisymm h1 h2

theorem measurable_lem_58 {y : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite) (g : 𝔏 → ℝ) :
    Measurable fun β : ℝ => g (y.step β) := by
  intro s _
  have h_step_10179 : (fun β : ℝ => g (y.step β)) ⁻¹' s =
      ⋃ S ∈ Set.range y.step ∩ g ⁻¹' s, y.step ⁻¹' {S} := by
    ext β
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨⟨β, rfl⟩, h⟩, rfl⟩
    · rintro ⟨S, ⟨-, hS⟩, rfl⟩
      exact hS
  rw [h_step_10179]
  exact (hy.subset Set.inter_subset_left).measurableSet_biUnion fun S _ =>
    measurable_lem_9 y S

theorem integrable_lem_71 {y : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite) {k : v.T.toAuxStruct262.X}
    (hk : v.aux_sym_10069 k = 0) : Integrable fun β : ℝ => v.T.aux_sym_6907 (v.aux_sym_2528 (y.step β)) k.pt.1 := by
  have aux_sym_6142 : v.T.toAuxStruct262.aux_sym_10069 k.pt.1 = 0 := hk
  have aux_sym_2467 : v.T.aux_sym_6907 (v.aux_sym_2528 ⊤) k.pt.1 = 0 := by
    have h := aux_sym_223.card_eq_lem_13 (T := v.T) (ι := Unit) k.pt.2
    rw [aux_sym_223.aux_eq_lem_16223, aux_sym_6142, mul_zero] at h
    rw [v.aux_eq_lem_9487]
    exact h
  have h_step_51890 : v.T.aux_sym_6907 (v.aux_sym_2528 ⊥) k.pt.1 = 0 := by
    rw [v.aux_eq_lem_7196]
    exact aux_sym_223.aux_eq_zero_lem_1671 k.pt.2
  obtain ⟨a, ha⟩ := aux_lem_21736 hy
  obtain ⟨b, hb⟩ := aux_eq_lem_9386 hy
  obtain ⟨C, hC⟩ := (hy.image fun S => |v.T.aux_sym_6907 (v.aux_sym_2528 S) k.pt.1|).bddAbove
  have hmeas := measurable_lem_58 hy fun S => v.T.aux_sym_6907 (v.aux_sym_2528 S) k.pt.1
  refine Integrable.mono' (((continuous_const (y := C)).integrableOn_Icc (a := a) (b := b)).integrable_indicator
    measurableSet_Icc) hmeas.aestronglyMeasurable (Eventually.of_forall fun β => ?_)
  rw [Real.norm_eq_abs]
  by_cases hβ : β ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hβ]
    exact hC ⟨y.step β, ⟨β, rfl⟩, rfl⟩
  · rw [Set.indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [ha β (le_of_lt (not_le.1 h)), aux_sym_2467, abs_zero]
    · rw [hb β (le_of_lt (not_le.1 h)), h_step_51890, abs_zero]

end aux_sym_10207.AuxNs1824.MeasurableMeasureNs119

