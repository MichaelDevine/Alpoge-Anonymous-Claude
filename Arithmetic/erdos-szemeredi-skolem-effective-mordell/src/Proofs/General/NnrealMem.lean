module

public import Proofs.Measure.MeasureIntegralFilterLe

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249
open aux_sym_10020

theorem aux_sym_10020.aux_mem_lem_2093 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {J : Type*} {x x' : J → X}
    (aux_sym_2786 : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, aux_sym_5591 (x i) (x' i) (x j) ∧ aux_sym_5591 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, AuxNs938 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, aux_sym_5591 (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, aux_sym_5591 (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → aux_sym_5591 y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, aux_sym_4274 0, fun j => aux_lem_28813 _ _, fun j => aux_lem_28813 _ _, fun z _ => by simp [aux_sym_5591]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', aux_lem_20007 h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).aux_lem_238 a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', aux_sym_8706⟩
    obtain ⟨h₁, h₂⟩ := aux_lem_24100 k h (aux_sym_8706 y hy) (aux_sym_8706 y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => aux_sym_5591.box (aux_sym_2786 j) (hy j) (hw j), fun j => aux_sym_5591.box (aux_sym_2786 j) (hy' j) (hw' j),
      fun z h => h₂ z (aux_sym_8706 z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact aux_sym_5591.aux_eq_lem_12972 h (hz y hy) (hz w hw)
  · exact ⟨x' j, aux_sym_2786 j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (aux_sym_7494 _ _).trans (aux_sym_2786 j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem aux_sym_6440.AuxNs3561.aux_mem_lem_1496 {L : Type*} [aux_sym_7861 L] {J : Type} {x x' : J → aux_sym_6440 L} (h : aux_sym_6440.AuxNs3561 x x') :
    ∃ 𝒦 : Set (aux_sym_6440 L), AuxNs938 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, aux_sym_6440.AuxNs5301 (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := aux_sym_10020.aux_mem_lem_2093 (x := x) (x' := x') h.aux_sym_2786 fun i j =>
    ⟨((h.aux_sym_2786 i).aux_sym_6701 _).1 (h.aux_sym_10934 i j).1, ((h.aux_sym_2786 i).aux_sym_6701 _).1 (h.aux_sym_10934 i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.aux_sym_2786 j).aux_sym_6701 y).2 (h₃ j y hy)⟩

end aux_sym_4249
