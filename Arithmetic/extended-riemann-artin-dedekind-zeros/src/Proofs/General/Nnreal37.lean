module

public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249
open aux_sym_10020

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {J : Type*} {x x' : J → X}

private def aux_sym_5188 (x x' : J → X) (z : X) : Prop := ∀ j, aux_sym_5591 (x j) (x' j) z

private def aux_decl_194 (x x' : J → X) : Set X :=
  {y | ∃ y', y ⊞₂ y' = 0 ∧ aux_sym_5188 x x' y ∧ aux_sym_5188 x x' y' ∧ ∀ z, aux_sym_5188 x x' z → aux_sym_5591 y y' z}

private theorem aux_lem_5755 (aux_sym_2786 : ∀ j, x j ⊞₂ x' j = 0) : AuxNs938 (aux_decl_194 x x') where
  zero := ⟨0, aux_sym_4274 0, fun _ => aux_lem_28813 _ _, fun _ => aux_lem_28813 _ _, fun z _ => by simp [aux_sym_5591]⟩
  smul c _ := fun ⟨a', o, aux_sym_5702, ka', hp⟩ => ⟨c • a', aux_lem_20007 o c, fun j => (aux_sym_5702 j).smul c,
    fun j => (ka' j).smul c, fun z hz => (hp z hz).aux_lem_238 c⟩
  box a := by
    rintro ⟨a', o, aux_sym_5702, ka', hp⟩ b ⟨b', o', aux_sym_1352, kb', hq⟩
    obtain ⟨e, aux_sym_5649⟩ := aux_lem_24100 o' o (hq a aux_sym_5702) (hq a' ka')
    exact ⟨a' ⊞₂ b', e, fun j => aux_sym_5591.box (aux_sym_2786 j) (aux_sym_5702 j) (aux_sym_1352 j),
      fun j => aux_sym_5591.box (aux_sym_2786 j) (ka' j) (kb' j), fun z hz => aux_sym_5649 z (hq z hz) (hp z hz)⟩
  add a ha b := by
    rintro ⟨b', o, -, -, hq⟩ z hz
    exact aux_sym_5591.aux_lem_27896 o (hq a ha.choose_spec.2.1) (hq z hz.choose_spec.2.1)

end Cone

theorem aux_sym_10020.aux_mem_lem_2093 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]
    {J : Type*} {x x' : J → X} (aux_sym_2786 : ∀ j, x j ⊞₂ x' j = 0)
    (par : ∀ i j, aux_sym_5591 (x i) (x' i) (x j) ∧ aux_sym_5591 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, AuxNs938 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, aux_sym_5591 (x j) (x' j) y :=
  ⟨aux_decl_194 x x', aux_lem_5755 aux_sym_2786,
    fun j => ⟨⟨x' j, aux_sym_2786 j, fun i => (par i j).1, fun i => (par i j).2, fun _ hz => hz j⟩,
      ⟨x j, (aux_sym_7494 _ _).trans (aux_sym_2786 j), fun i => (par i j).2, fun i => (par i j).1,
        fun _ hz => (hz j).symm⟩⟩,
    fun j _ hy => hy.choose_spec.2.1 j⟩

theorem aux_sym_6440.AuxNs3561.aux_mem_lem_1496 {L : Type*} [aux_sym_7861 L] {J : Type} {x x' : J → aux_sym_6440 L}
    (h : aux_sym_6440.AuxNs3561 x x') :
    ∃ 𝒦 : Set (aux_sym_6440 L), AuxNs938 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, aux_sym_6440.AuxNs5301 (x j) (x' j) y := by
  obtain ⟨𝒦, f, m, p⟩ := aux_sym_10020.aux_mem_lem_2093 h.aux_sym_2786 fun i j =>
    ⟨(h.aux_sym_2786 i).aux_iff_lem_232.1 (h.aux_sym_10934 i j).1, (h.aux_sym_2786 i).aux_iff_lem_232.1 (h.aux_sym_10934 i j).2⟩
  exact ⟨𝒦, f, m, fun j y hy => (h.aux_sym_2786 j).aux_iff_lem_232.2 (p j y hy)⟩

end aux_sym_4249
