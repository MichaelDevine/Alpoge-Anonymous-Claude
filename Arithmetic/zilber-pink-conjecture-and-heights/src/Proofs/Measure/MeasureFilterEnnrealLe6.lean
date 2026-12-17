module

public import Proofs.Measure.MeasurableMeasureIntegrableDefs5
import Proofs.Measure.MeasurableMeasureFilter8
import Proofs.Measure.MeasurableMeasureTendstoEq6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
open aux_sym_10020
theorem AuxNs3561.aux_lem_32137 {J : Type} [Countable J] {x x' : J → aux_sym_6440 L} (h : AuxNs3561 x x') :
    ∃ C : AuxNs3234 (J → ℝ) L,
      (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, AuxNs6352 (x j) (x' j) S) → C.AuxNs6352 S :=
  AuxNs5321.aux_lem_32137 h
theorem AuxNs3561.aux_lem_16527 {J : Type} [Fintype J] {x x' : J → aux_sym_6440 L} (h : AuxNs3561 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (aux_sym_5807 : Lp ℝ 2 ν → aux_sym_6440 L), Isometry aux_sym_5807 ∧
      (∀ f g, aux_sym_5807 (f + g) = aux_sym_5807 f ⊞₂ aux_sym_5807 g) ∧ (∀ (c : ℝ≥0) f, aux_sym_5807 ((c : ℝ) • f) = c • aux_sym_5807 f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ aux_sym_5807 f = x j ∧ aux_sym_5807 (-f) = x' j) ∧
      (∀ f, (aux_sym_5807 f).aux_decl_3 = ν.map f) ∧
      ∀ S, (∀ j, AuxNs6352 (x j) (x' j) S) → ∀ f, AuxNs6352 (aux_sym_5807 f) (aux_sym_5807 (-f)) S := by
  obtain ⟨C, hc, hk⟩ := AuxNs5321.aux_lem_32137 h
  refine ⟨C.ν, inferInstance, C.aux_sym_5807, C.aux_lem_12941, C.aux_lem_8687, fun c f => C.eq_of_nnreal_lem_173 c f,
    fun j => AuxNs6650.eq_of_measurable_lem_26 C (measurable_pi_apply j) (hc j), C.aux_eq_lem_16101,
    fun S hS f => (C.aux_iff_lem_110 S).1 (hk S hS) f⟩
theorem aux_sym_7249 {J : Type} {x x' : J → aux_sym_6440 L} (C : AuxNs3234 (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a)
    (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.aux_sym_5807 f = x j ∧ C.aux_sym_5807 (-f) = x' j :=
  AuxNs6650.eq_of_measurable_lem_26 C (measurable_pi_apply j) (h j)
end aux_sym_6440

end aux_sym_4249
