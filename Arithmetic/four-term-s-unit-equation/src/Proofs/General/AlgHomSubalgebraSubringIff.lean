module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly6
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420

namespace AuxNs6890

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem alg_hom_iff_lem_14 (t : K) (O : ValuationSubring K) :
    Set.range (algebraMap k K) ∪ {t} ⊆ (O.toSubring : Set K) ↔ algHomDef_96 k K O ∧ t ∈ O := by
  simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
  rfl

theorem aux_sym_9064 (t x : K) :
    x ∈ auxDef_12189 k K t ↔ x ∈ integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {t})) K := by
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  refine ⟨fun h V ↦ ?_, fun h O hO ht ↦ ?_⟩
  · obtain ⟨hc, ht⟩ := (alg_hom_iff_lem_14 t V.1).1 V.2
    exact h V.1 hc ht
  · exact h ⟨O, (alg_hom_iff_lem_14 t O).2 ⟨hO, ht⟩⟩

end AuxNs6890

open AuxNs6890 in
theorem aux_sym_4304 : AuxNs6890 := by
  intro k K _ _ _ t x
  rw [aux_sym_9064, ← Algebra.adjoin_eq_ring_closure, mem_integralClosure_iff]
  exact Iff.rfl

end aux_sym_5167.aux_sym_9420
