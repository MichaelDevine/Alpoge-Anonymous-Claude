module
public import Proofs.MatrixLinear.CoreArithmeticNs3454CoreArithmeticNs3598
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454

namespace CoreArithmeticNs4010

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem core_arithmetic_iff_lem_374 (t : K) (O : ValuationSubring K) :
    Set.range (algebraMap k K) ∪ {t} ⊆ (O.toSubring : Set K) ↔ IsArtinGaloisMemPred28 k K O ∧ t ∈ O := by
  simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
  rfl

theorem core_arithmetic_iff_lem_858 (t x : K) :
    x ∈ IsAbsMemPred44 k K t ↔ x ∈ integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {t})) K := by
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  refine ⟨fun h V ↦ ?_, fun h O hO ht ↦ ?_⟩
  · obtain ⟨hc, ht⟩ := (core_arithmetic_iff_lem_374 t V.1).1 V.2
    exact h V.1 hc ht
  · exact h ⟨O, (core_arithmetic_iff_lem_374 t O).2 ⟨hO, ht⟩⟩

end CoreArithmeticNs4010

open CoreArithmeticNs4010 in
theorem core_arithmetic_eq_lem_9718 : CoreArithmeticNs4010 := by
  intro k K _ _ _ t x
  rw [core_arithmetic_iff_lem_858, ← Algebra.adjoin_eq_ring_closure, mem_integralClosure_iff]
  exact Iff.rfl

end Arithmetic2.CoreArithmeticNs3454
