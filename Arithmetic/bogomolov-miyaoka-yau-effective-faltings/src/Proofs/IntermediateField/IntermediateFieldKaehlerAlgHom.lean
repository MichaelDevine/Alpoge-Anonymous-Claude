import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski

namespace aux_sym_5167.AuxNs5216.AuxNs3137

theorem aux_lem_10382 (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

theorem kaehler_injective_lem_3 (k K L : Type) [Field k] [Field K] [Field L] [CharZero K]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] :
    Function.Injective (KaehlerDifferential.mapBaseChange k K L) := by
  have := aux_lem_10382 K L
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k K L x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

end aux_sym_5167.AuxNs5216.AuxNs3137
