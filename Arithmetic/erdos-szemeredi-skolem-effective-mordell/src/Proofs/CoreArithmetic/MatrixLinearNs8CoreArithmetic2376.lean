module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

@[expose] public section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MatrixLinearNs2248

private lemma core_arithmetic_prop_lem_2376 {ι B : Type*} [CommRing B] (J : Finset ι) :
    ConvexMeasureConeNs26 J (0 : matrixLinearDef_856 ι B) := by
  simp [ConvexMeasureConeNs26]

private lemma core_arithmetic_prop_lem_2128 {ι B : Type*} [Fintype ι] [CommRing B] (m : ℤ) :
    IsSuppCoeffSumMemPred m (0 : matrixLinearDef_856 ι B) := by
  simp [IsSuppCoeffSumMemPred]

theorem core_arithmetic_eq_lem_15610 : IsPolynomialRingsEqPred672.{u} := by
  intro core_arithmetic_eq_lem_15176 ι B _ _ _ C j n m e he hhom
  classical
  have hlift := fun J => core_arithmetic_eq_lem_15176 ι B C j J m (e J) (he.convex_measure_prop_lem_1182 J) (hhom J)
  refine ⟨fun J => if J.card = n then (hlift J).choose else 0, ⟨fun J matrix_eq_zero_lem_168 => ?_, fun J l => ?_⟩,
    fun J l => ?_, funext fun J => ?_⟩
  · by_contra h
    exact matrix_eq_zero_lem_168 (by simp [h])
  · split_ifs
    · exact (hlift J).choose_spec.1 l
    · exact core_arithmetic_prop_lem_2376 J
  · dsimp only
    split_ifs
    · exact (hlift J).choose_spec.2.1 l
    · exact core_arithmetic_prop_lem_2128 _
  · by_cases h : J.card = n
    · simp only [matrixLinearDef_1014, h, reduceIte]
      exact (hlift J).choose_spec.2.2
    · have he0 : e J = 0 := by
        by_contra h0
        exact h (he.card_eq J h0)
      simp [matrixLinearDef_1014, h, he0]

end Arithmetic2.AbelianHeights.MatrixLinearNs8
