import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E]

private theorem core_arithmetic_lt_lem_846 (hS : FinrankSumStruct18) (P : Place k F) :
    ∃ Q : Place k E, Q.IsPolynomialRingsLePred F = P ∧ 0 < Q.matrix_linear_ne_zero_lem_412 F := by
  obtain ⟨S, hmem, hsum⟩ := hS k F E P
  have coeff_ne_zero_of_val_lem : ∑ Q ∈ S, Q.matrix_linear_ne_zero_lem_412 F ≠ 0 := by
    rw [hsum]
    exact Module.finrank_pos.ne'
  obtain ⟨Q, hQ, h_ne_zero_hyp_604⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  exact ⟨Q, (hmem Q).mpr hQ, Nat.pos_of_ne_zero h_ne_zero_hyp_604⟩

private theorem core_arithmetic_iff_lem_952 (hR : ArtinGaloisStruct600) (hS : FinrankSumStruct18) (hI : ArtinGaloisStruct230) (D : SchemesCurvesNs8 k F)
    (D' : SchemesCurvesNs8 k E) (hD : ∀ Q : Place k E, D' Q = (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * D (Q.IsPolynomialRingsLePred F)) (f : F) :
    algebraMap F E f ∈ matrixDef_200 k D' ↔ f ∈ matrixDef_200 k D := by
  rw [hI k E, hI k F]
  by_cases hf : f = 0
  · subst hf
    simp [Place.suppSumProdDef]
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).mpr hf
  simp only [Place.suppSumProdDef, hf, hf', false_or, hD]
  constructor
  · intro h P
    obtain ⟨Q, rfl, hpos⟩ := core_arithmetic_lt_lem_846 (E := E) hS P
    have h1 := h Q
    rw [hR k F E Q f hf] at h1
    have h_lt_hyp_1972 : (0 : ℤ) < Q.matrix_linear_ne_zero_lem_412 F := by exact_mod_cast hpos
    nlinarith
  · intro h Q
    rw [hR k F E Q f hf]
    have h1 := h (Q.IsPolynomialRingsLePred F)
    have hnn : (0 : ℤ) ≤ Q.matrix_linear_ne_zero_lem_412 F := by positivity
    nlinarith

end

theorem core_arithmetic_eq_lem_8422 : IsArtinGaloisEqPred620 := by
  intro hR hS hI _ _ _ _ _ k F E _ _ _ _ _ _ _ _ _ _ D D' hD f
  exact core_arithmetic_iff_lem_952 hR hS hI D D' hD f

end Arithmetic2.CoreArithmeticNs3662
