module
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_3930 : IsAbelianHeightsEqPred776 := by
  intro coeff_ne_zero_of_val_lem g M hM τ hτ L _ i F _ _ ρ hρ O
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ
    (fun c => O.valuation (IsDiffMatrixMatrixEventuallyPred hM ρ c)) ⟨IsMatrixLinearLtPred38 hM, Finset.mem_univ _⟩
  refine ⟨b, fun c => ?_⟩
  have h0 : IsDiffMatrixMatrixEventuallyPred hM ρ b ≠ 0 := coeff_ne_zero_of_val_lem g M hM τ hτ L i F ρ hρ b
  have hpos : 0 < O.valuation (IsDiffMatrixMatrixEventuallyPred hM ρ b) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0)
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb c (Finset.mem_univ c)

end Arithmetic2.AbelianHeights
