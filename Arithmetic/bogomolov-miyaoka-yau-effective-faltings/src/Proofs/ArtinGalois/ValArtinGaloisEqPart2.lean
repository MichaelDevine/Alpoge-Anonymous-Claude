import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal Classical

theorem artin_galois_eq_lem_10432 : IsArtinGaloisEqPred1634 := by
  intro hRS h_mem_hyp_3206 hH h_step_hyp_34740 hP k K _ _ _ _ X s b hb β η hη
  obtain ⟨p, hp, -⟩ := hP k β s b hb.inj
  have hsum : ∑ i, matrixLinearDef_666 X (b i) η = 0 := (hRS k K X s b hb η hη).1
  have core_arithmetic_eq_lem_4152 : 0 ≤ mkPlacedTensor (matrix_linear_le_lem_4 β) X b 2 η :=
    (hH k K X s b hb (matrix_linear_le_lem_4 β) (fun a => (β a).2) (by simp [matrix_linear_le_lem_4]) (fun a a' => by simp [matrix_linear_le_lem_4]) 2 η hη 1).2.1
  refine ⟨fun π => if π.2 = p π.1 then
    (b π.1 - b π.2) * (∑ l with β (b l - b π.1) < β (b π.1 - b π.2), matrixLinearDef_666 X (b l) η) else 0, ?_, ?_⟩
  · intro π
    dsimp only
    split_ifs with h
    · by_cases coeff_ne_zero_of_val_lem : π.1 = π.2
      · simpa [coeff_ne_zero_of_val_lem] using core_arithmetic_eq_lem_4152
      have hpos : (0 : ℝ) < β (b π.1 - b π.2) := by
        have : b π.1 - b π.2 ≠ 0 := sub_ne_zero.2 (fun e => coeff_ne_zero_of_val_lem (hb.inj e))
        exact_mod_cast (Valuation.pos_iff β).2 this
      have hd := (h_step_hyp_34740 k K X s b hb β η hη (b π.1) _ hpos).1
      have hle : subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η (b π.1) (β (b π.1 - b π.2)) ≤ mkPlacedTensor (matrix_linear_le_lem_4 β) X b 2 η :=
        le_ciSup (f := fun π : Fin s × Fin s => subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η (b π.1) (matrix_linear_le_lem_4 β (b π.1 - b π.2)))
          (Set.finite_range _).bddAbove π
      simp only [NNReal.coe_lt_coe] at hd
      rw [map_mul, NNReal.coe_mul, mul_comm]
      exact hd.trans hle
    · simpa using core_arithmetic_eq_lem_4152
  · intro u
    rw [(h_mem_hyp_3206 k K X s b hb η hη).2.2.2 u, hp u _ hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : b i - b (p i) = 0
    · have : i = p i := hb.inj (sub_eq_zero.1 hi)
      rw [← this]
      simp
    · simp only [convex_measure_le_lem_54]
      rw [← mul_assoc, div_mul_cancel₀ _ hi]

end Arithmetic2.Parshin.Val
