module
public import Proofs.CoreArithmetic.MatrixLinearNs8CoreArithmeticStruct524

public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

private theorem supp_coeff_exists_lem_4 {ι B κ : Type*} [LinearOrder ι]
    [CommRing B] {c : Finset ι → κ → matrixLinearDef_856 ι B} {J : Finset ι} {l : κ} {a : ι → ℤ}
    (ha : a ∈ (IsCardSumLtPred c J l).coeff.support) :
    ∃ j ∈ J, a ∈ (c (J.erase j) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha
  simp only [IsCardSumLtPred, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at ha
  obtain ⟨j, hj, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨j, hj, Finsupp.mem_support_iff.2 fun h => coeff_ne_zero_of_val_lem (by simp [h])⟩

theorem combinatorics_graph_eq_lem_5138 : CoreArithmeticStruct524 := by
  intro ι B κ _ _ _ n μ c
  refine ⟨fun hc => ⟨fun J matrix_eq_zero_lem_168 => ?_, fun J l a ha i hi => ?_⟩, fun hc J l a ha => ?_⟩
  · unfold IsCardSumLtPred at matrix_eq_zero_lem_168
    obtain ⟨j, hj, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero matrix_eq_zero_lem_168
    rw [← Finset.card_erase_add_one hj, hc.card_eq _ fun h => coeff_ne_zero_of_val_lem (by simp [h])]
  · obtain ⟨j, -, ha⟩ := supp_coeff_exists_lem_4 ha
    exact hc.convex_measure_prop_lem_1182 _ l a ha i fun hi' => hi (Finset.mem_of_mem_erase hi')
  · obtain ⟨j, -, ha⟩ := supp_coeff_exists_lem_4 ha
    exact hc _ l a ha

end Arithmetic2.AbelianHeights.MatrixLinearNs8
