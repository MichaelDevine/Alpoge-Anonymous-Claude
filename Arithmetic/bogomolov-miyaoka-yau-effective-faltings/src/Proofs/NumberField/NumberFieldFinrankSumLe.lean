import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.Finset.FinsetSumProdEq

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs2523

open NumberField Height Module aux_sym_4157

variable {ι F : Type} [Field F] [NumberField F]

theorem aux_le_lem_9068 [Finite ι] (y : ι → F) (a b : ι) : logHeight₁ (y a / y b) ≤ logHeight y := by
  rw [logHeight₁_div_eq_logHeight]
  have h := logHeight_comp_le ![a, b] y
  have e : y ∘ ![a, b] = ![y a, y b] := by
    funext i
    fin_cases i <;> simp
  rwa [e] at h

theorem sum_le_lem_437 [Fintype ι] (t : ι → F) : logHeight t ≤ ∑ a, logHeight₁ (t a) := by
  have h := aux_sym_5167.V.aux_sym_388.sum_le_lem_110 (t ∘ (Fintype.equivFin ι).symm)
  rw [logHeight_comp_equiv] at h
  exact h.trans_eq (Equiv.sum_comp (Fintype.equivFin ι).symm fun a => logHeight₁ (t a))

theorem finrank_eq_lem_51 (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hd.ne').symm

end aux_sym_5167.AuxNs436.AuxNs2523
