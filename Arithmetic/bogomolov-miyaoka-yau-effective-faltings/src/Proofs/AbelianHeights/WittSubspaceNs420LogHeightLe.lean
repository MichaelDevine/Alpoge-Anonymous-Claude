import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.AbelianHeights.Bounded2ProdEq206

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.WittSubspaceNs420

open NumberField Height Module AbcStatement

variable {ι F : Type} [Field F] [NumberField F]

theorem log_height_le_lem_144 [Finite ι] (y : ι → F) (a b : ι) : logHeight₁ (y a / y b) ≤ logHeight y := by
  rw [logHeight₁_div_eq_logHeight]
  have h := logHeight_comp_le ![a, b] y
  have e : y ∘ ![a, b] = ![y a, y b] := by
    funext i
    fin_cases i <;> simp
  rwa [e] at h

theorem log_height_sum_le_lem_36 [Fintype ι] (t : ι → F) : logHeight t ≤ ∑ a, logHeight₁ (t a) := by
  have h := Arithmetic2.V.Bounded2.log_height_sum_le_lem_16 (t ∘ (Fintype.equivFin ι).symm)
  rw [logHeight_comp_equiv] at h
  exact h.trans_eq (Equiv.sum_comp (Fintype.equivFin ι).symm fun a => logHeight₁ (t a))

theorem log_height_finrank_eq_lem_40 (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hd.ne').symm

end Arithmetic2.MatrixLinearNs136.WittSubspaceNs420
