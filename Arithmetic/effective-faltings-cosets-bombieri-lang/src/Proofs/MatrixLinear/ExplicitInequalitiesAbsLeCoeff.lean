module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceNs52

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

namespace MatrixLinearNs1350

theorem abs_le_of_coeff_lem_6 (f g : ℤ[X]) (m n B : ℕ) (hf : ∀ i, |f.coeff i| ≤ (B : ℤ))
    (hg : ∀ i, |g.coeff i| ≤ (B : ℤ)) (i j : Fin (m + n)) : |f.sylvester g m n i j| ≤ (B : ℤ) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

end MatrixLinearNs1350

theorem matrix_linear_eq_lem_4096 : MatrixLinearNs1350 := by
  intro f g m n B _ _ hf hg
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (MatrixLinearNs1350.abs_le_of_coeff_lem_6 f g m n B hf hg)
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  rw [Polynomial.resultant]
  push_cast
  simpa using h

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
