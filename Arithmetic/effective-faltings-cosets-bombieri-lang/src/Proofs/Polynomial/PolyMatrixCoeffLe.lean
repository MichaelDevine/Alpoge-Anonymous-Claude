module
public import Proofs.Polynomial.PolyFinsetCard9

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

namespace AuxNs3375

theorem le_of_poly_coeff_lem_20 (f g : ℤ[X]) (m n B : ℕ) (hf : ∀ i, |f.coeff i| ≤ (B : ℤ))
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

end AuxNs3375

theorem aux_lem_9680 : AuxNs3375 := by
  intro f g m n B _ _ hf hg
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (AuxNs3375.le_of_poly_coeff_lem_20 f g m n B hf hg)
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  rw [Polynomial.resultant]
  push_cast
  simpa using h

end aux_sym_5167.AuxNs6011.AuxNs3439
