import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyLaurentNs7

open aux_sym_5167.aux_sym_7962.AuxNs1513

variable {R : Type} [CommRing R] [IsDomain R]

theorem eq_zero_of_aeval_lem (hK : auxDef_277) {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩}
    (hP : laurentCoeffFinsuppDef δ G X) {n : ℕ} {H : AuxNs781 R} (hH : H.IsHomogeneous n) (aux_sym_8921 : degreeOf 2 H < δ)
    (h0 : aeval X H = 0) : H = 0 := by
  obtain ⟨Q, rfl⟩ := hK δ R G X hP n H hH h0
  by_contra aux_sym_8036
  rw [degreeOf_mul_eq (left_ne_zero_of_mul aux_sym_8036) (right_ne_zero_of_mul aux_sym_8036)] at aux_sym_8921
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, hP.2.2.1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  omega

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyLaurentNs7
