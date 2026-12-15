module
public import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422

open MvPolynomial

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_144 {K : Type} [Field K] {g : MvPolynomial (Fin 0) K}
    (hg : g.IsHomogeneous 1) : g = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have h := hg.totalDegree coeff_ne_zero_of_val_lem
  rw [eq_C_of_isEmpty g, totalDegree_C] at h
  exact absurd h (by decide)

theorem ideal_eq_lem_388 : IsPolynomialRingsEqPred458 := by
  intro m ι K _ _ _ f _ _ g hg
  rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_144 hg]
  exact Ideal.zero_mem _

end Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422
