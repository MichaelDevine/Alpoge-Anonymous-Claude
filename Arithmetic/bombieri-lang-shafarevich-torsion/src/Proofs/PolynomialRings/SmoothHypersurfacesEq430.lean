import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.PolynomialRings.PolynomialRingsNs736DerivEqZero
set_option autoImplicit false

open MvPolynomial

namespace SmoothHypersurfaces

theorem val_eq_lem_430 : IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffLePred22 := by
  intro artin_galois_le_lem_2234 n d L _ O F hF
  refine ⟨?_, fun a b m h x u v => (h x u v).imp fun j l => ((map_mul _ _ _).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 m))).trans l,
    fun g a d3 m c lo lo' => PolynomialRingsNs736.both O d3 hF ((artin_galois_le_lem_2234 n L F).2.2.1 _ d hF) c g.inv_mul g.mul_inv m (fun x u v => (lo x u v).imp fun j l => ?_) fun x u v => (lo' x u v).imp fun j l => ?_⟩
  · rintro ⟨F₀, rfl, matrix_linear_le_lem_2338⟩ x u ⟨i, v⟩
    refine by_contra fun c => ?_
    have e := PolynomialRingsNs736.deriv_eq_zero_of_mvpoly_poly_lem O hF (fun i => ⟨x i, u i⟩) (fun j => not_le.1 fun l => c ⟨j, l⟩) i
    exact ((O.valuation_lt_one_iff ⟨x i, u i⟩).1 ((IsLocalRing.residue_eq_zero_iff _).1 (congrFun (matrix_linear_le_lem_2338 _ _ _ e.1 e.2) i))).ne v
  · rwa [← (artin_galois_le_lem_2234 n L _).2.2.2.2.2.2.2.1, (artin_galois_le_lem_2234 n L F).2.1, g.mul_inv, (artin_galois_le_lem_2234 n L F).1]
  · rwa [← (artin_galois_le_lem_2234 n L F).2.2.2.2.2.2.2.1]

end SmoothHypersurfaces
