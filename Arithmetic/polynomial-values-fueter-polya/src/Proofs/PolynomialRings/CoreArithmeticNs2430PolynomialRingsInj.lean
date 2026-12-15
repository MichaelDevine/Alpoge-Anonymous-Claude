module
public import Proofs.PolynomialRings.CoreArithmeticNs2430CombinatoricsGraphNs722

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

namespace PolynomialRingsNs1626

theorem polynomial_rings_prop_of_inj_lem_8 {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (hu : ∀ r, IsUnit (f r) → IsUnit r) (p : R[X]) (h : IsUnit (p.map f)) :
    IsUnit p := by
  obtain ⟨s, hs, hps⟩ := Polynomial.isUnit_iff.mp h
  have IsPolyCoeffNatDegLePred6 : p.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hf p, ← hps, natDegree_C]
  rw [eq_C_of_natDegree_eq_zero IsPolyCoeffNatDegLePred6, isUnit_C]
  apply hu
  have hcoeff := congrArg (coeff · 0) hps
  simp only [coeff_C_zero, coeff_map] at hcoeff
  rwa [← hcoeff]

theorem polynomial_rings_eq_lem_2126 (r : ℚ) (h : IsUnit (algebraMap ℚ ℂ r)) : IsUnit r :=
  isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at h

theorem polynomial_rings_prop_lem_1088 : IsLocalHom (mapRingHom (mapRingHom (algebraMap ℚ ℂ))) where
  map_nonunit p h := polynomial_rings_prop_of_inj_lem_8 _ (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
    (polynomial_rings_prop_of_inj_lem_8 _ (algebraMap ℚ ℂ).injective polynomial_rings_eq_lem_2126) p h

end PolynomialRingsNs1626

theorem polynomial_rings_eq_lem_5430 : PolynomialRingsNs1626 := fun G hG => by
  have := PolynomialRingsNs1626.polynomial_rings_prop_lem_1088
  exact Irreducible.of_map (f := mapRingHom (mapRingHom (algebraMap ℚ ℂ))) hG

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
