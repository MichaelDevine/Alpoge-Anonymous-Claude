module
public import Proofs.PolynomialRings.CoreArithmeticNs2430MvpolyPolyNat

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

namespace PolynomialRingsNs766

theorem mvpoly_poly_eq_lem_2454 {S : Type} [CommRing S] [Algebra ℚ S] (s t : S) :
    (MvPolynomial.aeval ![s, t]).toRingHom.comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
      eval₂RingHom (algebraMap ℚ S) s := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end PolynomialRingsNs766

theorem polynomial_rings_eq_lem_3262 : PolynomialRingsNs766 := by
  intro S _ _ G s t
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval ![s, t]).toRingHom (MvPolynomial.X 1)
  rw [PolynomialRingsNs766.mvpoly_poly_eq_lem_2454] at h
  simpa [zmodDef_404] using h

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
