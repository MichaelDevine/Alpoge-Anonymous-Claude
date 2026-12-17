module
public import Proofs.MvPolynomial.MvpolyPolyIdeal41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

namespace AuxNs2416

theorem mvpoly_ring_hom_lem_21 {S : Type} [CommRing S] [Algebra ℚ S] (s t : S) :
    (MvPolynomial.aeval ![s, t]).toRingHom.comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
      eval₂RingHom (algebraMap ℚ S) s := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end AuxNs2416

theorem aux_sym_5064 : AuxNs2416 := by
  intro S _ _ G s t
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval ![s, t]).toRingHom (MvPolynomial.X 1)
  rw [AuxNs2416.mvpoly_ring_hom_lem_21] at h
  simpa [auxDef_14113] using h

end aux_sym_5167.AuxNs6785.AuxStruct209
