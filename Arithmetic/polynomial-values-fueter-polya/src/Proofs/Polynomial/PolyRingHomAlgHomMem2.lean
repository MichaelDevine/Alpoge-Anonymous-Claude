module
public import Proofs.Weierstrass.WeierstrassRingHomComplex

@[expose] public section

namespace AuxNs3019

variable {F : Type} [Field F] [CharZero F]

theorem alg_hom_mem_lem_60 {x : AlgebraicClosure F}
    (hx : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g x = x) :
    x ∈ (algebraMap F (AlgebraicClosure F)).range :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx

theorem poly_alg_hom_eq_of_ring_hom_lem {p : Polynomial (AlgebraicClosure F)}
    (hp : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      p.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = p) :
    ∃ q : Polynomial F, q.map (algebraMap F (AlgebraicClosure F)) = p := by
  refine (Polynomial.lifts_iff_set_range p).mp ((Polynomial.lifts_iff_coeff_lifts p).mpr fun n ↦ ?_)
  refine alg_hom_mem_lem_60 fun g ↦ ?_
  simpa using congrArg (Polynomial.coeff · n) (hp g)

end AuxNs3019
