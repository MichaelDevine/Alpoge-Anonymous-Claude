module
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236

@[expose] public section

namespace Corollaries

variable {F : Type} [Field F] [CharZero F]

theorem core_arithmetic_mem_lem_1140 {x : AlgebraicClosure F}
    (hx : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g x = x) :
    x ∈ (algebraMap F (AlgebraicClosure F)).range :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx

theorem poly_eq_lem_188 {p : Polynomial (AlgebraicClosure F)}
    (hp : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      p.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = p) :
    ∃ q : Polynomial F, q.map (algebraMap F (AlgebraicClosure F)) = p := by
  refine (Polynomial.lifts_iff_set_range p).mp ((Polynomial.lifts_iff_coeff_lifts p).mpr fun n ↦ ?_)
  refine core_arithmetic_mem_lem_1140 fun g ↦ ?_
  simpa using congrArg (Polynomial.coeff · n) (hp g)

end Corollaries
