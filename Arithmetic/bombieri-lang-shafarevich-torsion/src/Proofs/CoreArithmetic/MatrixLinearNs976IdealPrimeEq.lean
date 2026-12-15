import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.MatrixLinearNs976DetNormLe

set_option autoImplicit false
namespace UniformPoints2.MatrixLinearNs976

theorem ideal_prime_eq_lem_30 : UniformPoints2.IsMvpolyPolyIdealIffPred24 := fun _ _ _ _ _ _ _ _ => ⟨fun _ => complex_analytic_eq_zero_of_mvpoly_poly_lem_12, fun _ i => ⟨fun _ h p => le_antisymm
  (fun _ a => Ideal.mem_span_singleton.2 (gen i p h a)) ((Ideal.span_singleton_le_iff_mem _).2 h),
    fun n => ((RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot n).imp fun _ q => ⟨q.1, q.2.irreducible⟩⟩⟩

end UniformPoints2.MatrixLinearNs976
