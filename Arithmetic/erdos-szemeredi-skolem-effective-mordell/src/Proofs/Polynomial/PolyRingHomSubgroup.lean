import Proofs.General.AuxModule55
import Proofs.Matrix.MatrixComplex10
import Proofs.Computability.PrimeComputableFinset
import Proofs.Galois.GaloisAlgHomPrime
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace aux_sym_2554.W.aux_sym_7915

open AuxNs1944 AuxNs372 Filter
variable {K : AuxStruct297} {M X : Type} [AddCommGroup M] {F : Set aux_sym_4014} {U V : Subgroup (AuxNs181 K)} {S : Finset aux_sym_4014}
  {g g' h h' : AuxNs181 K}

theorem aux_lem_21316 (z : aux_sym_4014) : (Set.range fun g : AuxNs181 K => g.1 z).Finite := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly ℚ z).rootSet_finite aux_sym_4014).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz)]
  have := Polynomial.aeval_algHom_apply (g.1 : aux_sym_4014 →+* aux_sym_4014).toRatAlgHom z (minpoly ℚ z)
  rw [minpoly.aeval, map_zero] at this
  exact this

end aux_sym_2554.W.aux_sym_7915
