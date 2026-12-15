import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.MatrixLinear.ArtinGaloisNs46MatrixLinear1292
set_option autoImplicit false
namespace ProjectiveVarieties.B

theorem artin_galois_eq_lem_2426 : PolynomialRingsStruct298 → Spec := fun o E Ω R R' _ _ _ _ _ _ _ _ _ j fg li => by
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[E] R' := ⟨j, li.1⟩
  have g : UniformBounds.CoreArithmeticNs184 E R := fun a h => IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one E a
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible h.isIntegral)))
  exact ArtinGaloisNs46.ideal_exists_of_prime_lem j' ((o.sum_iff_lem_44.1 E Ω R' R j' fg g li.2).2.1 _ _ (Module.Basis.ofVectorSpace E R).linearIndependent) li.2.1 fg

end ProjectiveVarieties.B
