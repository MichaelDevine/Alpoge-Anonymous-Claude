import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118
import Proofs.ArtinGalois.ArtinGaloisNs852Fin
set_option autoImplicit false

namespace UniformBounds.ArtinGaloisNs852
theorem map : UniformBounds.IsMatrixLinearEqPred244 := by
  intro sub artin_galois_eq_lem_1526 core_arithmetic_eq_lem_21334 k K W _ _ _ _ _ _ _ f g
  have := core_arithmetic_eq_lem_21334 k W inferInstance g
  refine fin ((artin_galois_eq_lem_1526 k K f).subset ?_)
  rintro _ ⟨φ, rfl⟩
  exact sub k k φ.fieldRange W φ.equivFieldRange.toAlgHom g (artin_galois_prop_of_abs_lem φ.equivFieldRange g.1) (mvpoly_poly_exists_of_ideal_prime_lem φ.equivFieldRange)
end UniformBounds.ArtinGaloisNs852
