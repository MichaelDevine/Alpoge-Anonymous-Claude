import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.PolynomialRings.ConvexMeasureNs2192MatrixLinear2132
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial IntermediateField ProjectiveVarieties.B.ConvexMeasureNs2192 in
theorem artin_galois_eq_lem_5028 : CoreArithmeticStruct100 → MatrixLinearNs1894 := by
  intro _ N n K _ χ 𝓘 h
  classical
  let Ω := AlgebraicClosure K
  let Q := fun (P : Ideal (MvPolynomial (Fin (n + 1)) Ω)) (I : Ideal (CombinatoricsGraphNs8 N K)) => I ∈ 𝓘 ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCase.IsFunctionField (I.map (MvPolynomial.map (algebraMap K Ω))) x ∧ adjoin Ω (Set.range t) = ⊤ ∧ RingHom.ker (aeval t : _ →ₐ[Ω] R) = P
  have F := (Ideal.span {MvPolynomial.map (algebraMap K Ω) χ}).finite_minimalPrimes_of_isNoetherianRing.image fun P => Classical.epsilon (Q P)
  refine ⟨F.toFinset, fun I m => ?_⟩
  obtain ⟨c0, R, _, _, x, t, f, r, g, z⟩ := h I m
  obtain ⟨m₁, R₁, _, _, x₁, t₁, f₁, g₁, k₁⟩ := Classical.epsilon_spec (p := Q _) ⟨I, m, R, _, _, _, _, f, g, rfl⟩
  obtain ⟨η, w⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 t₁ _ g₁ g k₁
  exact ⟨_, F.mem_toFinset.2 ⟨_, mvpoly_poly_deriv_eq_zero_lem t g r ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K Ω).injective)).2 c0) z, rfl⟩, m₁, R, _, _, _, _, f, ProjectiveVarieties.B.ConvexMeasureNs2192.polynomial_rings_eq_lem_5700 f₁ η w⟩
end ProjectiveVarieties.D
