import Proofs.ArtinGalois.DArtinGaloisIff

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.D

attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518

theorem polynomial_rings_lt_lem_242 : CoreArithmeticStruct316 → IsMatrixLinearExistsPred146 → IsMvpolyPolyEqPred72 → ∀ a b, 0 < a → 0 < b → IsMvpolyPolyCoeffExistsPred2 a b := by
  intro o fib submoduleDef_184 a b ha hb s N n d t E _ _ x ψ top polynomial_rings_eq_lem_2166 tac_step_4
  obtain ⟨𝒯, fin, hT⟩ := ArtinGaloisNs1838.artin_galois_iff_of_mvpoly_poly_lem_72 x ψ
  obtain ⟨p, m, τ, π, g, polynomial_rings_eq_lem_3548, h_eq_hyp_8246, ga, fr⟩ := fib s N n d a b E (sumDef_518 x) 𝒯 ha hb polynomial_rings_eq_lem_2166 fin
    fun T q O matrix_linear_eventually_lem_124 l => ⟨_, 1, tac_step_4 O ((hT O matrix_linear_eventually_lem_124).1 ⟨T, q, l⟩), (o.matrixSumMatrixDef_20 _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, submoduleDef_184 E _ t p m x ψ τ π top polynomial_rings_eq_lem_3548 h_eq_hyp_8246 fun O matrix_linear_eventually_lem_124 => by simpa only [hT O matrix_linear_eventually_lem_124, CoreArithmeticNs3170] using fr O matrix_linear_eventually_lem_124,
    fun α => ArtinGaloisNs1838.artin_galois_prop_lem_26 _ _ _ _ (ga α)⟩

end ProjectiveVarieties.D
