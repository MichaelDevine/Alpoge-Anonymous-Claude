import Proofs.CoreArithmetic.JMatrixLinearNs1014
import Proofs.CoreArithmetic.XCoreArithmeticNs1856
import Proofs.MatrixLinear.CoreArithmeticNs1206MatrixLinearExists

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura Matrix PureShimura.L PureShimura.LT PureShimura.LT.A
variable {F : Sc}
theorem artin_galois_eq_lem_10212 (g : PolynomialRingsNs712 F) (sl : MatrixLinearNs1292.IsValExistsPred30 F) (mvpoly_poly_le_of_submodule_lem : MatrixLinearNs1292.IsMatrixLinearExistsPred224 F) : X.IsCoreArithmeticEqPred1204 (IsCombinatoricsGraphLePred60 F) := fun D R s polynomial_rings_eq_lem_2330 ⟨_, _, _, _, _, _, _, _, dt⟩ => by
  obtain ⟨E, sd, -, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, -, sp⟩ := (sl D _ (core_arithmetic_le_lem_846 g s 97) polynomial_rings_eq_lem_2330).2.2.1
  obtain ⟨⟨sumDef_200, sum_eq_lem_636⟩, abs_lt_lem_418, -⟩ := dt.cut.matrix_linear_eq_lem_14106
  have : Nonempty (Fin D.n) := not_isEmpty_iff.1 fun _ => sumDef_200 (Subsingleton.elim _ _)
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (sum_eq_lem_636 _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := matrix_linear_mem_of_submodule_lem_112.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (matrix_linear_eq_lem_12662 y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [matrix_linear_iff_lem_1120.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (matrix_eq_lem_1910 x y))).resolve_left u
  replace sp := sp j
  obtain ⟨matrixLinearDef_580, IsMatrixSumEqPred2, r2, -⟩ := ty j
  dsimp only at sp
  generalize P j = P at sp matrixLinearDef_580
  generalize U j = U at hU P sp matrixLinearDef_580
  subst hU
  obtain ⟨y, t, m, ρ, ψ, a, z, e, d, -⟩ := mvpoly_poly_le_of_submodule_lem D _ ⟨sumDef_200, sum_eq_lem_636⟩ abs_lt_lem_418 ⟨sd, _, mem_connectedComponentIn D.mem, E, _, _, P, cm, matrixLinearDef_580, IsMatrixSumEqPred2, r2, sp⟩
  exact core_arithmetic_eq_lem_9398 F R ▸ ⟨y, t, m, ρ, ψ, a, z, e, d⟩
end PureShimuraBounds.J
