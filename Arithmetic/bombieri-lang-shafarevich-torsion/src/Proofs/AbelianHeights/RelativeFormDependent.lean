import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightEq
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEqPart4
import Proofs.PolynomialRings.CoreArithmeticNs2522DiffEq102

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace AbelianHeightsNs316

open MvPolynomial

theorem dependent [Algebra AlgebraicNumbers ℂ] {G M : ℕ} {L : AlgClosureLoc10} [NumberField L] (z : WittSubspaceNs800 G M L) (hz : z.i = ArtinGaloisStruct12 L)
    (M₀ : M ≠ 0) (hM : 4 * (wittSubspaceDef_174 G 4).factorial ∣ M) : WittSubspaceStruct6 (matrixDef_636 z.Ω) G := by
  intro e
  set d := wittSubspaceDef_174 G 4
  have hN : Even 4 := by decide
  obtain ⟨Q, CoreArithmeticNs3418, hQ, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs122.sum_exists_lem_64 z.absDef_314 hN four_ne_zero e
  obtain ⟨ρ, rfl⟩ := MatrixLinearNs122.sum_prod_eq_of_mvpoly_poly_lem_2 d Q hQ
  obtain ⟨y, hy⟩ : ∃ y, eval y (∑ m, C (ρ m) * ∏ j, X (m j) : MvPolynomial _ ℂ) ≠ 0 := by
    by_contra! h
    exact CoreArithmeticNs3418 (MvPolynomial.funext fun y => by simpa using h y)
  choose x hx hh using abelian_heights_eq_lem_2260 G 4 M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  have value : ∀ (w : (Fin d → Option (Option (Fin G))) → ℂ) l,
      ∑ m, w m * ∏ j, core_arithmetic_nonempty_lem 4 z.Ω (core_arithmetic_eq_lem_118 M l) (e (m j)) = 0 ↔
        ∑ m, w m * z.i (∏ j, x l (e (m j))) = 0 := fun w l => by
    obtain ⟨c, c0, hc⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * z.i _), Finset.mul_sum, hc]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  obtain ⟨v, v1, v2, -, -⟩ := MatrixLinearNs122.log_height_finrank_exists_of_sum_lem z.i (fun l (m : Fin d → _) => ∏ j, x l (e (m j)))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (MatrixLinearNs122.log_height_sum_prod_le_lem_6 fun _ => x l ∘ e).trans (by
      simpa using mul_le_mul_of_nonneg_left ((logHeight_comp_le _ _).trans (hh l)) d.cast_nonneg))
    (fun m => ∏ j, y (m j)) ρ (fun l => (value ρ l).1 (by simpa using core_arithmetic_eq_lem_15176 (core_arithmetic_eq_lem_118 M l))) (by simpa using hy)
  refine ⟨∑ m, C (algebraMap L AlgebraicNumbers (v m)) * ∏ j, X (m j), d, fun hP => v2 ?_, ?_, fun b => ?_⟩
  · have := congrArg (aeval y) hP
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, map_zero] at this
    simpa [hz, ArtinGaloisStruct12] using this
  · exact IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X AlgebraicNumbers (m j)) _
  · have := MatrixLinearNs122.sum_prod_eq_zero_lem_2 witt_subspace_exists_lem_28 z.absDef_314 hN M₀ hM e (fun m => z.i (v m))
      (fun l => (value _ l).2 (by simpa using congrArg z.i (v1 l))) ((4 : ℝ) • b)
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, Function.comp_apply]
    simpa [hz, ArtinGaloisStruct12, matrixDef_636, matrixDef_834] using this

end AbelianHeightsNs316

theorem abelian_heights_eq_lem_676 : IsAbelianHeightsExistsPred58 := by
  intro _ G M L _ z hz M₀ hM
  refine ⟨?_, AbelianHeightsNs316.dependent z hz M₀ hM⟩
  exact MatrixLinearNs122.mvpoly_poly_eq_zero_lem_158 (p := core_arithmetic_nonempty_lem 4 z.Ω) (matrixDef_10 4 z.Ω) (MatrixLinearNs122.abelian_heights_eq_lem_124 z.absDef_314 (by decide) id)
    (fun n Q => witt_subspace_ne_zero_lem_184 G 4 n z.Ω Q z.absDef_314)
    fun a => Function.ne_iff.1 (polynomial_rings_eq_lem_924 four_ne_zero (by decide) z.Ω z.absDef_314 a)

end CoreArithmeticNs2522.RelativeForm
