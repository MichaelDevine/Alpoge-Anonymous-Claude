import Proofs.MatrixLinear.MatrixLinearNs2538MultiplicativeSpectrumPoint

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs2538
open PureShimura PureShimura.L PureShimura.N.CoreArithmeticNs3758 Matrix K
open MatrixLinearNs2372 (matrixMatrixDef_80)
variable {D : PolynomialRingsNs280} {R : ℕ} (s : ArtinGaloisNs818 D R) {w : IsPolynomialRingsEqPred490 D.n ℝ} {G : CoreArithmeticNs1920 D.n ℤ}
include s
open CombinatoricsGraphNs1064.G in
theorem deriv_sum_eq_lem_42 (t : MatrixLinearNs1262 D w) (g : IsMultiplicativeSpectrumPoint R G (N.A.ev w 2)) : ∃ π : Fin 5 → CoreArithmeticNs1920 D.n ℚ, (∀ i, MatrixLinearNs1734 (A 60 R) (π i)) ∧
    (∀ u, matrix_linear_prop_of_prime_lem_26 u ∈ N.A.ev w 2 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.MatrixLinearNs62 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  obtain ⟨x, -, t, -⟩ := t
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 s.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
  have : ∀ i j, CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) (G i j).natAbs 0 := fun i j => .exp_abs_eq_lem (g.1 i j)
  have W : ∀ u, u ∈ ConvexMeasureNs1494 D.L ((2 : ℝ)⁻¹ • w) 1 ↔ u ∈ N.A.ev w 2 := fun u => by
    rw [coeff_iff_lem_68, N.A.submodule_matrix_mem_lem_30, matrix_linear_eq_zero_lem_1314, smul_mulVec, one_smul, inv_smul_eq_iff₀ two_ne_zero]; rfl
  generalize (2 : ℝ)⁻¹ • w = h at t W
  obtain ⟨u, hu⟩ : ∃ u : Fin D.n → IsPolynomialRingsEqPred490 D.n ℚ, u = fun j i => (G i j : ℚ) := ⟨_, rfl⟩
  have : K.LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 s.1) u 9 := ⟨hu ▸ K.core_arithmetic_le_lem (coreArithmeticDef_2880 s.1) 9⟩
  have u1 : ∀ v, matrixMatrixDef_80 G *ᵥ v = ∑ j, v j • matrix_linear_prop_of_prime_lem_26 (u j) := fun v => funext fun i => by
    simp [hu, matrixMatrixDef_80, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct, mul_comm]
  have core_arithmetic_eq_lem_20322 : ∀ j, matrix_linear_prop_of_prime_lem_26 (u j) ∈ ConvexMeasureNs1494 D.L h 1 := fun j => (W _).2 ((g.2 _).2 ⟨Pi.single j 1, by simp [u1, Pi.single_apply]⟩)
  have k : ∀ z : Fin D.n × Fin D.n → ℚ, (∀ p : Fin D.n × Fin D.n, (fun q : Fin D.n × Fin D.n => (ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) ⬝ᵥ z +
      u p.1 p.2 = 0) ↔ ∀ j, ad D.L ℚ (u j) *ᵥ ∑ i, ad D.L ℚ (u i) *ᵥ (fun l => z (i, l)) = -u j := fun z => by
    simp only [funext_iff, Prod.forall, mulVec_sum, mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.neg_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨p, hp, m, -, -, e1⟩ := t.core_arithmetic_le_lem_14
  obtain ⟨v, rfl⟩ := (g.2 p).1 ((W p).1 hp)
  have m1 : ∀ p q : Fin D.n × Fin D.n, PolynomialRingsNs410 (A 28 R) ((ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) := fun p q => polynomial_rings_exists_lem_10 (coreArithmeticDef_2880 s.1) 28
  have log_sum_prod_exists_lem : ∀ p : Fin D.n × Fin D.n, PolynomialRingsNs410 (A 28 R) (u p.1 p.2) := fun p => polynomial_rings_exists_lem_10 (coreArithmeticDef_2880 s.1) 28
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := IsSubmoduleMatrixMatrixIffPred (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 28) s.1) (absDef (coreArithmeticDef_2880 s.1) _ 28) m1 log_sum_prod_exists_lem (z := fun q => φ (2 * v q.1 * m q.2)) ((k _).2 fun j => by
      have a : φ ∘ h = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => φ (2 * v i * m l) := by
        rw [e1, u1, sum_mem_lem_2116, sum_mulVec, Finset.smul_sum]
        refine (map_sum (φ.compLeft _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_smul, ← mulVec_smul, matrix_eq_lem_2154]
        exact matrix_iff_lem_134 φ _ _
      rw [← a, matrix_eq_lem_1910, ← submodule_mem_lem_92, coeff_iff_lem_68.1 (core_arithmetic_eq_lem_20322 j), one_smul]
      exact congrArg _ (funext fun i => LinearMap.congr_fun e _))
  rw [k] at matrix_linear_mem_lem_1776
  have : K.LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 s.1) z 29 := ⟨fun q => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (matrix_linear_ne_zero_lem_38 q.1) ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => z (i, l) := ⟨_, rfl⟩
  have : K.LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 s.1) X 39 := ⟨hX ▸ K.core_arithmetic_le_lem (coreArithmeticDef_2880 s.1) 39⟩
  obtain ⟨π, a, b, c⟩ := sum_lt_lem_40 t (X := X) (by
    rw [hX, show matrix_linear_prop_of_prime_lem_26 _ = _ from map_sum ((Algebra.linearMap ℚ ℝ).compLeft _) _ _]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, core_arithmetic_eq_lem_20322 i, _, (matrix_linear_eq_lem_6016 _ _).symm⟩) fun y m => by
      obtain ⟨v, rfl⟩ := (g.2 y).1 ((W y).1 m)
      rw [u1, mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, matrix_linear_eq_lem_6016, matrix_eq_lem_1910, hX, matrix_linear_mem_lem_1776, neg_neg]
  have : ∀ i, K.LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 s.1) (polynomial_rings_dvd_of_mvpoly_poly_lem i) 9 := fun i => ⟨by unfold polynomial_rings_dvd_of_mvpoly_poly_lem; exact K.core_arithmetic_le_lem (coreArithmeticDef_2880 s.1) 9⟩
  have d : MatrixLinearNs1698 (A 55 R) fun E : Fin 5 → CoreArithmeticNs1920 D.n ℝ => ∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 X) * E i = (polynomial_rings_dvd_of_mvpoly_poly_lem i : ℝ) • E i := polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 s.1) 55
  replace d := ((ncard_abs_exists_lem_8 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 s.1) (absDef (coreArithmeticDef_2880 s.1) _ 55) d ((a _).2 rfl)).2
    (Set.Subsingleton.countable fun _ p _ q => ((a _).1 p).trans ((a _).1 q).symm)).1
  exact ⟨π, fun i p q => linear_recurrence_le_lem (d (i, p, q, ())), fun y m => b y ((W _).2 m), c⟩

end PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs2538
