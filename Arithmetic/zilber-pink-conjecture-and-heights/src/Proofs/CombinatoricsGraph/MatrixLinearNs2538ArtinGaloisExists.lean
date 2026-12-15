import Proofs.MatrixLinear.MatrixLinearNs2538Small
import Proofs.MatrixLinear.MatrixLinearNs2538DerivSumEq

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs2538
open PureShimura PureShimura.L PureShimura.N.CoreArithmeticNs3758 Matrix K Complex Filter Topology
open MatrixLinearNs2372 (matrixMatrixDef_80)
variable {D : PolynomialRingsNs280} {R m : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {G : Fin m → CoreArithmeticNs1920 D.n ℤ}
variable (s : ArtinGaloisNs818 D R)
include s
theorem artin_galois_exists_lem_20 {r : ℕ} (l : r ≤ R) (h : PolynomialRingsNs8 D r (R, y)) : ∃ a : D.MatrixLinearNs1498, LinearRecurrenceNs138 (A 60 R) a ∧ y ∈ a.set := by
  obtain ⟨m, G, ⟨-, w, submoduleDef_184, ⟨G₀, matrixLinearDef_936⟩, g⟩, x, σ, t, a, b, c, d⟩ := h
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := deriv_sum_eq_lem_42 s submoduleDef_184 ⟨fun i j => (matrixLinearDef_936.1 i j).trans (Nat.cast_le.2 l), matrixLinearDef_936.2⟩
  obtain ⟨x₀, m0, -, E, T⟩ := submoduleDef_184
  have MatrixLinearNs1918 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = R * (D.n + 1) := ⟨_, rfl⟩
  have CoreArithmeticNs3418 : 0 < Q := hQ ▸ by positivity
  choose p γ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun j => measurableDef_6 (Q • σ j)
  obtain ⟨N, hN⟩ : ∃ N : Fin m × Fin D.n × Bool → IsPolynomialRingsEqPred490 D.n ℤ, N = fun k => G k.1 *ᵥ p k.1 k.2 := ⟨_, rfl⟩
  have n1 : ∀ k, matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N k)) = matrixMatrixDef_80 (G k.1) *ᵥ fun i => (p k.1 k.2 i : ℝ) := fun k => funext fun i => by
    simp [hN, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrixMatrixDef_80, mulVec, dotProduct]
  have polynomial_rings_not_lem_24 : ∀ k, matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N k)) ∈ PureShimura.N.A.ev w 2 := fun k => let ⟨_, u, v⟩ := g k.1; u ((v.2 _).2 ⟨_, (n1 k).symm⟩)
  obtain ⟨m', e, t', li, t0, z⟩ := sum_exists_lem_294 (fun k => matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N k))) _ (⇑(Fintype.equivFin _).symm)
    ((fun k => t k.1 * Q⁻¹ * γ k.1 k.2) ∘ (Fintype.equivFin _).symm) fun j => mul_nonneg (mul_nonneg (b _).1 (inv_pos.2 CoreArithmeticNs3418).le) (witt_subspace_eq_lem_336 _ _).1
  have tac_step_4 : ∀ u : Fin m' → ℝ, (∀ j, 0 ≤ u j) → ArtinGaloisNs636 D R (∑ j, u j • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N (e j)))) := fun u u0 => by
    classical
    refine (congrArg (ArtinGaloisNs636 D R) ?_).mp (d (fun k => (∑ j, if e j = k then u j else 0) * Q) (fun k => Q⁻¹ • fun i => (p k.1 k.2 i : ℝ)) fun k =>
      ⟨mul_nonneg (Finset.sum_nonneg fun j _ => ite_nonneg (u0 j) le_rfl) CoreArithmeticNs3418.le, fun i => ?_⟩)
    · simp only [mulVec_smul, n1, smul_smul, mul_inv_cancel_right₀ CoreArithmeticNs3418.ne', Finset.sum_smul]
      rw [Finset.sum_comm]
      simp
    · show |(R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i)| ≤ 1
      rw [show (R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i) = (p k.1 k.2 i - Q * σ k.1 i) / (D.n + 1) by rw [hQ]; field_simp, abs_div,
        abs_of_pos (a := (D.n + 1 : ℝ)) (by positivity)]
      exact div_le_one_of_le₀ ((witt_subspace_eq_lem_336 k.1 k.2).2 i) (by positivity)
  have cp : IsCompact (IsCoreArithmeticEqPred2670 D R) ∧ IsCoreArithmeticEqPred2670 D R ⊆ D.X := ⟨(isCompact_closedBall (0 : IsPolynomialRingsEqPred490 D.n ℝ) R).of_isClosed_subset
    ((closed_eq_lem_2 D.mem).2.inter (isClosed_le continuous_norm continuous_const)) fun _ k => mem_closedBall_zero_iff.2 k.2, fun _ => And.left⟩
  have convexMeasureDef_106 := fun j => polynomial_rings_not_lem_24 (e j)
  refine ⟨⟨m', fun j => N (e j), _, cp, Fintype.linearIndependent_iff.2 fun u k j => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li
    (fun j => u j) (funext fun i => by simpa [matrix_linear_prop_of_prime_lem_26, submoduleDef_248] using congrArg (Int.cast : ℤ → ℝ) (congrFun k i)) j), tensor_liouville_eq_zero_lem_42 card_prod_eq_lem_8 m0 T convexMeasureDef_106,
    pos' card_prod_eq_lem_8 m0 T convexMeasureDef_106 tac_step_4 PureShimura.N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762, norm_sum_le_of_compact_lem_2 card_prod_eq_lem_8 m0 T convexMeasureDef_106 tac_step_4 core_arithmetic_mem_lem_478 PureShimura.N.CoreArithmeticNs1438.exp_norm_exists_lem_6 cp⟩, ⟨fun j i => ?_, ⟨R, ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl, rfl⟩,
      π, p1, fun j => p2 _ (convexMeasureDef_106 j), core_arithmetic_ne_zero_lem_70⟩, t', t0, x, a, ?_⟩
  · have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
    have k : ∀ j i, |p (e j).1 (e j).2 i| ≤ ((R * (D.n + 1) * R + (D.n + 1) : ℕ) : ℤ) := fun j i => Int.cast_le (R := ℝ).1 (by
      have := (abs_sub_abs_le_abs_sub _ _).trans ((witt_subspace_eq_lem_336 (e j).1 (e j).2).2 i)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos CoreArithmeticNs3418] at this
      push_cast
      rw [← hQ]
      linarith [mul_le_mul_of_nonneg_left (show _ ≤ (R : ℝ) from (b (e j).1).2 i) CoreArithmeticNs3418.le])
    refine le_trans ?_ (Nat.cast_le.2 (absDef (coreArithmeticDef_2880 s.1) (D.n * (R * (R * (D.n + 1) * R + (D.n + 1)))) 60))
    obtain ⟨_, -, v, -⟩ := g (e j).1
    show |N (e j) i| ≤ _
    rw [hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun u _ => (abs_mul _ _).trans_le
      (mul_le_mul ((v i u).trans (Nat.cast_le.2 l)) (k j u) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]))
  · show D.SchemesCurvesNs116 (∑ j, (I * t' j) • fun i => (N (e j) i : ℂ)) x y
    rw [core_arithmetic_eq_of_matrix_lem_184 fun j => N (e j)]
    refine (congrArg (fun Y => D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 Y) x y) (z.symm.trans ((Equiv.sum_comp (Fintype.equivFin _).symm
      fun k : Fin m × Fin D.n × Bool => (t k.1 * Q⁻¹ * γ k.1 k.2) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N k))).trans ?_))).mpr c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_smul_smul₀ CoreArithmeticNs3418.ne' (σ j), core_arithmetic_exists_lem_182 j]
    simp only [n1, mulVec_smul, mulVec_sum, Finset.smul_sum, mul_smul]
omit s
theorem combinatorics_graph_eq_lem_1124 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : complexAnalyticDef_10 (IsCombinatoricsGraphLePred60 F) := fun D R b s l y ⟨P, p, r⟩ => by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 s.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
  have : ∀ i j, CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) (P.1 i j).natAbs 0 := fun i j => .exp_abs_eq_lem (p i j).1
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) (A 120 (A 47 R)) 167 := ⟨ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 s.1) (matrix_linear_eq_lem_1508 (matrix_linear_le_lem_2262 s (ArtinGaloisNs2270.IsIdealAbsExistsPred (j := 47) le_rfl)))).comp
  have c0 : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1))
  have hc : K.LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 s.1) (1 / R : ℝ) 9 := ⟨K.core_arithmetic_le_lem (coreArithmeticDef_2880 s.1) 9⟩
  generalize (1 / R : ℝ) = c at r c0 hc
  have d : MatrixLinearNs1698 (A 170 R) fun ρ : ℝ => ∀ y, D.PolynomialRingsNs6 P c y → PolynomialRingsNs8 D (A 47 R) (ρ, y) := by
    unfold PolynomialRingsNs280.PolynomialRingsNs6 MatrixLinearNs2372.ConvexMeasureNs1494 Matrix.IsSymm
    exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 s.1) 170
  exact (artin_galois_exists_lem_20 (matrix_linear_le_lem_2262 s (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)) (core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 s.1) d (SchemesCurvesNs32 s p c0) (b := A 171 R) ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le le_rfl y r)).imp
    fun a k => ⟨artin_galois_exists_lem_44 k.1 (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans ((artin_galois_le_lem_1066 g R (i := 0) (k := 26)).trans (artin_galois_le_lem_1132 g l))), k.2⟩

end PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs2538
