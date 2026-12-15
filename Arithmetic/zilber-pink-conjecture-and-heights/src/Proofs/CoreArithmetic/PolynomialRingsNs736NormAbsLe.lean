import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36
import Proofs.CoreArithmetic.PolynomialRingsNs1000CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs984MatrixLinearEq

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open PureShimura PureShimura.PolynomialRingsNs280 K K.P Filter Matrix

theorem norm_abs_le_lem_26 (D : PolynomialRingsNs280) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : IsPolynomialRingsEqPred490 D.n ℝ, ∀ i j, |D.exp_norm_exists_lem_6 y i j| ≤ K * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := PureShimura.ComplexAnalyticNs6.MatrixLinearNs984.norm_le_lem_1022 D.L
  set f := LinearMap.toContinuousLinearMap (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin
  refine ⟨‖f‖ * (1 + 2 * C ^ 2), by positivity, fun y i j => ?_⟩
  set e : IsPolynomialRingsEqPred490 D.n ℝ := Pi.single j 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, Pi.single_apply, hk]
  have primeSpectrumIdealPrimeSpectrumDef_10 : D.exp_norm_exists_lem_6 y *ᵥ e = -(f (e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)))) := by
    have IsProdLePred14 : ∀ v, f v = matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v := fun v => by simp [f]
    rw [IsProdLePred14, PolynomialRingsNs280.exp_norm_exists_lem_6, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  set w : IsPolynomialRingsEqPred490 D.n ℝ := e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))
  have hw : ‖w‖ ≤ 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by
    have a1 := hC y e
    have a2 := hC y (ad D.L ℝ y *ᵥ e)
    calc ‖w‖ ≤ ‖e‖ + ‖(2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))‖ := norm_add_le _ _
      _ = ‖e‖ + 2 * ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ := by rw [norm_smul]; norm_num
      _ ≤ 1 + 2 * (C * ‖y‖ * (C * ‖y‖ * 1)) := by
          gcongr
          calc ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ ≤ C * ‖y‖ * ‖ad D.L ℝ y *ᵥ e‖ := a2
            _ ≤ C * ‖y‖ * (C * ‖y‖ * 1) := by
                gcongr
                exact a1.trans (by gcongr)
      _ = 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by ring
  have m1 : D.exp_norm_exists_lem_6 y i j = (D.exp_norm_exists_lem_6 y *ᵥ e) i := by simp [e, mulVec_single_one]
  calc |D.exp_norm_exists_lem_6 y i j| = ‖(D.exp_norm_exists_lem_6 y *ᵥ e) i‖ := by rw [m1, Real.norm_eq_abs]
    _ ≤ ‖D.exp_norm_exists_lem_6 y *ᵥ e‖ := norm_le_pi_norm _ i
    _ = ‖f w‖ := by rw [primeSpectrumIdealPrimeSpectrumDef_10, norm_neg]
    _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2 * ‖y‖ ^ 2) := by gcongr
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2 :=         by
        have q : (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2         - (1 + 2 * C ^ 2 * ‖y‖ ^ 2) =
            2 * ‖y‖ + ‖y‖ ^ 2 + 2 * C ^ 2 + 4 * (C       ^ 2 * ‖y‖) := by ring
        have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ C ^ 2 * ‖y‖ := by positivity
        have core_arithmetic_exists_lem_182 : 1 + 2 * C ^ 2 * ‖y‖ ^ 2 ≤ (1 +    2 * C ^ 2) * (1 + ‖y‖) ^ 2 := by
          nlinarith [norm_nonneg y, sq_nonneg ‖y‖,       sq_nonneg C]
        exact (mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_182 (norm_nonneg f)).trans (le_of_eq (by ring))

theorem core_arithmetic_eq_lem_25136 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem core_arithmetic_eq_lem_12684 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsAbsNeZeroPred26 (IsCombinatoricsGraphLePred60 F) := by
  intro D R b h l
  have := MatrixLinearNs502.coreArithmeticDef_2880 CoreArithmeticNs186.core_arithmetic_eq_lem_4836 h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  have B : ContainsSpecialLinear (A 200 R) := (coreArithmeticDef_2880 h.1).abs_lt_lem_418 200
  have abelianHeightsDef_64 : A 1 (A 200 R) ≤ b := (core_arithmetic_eq_lem_25136 200).trans_le ((artin_galois_le_lem_1066 g R (j := 201) (i := 0) (k := 99)).trans (artin_galois_le_lem_1132 g l))
  have d : MatrixLinearNs1698 (A 200 R) fun u : ℝ => (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ u * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x)) ∧
      (∀ i j, |D.exp_norm_exists_lem_6 y i j| ≤ u * (1 + ‖y‖) ^ 2) ∧ ∀ a, N.MatrixLinearNs34 D a → ∀ i j, |a i j| ≤ u * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧
      ‖D.y₀‖ ≤ u ∧ ∀ x : IsPolynomialRingsEqPred490 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ u * ‖D.pm D.y₀ *ᵥ mvpoly_poly_eq_lem_10 x‖ := matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 h.1) 200
  obtain ⟨K1, -, h1⟩ := PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260.low D
  obtain ⟨K2, -, h2⟩ := norm_abs_le_lem_26 D
  obtain ⟨PolynomialRingsNs1298, -, h3⟩ := PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260.artinGaloisDef_934 D
  obtain ⟨PolynomialRingsNs556, -, h5⟩ := PureShimura.Z.PolynomialRingsNs1000.norm_eq_zero_lem_24 (D := D)
  refine core_arithmetic_eventually_lem_98 B d ?_ abelianHeightsDef_64
  filter_upwards [eventually_ge_atTop K1, eventually_ge_atTop K2, eventually_ge_atTop PolynomialRingsNs1298, eventually_ge_atTop ‖D.y₀‖,
    eventually_ge_atTop PolynomialRingsNs556] with u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 h_lt_hyp_1872
  refine ⟨fun y hy => ⟨fun x => ?_, fun i j => (h2 y i j).trans (by gcongr), fun a ha i j => ?_⟩, u4, fun x hx => ?_⟩
  · exact (h1 y hy x).trans (mul_le_mul_of_nonneg_right (by gcongr) (PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260.complex_analytic_le_lem_20 hy x))
  · exact (h3 a ha y hy i j).trans (mul_le_mul_of_nonneg_right wittMvpolyPolyDef_84 (by positivity))
  · exact (h5 x hx).trans (mul_le_mul_of_nonneg_right h_lt_hyp_1872 (norm_nonneg _))

end PureShimuraBounds.PolynomialRingsNs736
