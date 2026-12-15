import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq
import Proofs.CoreArithmetic.KConvexMeasureNs1594
import Proofs.CombinatoricsGraph.MatrixLinearNs718Matrix726

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem abs_ne_zero_lem_322 {m : ℕ} (b : MatrixLinearNs1568 (Fin g) m) : m • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 (Fin g) := by
  rcases eq_or_ne m 0 with rfl | h
  · rw [zero_smul]; exact zero_mem _
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
  refine complex_analytic_iff_lem_32.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [IsComplexAnalyticIffPred8, polynomialRingsDef_1072] <;> field_simp

theorem convex_measure_mem_lem_28 {m k : ℕ} (d : m ∣ k) {a : PolynomialRingsStruct384 (Fin g)} (h : m • a ∈ MatrixLinearNs2444 _) : k • a ∈ MatrixLinearNs2444 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_ne_zero_lem_4 (s : MatrixLinearNs1282 Ω) (x : V (Fin g)) (l) : ‖CoreArithmeticNs1748 Ω (x + polynomial_rings_ne_zero_of_matrix_abs_lem l)‖ = ‖CoreArithmeticNs1748 Ω x‖ := by
  rw [complex_analytic_eq_lem_16 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, norm_exists_lem_112, one_mul]

theorem convex_measure_ne_zero_lem_64 (d : 2 ∣ r) (z : r ≠ 0) (s : MatrixLinearNs1282 Ω) : CoreArithmeticNs1482 (matrixDef_726 r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (s.abelian_heights_ne_zero_lem_360 even_two two_ne_zero ((2 : ℝ)⁻¹ • linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)))
  have h1 : CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b + polynomialRingsDef_1072 c)) ≠ 0 := by
    simp only [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [complex_analytic_lt_lem_44, complex_analytic_lt_lem_6 c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ := complex_analytic_exists_lem_42 z (b := polynomialRingsDef_1072 b + polynomialRingsDef_1072 c) (by
    rw [smul_add]; exact add_mem (abs_ne_zero_lem_322 b) (convex_measure_mem_lem_28 d (abs_ne_zero_lem_322 c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show polynomialRingsDef_1072 i - polynomialRingsDef_1072 b = polynomialRingsDef_1072 c - IsComplexAnalyticIffPred8 l by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (convex_measure_mem_lem_28 (by norm_num) (abs_ne_zero_lem_322 c)) (nsmul_mem (complex_analytic_iff_lem_32.2 ⟨l, rfl⟩) _)
  · rw [e, complex_analytic_lt_lem_44, complex_analytic_lt_lem_48, ← norm_ne_zero_iff, norm_ne_zero_lem_4 s, norm_ne_zero_iff] at h1
    exact h1

theorem convex_measure_le_lem_1936 (z : r ≠ 0) (s : MatrixLinearNs1282 Ω) {a : PolynomialRingsStruct384 (Fin g)} (h : r • a ∈ MatrixLinearNs2444 _) : ‖CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a)‖ ≤ ‖matrixDef_726 r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := complex_analytic_exists_lem_42 z h
  rw [complex_analytic_lt_lem_44, complex_analytic_lt_lem_48, norm_ne_zero_lem_4 s]
  exact norm_le_pi_norm (matrixDef_726 r Ω) i

theorem norm_exists_lem_26 (s : MatrixLinearNs1282 Ω) : ∃ x, 1 ≤ ‖CoreArithmeticNs1748 Ω x‖ ∧ ∀ y, ‖CoreArithmeticNs1748 Ω y‖ ≤ ‖CoreArithmeticNs1748 Ω x‖ := by
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := compact_norm_exists_lem_6 (n := Fin g)
  obtain ⟨x, -, hx⟩ := linear_recurrence_eq_lem_486.exists_isMaxOn ((linear_recurrence_eq_lem_500 0).imp fun _ h => h.1)
    s.artin_galois_prop_lem_1672.cont_eq_lem_16.norm.continuousOn
  have all : ∀ y, ‖CoreArithmeticNs1748 Ω y‖ ≤ ‖CoreArithmeticNs1748 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := linear_recurrence_eq_lem_500 y
    rw [norm_ne_zero_lem_4 s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := TorusFourierNs4.complex_analytic_eq_zero_lem_72 s 0
  have z : TorusFourierNs4.torusFourierDef (0 : Fin g → ℤ) = 0 := funext fun i => by simp [TorusFourierNs4.torusFourierDef]
  simp only [TorusFourierNs4.co, TorusFourierNs4.torus_fourier_eq_zero_lem_2, z, zero_dotProduct, mul_zero, add_zero, neg_zero, matrix_linear_ne_zero_lem_322,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := TorusFourierNs4.convexMeasureDef_696 (0 : Fin g → ℝ)) (f := fun y => CoreArithmeticNs1748 Ω (0, y)) (C := ‖CoreArithmeticNs1748 Ω x‖)
    (by rw [TorusFourierNs4.convex_measure_eq_lem_7024]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, TorusFourierNs4.convex_measure_eq_lem_7024] using this

theorem low (d : 2 ∣ r) (z : r ≠ 0) (s : MatrixLinearNs1282 Ω) : 1 ≤ 2 ^ g * ‖matrixDef_726 r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := norm_exists_lem_26 s
  obtain ⟨c, hc⟩ := (polynomial_rings_eq_lem_4538 s two_ne_zero).norm_sum_exists_of_card_lem
  have MatrixLinearNs996 := norm_nonneg (matrixDef_726 r Ω)
  set N := ‖matrixDef_726 r Ω‖ with hN
  set S := ‖CoreArithmeticNs1748 Ω x‖
  have key : ∀ a : PolynomialRingsStruct384 (Fin g), 2 ^ g * ‖CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a)‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (polynomial_rings_eq_lem_4538 s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := convex_measure_le_lem_1936 z s (convex_measure_mem_lem_28 d (abs_ne_zero_lem_322 b))
      rw [norm_mul, ← Complex.ofReal_ratCast, norm_exists_lem_112, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (linear_recurrence_eq_of_computable_lem (a + a + polynomialRingsDef_1072 b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : V (Fin g) | 2 ^ g * ‖CoreArithmeticNs1748 Ω y‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.artin_galois_prop_lem_1672.cont_eq_lem_16.norm.pow 4)) continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (abs_exists_lem_124 le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one MatrixLinearNs996 this (by norm_num)
  nlinarith

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
