module

public import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSumPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffDvd
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178Part2

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open CoreArithmeticNs3666 MatrixLinearNs110 Matrix
variable {A : MatrixLinearNs110}

theorem core_arithmetic_eq_of_coprime_lem_28 {k : ℕ} (E : ConvexMeasureNs2026.Data2 A.M k) (fin : ∀ v, A.ConvexMeasureReductionNs2 (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (polynomial_rings_eq_lem_4394 : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : WittSubspaceNs624 A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose s t hst using prim
  let submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -t v, s v]
  have one : ∀ v, (submoduleZmodDef_2 v).det = 1 := fun v => by
    rw [Matrix.det_fin_two_of]; linear_combination hst v
  have row : ∀ v j, matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v) 0 j = E.g v 0 j := fun v j => by
    rw [polynomial_rings_eq_lem_4394 v]; fin_cases j <;> rfl
  have diff_det_eq_of_matrix_lem_6 : ∀ v, (matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v)).det ≠ 0 := fun v => by
    rw [matrixMatrixDef_262, ← Int.cast_det, one]; simp
  refine ⟨⟨⟨fun v => matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v), diff_det_eq_of_matrix_lem_6, fun v w hvw => by simpa only [row] using E.IsMatrixLePred24 hvw,
    E.z, E.R, E.int⟩, submoduleZmodDef_2, fun _ => rfl, one, fin, _, fun v =>
      Finset.le_sup (f := fun v => matrixMatrixDef_2 (submoduleZmodDef_2 v)) (Finset.mem_univ v)⟩,
    fun v => funext (row v), rfl, rfl, fun v p => by simp [WittSubspaceNs624.u, submoduleZmodDef_2]⟩

structure WittSubspaceNs66 (a b c : ℕ) (E : ConvexMeasureNs2026.Data2 A.M 4) (R₀ R₁ : ℕ) (ν : ConvexMeasureNs A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  core_arithmetic_eq_of_prime_lem_4 : Nat.Coprime a b
  prop_fld_1566 : 1 ≤ R₀
  prop_fld_1070 : 1 ≤ R₁
  fin : ∀ v, A.ConvexMeasureReductionNs2 (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  polynomial_rings_eq_lem_4394 : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace WittSubspaceNs66
variable {a b c : ℕ} {E : ConvexMeasureNs2026.Data2 A.M 4} {R₀ R₁ : ℕ} {ν : ConvexMeasureNs A} (h : WittSubspaceNs66 a b c E R₀ R₁ ν)
include h

theorem PolynomialRingsNs1248 : E.PolynomialRingsNs1248 = 3 * R₀ + R₁ := by
  simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h.range, Fin.sum_univ_four]; omega

theorem artin_galois_ne_zero_lem_818 : a ≠ 0 := by have := h.a_pos; omega

theorem matrix_linear_ne_zero_lem_834 : b ≠ 0 := by have := h.a_pos; have := h.le; omega

theorem coprime_ne_zero_lem_8 : c ≠ 0 := by have := h.a_pos; have := h.add; omega

theorem coprime_eq_lem_54 : Nat.Coprime a c := by
  rw [← h.add, Nat.coprime_self_add_right]; exact h.core_arithmetic_eq_of_prime_lem_4

theorem coprime_eq_lem_32 : Nat.Coprime b c := by
  rw [← h.add, Nat.coprime_add_self_right]; exact h.core_arithmetic_eq_of_prime_lem_4.symm

theorem core_arithmetic_eq_lem_18882 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v.castSucc) R₀ := by
  have core_arithmetic_eq_lem_15176 := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using core_arithmetic_eq_lem_15176

theorem disjoint_eq_lem {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h_ne_zero_hyp_810 : u ≠ 0) :
    Disjoint (IsDisjointAbsPrimeEventuallyPred u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν => h.off ℓ hν (((coprime_disjoint_iff_of_prime_lem h_ne_zero_hyp_810).1 hℓ).trans hu)

theorem core_arithmetic_ne_zero_lem_564 : E.MatrixLinearNs2764 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have hc : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.coprime_ne_zero_lem_8
  rw [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, congrFun h.polynomial_rings_eq_lem_4394 v]
  fin_cases v <;> simp; linarith

theorem InjSurjStruct (d : ConvexMeasureNs62 A) {C : ℝ} (hC : d.IsPrimeCoprimeDisjointEqPred C) :
    d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) +
        Real.log c * ((E.PolynomialRingsNs1248 + ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) * (R₁ - (E.z 3).integrable_integral_eq_of_tendsto_lem)) ≤
      -d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (1, -1)) + Real.log c * norm_integral_eq_of_measurable_lem (E.z 3).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (1, -1)).matrix_linear_eq_lem_3254 +
        Real.log 2 * (R₁ * E.PolynomialRingsNs1248) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.coprime_ne_zero_lem_8
  have hu0 : a + c ≠ 0 := by have := h.coprime_ne_zero_lem_8; omega
  obtain ⟨E', hg, hz, hR, hu⟩ :=
    core_arithmetic_eq_of_coprime_lem_28 E h.fin ![(1, 0), (-1, 1), (0, 1), ((c : ℤ), -(a : ℤ))]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime_eq_lem_54.symm).neg_right])
    (fun v => by rw [congrFun h.polynomial_rings_eq_lem_4394 v]; fin_cases v <;> simp)
  have hoff := h.core_arithmetic_ne_zero_lem_564
  obtain ⟨h_step_hyp_20590, h_step_hyp_26934⟩ := matrix_linear_eq_lem_2074 (D' := E'.toData2) hg hz hR hoff
  have h_step_hyp_45180 := matrix_linear_eq_lem_13708 (D' := E'.toData2) hg hz hR (2 * E.PolynomialRingsNs1248)
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]
  have hq : primeDef (1, -1) = (1, -1) := by simp [primeDef]
  have h_eq_hyp_7622 : ht ((1 : ℤ), (-1 : ℤ)) = 0 := by simp [ht]
  let P : Fin 4 → Finset Nat.Primes := ![∅, ∅, ∅, IsDisjointAbsPrimeEventuallyPred (a + c)]
  have h_step_hyp_18170 : Pairwise fun v w => Disjoint (P v) (P w) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp [P] at hvw ⊢
  have hdisj : ∀ v, Disjoint (P v) ν.supp := by
    intro v
    fin_cases v <;> first
      | exact Finset.disjoint_empty_left _
      | exact h.disjoint_eq_lem (dvd_mul_left _ _) hu0
  have key := (hC E' (1, -1) ν P isCoprime_one_left (by rw [hq]; exact h_step_hyp_20590) h_step_hyp_18170 hdisj).1
  rw [hq, h_step_hyp_26934, h_eq_hyp_1778, h_step_hyp_45180, hz, hR, h_eq_hyp_7622, zero_mul, add_zero] at key
  set y := E.convex_measure_eq_lem_120 ((1 : ℚ), (-1 : ℚ)) with hy
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by rw [hu]; simp; omega
  have h_le_hyp_13582 : E.R 3 = R₁ := by rw [h.range]; rfl
  have h_log_le_hyp_190 : ∀ u, padicValLogSumDef_2 ∅ u = 0 := fun _ => Finset.sum_empty
  have h_step_hyp_33730 : padicValLogSumDef_2 (IsDisjointAbsPrimeEventuallyPred (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simp only [padicValLogSumDef_2, ← padic_val_log_sum_mem_lem_8 hu0, mul_comm]
  simp only [Fin.sum_univ_four, P, Matrix.cons_val, hu3, h_step_hyp_33730, h_le_hyp_13582, h_log_le_hyp_190, Finset.sum_empty,
    mul_zero, zero_add, ← sum_le_lem_1100 hu0] at key
  have h_step_hyp_7018 : ConvexMeasureNs2026.ConvexMeasureNs836 y E.PolynomialRingsNs1248 := by rw [hy, ← E.convex_measure_ne_zero_lem_170 hoff]; exact E.convex_measure_eq_lem_882 hoff.1
  have h_abs_le_hyp_102 : y.integrable_integral_eq_of_tendsto_lem = ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem := by
    rw [hy, ← E.convex_measure_ne_zero_lem_170 hoff]; exact E.sum_eq_lem_2154 hoff.1
  have hP : 0 ≤ ((E.PolynomialRingsNs1248 : ℝ) + y.integrable_integral_eq_of_tendsto_lem) * ((R₁ : ℝ) - (E.z 3).integrable_integral_eq_of_tendsto_lem) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_le_lem_1222 h_step_hyp_7018)).1])
      (by linarith [(abs_le.1 (abs_le_lem_1222 h.core_arithmetic_eq_lem_18882)).2])
  have hG := (abs_le.1 (log_abs_le_lem_176 (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at hG
  have hN : 0 ≤ norm_integral_eq_of_measurable_lem (E.z 3).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := mul_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)
  have val_fld_5668 : Real.log c ≤ Real.log (a + c : ℕ) :=
    Real.log_le_log hc (by exact_mod_cast (show c ≤ a + c by omega))
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.le; have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  rw [← h_abs_le_hyp_102]
  linarith [mul_le_mul_of_nonneg_right val_fld_5668 hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (matrix_linear_le_lem_668 h.core_arithmetic_eq_lem_18882) (matrix_linear_le_lem_668 h_step_hyp_7018) (convex_measure_eq_zero_lem_728 _)
      (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)]

end WittSubspaceNs66
end CoreArithmeticNs1568
end PlacedTensorLiouville
