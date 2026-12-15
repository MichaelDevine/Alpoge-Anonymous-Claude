module

public import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSum
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffLe176
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open CoreArithmeticNs3666 MatrixLinearNs110 Matrix
variable {A : MatrixLinearNs110}

theorem core_arithmetic_eq_of_coprime_lem_28 {k : ℕ} (E : ConvexMeasureNs2026.Data2 A.M k) (fin : ∀ v, A.ConvexMeasureReductionNs2 (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (polynomial_rings_eq_lem_4394 : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : WittSubspaceNs624 A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (submoduleZmodDef_2 v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v) 0 = E.g v 0 := fun v => by
    rw [polynomial_rings_eq_lem_4394]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩, submoduleZmodDef_2, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => matrixMatrixDef_2 (submoduleZmodDef_2 v), fun v => Finset.le_sup (f := fun v => matrixMatrixDef_2 (submoduleZmodDef_2 v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [matrixMatrixDef_262, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.IsMatrixLePred24 h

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
  simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h.range, Fin.sum_univ_four]
  ring
theorem artin_galois_ne_zero_lem_818 : a ≠ 0 := by have := h.a_pos; omega
theorem matrix_linear_ne_zero_lem_834 : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem coprime_ne_zero_lem_8 : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem coprime_eq_lem_54 : Nat.Coprime a c := by rw [← h.add]; simpa using h.core_arithmetic_eq_of_prime_lem_4
theorem coprime_eq_lem_32 : Nat.Coprime b c := by rw [← h.add]; simpa using h.core_arithmetic_eq_of_prime_lem_4.symm
theorem core_arithmetic_eq_lem_18882 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem disjoint_eq_lem {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h_ne_zero_hyp_810 : u ≠ 0) : Disjoint (IsDisjointAbsPrimeEventuallyPred u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((coprime_disjoint_iff_of_prime_lem h_ne_zero_hyp_810).1 h₁).trans hu)

theorem core_arithmetic_ne_zero_lem_564 : E.MatrixLinearNs2764 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, congrFun h.polynomial_rings_eq_lem_4394 v]
  fin_cases v <;> simp [this]

theorem InjSurjStruct (d : ConvexMeasureNs62 A) {C : ℝ} (hC : d.IsPrimeCoprimeDisjointEqPred C) :
    d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) + Real.log c * ((E.PolynomialRingsNs1248 + ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) * (R₁ - (E.z 3).integrable_integral_eq_of_tendsto_lem)) ≤
      -d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (1, -1)) + Real.log c * norm_integral_eq_of_measurable_lem (E.z 3).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (1, -1)).matrix_linear_eq_lem_3254 +
        Real.log 2 * (R₁ * E.PolynomialRingsNs1248) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := core_arithmetic_eq_of_coprime_lem_28 E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime_eq_lem_54.symm).neg_right])
    (fun v => by rw [congrFun h.polynomial_rings_eq_lem_4394 v]; fin_cases v <;> simp)
  have pt : primeDef (1, -1) = (1, -1) := by simp [primeDef]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := matrix_linear_eq_lem_2074 hg hz hR h.core_arithmetic_ne_zero_lem_564
  have PolynomialRingsNs1248 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by rw [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then IsDisjointAbsPrimeEventuallyPred (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases core_arithmetic_eq_lem_15176 : v = 3 <;> simp [core_arithmetic_eq_lem_15176, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.disjoint_eq_lem (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : padicValLogSumDef_2 (IsDisjointAbsPrimeEventuallyPred (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [padicValLogSumDef_2, ← padic_val_log_sum_mem_lem_8 hac, mul_comm]
  have h_step_hyp_40978 : ∀ u, padicValLogSumDef_2 ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, PolynomialRingsNs1248, matrix_linear_eq_lem_13708 hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    h_step_hyp_40978, ht₀, ← sum_le_lem_1100 hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.core_arithmetic_ne_zero_lem_564.1
  have convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (1, -1)) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 h.core_arithmetic_ne_zero_lem_564 ▸ E.convex_measure_eq_lem_882 hp
  have mean : (E.convex_measure_eq_lem_120 (1, -1)).integrable_integral_eq_of_tendsto_lem = ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem := E.convex_measure_ne_zero_lem_170 h.core_arithmetic_ne_zero_lem_564 ▸ E.sum_eq_lem_2154 hp
  have wittSubspaceDef_534 := (abs_le.1 (log_abs_le_lem_176 (Int.natCast_ne_zero.2 hac) (E.convex_measure_eq_lem_120 (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at wittSubspaceDef_534
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.coprime_ne_zero_lem_8)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (convex_measure_eq_zero_lem_728 (E.z 3).matrix_linear_eq_lem_3254) (convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 (1, -1)).matrix_linear_eq_lem_3254)
  have n₁ := mul_le_mul (matrix_linear_le_lem_668 h.core_arithmetic_eq_lem_18882) (matrix_linear_le_lem_668 convexMeasureDef_462) (convex_measure_eq_zero_lem_728 _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 (1, -1)).integrable_integral_eq_of_tendsto_lem) * (R₁ - (E.z 3).integrable_integral_eq_of_tendsto_lem) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_le_lem_1222 convexMeasureDef_462)).1]) (by linarith [(abs_le.1 (abs_le_lem_1222 h.core_arithmetic_eq_lem_18882)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [PolynomialRingsNs1248] at star
  linarith

end WittSubspaceNs66
end CoreArithmeticNs1568
end PlacedTensorLiouville
