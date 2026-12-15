module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs2892
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {k : ℕ}

structure CoreArithmeticNs232 (d : ConvexMeasureNs62 A) (E : MatrixLinearNs110.WittSubspaceNs624 A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  submoduleZmodDef_2 : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 = n₀

variable {E : MatrixLinearNs110.WittSubspaceNs624 A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

namespace CoreArithmeticNs232

theorem convex_measure_eq_lem_28 (h : CoreArithmeticNs232 d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [MatrixLinearNs110.WittSubspaceNs624.u, h.submoduleZmodDef_2]

theorem IsTensorLiouvilleLtPred (h : CoreArithmeticNs232 d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.MatrixLinearNs2764 (primeDef p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.matrix_linear_prop_of_mvpoly_poly_lem_16 v (primeDef p) = p.1 + (v : ℕ) * p.2 := by simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast, h.submoduleZmodDef_2, matrixMatrixDef_262, primeDef]
  rw [this]
  positivity

theorem sum_le_of_coprime_lem (h : CoreArithmeticNs232 d E ρ D₀ n₀) (hF : d.IsLogCoprimeAbsLePred C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (core_arithmetic_eq_of_prime_lem_4 : IsCoprime p.1 p.2) : ∑ v, A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) ≤
      A.wittSubspaceDef_534 p.1 (E.convex_measure_eq_lem_120 (primeDef p)) (E.z 0) +
        k * (ht p * n₀ * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 + logDef_2 C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range core_arithmetic_eq_of_prime_lem_4 (h.IsTensorLiouvilleLtPred h₁ h₂) (by simp [MatrixLinearNs110.ConvexMeasureNs.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.convex_measure_eq_lem_28 0]
  simpa [mul_add] using tail

theorem log_sum_le_lem_198 (h : CoreArithmeticNs232 d E ρ D₀ n₀) : ∑ v, d.logSumDef_14 (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.convex_measure_eq_zero_lem_158, h.height]
end CoreArithmeticNs232

theorem log_le_lem_1230 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem log_abs_eq_zero_lem_4 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]

theorem log_abs_eq_zero_lem {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))

theorem CoreArithmeticNs232.fin (h : CoreArithmeticNs232 d E ρ D₀ n₀) (hF : d.IsLogCoprimeAbsLePred C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (u, 1))).matrix_linear_eq_lem_3254 ^ 2 - k * (Real.log u * n₀ * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (u, 1))).matrix_linear_eq_lem_3254) +
      d.D (E.convex_measure_eq_lem_120 (primeDef (u, 1))) - (k + 1) * D₀ - (k + 1) * logDef_2 C (k + 1) ρ E.H ≤
    A.wittSubspaceDef_534 u (E.convex_measure_eq_lem_120 (primeDef (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.IsTensorLiouvilleLtPred h₁ one_pos)
    (by simp [MatrixLinearNs110.ConvexMeasureNs.triv])).1
  have artin_galois_prop_lem_1946 := h.sum_le_of_coprime_lem hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have h_sum_hyp_164 : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [log_le_lem_1230 (by omega)]
      exact log_abs_eq_zero_lem (by omega) (by rw [h.convex_measure_eq_lem_28]; simp)
  rw [h_sum_hyp_164, h.log_sum_le_lem_198, d.convex_measure_eq_zero_lem_158] at main
  rw [log_le_lem_1230 (by omega)] at main artin_galois_prop_lem_1946
  linarith

theorem CoreArithmeticNs232.convex_measure_prop_lem_8 (h : CoreArithmeticNs232 d E ρ D₀ n₀) (hF : d.IsLogCoprimeAbsLePred C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (1, u))).matrix_linear_eq_lem_3254 ^ 2 - k * (Real.log u * n₀ * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (1, u))).matrix_linear_eq_lem_3254) +
      d.D (E.convex_measure_eq_lem_120 (primeDef (1, u))) - (k + 1) * D₀ - (k + 1) * logDef_2 C (k + 1) ρ E.H ≤
    d.logAbsSumDef_2 (E.convex_measure_eq_lem_120 (primeDef (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.IsTensorLiouvilleLtPred one_pos h₂)
    (by simp [MatrixLinearNs110.ConvexMeasureNs.triv])).2.2 0 (by rw [h.submoduleZmodDef_2, Matrix.one_fin_two]; simp) (by simp; omega)
  have artin_galois_prop_lem_1946 := h.sum_le_of_coprime_lem hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.wittSubspaceDef_534 1 (E.convex_measure_eq_lem_120 (primeDef (1, u))) (E.z 0) = 0 := by
    simpa using MatrixLinearNs110.log_abs_le_lem_176 one_ne_zero (E.convex_measure_eq_lem_120 (primeDef (1, u))) (E.z 0)
  have h_sum_hyp_164 : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2 (Fin.ext e)
        omega
      rw [log_abs_eq_zero_lem_4 (by omega)]
      exact log_abs_eq_zero_lem (by omega) (by rw [h.convex_measure_eq_lem_28]; nlinarith)
  rw [h_sum_hyp_164, h.log_sum_le_lem_198, d.convex_measure_eq_zero_lem_158] at main
  rw [log_abs_eq_zero_lem_4 (by omega)] at main artin_galois_prop_lem_1946
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main artin_galois_prop_lem_1946
  linarith

end PlacedTensorLiouville.Heights.CoreArithmeticNs2892
