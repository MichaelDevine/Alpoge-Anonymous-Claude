module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime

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

private theorem prime_eq_zero_lem_20 (y z : A.M.F) : A.wittSubspaceDef_534 1 y z = 0 := by
  have h0 : ∀ ℓ : Nat.Primes, A.padicValLogPrimeDef ℓ 1 y z = 0 := fun ℓ => by
    simp only [MatrixLinearNs110.padicValLogPrimeDef, padicValInt.one, Nat.cast_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, Place.convex_measure_mem_lem_26, Place.convex_measure_eq_zero_lem_268,
      mul_zero]
  simp only [MatrixLinearNs110.wittSubspaceDef_534, h0, finsum_zero]

namespace CoreArithmeticNs232

theorem convex_measure_eq_lem_28 (h : CoreArithmeticNs232 d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [MatrixLinearNs110.WittSubspaceNs624.u, h.submoduleZmodDef_2 v]

theorem IsTensorLiouvilleLtPred (h : CoreArithmeticNs232 d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.MatrixLinearNs2764 (primeDef p) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : ((p.1 : ℤ) : ℚ) = 0 := congrArg Prod.fst h0
    exact h₁.ne' (by exact_mod_cast h1)
  · have pos : (0 : ℤ) < p.1 + (v : ℕ) * p.2 := by positivity
    have hq : (0 : ℚ) < p.1 + (v : ℕ) * p.2 := by exact_mod_cast pos
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, h.submoduleZmodDef_2 v, primeDef] using hq.ne'

theorem sum_le_of_coprime_lem (h : CoreArithmeticNs232 d E ρ D₀ n₀) (hF : d.IsLogCoprimeAbsLePred C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (core_arithmetic_eq_of_prime_lem_4 : IsCoprime p.1 p.2) : ∑ v, A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) ≤
      A.wittSubspaceDef_534 p.1 (E.convex_measure_eq_lem_120 (primeDef p)) (E.z 0) +
        k * (ht p * n₀ * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 + logDef_2 C (k + 1) ρ E.H) := by
  obtain ⟨-, artin_galois_eq_lem_548, -⟩ := hF E ρ p (.triv A) h.range core_arithmetic_eq_of_prime_lem_4 (h.IsTensorLiouvilleLtPred h₁ h₂) (by simp [MatrixLinearNs110.ConvexMeasureNs.triv])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h.convex_measure_eq_lem_28 0 p]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  gcongr
  refine (Finset.sum_le_sum fun v _ => (artin_galois_eq_lem_548 v).trans_eq (by rw [h.norm v])).trans_eq ?_
  simp [Finset.card_erase_of_mem, mul_add]

theorem log_sum_le_lem_198 (h : CoreArithmeticNs232 d E ρ D₀ n₀) : ∑ v, d.logSumDef_14 (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.convex_measure_eq_zero_lem_158, h.height]
end CoreArithmeticNs232

theorem log_le_lem_1230 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by
  simp [ht, max_eq_left hu]
theorem log_abs_eq_zero_lem_4 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by
  simp [ht, max_eq_right hu]

theorem log_abs_eq_zero_lem {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  have le : (u : ℝ) ≤ |(m : ℝ)| := (by exact_mod_cast hm : ((u : ℤ) : ℝ) ≤ m).trans (le_abs_self _)
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log pos le))

theorem CoreArithmeticNs232.fin (h : CoreArithmeticNs232 d E ρ D₀ n₀) (hF : d.IsLogCoprimeAbsLePred C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (u, 1))).matrix_linear_eq_lem_3254 ^ 2 - k * (Real.log u * n₀ * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (u, 1))).matrix_linear_eq_lem_3254) +
      d.D (E.convex_measure_eq_lem_120 (primeDef (u, 1))) - (k + 1) * D₀ - (k + 1) * logDef_2 C (k + 1) ρ E.H ≤
    A.wittSubspaceDef_534 u (E.convex_measure_eq_lem_120 (primeDef (u, 1))) (E.z 0) := by
  have hu1 : 1 ≤ u := by omega
  have h₁ : (0 : ℤ) < ((u : ℤ), (1 : ℤ)).1 := by
    simp only
    omega
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime ((u : ℤ), (1 : ℤ)).1 ((u : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  obtain ⟨low, -, -⟩ := hF E ρ ((u : ℤ), 1) (.triv A) h.range core_arithmetic_eq_of_prime_lem_4 (h.IsTensorLiouvilleLtPred h₁ one_pos)
    (by simp [MatrixLinearNs110.ConvexMeasureNs.triv])
  have up := h.sum_le_of_coprime_lem hF h₁ one_pos core_arithmetic_eq_of_prime_lem_4
  have h_sum_hyp_164 : ∑ v, max (ht ((u : ℤ), 1) - Real.log |((E.u v ((u : ℤ), 1) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [log_le_lem_1230 hu1, h.convex_measure_eq_lem_28]
      exact log_abs_eq_zero_lem hu1 (by simp)
  rw [h_sum_hyp_164, h.log_sum_le_lem_198, d.convex_measure_eq_zero_lem_158, log_le_lem_1230 hu1] at low
  rw [log_le_lem_1230 hu1] at up
  linarith

theorem CoreArithmeticNs232.convex_measure_prop_lem_8 (h : CoreArithmeticNs232 d E ρ D₀ n₀) (hF : d.IsLogCoprimeAbsLePred C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (1, u))).matrix_linear_eq_lem_3254 ^ 2 - k * (Real.log u * n₀ * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (1, u))).matrix_linear_eq_lem_3254) +
      d.D (E.convex_measure_eq_lem_120 (primeDef (1, u))) - (k + 1) * D₀ - (k + 1) * logDef_2 C (k + 1) ρ E.H ≤
    d.logAbsSumDef_2 (E.convex_measure_eq_lem_120 (primeDef (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have hu1 : 1 ≤ u := by omega
  have h₂ : (0 : ℤ) < ((1 : ℤ), (u : ℤ)).2 := by
    simp only
    omega
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime ((1 : ℤ), (u : ℤ)).1 ((1 : ℤ), (u : ℤ)).2 := isCoprime_one_left
  have matrixLinearDef_936 : E.submoduleZmodDef_2 0 = 1 := by rw [h.submoduleZmodDef_2, Matrix.one_fin_two]; simp
  obtain ⟨-, -, IsArtinGaloisLePred110⟩ := hF E ρ ((1 : ℤ), u) (.triv A) h.range core_arithmetic_eq_of_prime_lem_4 (h.IsTensorLiouvilleLtPred one_pos h₂)
    (by simp [MatrixLinearNs110.ConvexMeasureNs.triv])
  have low := IsArtinGaloisLePred110 0 matrixLinearDef_936 (by simp only [Int.natAbs_one, Int.natAbs_natCast]; omega)
  have up := h.sum_le_of_coprime_lem hF one_pos h₂ core_arithmetic_eq_of_prime_lem_4
  have h_sum_hyp_164 : ∑ v with v ≠ 0, max (ht ((1 : ℤ), (u : ℤ)) - Real.log |((E.u v ((1 : ℤ), u) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by
      have v1 : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2 (Fin.ext (by simp [e]))
        omega
      rw [log_abs_eq_zero_lem_4 hu1, h.convex_measure_eq_lem_28]
      exact log_abs_eq_zero_lem hu1 (by simp only; nlinarith)
  have x : ((((1 : ℤ), (u : ℤ)).2 : ℚ) / (((1 : ℤ), (u : ℤ)).1 : ℚ)) = (u : ℚ) := by simp
  rw [h_sum_hyp_164, h.log_sum_le_lem_198, d.convex_measure_eq_zero_lem_158, log_abs_eq_zero_lem_4 hu1, x] at low
  rw [log_abs_eq_zero_lem_4 hu1, prime_eq_zero_lem_20] at up
  linarith

end PlacedTensorLiouville.Heights.CoreArithmeticNs2892
