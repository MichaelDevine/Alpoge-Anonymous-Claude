module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleGraphCoreArithmeticMatrix
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754Part2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticFieldNs48
open MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub

theorem log_abs_le_lem_158 {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    matrix_linear_le_lem_536 e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  unfold matrix_linear_le_lem_536 coreArithmeticDef_2634
  rw [Real.log_pow]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_le_hyp_14146 : (R : ℝ) ≤ m := by exact_mod_cast hR
  have matrix_linear_eq_zero_lem_1192 : ((e - 1 : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show e - 1 ≤ 3 * m by omega)
  set n := e + 2 * (2 * R)
  have hn : (n : ℝ) ≤ 7 * m := by exact_mod_cast (show n ≤ 7 * m by omega)
  set L := Real.log (2 * H * m)
  have h0 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have h_le_hyp_338 : Real.log (2 * (H : ℝ)) ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have h4 : Real.log (2 * n) ≤ 4 * L := by
    rw [show 4 * L = Real.log ((2 * H * m) ^ 4) by rw [Real.log_pow]; norm_num; rfl]
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; exact Real.log_nonneg
        (one_le_pow₀ (by nlinarith))
    apply Real.log_le_log (by positivity)
    nlinarith [le_self_pow₀ hm' (show 4 ≠ 0 by norm_num),
      pow_le_pow_left₀ (by positivity) (show 2 * (m : ℝ) ≤ 2 * H * m by nlinarith) 4]
  have h1 := mul_le_mul (by linarith : 2 * (R : ℝ) ≤ 2 * m) (mul_le_mul matrix_linear_eq_zero_lem_1192 h_le_hyp_338 h0 (by positivity))
    (by positivity) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ 4 * L))
  have h5 : (m : ℝ) * L ≤ m ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) (h0.trans h_le_hyp_338)
  push_cast at h1 ⊢
  nlinarith

variable {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k)

abbrev core_arithmetic_mem_lem_2 (e : ℕ) : A.M.Sub (Fin e ⊕ ConvexMeasureNs1754 E.R) := matrix_linear_prop_lem_1388 ⊤ (lam E.z E.R)
abbrev artin_galois_prop_lem_36 (e : ℕ) : Matrix (ConvexMeasureNs1754 E.R) (Fin e ⊕ ConvexMeasureNs1754 E.R) ℤ := core_arithmetic_prop_of_matrix_log_lem (co E.submoduleZmodDef_2 E.R e)

theorem prime_eq_lem_214 (e : ℕ) : E.polynomialRingsDef_1168 e = (lam E.z E.R).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (co E.submoduleZmodDef_2 E.R e)) :=
    core_arithmetic_eq_of_det_lem_14 E.toData2 E.cast E.one e

theorem core_arithmetic_eq_of_prime_lem_98 {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.ArtinGaloisNs1788 P E') (e : ℕ) :
    E'.polynomialRingsDef_1168 e = (A.red P (lam E.z E.R)).tensorLiouvilleDef_10 (matrixMatrixDef_262 _ (co E.submoduleZmodDef_2 E.R e)) := by
  obtain ⟨hg, hz, hR⟩ := h
  rw [core_arithmetic_eq_of_det_lem_14 E' hg E.one e, sum_mem_of_prime_lem_8, show E'.z = _ from funext hz, hR]

theorem core_arithmetic_le_of_prime_lem_86 {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.ArtinGaloisNs1788 P E') (e : ℕ) :
    A.red P (E.polynomialRingsDef_1168 e) ≤ E'.polynomialRingsDef_1168 e := by
  have key := witt_subspace_le_of_matrix_lem_26 P (co E.submoduleZmodDef_2 E.R e) ⊤ (lam E.z E.R)
  rw [top_inf_eq, ← prime_eq_lem_214] at key
  exact (core_arithmetic_eq_of_prime_lem_98 E h e).symm ▸ key.trans inf_le_right

variable (d : ConvexMeasureNs62 A)

include d in
theorem core_arithmetic_le_of_prime_lem_78 {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.ArtinGaloisNs1788 P E') (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) ≤ A.matrixMatrixPrimeDef_2 P (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e) := by
  rw [core_arithmetic_eq_of_prime_lem_98 E h, prime_eq_lem_214]
  exact core_arithmetic_prop_of_prime_lem_100 _ d (prime_eq_lem_166 E) P

theorem log_sum_le_of_prime_disjoint_lem_2 (ν : ConvexMeasureNs A) {e m : ℕ} (hR : 1 ≤ E.PolynomialRingsNs1248) (he : e ≤ 3 * m) (hm : E.PolynomialRingsNs1248 ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.logSumDef_14 ν (E.z v) - d.logSumDef_18 ν (IsAbsExistsPred156 (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ
        (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.logSumDef_18 ν (E.polynomialRingsDef_1168 e) := by
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast convex_measure_eq_zero_lem_708 E hR
  have key := log_card_le_of_prime_disjoint_lem (co E.submoduleZmodDef_2 E.R e) d ν (prime_eq_lem_166 E)
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * E.H)) (abs_le_lem_298 E e) s hs
  rw [sum_eq_lem_1138, ← prime_eq_lem_214, Fintype.card_fin, matrix_card_sum_eq_lem] at key
  have := log_abs_le_lem_158 (R := ∑ v, E.R v) (H := E.H) he hm (hR.trans hm) (by exact_mod_cast hH)
  dsimp only [artin_galois_prop_lem_36, core_arithmetic_mem_lem_2]
  linarith

theorem log_sum_le_lem_156 (ν : ConvexMeasureNs A) {e : ℕ} (he : 2 * E.PolynomialRingsNs1248 ≤ e) :
    ∑ v, -d.logSumDef_14 ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.logSumDef_18 ν (E.polynomialRingsDef_1168 e) := by
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | hR
  ·
    have val_fld_4140 : lam E.z E.R = ⊤ := by
      have : IsEmpty (ConvexMeasureNs1754 E.R) := ⟨fun ⟨v, j⟩ => by
        have := j.isLt; have := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v); omega⟩
      exact (congrArg ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (funext isEmptyElim : _ = fun _ => ⊤)).trans ConvexMeasureNs2026.convex_measure_eq_lem_6178
    have hs := sum_eq_lem_1138 E d ν
    rw [val_fld_4140, d.matrix_eq_zero_lem_238] at hs
    rw [prime_eq_lem_214, val_fld_4140, CoreArithmeticNs170.Sub.matrix_mem_lem, d.matrix_eq_zero_lem_238, ← hs]
    have := Real.log_natCast_nonneg (2 * E.H * e)
    push_cast at this
    nlinarith [sq_nonneg (e : ℝ)]
  have h_step_hyp_6472 : IsAbsExistsPred156 (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e) = ⊤ := by
    change CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_log_lem _)) _ = ⊤
    rw [matrix_abs_lt_lem_44]
    exact matrix_eq_lem_176 _ _ (core_arithmetic_eq_of_det_lem E.toData2 E.cast E.one he)
  have key := log_sum_le_of_prime_disjoint_lem_2 E d ν (e := e) (m := e) hR
      (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
  rw [h_step_hyp_6472, d.matrix_eq_zero_lem_238, Finset.sum_empty] at key
  linarith

theorem log_sum_le_of_prime_lem_22 (hR : 1 ≤ E.PolynomialRingsNs1248) {e : ℕ} (he : e ≤ 2 * E.PolynomialRingsNs1248 + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.matrixMatrixPrimeDef_2 P (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e) * Real.log P -
      90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ d.deg (E.polynomialRingsDef_1168 e) := by
  have key := log_sum_le_of_prime_disjoint_lem_2 E d (ConvexMeasureNs.triv A) (e := e) (m := E.PolynomialRingsNs1248) hR (by omega) le_rfl s
    (Finset.disjoint_empty_right s)
  simp only [d.convex_measure_eq_lem_5944, d.convex_measure_eq_zero_lem_158, mul_comm (Real.log _) (A.matrixMatrixPrimeDef_2 _ _ _)] at key
  have h_step_hyp_6472 : d.deg (IsAbsExistsPred156 (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e)) ≤ 0 :=
    d.nonpos _ (matrix_eq_lem_2464 _ (convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 (prime_eq_lem_166 E)))
  linarith

end CoreArithmeticFieldNs48
end PlacedTensorLiouville
