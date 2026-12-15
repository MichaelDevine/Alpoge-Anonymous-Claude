module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleGraphCoreArithmeticMatrix
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticFieldNs48
open MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub

theorem log_abs_le_lem_158 {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    matrix_linear_le_lem_536 e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have h_log_le_hyp_368 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have h_log_hyp_110 : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have h_log_hyp_550 : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) matrix_linear_mem_of_mvpoly_poly_lem_134 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count h_log_hyp_110 h_log_le_hyp_368 (by positivity)
  have second : coreArithmeticDef_2634 (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (mono_abs_le_lem_30 (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left h_log_hyp_550 (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (h_log_le_hyp_368.trans h_log_hyp_110)
    rw [coreArithmeticDef_2634]
    push_cast at h₁ ⊢
    linarith
  rw [matrix_linear_le_lem_536, Real.log_pow, ← mul_assoc]
  linarith

variable {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k)

abbrev core_arithmetic_mem_lem_2 (e : ℕ) : A.M.Sub (Fin e ⊕ ConvexMeasureNs1754 E.R) := matrix_linear_prop_lem_1388 ⊤ (lam E.z E.R)
abbrev artin_galois_prop_lem_36 (e : ℕ) : Matrix (ConvexMeasureNs1754 E.R) (Fin e ⊕ ConvexMeasureNs1754 E.R) ℤ := core_arithmetic_prop_of_matrix_log_lem (co E.submoduleZmodDef_2 E.R e)

theorem prime_eq_lem_214 (e : ℕ) : E.polynomialRingsDef_1168 e = (lam E.z E.R).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (co E.submoduleZmodDef_2 E.R e)) :=
  core_arithmetic_eq_of_det_lem_14 E.toData2 E.cast E.one e

theorem core_arithmetic_eq_of_prime_lem_98 {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.ArtinGaloisNs1788 P E') (e : ℕ) :
    E'.polynomialRingsDef_1168 e = (A.red P (lam E.z E.R)).tensorLiouvilleDef_10 (matrixMatrixDef_262 _ (co E.submoduleZmodDef_2 E.R e)) := by
  rw [core_arithmetic_eq_of_det_lem_14 E' h.1 E.one, sum_mem_of_prime_lem_8, h.2.2, funext h.2.1]

theorem core_arithmetic_le_of_prime_lem_86 {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.ArtinGaloisNs1788 P E') (e : ℕ) :
    A.red P (E.polynomialRingsDef_1168 e) ≤ E'.polynomialRingsDef_1168 e := by
  rw [prime_eq_lem_214, core_arithmetic_eq_of_prime_lem_98 E h, ← top_inf_eq (tensorLiouvilleDef_10 _ (lam E.z E.R))]
  exact (witt_subspace_le_of_matrix_lem_26 P _ ⊤ _).trans inf_le_right

variable (d : ConvexMeasureNs62 A)

include d in
theorem core_arithmetic_le_of_prime_lem_78 {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.ArtinGaloisNs1788 P E') (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) ≤ A.matrixMatrixPrimeDef_2 P (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e) := by
  rw [prime_eq_lem_214, core_arithmetic_eq_of_prime_lem_98 E h]
  exact core_arithmetic_prop_of_prime_lem_100 _ d (prime_eq_lem_166 E) P

theorem log_sum_le_of_prime_disjoint_lem_2 (ν : ConvexMeasureNs A) {e m : ℕ} (hR : 1 ≤ E.PolynomialRingsNs1248) (he : e ≤ 3 * m) (hm : E.PolynomialRingsNs1248 ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.logSumDef_14 ν (E.z v) - d.logSumDef_18 ν (IsAbsExistsPred156 (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.logSumDef_18 ν (E.polynomialRingsDef_1168 e) := by
  have hH := convex_measure_eq_zero_lem_708 E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := log_card_le_of_prime_disjoint_lem (co E.submoduleZmodDef_2 E.R e) d ν (prime_eq_lem_166 E) one (abs_le_lem_298 E e) s hs
  rw [sum_eq_lem_1138, Fintype.card_fin, matrix_card_sum_eq_lem, ← Data2.PolynomialRingsNs1248, ← prime_eq_lem_214] at law
  linarith [log_abs_le_lem_158 he hm (hR.trans hm) hH]

theorem log_sum_le_lem_156 (ν : ConvexMeasureNs A) {e : ℕ} (he : 2 * E.PolynomialRingsNs1248 ≤ e) :
    ∑ v, -d.logSumDef_14 ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.logSumDef_18 ν (E.polynomialRingsDef_1168 e) := by
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with hR | hR
  · have empty : IsEmpty (ConvexMeasureNs1754 E.R) := Fintype.card_eq_zero_iff.1 (by rw [matrix_card_sum_eq_lem, ← Data2.PolynomialRingsNs1248, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← convex_measure_eq_lem_6178, Subsingleton.elim (fun _ : ConvexMeasureNs1754 E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← sum_eq_lem_1138, prime_eq_lem_214, top, matrix_mem_lem, d.matrix_eq_zero_lem_238, d.matrix_eq_zero_lem_238, zero_sub, neg_nonpos]
    positivity
  · have law := log_sum_le_of_prime_disjoint_lem_2 E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [IsAbsExistsPred156, matrix_abs_lt_lem_44, matrix_eq_lem_176 _ _ (core_arithmetic_eq_of_det_lem E.toData2 E.cast E.one he), d.matrix_eq_zero_lem_238, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem log_sum_le_of_prime_lem_22 (hR : 1 ≤ E.PolynomialRingsNs1248) {e : ℕ} (he : e ≤ 2 * E.PolynomialRingsNs1248 + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.matrixMatrixPrimeDef_2 P (artin_galois_prop_lem_36 E e) (core_arithmetic_mem_lem_2 E e) * Real.log P -
      90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ d.deg (E.polynomialRingsDef_1168 e) := by
  have law := log_sum_le_of_prime_disjoint_lem_2 E d (ConvexMeasureNs.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.convex_measure_eq_lem_5944, d.convex_measure_eq_zero_lem_158, mul_comm (Real.log _) (A.matrixMatrixPrimeDef_2 _ _ _)] at law
  linarith [d.nonpos _ (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ (artin_galois_prop_lem_36 E e)) (convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 (prime_eq_lem_166 E)))]

end CoreArithmeticFieldNs48
end PlacedTensorLiouville
