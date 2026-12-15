import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.MatrixLinearNs1176MatrixLinearNs380
import Proofs.PolynomialRings.PolynomialRingsNs396AbsEq542
set_option autoImplicit false

namespace ProjectiveVarieties.E
open MvPolynomial

attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518

theorem computable_eq_lem_1302 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsMatrixCoeffExistsPred2 := by
  intro o e
  have matrix_linear_eq_lem_2250 : Computable fun σ : ℕ => (σ + 1) * (σ + 1) := ((e.val_fld_2690 _ _).2 Computable.succ Computable.succ).2.1
  have coreArithmeticDef_2748 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * (σ + 1)) := ((e.val_fld_2690 _ _).2 Computable.succ matrix_linear_eq_lem_2250).2.2.1
  refine ⟨fun σ => (σ + 1) ^ ((σ + 1) * (σ + 1)) * (σ + 1) ^ ((σ + 1) * (σ + 1)) + 1, Computable.succ.comp ((e.val_fld_2690 _ _).2 coreArithmeticDef_2748 coreArithmeticDef_2748).2.1, ?_⟩
  intro σ s N n d a b K _ _ F le _ hF H H1
  have d0 := hF.pos
  have H0 := zero_le_one.trans H1
  have linear_recurrence_eq_lem_486 : (s + 1) * d ≤ (σ + 1) * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
  have linear_recurrence_eq_lem_500 : (d + 1) ^ ((s + 1) * N) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos (Nat.mul_le_mul (by omega) (by omega)))
  have linear_recurrence_eq_lem_320 : N ^ ((s + 1) * d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos linear_recurrence_eq_lem_486)
  have linear_recurrence_eq_lem_844 : (s + 1) * d ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := linear_recurrence_eq_lem_486.trans (Nat.lt_pow_self (by omega)).le
  have linear_recurrence_eq_lem_372 : Fintype.card (IsMatrixSumEqPred s N d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Fintype.card_coe _).le.trans ((MatrixLinearNs1176.card s N d).trans linear_recurrence_eq_lem_500)
  beta_reduce
  generalize (σ + 1) ^ ((σ + 1) * (σ + 1)) = A at linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372
  have c1 : (1 : ℝ) ≤ (A * A + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos _)
  refine ⟨fun g h1 h2 α => ⟨(o.matrixSumMatrixDef_20 s N K F).2.2.2.2.2.2.2.2.1 (integralClosure ℤ K).toSubring g (fun α => (h1 α).1) (fun i j => (h2 i j).1) α, fun ι => ?_⟩, fun h => ?_⟩
  · obtain ⟨m1, -, -, -, log_sum_prod_exists_lem⟩ := (o.matrixSumMatrixDef_20 s N K F).2.2.2.2.2.1 ℂ ι
    rw [← coeff_map, m1]
    exact (MatrixLinearNs1176.core_arithmetic_prop_lem_12 (log_sum_prod_exists_lem d hF.matrix_linear_eq_zero_lem_420) H0 (fun α => by rw [coeff_map]; exact (h1 α).2 ι) (fun i j => (h2 i j).2 ι) α).trans
      (PolynomialRingsNs396.up H1 (Nat.cast_le.2 ((Nat.mul_le_mul linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320).trans (Nat.le_succ _))) (Nat.succ_le_succ (linear_recurrence_eq_lem_844.trans (Nat.le_mul_self A))))
  choose u u0 u1 core_arithmetic_eq_lem_20322 using fun α : IsMatrixSumEqPred s N d => (h α.1).1
  have t1 := PolynomialRingsNs396.card_prod_le_lem_22 u1
  refine ⟨∏ α, u α, Finset.prod_pos fun α _ => u0 α, t1.trans ((one_mul _).ge.trans (PolynomialRingsNs396.up H1 c1 (linear_recurrence_eq_lem_372.trans ((Nat.le_mul_self A).trans (Nat.le_succ _))))), fun α => ?_⟩
  rw [coeff_C_mul]
  refine ⟨?_, fun ι => ?_⟩
  · by_cases m : α ∈ IsMatrixSumEqPred s N d
    · obtain ⟨w, hw⟩ := (Finset.dvd_prod_of_mem u (Finset.mem_univ ⟨α, m⟩)).trans (dvd_pow_self _ (Nat.mul_pos s.succ_pos d0).ne')
      have q := (core_arithmetic_eq_lem_20322 ⟨α, m⟩).nsmul w
      rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm w, ← hw, Nat.cast_pow] at q
    · rw [notMem_support_iff.1 fun z => m (hF.matrix_linear_eq_zero_lem_420 z), mul_zero]
      exact isIntegral_zero
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _) ((h α).2 ι) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_succ]
    exact (one_mul _).ge.trans (PolynomialRingsNs396.up H1 c1 (Nat.succ_le_succ (Nat.mul_le_mul linear_recurrence_eq_lem_372 linear_recurrence_eq_lem_844)))

end ProjectiveVarieties.E
