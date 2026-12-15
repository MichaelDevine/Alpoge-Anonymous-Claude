import Proofs.CoreArithmetic.CoreArithmeticNs306TensorPower

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862.CoreArithmeticNs306
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven Equiv

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {v : Valuation F Γ}
  {b : Fin 4 → F} {κ t : F}

section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ} (hD : ∀ g ∈ O, D g ∈ O) (hl : lam D b ∈ O)
  (ho : matrix_linear_le_lem_2040 D b ∈ O) (hκ : κ ∈ O) (h7 : (7 : F)⁻¹ ∈ O) (hw : wt b ∈ O)
include hD hl ho hκ h7 hw in
omit [CharZero F] in
theorem matrixDef_8 : ConvexMeasureNs736 D b ∈ O ∧ PolynomialRingsNs8 D b κ ∈ O := by
  have a1 := hD _ hl
  have a2 := hD _ ho
  simp only [ConvexMeasureNs736, PolynomialRingsNs8, MatrixLinearNs332, coreArithmeticDef_1504, div_eq_mul_inv]
  exact ⟨by vr, by vr⟩
end

omit [CharZero F] in
theorem ncard_supp_eq_zero_of_lin_indep_lem {R : Subalgebra K F} [CharZero K] (hD : ∀ g ∈ R, D g ∈ R) (hb : ∀ i, b i ∈ R ∧ (b i)⁻¹ ∈ R)
    (hκ : κ ∈ R) : (matrix_linear_le_lem_2040 D b + κ) ^ 7 ∈ R ∧ artin_galois_exists_lem_268 D b κ ∈ R ∧ ConvexMeasureNs736 D b ∈ R ∧ PolynomialRingsNs8 D b κ ∈ R := by
  have r : ∀ i j, b i / b j ∈ R := fun i j => div_eq_mul_inv (b i) _ ▸ mul_mem (hb i).1 (hb j).2
  have o : ∀ i j, artinGaloisDef_26 D (b i / b j) ∈ R := fun i j => by
    rw [artinGaloisDef_26, div_eq_mul_inv (D _), inv_div]; exact mul_mem (hD _ (r i j)) (r j i)
  have a : (matrix_linear_le_lem_2040 D b + κ) ^ 7 ∈ R := pow_mem (add_mem (o 0 1) hκ) 7
  refine ⟨a, ?_, matrixDef_8 hD (o 1 3) (o 0 1) hκ (by simpa only [map_inv₀, map_ofNat] using R.algebraMap_mem (7 : K)⁻¹) ?_⟩
  · rw [artin_galois_exists_lem_268, div_eq_mul_inv (_ * _), inv_div]
    exact mul_mem (mul_mem (mul_mem (r 0 3) (r 1 3)) (r 3 2)) a
  · rw [wt, div_eq_mul_inv (_ ^ 2), ← inv_pow, inv_div]
    exact mul_mem (r 0 1) (mul_mem (pow_mem (r 1 3) 2) (pow_mem (r 3 2) 3))

variable (core_arithmetic_eq_lem_15176 : Place K v) (ht : IsPolynomialRingsIffPred48 (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring)
  (hb : ∀ i, b i ≠ 0) (hκ : κ ∈ v.valuationSubring)

include hE in
omit [CharZero F] in
theorem val_eq_zero_lem_14 {g : F} (h : v g = 1) : artinGaloisDef_26 D g ∈ v.valuationSubring := by
  rw [artinGaloisDef_26, div_eq_mul_inv]; exact mul_mem (hE g h.le) (complex_analytic_prop_lem_94 h)

include core_arithmetic_eq_lem_15176 ht hE hb hκ
omit [CharZero F] in
theorem core_arithmetic_le_lem_168 (h2 : v (b 2 / b 3) = 1) (h : ∀ i, IsPolynomialRingsIffPred48 (v (b i / b 3)) = 0 ∨ 7 ≤ IsPolynomialRingsIffPred48 (v (b i / b 3))) :
    v (artin_galois_exists_lem_268 D b κ) ≤ 1 := by
  have n := fun i => div_ne_zero (hb i) (hb 3)
  have p := fun i => artin_galois_exists_lem_16 (E := D) core_arithmetic_eq_lem_15176 ht hE (n i) (Int.toNat_of_nonneg (by have := h i; omega)).symm
  have le : ∀ i, v (b i / b 3) ≤ 1 := fun i => (abs_iff_lem_166 core_arithmetic_eq_lem_15176).2 (by have := h i; omega)
  have e : matrix_linear_le_lem_2040 D b = artinGaloisDef_26 D (b 0 / b 3) - artinGaloisDef_26 D (b 1 / b 3) := by
    rw [matrix_linear_le_lem_2040, core_arithmetic_ne_zero_lem_718 (hb 0) (hb 1), core_arithmetic_ne_zero_lem_718 (hb 0) (hb 3), core_arithmetic_ne_zero_lem_718 (hb 1) (hb 3)]; ring
  have a : v (t * (matrix_linear_le_lem_2040 D b + κ)) ≤ 1 := by
    rw [e, mul_add, mul_sub]
    exact (add_mem (sub_mem (p 0).2.2.2.1 (p 1).2.2.2.1) (mul_mem (p 0).1.le hκ) : _ ∈ v.valuationSubring)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ i, 7 ≤ IsPolynomialRingsIffPred48 (v (b i / b 3)) → v (b i / b 3) * v (matrix_linear_le_lem_2040 D b + κ) ^ 7 ≤ 1 := fun i z => by
    rw [(p i).2.1]
    refine (mul_le_mul' (pow_le_pow_of_le_one zero_le' (p i).1.le (show 7 ≤ _ by omega)) le_rfl).trans ?_
    rw [← mul_pow, ← map_mul]
    exact pow_le_one₀ zero_le' a
  rw [artin_galois_exists_lem_268, map_mul, map_div₀ v (_ * _), map_mul, map_pow, h2, div_one]
  rcases h 0 with z0 | z0
  · rw [mul_assoc]
    refine mul_le_one' (le 0) ((h 1).elim (fun matrix_linear_mem_lem_1776 => mul_le_one' (le 1) (pow_le_one₀ zero_le' ?_)) (matrix_linear_mem_of_mvpoly_poly_lem_134 1))
    rw [e]
    exact (add_mem (sub_mem (val_eq_zero_lem_14 hE (core_arithmetic_iff_lem_882 core_arithmetic_eq_lem_15176 (n 0) z0)) (val_eq_zero_lem_14 hE (core_arithmetic_iff_lem_882 core_arithmetic_eq_lem_15176 (n 1) matrix_linear_mem_lem_1776))) hκ :
      _ ∈ v.valuationSubring)
  · rw [mul_right_comm]
    exact mul_le_one' (matrix_linear_mem_of_mvpoly_poly_lem_134 0 z0) (le 1)

theorem core_arithmetic_exists_lem_1142 (h1 : v (b 1 / b 3) = 1) (h2 : v (b 2 / b 3) = 1)
    (h : IsPolynomialRingsIffPred48 (v (b 0 / b 1)) = 0 ∨ 7 ≤ IsPolynomialRingsIffPred48 (v (b 0 / b 1))) : v (PolynomialRingsNs8 D b κ) ≤ 1 ∧
    (v (PolynomialRingsNs8 D b κ) = 1 → IsPolynomialRingsIffPred48 (v (b 0 / b 1)) = 0 ∨ IsPolynomialRingsIffPred48 (v (b 0 / b 1)) = 8) ∧
    (IsPolynomialRingsIffPred48 (v (b 0 / b 1)) = 8 → v (lam D b) = 1 → (∃ c : K, v (b 1 / b 3 - algebraMap K F c) < 1) →
      v (MatrixLinearNs332 D b 1 - coreArithmeticDef_1504 D b κ - MatrixLinearNs766 D b) < v (MatrixLinearNs766 D b)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, IsPolynomialRingsIffPred48 (v (b 0 / b 1)) = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have matrixLinearDef_936 := div_ne_zero (hb 0) (hb 1)
  have l : lam D b ∈ v.valuationSubring := val_eq_zero_lem_14 hE h1
  have l' := hE _ l
  have val_mem_lem_44 : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using val_ne_zero_lem_66 core_arithmetic_eq_lem_15176 7
  obtain ⟨a1, a2, a3⟩ := lead core_arithmetic_eq_lem_15176 ht hE matrixLinearDef_936 hm (X := MatrixLinearNs332 D b 1 - coreArithmeticDef_1504 D b κ) l
    (show lam D b ^ 2 - D (lam D b) - 12 * 7⁻¹ * lam D b * κ ∈ _ by vr)
    (show -(6 * 7⁻¹ * lam D b * κ ^ 2) ∈ _ by vr) (by simp only [MatrixLinearNs332, coreArithmeticDef_1504, matrix_linear_le_lem_2040]; ring) (by omega)
  have e : v (PolynomialRingsNs8 D b κ) = v (b 0 / b 1 * (MatrixLinearNs332 D b 1 - coreArithmeticDef_1504 D b κ) ^ 4) := by
    rw [PolynomialRingsNs8, wt, map_mul, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow v _ 3, h1, h2, map_mul]; simp
  rw [e, hm]
  refine ⟨a1, fun z => (Classical.em (m = 0)).imp (by omega) fun y => by have := a2 y z; omega, ?_⟩
  rintro val_fld_5732 l1 ⟨c, hc⟩
  obtain rfl : m = 8 := by omega
  refine (a3 rfl (.inl ?_)).1
  have d1 : v (D (b 1 / b 3 - algebraMap K F c)) = 1 := by
    rw [lam, artinGaloisDef_26, map_div₀, h1, div_one] at l1
    rwa [map_sub, D.map_algebraMap, sub_zero]
  generalize b 1 / b 3 - algebraMap K F c = s at hc d1
  have s0 : s ≠ 0 := fun z => by simp [z] at d1
  have t0 : t ≠ 0 := fun z => by simp [z, combinatorics_graph_eq_zero_lem_506] at ht
  have artin_galois_eq_lem_252 := (abs_iff_lem_166 core_arithmetic_eq_lem_15176).1 hc.le
  have s1 : IsPolynomialRingsIffPred48 (v s) = 1 := by
    have p : v (t * artinGaloisDef_26 D s) ≤ 1 := (artin_galois_exists_lem_16 (E := D) core_arithmetic_eq_lem_15176 ht hE s0 (Int.toNat_of_nonneg artin_galois_eq_lem_252).symm).2.2.2.1
    rw [artinGaloisDef_26, map_mul, map_div₀, d1, mul_one_div, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 s0)),
      artin_galois_le_lem_3524 core_arithmetic_eq_lem_15176 t0 s0, ht] at p
    have : IsPolynomialRingsIffPred48 (v s) ≠ 0 := fun z => hc.ne (core_arithmetic_iff_lem_882 core_arithmetic_eq_lem_15176 s0 z)
    omega
  have f1 : v (b 0 / b 1 / s ^ 8) = 1 :=
    matrix_lt_lem_42 (pow_ne_zero 8 s0) (by rw [map_pow]; exact (artin_galois_exists_lem_16 (E := D) core_arithmetic_eq_lem_15176 s1 hE matrixLinearDef_936 hm).2.1)
  have c1 : ∀ n : ℕ, n ≠ 0 → v (n : F) = 1 := fun n z =>
    core_arithmetic_iff_lem_882 core_arithmetic_eq_lem_15176 (Nat.cast_ne_zero.2 z) (by simpa using core_arithmetic_eq_lem_15176.2 (n : K))
  have matrix_linear_prop_lem_1058 : v (8 * D s) = 1 := by rw [map_mul, d1, mul_one]; simpa using c1 8 (by norm_num)
  have h_step_hyp_13558 : v 56 = 1 := by simpa using c1 56 (by norm_num)
  have matrix_linear_le_lem_1054 : v (s * artinGaloisDef_26 D (b 0 / b 1)) = 1 := by
    have : s * artinGaloisDef_26 D (b 0 / b 1) = 8 * D s + s * artinGaloisDef_26 D (b 0 / b 1 / s ^ 8) := by
      rw [core_arithmetic_ne_zero_lem_718 matrixLinearDef_936 (pow_ne_zero 8 s0), artinGaloisDef_26, artinGaloisDef_26, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp; ring
    rw [this, Valuation.map_add_eq_of_lt_left, matrix_linear_prop_lem_1058]
    rw [matrix_linear_prop_lem_1058, map_mul]
    exact (drop rfl (val_eq_zero_lem_14 hE f1)).trans_lt hc
  rw [show b 0 / b 1 * (lam D b * artinGaloisDef_26 D (b 0 / b 1) ^ 2 / 56) ^ 4 =
    b 0 / b 1 / s ^ 8 * (lam D b * (s * artinGaloisDef_26 D (b 0 / b 1)) ^ 2 / 56) ^ 4 by field_simp, map_mul, map_pow,
    map_div₀ v (_ * _), map_mul, map_pow, f1, l1, matrix_linear_le_lem_1054, h_step_hyp_13558]
  simp

end Arithmetic2.CoreArithmeticNs862.CoreArithmeticNs306
