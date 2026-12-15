import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix804
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522PolynomialRingsEqPart2
import Proofs.ComplexAnalytic.CoreArithmeticNs2522AnalyticEqDiff

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem abs_eq_lem_1052 (t : Option (matrixDef_580 g)) : ConvexMeasureNs1542 (matrixDef_804 t) := by
  cases t with
  | none => exact abs_sum_le_lem_190 (none : Option (Fin g))
  | some p =>
    intro x
    have h := abs_sum_le_of_matrix_norm_lem (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [matrixDef_804, single_mulVec, artinGaloisDef_132, dotProduct, Function.update_apply] using h

theorem sum_eq_lem_1056 (a : V (Fin g)) (t : Option (matrixDef_580 g)) : matrixMatrixDef_232 Ω a t =
    ∑' l, (t.elim 1 fun p => IsIdealCardAbsExistsPred a l p.1.1 * IsIdealCardAbsExistsPred a l p.1.2) * term Ω a l := by
  rw [matrixMatrixDef_232, combinatorics_graph_eq_of_sum_lem_50]
  refine tsum_congr fun l => ?_
  cases t <;> simp [matrixDef_804, IsIdealCardAbsExistsPred]

theorem core_arithmetic_eq_lem_7624 (h : Ω.IsSymm) (a : V (Fin g)) : matrixMatrixDef_232 Ω a none = CoreArithmeticNs1748 Ω a := by
  rw [sum_eq_lem_1056, ← matrix_linear_eq_lem_10374 h, exp_norm_sum_eq_lem]
  rfl

theorem core_arithmetic_eq_lem_21730 (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (t : Option (matrixDef_580 g)) :
    matrixMatrixDef_232 Ω (a + polynomial_rings_ne_zero_of_matrix_abs_lem l) t = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l)) * matrixMatrixDef_232 Ω a t := by
  rw [sum_eq_lem_1056, sum_eq_lem_1056, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => IsIdealCardAbsExistsPred a n p.1.1 * IsIdealCardAbsExistsPred a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : IsIdealCardAbsExistsPred (a + polynomial_rings_ne_zero_of_matrix_abs_lem l) n = IsIdealCardAbsExistsPred a (n + l.1) := by
    funext i; simp [IsIdealCardAbsExistsPred, polynomial_rings_ne_zero_of_matrix_abs_lem]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + polynomial_rings_ne_zero_of_matrix_abs_lem l).1 i) ⬝ᵥ artinGaloisDef_132 (a + polynomial_rings_ne_zero_of_matrix_abs_lem l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ artinGaloisDef_132 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, artinGaloisDef_132, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← matrix_linear_eq_lem_4958, ← add_assoc, matrix_linear_eq_lem_4958 _ (2 * _),
    sum_prod_mem_lem_78, mul_one, add_left_comm]

theorem norm_le_lem_460 {R : ℕ} (hR : R ≠ 0) (h : MatrixLinearNs242 (1 / R) Ω) (a : V (Fin g))
    (t : Option (matrixDef_580 g)) : ‖matrixMatrixDef_232 Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : WittSubspaceWeightNs2 R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, matrixMatrixDef_162] using h1
  have h2 := k.exp_norm_abs_le_lem_20 (abs_eq_lem_1052 t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [matrixMatrixDef_232] using h2

theorem abs_ne_zero_lem_282 (b : MatrixLinearNs1568 (Fin g) M) : coreArithmeticDef_2526 b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [coreArithmeticDef_2526, ex, ← exp_nat_mul, ← sum_prod_mem_lem_78 (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)), ex]
  congr 1
  simp only [dotProduct, artinGaloisDef_132, IsConvexMeasureExistsPred2]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem core_arithmetic_eq_lem_17210 (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_668 M Ω b = coreArithmeticDef_2526 b * mvpoly_poly_ideal_eq_zero_lem_10 Ω (IsConvexMeasureExistsPred2 b) none := by
  rw [exp_norm_sum_eq_lem, matrixDef_668, matrixDef_362, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l := by
    funext j; simp [IsIdealCardAbsExistsPred, IsConvexMeasureExistsPred2]
  simp only [e]
  rw [Option.elim_none, one_mul, coreArithmeticDef_2526, term, ← matrix_linear_eq_lem_4958, ex, mul_add, mul_add, add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, IsIdealCardAbsExistsPred, artinGaloisDef_132, IsConvexMeasureExistsPred2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem core_arithmetic_eq_lem_9660 (h : Ω.IsSymm) (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_668 M Ω b = coreArithmeticDef_2526 b * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) := by
  rw [core_arithmetic_eq_lem_17210, matrix_linear_eq_lem_10374 h]

private theorem core_arithmetic_eq_lem_19788 (h : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) M) (p : matrixDef_580 g) :
    matrixDef_464 M Ω b p = coreArithmeticDef_2526 b * matrixMatrixDef_232 Ω (IsConvexMeasureExistsPred2 b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ matrixDef_632 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [matrixDef_632, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((has_deriv_sum_eq_of_matrix_lem_8 h.2 (matrixDef_632 p) (IsConvexMeasureExistsPred2 b)).const_mul (coreArithmeticDef_2526 b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [matrixDef_464, core_arithmetic_eq_lem_17210, h1, sum_eq_lem_1056, Option.elim_some]
  field_simp

theorem prod_eq_lem_154 (h : MatrixLinearNs1282 Ω) (f : Frame g M) :
    matrixDetMatrixDef_8 M Ω f = (∏ i, coreArithmeticDef_2526 (f i)) * detMatrixDef_2 Ω fun i => IsConvexMeasureExistsPred2 (f i) := by
  rw [matrixDetMatrixDef_8, detMatrixDef_2, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [core_arithmetic_eq_lem_9660 h.1, core_arithmetic_eq_lem_7624 h.1]
  | some p => simp [core_arithmetic_eq_lem_19788 h]

end CoreArithmeticNs2522
