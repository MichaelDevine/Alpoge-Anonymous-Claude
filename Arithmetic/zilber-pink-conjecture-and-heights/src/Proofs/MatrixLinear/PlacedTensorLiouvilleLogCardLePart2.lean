module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleWittSubspace454
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs2276
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
open CoreArithmeticNs3666 (tensorLiouvilleDef_126 convex_measure_eq_lem_500)
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem log_card_le_of_matrix_lem_6 {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.ConvexMeasureNs104 S) (hV : A.ConvexMeasureNs104 V)
    (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : IsAbsMatrixLePred g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S V) (fromCols t (x • (t * g))) ≤ d.matrixDef_868 S t + ConvexMeasureNs826.matrixLinearDef_900 V * Real.log |(x : ℝ)| +
      4 * coreArithmeticDef_2634 (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have h_mem_hyp_4116 := convex_measure_eq_lem_7706 hS hV
  have hle : (V.map (t * g) : A.M.Sub κ) ≤ S.map t := by
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46]; exact CoreArithmeticNs170.Sub.matrix_le_lem_6 t h
  have h1 := matrix_linear_eq_of_mvpoly_poly_lem_4 d hS hV hle hx
  have h2 := card_le_of_matrix_lem_18 d hS h_mem_hyp_4116 (t := t) (t' := fromCols t (t * g))
    (g := fromCols (1 : Matrix ι ι ℚ) g)
    (fun k j => by
      rcases j with i | i
      exacts [by simpa using matrix_abs_lt_lem_80 k i, by simpa using hg k i])
    (by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]; exact sup_le le_rfl h)
    (by rw [Matrix.mul_fromCols, Matrix.mul_one, sub_self, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]; exact le_top)
    (by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_624]; exact sup_eq_left.2 hle)
  simp only [Fintype.card_sum, ← add_assoc, ← two_mul] at h2
  linarith [mono_abs_le_lem_30 (Nat.add_le_add_right (Nat.le_mul_of_pos_left (Fintype.card ι) two_pos)
      (Fintype.card ι')),
    combinatorics_graph_le_lem_294 (2 * Fintype.card ι + Fintype.card ι')]
theorem matrix_linear_eq_of_matrix_lem_82 (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι' ℚ) :
    d.matrixDef_868 (combinatoricsGraphDef_24 e S) t = d.matrixDef_868 S (t.submatrix id e) := by
  simpa [Matrix.submatrix_submatrix] using d.matrix_linear_eq_of_matrix_lem_244 e (Equiv.refl κ) hS (t.submatrix id e)
def matrixLinearDef_1076 (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev tower (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

private def matrixLogAbsDef (n : ℕ) : Matrix (Fin (n + 1)) Unit ℚ :=
  fun i _ => if i = Fin.last n then 1 else 0

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem log_abs_eq_lem_30 (hU : A.ConvexMeasureNs104 (U 0)) (hr : r 0 ≠ 0) :
    d.matrixDef_868 (tower U 0) (row r 0) = ConvexMeasureNs826.matrixLinearDef_900 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e : tower U 0 = combinatoricsGraphDef_24 (Equiv.ofUnique Unit (Fin 1)) (U 0) := submodule_iff_lem_212 fun y => by
    rw [matrix_linear_iff_lem_502, matrix_linear_iff_lem_1054]
    simp [Fin.forall_fin_one]
  have artin_galois_le_lem_3434 : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by ext; simp [row]
  rw [e, matrix_linear_eq_of_matrix_lem_82 d _ hU, artin_galois_le_lem_3434, d.matrix_linear_eq_of_matrix_lem_562 hU _ hr, d.matrix_eq_zero_lem_36 hU, CoreArithmeticNs170.Sub.matrix_eq_lem, zero_add]
theorem log_abs_le_lem_72 (hU : ∀ i, A.ConvexMeasureNs104 (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) :
    d.matrixDef_868 (tower U (n + 1)) (row r (n + 1)) ≤ d.matrixDef_868 (tower U n) (row r n) +
      ConvexMeasureNs826.matrixLinearDef_900 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * coreArithmeticDef_2634 (2 * (n + 1) + 1) := by
  classical
  have hS : A.ConvexMeasureNs104 (tower U n) := matrix_linear_prop_lem_1896 fun j => hU j
  have h_step_hyp_4030 : tower U (n + 1) = combinatoricsGraphDef_24 (matrixLinearDef_1076 (n + 1)) (matrix_linear_prop_lem_1388 (tower U n) (U (n + 1))) := by
    refine submodule_iff_lem_212 fun y => ?_
    rw [matrix_linear_iff_lem_502, Fin.forall_fin_succ', matrix_linear_iff_lem_1054]
    simp only [matrix_linear_prop_lem_1388, matrix_linear_iff_lem_678, matrix_linear_iff_lem_502]
    simp [matrixLinearDef_1076]
  have artin_galois_le_lem_3434 : (row r (n + 1)).submatrix id (matrixLinearDef_1076 (n + 1)) =
      fromCols (row r n) (x • (row r n * matrixLogAbsDef n)) := by
    ext _ (i | _) <;> simp [row, matrixLinearDef_1076, matrixLogAbsDef, Matrix.mul_apply, hr]
  have hnorm : IsAbsMatrixLePred (matrixLogAbsDef n) 1 := fun i _ => by unfold matrixLogAbsDef; split_ifs <;> simp
  have mvpoly_poly_coeff_eq_lem_106 : ((U (n + 1)).map (matrixLogAbsDef n) : A.M.Sub (Fin (n + 1))) ≤ tower U n := by
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    refine matrix_linear_iff_lem_502.2 fun j => ?_
    by_cases hj : j = Fin.last n
    · subst hj
      have e : (fun _ : Unit => arithmeticAction A.M.W (matrixLogAbsDef n) v (Fin.last n)) = v :=
        funext fun u => by cases u; simp [matrix_sum_iff_lem_12, matrixLogAbsDef]
      rw [e]
      simpa using anti (Nat.le_succ n) core_arithmetic_eq_lem_15176
    · have e : (fun _ : Unit => arithmeticAction A.M.W (matrixLogAbsDef n) v j) = 0 :=
        funext fun u => by simp [matrix_sum_iff_lem_12, matrixLogAbsDef, hj]
      rw [e]
      exact Submodule.zero_mem _
  rw [h_step_hyp_4030, matrix_linear_eq_of_matrix_lem_82 d _ (convex_measure_eq_lem_7706 hS (hU _)), artin_galois_le_lem_3434]
  have := log_card_le_of_matrix_lem_6 d hS (hU (n + 1)) (row r n) hnorm mvpoly_poly_coeff_eq_lem_106 hx
  simp only [Fintype.card_fin, Fintype.card_unit] at this
  exact this
theorem log_abs_sum_le_lem (hU : ∀ i, A.ConvexMeasureNs104 (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0)
    (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.matrixDef_868 (tower U n) (row r n) ≤ ConvexMeasureNs826.matrixLinearDef_900 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, ConvexMeasureNs826.matrixLinearDef_900 (U (i + 1))) * Real.log |(x : ℝ)| +
      n * (4 * coreArithmeticDef_2634 (2 * n + 1)) := by
  induction n with
  | zero => rw [log_abs_eq_lem_30 d (hU 0) hr₀]; simp
  | succ n ih =>
    have step := log_abs_le_lem_72 d hU anti hr hx n
    have hm : (n : ℝ) * (4 * coreArithmeticDef_2634 (2 * n + 1)) ≤ n * (4 * coreArithmeticDef_2634 (2 * (n + 1) + 1)) := by
      have := mono_abs_le_lem_30 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)
      gcongr
    rw [Finset.sum_range_succ]
    push_cast at step hm ⊢
    nlinarith [step, ih, hm]
theorem sum_mem_lem_1156 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    ∑ i ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.integrable_integral_eq_of_tendsto_lem := by
  have h := hz.integral_eq_lem_234
  rw [A.mass, mul_one] at h
  rw [← Finset.sum_range_reflect, add_comm (R : ℝ), h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  rw [show 2 * R - 1 - j + 1 = 2 * R - j by omega, Nat.cast_sub hj.le]
  push_cast
  ring
theorem log_abs_le_lem_158 (R : ℕ) :
    (2 * R : ℕ) * (4 * coreArithmeticDef_2634 (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  unfold coreArithmeticDef_2634
  push_cast
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) ≤ 4 * Real.log (2 * R) := by
    have e : 4 * Real.log (2 * (R : ℝ)) = Real.log ((2 * R) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have h3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ R)
    nlinarith
  have key := mul_le_mul (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) hL h_le_hyp_4022 (by positivity)
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * R)
  nlinarith
theorem log_abs_le_lem_44 {z : A.M.F} {R : ℕ} (hfin : A.ConvexMeasureReductionNs2 z) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) (hx : 1 ≤ |x|) :
    d.matrixDef_868 (matrixDef_310 z R) (matrixDef_836 x R) ≤
      z.integrable_integral_eq_of_tendsto_lem * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  refine (log_abs_sum_le_lem d (U := fun i => z.step (((i : ℕ) : ℝ) - R))
    (r := fun i => x ^ ((i : ℤ) - R)) (fun i => hfin.2 _)
    (fun i j hij => z.anti (sub_le_sub_right (Nat.cast_le.2 hij) _)) (zpow_ne_zero _ hx0)
    (fun i => by
      rw [show ((i + 1 : ℕ) : ℤ) - R = ((i : ℤ) - R) + 1 by push_cast; ring, zpow_add_one₀ hx0,
        mul_comm])
    hx (2 * R)).trans ?_
  have h0 : ConvexMeasureNs826.matrixLinearDef_900 (z.step (((0 : ℕ) : ℝ) - R)) = 1 := by
    rw [Nat.cast_zero, zero_sub, hz.2.1, ConvexMeasureNs826.card_eq_lem_38, A.mass]; simp
  have hl : Real.log |((x ^ (((0 : ℕ) : ℤ) - R) : ℚ) : ℝ)| = -R * Real.log |(x : ℝ)| := by
    rw [Rat.cast_zpow, abs_zpow, Real.log_zpow]; push_cast; ring
  rw [h0, hl, sum_mem_lem_1156 hz]
  linarith [log_abs_le_lem_158 R]
theorem convex_measure_eq_lem_366 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) (hx : x ≠ 0) :
    ((matrixDef_310 z R).map (matrixDef_836 x R) : A.M.Sub Unit) = ⊤ := by
  classical
  unfold MatrixLinearNs110.matrixDef_310
  refine le_antisymm (fun _ _ => submodule_iff_lem_4 _) fun w _ => ?_
  refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨fun i => if i = 0 then (x ^ (R : ℤ)) • w () else 0,
    matrix_linear_iff_lem_502.2 fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have e : (((0 : Fin (2 * R + 1)) : ℕ) : ℝ) - R = -R := by simp
      rw [e, hz.2.1]
      exact submodule_iff_lem_4 _
    · simp only [hj, ↓reduceIte]
      exact Submodule.zero_mem _
  · funext u
    cases u
    simp [matrix_sum_iff_lem_12, matrixDef_836, smul_smul, inv_mul_cancel₀ (pow_ne_zero R hx)]
end CoreArithmeticNs2276
end PlacedTensorLiouville
