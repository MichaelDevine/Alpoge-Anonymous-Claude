module
public import Proofs.MatrixLinear.IntegralMvpolyPolySum
import Proofs.WittSubspace.IntegralWittSubspaceLePart2
import Proofs.CoreArithmetic.IntegralDerivEq140
import Proofs.WittSubspace.IntegralFinPlaceLog

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

private lemma witt_subspace_eq_lem_3114 (x y : ℤ) (i : Fin 4) :
    matrixLinearDef_1406 x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) := by
  fin_cases i <;> simp [matrixLinearDef_1406]

private lemma deriv_eq_lem_436 (n : ℕ) (φ : ℤ[X]) (x y : ℤ)
    (h_step_hyp_26326 : ((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0) (i : Fin 4) :
    matrixDetDef_4 (matrixLinearDef_1406 x y) (mvpolyPolyDerivDef_42 n φ x y)
        (fun _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      1 / ((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) *
        ![((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((mvpolyPolyDef_66 (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((mvpolyPolyDef_66 (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] i := by
  fin_cases i <;> simp [matrixDetDef_4, Matrix.det_unique, matrixLinearDef_1406, mvpolyPolyDerivDef_42] at h_step_hyp_26326 ⊢ <;> field_simp

theorem witt_subspace_prop_of_deriv_abs_lem {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y R : ℤ} {B E : ℝ} (hm : m ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (heq : mvpolyPolyDef_66 n φ x y = m)
    (h_step_hyp_26326 : mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y ≠ 0) (hR : R ≠ 0)
    (log_height_le_lem_26 : ∀ q : ℤ, q ∣ mvpolyPolyDef_66 (n - 1) (derivative φ) x y → q ∣ mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y → q ∣ R)
    (h_log_height_hyp_54 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |((mvpolyPolyDef_66 (n - 1) (derivative φ) x y : ℤ) : ℝ)|
      |((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℝ)|)
    (h_step_hyp_47216 : IsPrimeSpectrumPropPred6 (coeffDef_28 n φ m) (matrixLinearDef_1406 x y) (mvpolyPolyDerivDef_42 n φ x y) E) :
    ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤ E := by
  classical
  have h_deriv_eq_hyp_12 : x * mvpolyPolyDef_66 (n - 1) (derivative φ) x y + y * mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y =
      (n : ℤ) * m := by
    rw [deriv_eq_lem_140 hn, heq]
  obtain ⟨a, b, ha, hb, hunit, hle⟩ := inf_place_fin_place_exists_of_abs_lem_2 hn hx hy hR h_deriv_eq_hyp_12 log_height_le_lem_26 h_log_height_hyp_54
  have h_deriv_ne_zero_hyp_12 : ((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h_step_hyp_26326
  have hc : 1 / ((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := one_div_ne_zero h_deriv_ne_zero_hyp_12
  have matrix_eq_zero_lem_168 := h_step_hyp_47216 (fun v _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (a v))
    (fun w _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))
    (fun v => by rw [deriv_eq_lem_436 n φ x y h_deriv_ne_zero_hyp_12]; exact mul_ne_zero hc (ha v))
    (fun w => by rw [deriv_eq_lem_436 n φ x y h_deriv_ne_zero_hyp_12]; exact mul_ne_zero hc (hb w))
  have hfin : ∀ w : FinitePlace ℚ, ¬ ((∀ j, coeffDef_28 n φ m j ≠ 0 → w (coeffDef_28 n φ m j) = 1) ∧
      ∃ _ : Unit, w (matrixLinearDef_1406 x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))) ≠ 1) := by
    rintro w ⟨core_arithmetic_eq_lem_7230, -, hs⟩
    apply hs
    rw [witt_subspace_eq_lem_3114]
    refine hunit w ?_
    have hm1 : w (m : ℚ) = 1 := by simpa [coeffDef_28] using core_arithmetic_eq_lem_7230 (.inr 0) (by simpa [coeffDef_28] using hm)
    have hn1 : w (n : ℚ) = 1 := by
      simpa [coeffDef_28] using core_arithmetic_eq_lem_7230 (.inr 1) (by simp [coeffDef_28]; omega)
    push_cast
    rw [map_mul, hn1, hm1, one_mul]
  simp only [hfin, deriv_eq_lem_436 n φ x y h_deriv_ne_zero_hyp_12, ite_false, sub_zero] at matrix_eq_zero_lem_168
  have hrange : (Set.range fun w : FinitePlace ℚ => ![((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((mvpolyPolyDef_66 (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((mvpolyPolyDef_66 (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] (b w)).Finite :=
    (Set.finite_range _).subset (by rintro _ ⟨w, rfl⟩; exact ⟨b w, rfl⟩)
  have hsum := witt_subspace_eq_of_inf_place_fin_place_lem_2 hc _ _ ha hb hrange
  rw [infPlaceFinPlaceFinrankDef, Module.finrank_self, Nat.cast_one, div_one] at hsum
  linarith

end Corollaries.Integral
