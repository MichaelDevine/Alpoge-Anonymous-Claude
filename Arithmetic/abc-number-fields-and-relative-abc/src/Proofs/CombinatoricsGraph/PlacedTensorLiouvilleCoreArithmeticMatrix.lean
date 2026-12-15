module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEq
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixLinearIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} {y z : A.M.F} {R₀ R₁ e : ℕ}

def core_arithmetic_prop_of_matrix_log_lem (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def tensorLiouvilleDef_6 (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem combinatorics_graph_le_lem_168 {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : IsAbsMatrixLePred (core_arithmetic_prop_of_matrix_log_lem x R₀ e j) 1 := fun k i => by
  rw [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_le, core_arithmetic_prop_of_matrix_log_lem, of_apply]
  split_ifs
  · have h₁ : (i.1.choose j : ℚ) ≤ 2 ^ e := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le)
    have hx₀ : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ h₁ (by positivity))).trans
      (pow_le_one₀ hx₀ (inv_le_one_of_one_le₀ hx))
  · simp

theorem combinatorics_graph_le_lem_318 (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R₀) (x : ℚ) (j : ℕ) : (mvpoly_poly_tot_deg_exists_lem y R₀ e).map (core_arithmetic_prop_of_matrix_log_lem x R₀ e j) ≤ matrixDef_310 y R₀ := by
  refine matrix_linear_le_of_matrix_lem_80 fun k i h => ?_
  have hk : k.1 = 2 * R₀ - i.1 := by_contra fun hk => h (ite_eq_right hk)
  rcases le_total i.1 (2 * R₀) with hi | hi
  · refine y.anti (le_of_eq ?_)
    rw [hk, Nat.cast_sub hi]
    push_cast
    ring
  · rw [hk, Nat.sub_eq_zero_of_le hi, Nat.cast_zero, zero_sub, hy.2.1]
    exact le_top

theorem combinatorics_graph_eq_lem_838 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    deriv_sum_eq_of_mvpoly_poly_lem_4 a c q e j i = tensorLiouvilleDef_6 c (c / a) R₀ e j * (matrixDef_836 (c / a) R₀ * core_arithmetic_prop_of_matrix_log_lem (c / a) R₀ e j) () i := by
  have hx : c / a ≠ 0 := div_ne_zero hc ha
  rw [matrix_linear_eq_lem_218 h, mul_apply, Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩
    (fun k _ hk => by rw [core_arithmetic_prop_of_matrix_log_lem, of_apply, ite_eq_right fun e => hk (Fin.ext e), mul_zero]) (by simp),
    core_arithmetic_prop_of_matrix_log_lem, of_apply, ite_eq_left rfl, matrixDef_836, tensorLiouvilleDef_6]
  rcases lt_or_ge i.1 j.1 with hij | hij
  · simp [Nat.choose_eq_zero_of_lt hij]
  have e₁ : a ^ (i.1 - j.1) = c ^ ((i : ℤ) - j) * (c / a) ^ ((j : ℤ) - i) := by
    rw [← neg_sub (i : ℤ), _root_.zpow_neg, ← _root_.inv_zpow, ← mul_zpow, inv_div, mul_div_cancel₀ _ hc,
      ← Nat.cast_sub hij, zpow_natCast]
  have e₂ : c ^ ((e : ℤ) - 1 - j) = c ^ ((i : ℤ) - j) * c ^ (e - 1 - i.1) := by
    rw [← zpow_natCast, ← zpow_add₀ hc]
    congr 1
    omega
  have e₃ : (c / a) ^ ((j : ℤ) - i) = (c / a) ^ ((j : ℤ) - R₀) * (c / a) ^ (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀) *
      (c / a)⁻¹ ^ (i.1 - 2 * R₀) := by
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hx, ← zpow_add₀ hx]
    congr 1
    omega
  rw [e₁, e₂, e₃]
  field_simp

theorem log_eq_lem_194 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (tensorLiouvilleDef_6 c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [tensorLiouvilleDef_6]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_zpow, Real.log_zpow]
  push_cast
  rfl

variable (d : ConvexMeasureNs62 A) {Γ : A.M.Sub (Fin e)}

theorem combinatorics_graph_lt_of_log_lem {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.ConvexMeasureNs104 Γ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y)
    (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R₀) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (le : Γ ≤ mvpoly_poly_tot_deg_exists_lem y R₀ e)
    (top : Γ.map (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℚ) c (2 * R₁) e) ⊔ ConvexMeasureNs2026.matrixDef_52 z R₁ = ⊤) {m : ℝ}
    (h_step_hyp_31662 : d.matrixDef_868 (matrixDef_310 y R₀) (matrixDef_836 (c / a) R₀) ≤ y.integrable_integral_eq_of_tendsto_lem * Real.log (c / a) + m) : ∃ q : ℚ, 0 < q ∧
    d.matrixDef_868 (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) (fromCols (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℚ) c (2 * R₁) e) (q • 1)) -
        ConvexMeasureNs826.matrixLinearDef_900 (ConvexMeasureNs2026.matrixDef_52 z R₁) * Real.log q ≤
      ∑ j, IsCoreArithmeticLePred112 z R₁ j * (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.integrable_integral_eq_of_tendsto_lem) * Real.log (c / a)) -
        d.logAbsSumDef_2 z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) +
        3 * coreArithmeticDef_2634 ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have pos : ∀ j : Fin (2 * R₁), 0 < tensorLiouvilleDef_6 c (c / a) R₀ e j := fun j => by rw [tensorLiouvilleDef_6]; positivity
  have combinatorics_graph_eq_lem_462 := convex_measure_eq_lem_366 hy (x := c / a) (by positivity)
  obtain ⟨q, hq, hn⟩ := core_arithmetic_lt_of_matrix_lem (matrixDef_836 (c / a) R₀) pos
  refine ⟨q, hq, ?_⟩
  have mon := core_arithmetic_prop_of_matrix_lem_40 d hΓ (convex_measure_ne_zero_lem_138 polynomial_rings_eq_lem_7266 R₀) combinatorics_graph_eq_lem_462 (U := fun j : Fin (2 * R₁) => z.step (R₁ - j))
    (fun j => abelianHeightsDef_16.2 _) (q := q) (fun j => (pos j).ne') (fun j => combinatorics_graph_le_lem_168 hx j)
    (fun j => (matrix_le_lem_6 _ le).trans (combinatorics_graph_le_lem_318 hy _ j))
    (combinatorics_graph_eq_lem_838 (by positivity) (by positivity) he)
    (by rw [matrix_eq_lem_624, matrix_linear_eq_of_matrix_lem_842 hq.ne'.isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem]; exact top)
  have polynomial_rings_eq_lem_4394 := Finset.sum_le_sum fun (j : Fin (2 * R₁)) (_ : j ∈ Finset.univ) =>
    log_card_le_lem_16 d (convex_measure_ne_zero_lem_138 polynomial_rings_eq_lem_7266 R₀) combinatorics_graph_eq_lem_462 (abelianHeightsDef_16.2 (R₁ - j)) (pos j) hq (hn j)
  have b : d.logAbsSumDef_2 z y R₁ R₀ (c / a) = ∑ j : Fin (2 * R₁), (d.matrixDef_590 (matrixDef_310 y R₀) (matrixDef_836 (c / a) R₀)
      (z.step (R₁ - j)) - (1 - IsCoreArithmeticLePred112 z R₁ j) * (y.integrable_integral_eq_of_tendsto_lem * Real.log (c / a))) := by
    rw [ConvexMeasureNs62.logAbsSumDef_2, sum_mem_lem_2178 R₁ fun i => d.matrixDef_590 (matrixDef_310 y R₀) (matrixDef_836 (c / a) R₀) (z.step i) -
      ConvexMeasureNs826.matrixLinearDef_900 (z.step i) * (y.integrable_integral_eq_of_tendsto_lem * Real.log |((c / a : ℚ) : ℝ)|), abs_of_pos (by positivity)]
    simp only [IsCoreArithmeticLePred112, sub_sub_cancel, Rat.cast_div, Rat.cast_natCast]
  simp only [Fintype.card_fin] at mon polynomial_rings_eq_lem_4394
  rw [show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring] at polynomial_rings_eq_lem_4394
  have count : 2 * R₁ * (m + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) = ∑ _j : Fin (2 * R₁), (m + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
  rw [ConvexMeasureNs2026.matrixDef_52, ConvexMeasureNs2026.sum_eq_lem_2432, Finset.sum_mul, b, count, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    sub_le_iff_le_add, add_right_comm, ← Finset.sum_add_distrib]
  refine mon.trans (add_le_add (polynomial_rings_eq_lem_4394.trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
  rw [log_eq_lem_194 ha hc, IsCoreArithmeticLePred112]
  linarith

end CoreArithmeticNs1568
end PlacedTensorLiouville
