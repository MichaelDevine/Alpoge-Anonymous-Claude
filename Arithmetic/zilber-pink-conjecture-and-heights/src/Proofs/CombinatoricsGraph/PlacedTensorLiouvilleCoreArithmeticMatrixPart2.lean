module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart19
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNePart2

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

theorem combinatorics_graph_le_lem_168 {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : IsAbsMatrixLePred (core_arithmetic_prop_of_matrix_log_lem x R₀ e j) 1 := by
  intro k i
  simp only [core_arithmetic_prop_of_matrix_log_lem, of_apply]
  split_ifs
  · have h : |(i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))
    exact_mod_cast h
  · simp
theorem combinatorics_graph_le_lem_318 (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R₀) (x : ℚ) (j : ℕ) :
    (mvpoly_poly_tot_deg_exists_lem y R₀ e).map (core_arithmetic_prop_of_matrix_log_lem x R₀ e j) ≤ matrixDef_310 y R₀ := by
  refine matrix_linear_le_of_matrix_lem_80 fun k i hk => ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by
    by_contra h
    exact hk (by simp [core_arithmetic_prop_of_matrix_log_lem, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine le_of_eq (congrArg _ ?_)
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · rw [show ((k.1 : ℕ) : ℝ) - R₀ = -R₀ by rw [hk', Nat.sub_eq_zero_of_le h.le]; simp, hy.2.1]
    exact le_top
theorem combinatorics_graph_eq_lem_838 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    deriv_sum_eq_of_mvpoly_poly_lem_4 a c q e j i =
      tensorLiouvilleDef_6 c (c / a) R₀ e j * (matrixDef_836 (c / a) R₀ * core_arithmetic_prop_of_matrix_log_lem (c / a) R₀ e j) () i := by
  have hx : (c / a : ℚ) ≠ 0 := div_ne_zero hc ha
  rw [matrix_linear_eq_lem_218 h, Matrix.mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk => by
      simp only [core_arithmetic_prop_of_matrix_log_lem, of_apply]
      rw [if_neg fun h' => hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [matrixDef_836, core_arithmetic_prop_of_matrix_log_lem, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · rw [Nat.choose_eq_zero_of_lt hij]
    simp
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, tensorLiouvilleDef_6, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
theorem log_eq_lem_194 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (tensorLiouvilleDef_6 c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [tensorLiouvilleDef_6]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_zpow, Real.log_zpow]
  push_cast
  ring
variable (d : ConvexMeasureNs62 A) {Γ : A.M.Sub (Fin e)}

theorem combinatorics_graph_lt_of_log_lem {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.ConvexMeasureNs104 Γ)
    (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R₀) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (le : Γ ≤ mvpoly_poly_tot_deg_exists_lem y R₀ e)
    (top : Γ.map (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℚ) c (2 * R₁) e) ⊔ ConvexMeasureNs2026.matrixDef_52 z R₁ = ⊤) {m : ℝ}
    (h_step_hyp_31662 : d.matrixDef_868 (matrixDef_310 y R₀) (matrixDef_836 (c / a) R₀) ≤ y.integrable_integral_eq_of_tendsto_lem * Real.log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.matrixDef_868 (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) (fromCols (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℚ) c (2 * R₁) e) (q • 1)) -
        ConvexMeasureNs826.matrixLinearDef_900 (ConvexMeasureNs2026.matrixDef_52 z R₁) * Real.log q ≤
      ∑ j, IsCoreArithmeticLePred112 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.integrable_integral_eq_of_tendsto_lem) * Real.log (c / a)) -
        d.logAbsSumDef_2 z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) +
        3 * coreArithmeticDef_2634 ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have mvpoly_poly_supp_mem_lem_114 (j : Fin (2 * R₁)) : 0 < tensorLiouvilleDef_6 c (c / a) R₀ e j := by
    unfold tensorLiouvilleDef_6
    positivity
  obtain ⟨q, hq, hn⟩ := core_arithmetic_lt_of_matrix_lem (matrixDef_836 (c / a) R₀) mvpoly_poly_supp_mem_lem_114
  refine ⟨q, hq, ?_⟩
  have h_eq_hyp_2056 := convex_measure_ne_zero_lem_138 polynomial_rings_eq_lem_7266 R₀
  have ht := convex_measure_eq_lem_366 hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) : A.ConvexMeasureNs104 (z.step (R₁ - j)) := abelianHeightsDef_16.2 _
  have polynomial_rings_eq_lem_4394 := core_arithmetic_prop_of_matrix_lem_40 d hΓ h_eq_hyp_2056 ht hU (q := q) (ne_of_gt <| mvpoly_poly_supp_mem_lem_114 ·) (combinatorics_graph_le_lem_168 hx1 ·)
    (fun _ => (matrix_le_lem_6 _ le).trans (combinatorics_graph_le_lem_318 hy _ _))
    (combinatorics_graph_eq_lem_838 (by positivity) (by positivity) he)
    (by rw [matrix_eq_lem_624, matrix_linear_eq_of_matrix_lem_842 hq.ne'.isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem]; exact top)
  simp only [Fintype.card_fin] at polynomial_rings_eq_lem_4394
  rw [show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at polynomial_rings_eq_lem_4394
  rw [ConvexMeasureNs62.logAbsSumDef_2]
  set S₀ := matrixDef_310 y R₀
  set t := matrixDef_836 (c / a) R₀
  have convex_measure_exists_lem_240 : ∀ j : Fin (2 * R₁),
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S₀ (z.step (R₁ - j))) (fromCols (tensorLiouvilleDef_6 c (c / a) R₀ e j • t) (q • 1)) ≤
      IsCoreArithmeticLePred112 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.integrable_integral_eq_of_tendsto_lem) * Real.log (c / a)) -
        (d.matrixDef_590 S₀ t (z.step (R₁ - j)) - ConvexMeasureNs826.matrixLinearDef_900 (z.step (R₁ - j)) * (y.integrable_integral_eq_of_tendsto_lem * Real.log (c / a))) +
        ConvexMeasureNs826.matrixLinearDef_900 (z.step (R₁ - j)) * Real.log q + (m + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) := fun j => by
    have h := log_card_le_lem_16 d h_eq_hyp_2056 ht (hU j) (mvpoly_poly_supp_mem_lem_114 j) hq (hn j)
    rw [Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, log_eq_lem_194 ha hc] at h
    rw [IsCoreArithmeticLePred112]
    linear_combination h + h_step_hyp_31662
  have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => convex_measure_exists_lem_240 j
  rw [sum_mem_lem_2178 R₁ fun s : ℝ =>
    d.matrixDef_590 S₀ t (z.step s) - ConvexMeasureNs826.matrixLinearDef_900 (z.step s) * (y.integrable_integral_eq_of_tendsto_lem * Real.log |((c / a : ℚ) : ℝ)|)]
  simp only [ConvexMeasureNs2026.matrixDef_52, ConvexMeasureNs2026.sum_eq_lem_2432, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end CoreArithmeticNs1568
end PlacedTensorLiouville
