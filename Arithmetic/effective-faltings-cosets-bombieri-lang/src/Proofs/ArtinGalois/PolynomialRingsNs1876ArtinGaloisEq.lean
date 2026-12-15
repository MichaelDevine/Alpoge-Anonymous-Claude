module
public import Proofs.PolynomialRings.PolynomialRingsNs1876PolynomialRings1020
public import Proofs.PolynomialRings.PolynomialRingsNs1876PolynomialRingsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1876
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem artin_galois_eq_lem_7868 (P : Pair) (b : Fin (P.M + 1)) :
    IntermediateField.adjoin ℚ (Set.range fun i => P.x i / P.x b) = ⊤ := by
  refine eq_top_iff.2 (P.adjoin_x ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨i, rfl⟩
  have hxi : P.x i = (P.x i / P.x b) / (P.x 0 / P.x b) := by
    rw [P.x_zero]; field_simp [P.x_ne b]
  rw [hxi]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)

theorem val_exists_lem_28 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hb : ∀ i, P.x i / P.x b ∈ O) : ∃ (S : Fin P.n → Fin (P.M + 1)) (e : Fin P.n → Bool),
      P.matrixDetDef_90 (fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b) ≠ 0 ∧
        ∀ l, O.valuation (if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b) = 1 := by
  set y : Fin (P.M + 1) → P.K := fun i => P.x i / P.x b with hy
  obtain ⟨S, hS⟩ := polynomial_rings_prop_lem_1020 P y (artin_galois_eq_lem_7868 P b)
  set w : Fin P.n → P.K := fun l => P.x (S l) / P.x b with hw
  have hw0 : ∀ l, w l ≠ 0 := fun l => div_ne_zero (P.x_ne _) (P.x_ne b)
  have h_val_hyp_170 : ∀ l, O.valuation (w l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (hb _)
  refine ⟨S, fun l => decide (O.valuation (w l) ≠ 1), ?_, ?_⟩
  · set v : Fin P.n → P.K := fun l =>
      if decide (O.valuation (w l) ≠ 1) then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b with core_arithmetic_eq_lem_15176
    have abs_sum_le_lem_246 : ∀ l, v l ≠ 0 := by
      intro l
      simp only [core_arithmetic_eq_lem_15176]
      split_ifs with h
      · intro h0
        have h1 := Valuation.map_one_add_of_lt O.valuation
          (lt_of_le_of_ne (h_val_hyp_170 l) (of_decide_eq_true h))
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      · exact hw0 l
    have diff_deriv_eq_lem_12 : ∀ l j, P.deriv_sum_eq_of_coeff_lem j (v l) = P.deriv_sum_eq_of_coeff_lem j (w l) := by
      intro l j
      simp only [core_arithmetic_eq_lem_15176, hw]
      split_ifs
      · rw [map_add, Derivation.map_one_eq_zero, zero_add]
      · rfl
    have h_eq_hyp_8270 : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (v i) / v i) =
        Matrix.diagonal (fun l => w l / v l) * Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (w i) / w i := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, diff_deriv_eq_lem_12]
      field_simp [abs_sum_le_lem_246 i, hw0 i]
    have diff_on_diff_exists_lem_8 : P.matrixDetDef_90 v = (∏ l, w l / v l) * P.matrixDetDef_90 w := by
      simp only [Pair.matrixDetDef_90]
      rw [h_eq_hyp_8270, Matrix.det_mul, Matrix.det_diagonal]
    rw [diff_on_diff_exists_lem_8]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (hw0 l) (abs_sum_le_lem_246 l))
      (polynomial_rings_ne_zero_lem_192 P hS)
  · intro l
    by_cases h : O.valuation (w l) = 1
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      exact h
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true]
      exact Valuation.map_one_add_of_lt O.valuation (lt_of_le_of_ne (h_val_hyp_170 l) h)

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1876
