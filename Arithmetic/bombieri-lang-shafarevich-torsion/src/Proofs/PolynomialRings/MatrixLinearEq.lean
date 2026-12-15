import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.MatrixLinear.CoreArithmeticNs418PrimeSpectrumLog
set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix CanonicalHeights CanonicalHeights.P.CoreArithmeticNs418
open Fintype (card)

theorem CanonicalHeights.P.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (matrixCoeffSumDef : CanonicalHeights.MvpolyPolyIdealStruct58) : CanonicalHeights.IsAbsNeZeroPred40 := by
  intro ι κ μ _ _ _ R δ β F G hR hz
  let s : κ ⊕ μ → MvPolynomial ι Q := Sum.elim (fun i => IsPolynomialRingsExistsPred10 (F i)) fun i => IsPolynomialRingsExistsPred10 (G i)
  obtain ⟨t, artin_galois_le_lem_3538, hm⟩ := matrixCoeffSumDef ι R (Set.range s) (by omega) (by
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨δ, by omega, matrix_linear_eq_lem_2708 _⟩, ⟨β, by omega, matrix_linear_eq_lem_2708 _⟩]) fun y h =>
    hz y (funext fun i => (mvpoly_poly_prod_eq_lem_24 y (G i)).symm.trans (h _ ⟨.inr i, rfl⟩))
      (funext fun i => (mvpoly_poly_prod_eq_lem_24 y (F i)).symm.trans (h _ ⟨.inl i, rfl⟩))
  have x1 := core_arithmetic_eq_lem_17394.2.1 1 R
  have core_arithmetic_le_lem_5742 := core_arithmetic_eq_lem_17394.2.2.1 1 R (absDef_436 1 R) le_rfl
  rw [one_add_one_eq_two] at core_arithmetic_le_lem_5742
  generalize absDef_436 1 R = x at artin_galois_le_lem_3538 x1 core_arithmetic_le_lem_5742
  generalize absDef_436 2 R = Y at core_arithmetic_le_lem_5742 ⊢
  have coreArithmeticDef_2134 : 4 ≤ x ∧ card ι ≤ x ∧ δ ≤ x ∧ β ≤ x := by
    clear core_arithmetic_le_lem_5742
    omega
  have x0 : 0 < x := lt_of_lt_of_le four_pos coreArithmeticDef_2134.1
  obtain ⟨W, _, _, c, γ, j, M, coreArithmeticDef_1054, c1, c2, matrix_linear_eq_lem_12938, hM, d0⟩ := matrix_linear_prop_of_matrix_lem t s hm
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := abelian_heights_le_lem_14 x t (card ι) (card W) coreArithmeticDef_2134.1 artin_galois_le_lem_3538 coreArithmeticDef_2134.2.1 coreArithmeticDef_1054
  replace n1 := n1.trans core_arithmetic_le_lem_5742
  replace polynomial_rings_not_lem_24 := polynomial_rings_not_lem_24.trans core_arithmetic_le_lem_5742
  clear core_arithmetic_le_lem_5742
  refine ⟨M.det, d0, fun k hk => ?_, fun v => ?_⟩
  · rw [det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => ?_)
    rw [hM]
    generalize j (σ i) = q
    rcases q with l | l
    exacts [coeff_le_lem_120 k _ (fun w => hk (some (.inl (l, w)))) _ _, coeff_le_lem_120 k _ (fun w => hk (some (.inr (l, w)))) _ _]
  have WittSubspaceWeightNs10 : 1 ≤ val_iff_lem_8 v (co F G) := (map_one v).ge.trans (artin_galois_le_lem_1446 v (co F G) none)
  have MatrixLinearNs996 := zero_le_one.trans WittSubspaceWeightNs10
  have tensorPower : ∀ e ≤ x, wt v (card ι ^ e) * val_iff_lem_8 v (co F G) ≤ wt v (x ^ x) * val_iff_lem_8 v (co F G) := fun e h =>
    mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_994 v ((Nat.pow_le_pow_left coreArithmeticDef_2134.2.1 e).trans (Nat.pow_le_pow_right x0 h))) MatrixLinearNs996
  have en : ∀ a b, v (M a b) ≤ wt v (x ^ x) * val_iff_lem_8 v (co F G) := fun a b => by
    rw [hM]
    generalize j a = q
    rcases q with l | l
    · exact (norm_le_of_sum_lem_22 v (F l) _ MatrixLinearNs996 (fun w => artin_galois_le_lem_1446 v (co F G) (some (.inl (l, w)))) _ _).trans (tensorPower δ coreArithmeticDef_2134.2.2.1)
    · exact (norm_le_of_sum_lem_22 v (G l) _ MatrixLinearNs996 (fun w => artin_galois_le_lem_1446 v (co F G) (some (.inr (l, w)))) _ _).trans (tensorPower β coreArithmeticDef_2134.2.2.2)
  have CoreArithmeticNs3744 : 1 ≤ wt v (x ^ x) * val_iff_lem_8 v (co F G) := WittSubspaceWeightNs10.trans (le_mul_of_one_le_left MatrixLinearNs996 (tensor_liouville_le_lem_98 v (pow_pos x0 x)))
  have tot : wt v (card W).factorial * (wt v (x ^ x) * val_iff_lem_8 v (co F G)) ^ card W ≤ wt v Y * val_iff_lem_8 v (co F G) ^ Y := by
    rw [mul_pow, ← mul_assoc, ← matrix_linear_le_lem_964]
    exact mul_le_mul (combinatorics_graph_le_lem_994 v polynomial_rings_not_lem_24) (pow_le_pow_right₀ WittSubspaceWeightNs10 n1) (pow_nonneg MatrixLinearNs996 _) (prime_spectrum_log_le_lem_2 v _)
  generalize wt v (x ^ x) * val_iff_lem_8 v (co F G) = E at en CoreArithmeticNs3744 tot
  generalize wt v Y * val_iff_lem_8 v (co F G) ^ Y = K at tot ⊢
  refine ⟨(det_card_le_of_matrix_lem v M (fun _ => E) en).trans (by rw [Finset.prod_const, Finset.card_univ]; exact tot), fun y sumDef_200 hG => ?_⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.1 sumDef_200
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨i, hi⟩ : ∃ i, v (y i) = val_iff_lem_8 v y := exists_eq_ciSup_of_finite (f := fun i => v (y i))
  have m0 : 0 < val_iff_lem_8 v y := (v.pos matrix_linear_eq_zero_lem_1390).trans_le (artin_galois_le_lem_1446 v y i0)
  obtain ⟨w, hw⟩ := c2 (Finsupp.single i t) (Finsupp.degree_single _ _)
  obtain ⟨z, hz⟩ : ∃ z : W → Q, ∀ b, z b = eval y (monomial (c b) 1) := ⟨_, fun _ => rfl⟩
  have coreArithmeticDef_610 : v (z w) = val_iff_lem_8 v y ^ t := by rw [hz, hw, ← X_pow_eq_monomial, map_pow, eval_X, map_pow, hi]
  have hom : ∀ (P : MvPolynomial ι Q) d, P.IsHomogeneous d → ∑ b, z b • P.coeff (c b) = if d = t then eval y P else 0 := fun P d hP => by
    split_ifs with q
    · rw [q] at hP
      refine Eq.trans ?_ (congrArg (eval y) (matrix_linear_eq_lem_12938 P hP)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hz, eval_monomial, eval_monomial, one_mul, smul_eq_mul, mul_comm]
    · exact Finset.sum_eq_zero fun b _ => by rw [hP.coeff_eq_zero fun e => q (e.symm.trans (c1 b)), smul_zero]
  have constantZero : 0 ≤ val_iff_lem_8 v y ^ t * val_iff_lem_8 v (F *ᵥ prod_eq_lem_2 δ y) / val_iff_lem_8 v y ^ δ :=
    div_nonneg (mul_nonneg (pow_pos m0 t).le (fin_place_ne_zero_lem_16 v _)) (pow_pos m0 δ).le
  have hb : ∀ a, v (∑ b, z b • M a b) ≤ val_iff_lem_8 v y ^ t * val_iff_lem_8 v (F *ᵥ prod_eq_lem_2 δ y) / val_iff_lem_8 v y ^ δ := fun a => by
    simp only [hM]
    generalize j a = q
    rcases q with l | l
    · change v (∑ b, z b • (monomial (γ a) 1 * IsPolynomialRingsExistsPred10 (F l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (matrix_linear_eq_lem_2708 (F l)))]
      split_ifs with q
      · rw [map_mul, map_mul, mvpoly_poly_prod_eq_lem_24, le_div_iff₀ (pow_pos m0 δ), ← q, pow_add, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (log_height_le_lem v y _) (pow_pos m0 δ).le) (artin_galois_le_lem_1446 v (F *ᵥ prod_eq_lem_2 δ y) l) (v.nonneg _)
          (mul_nonneg (pow_pos m0 _).le (pow_pos m0 δ).le)
      · exact (map_zero v).trans_le constantZero
    · change v (∑ b, z b • (monomial (γ a) 1 * IsPolynomialRingsExistsPred10 (G l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (matrix_linear_eq_lem_2708 (G l)))]
      have matrixLinearDef_936 : G l ⬝ᵥ prod_eq_lem_2 β y = 0 := congrFun hG l
      rw [map_mul, mvpoly_poly_prod_eq_lem_24, matrixLinearDef_936, mul_zero, ite_self]
      exact (map_zero v).trans_le constantZero
  have dl := det_card_le_of_matrix_lem v (M.updateCol w fun a => ∑ b, z b • M a b)
    (fun b => E * if b = w then val_iff_lem_8 v y ^ t * val_iff_lem_8 v (F *ᵥ prod_eq_lem_2 δ y) / val_iff_lem_8 v y ^ δ else 1) fun a b => by
      rw [updateCol_apply]
      split_ifs
      · exact (hb a).trans (le_mul_of_one_le_left constantZero CoreArithmeticNs3744)
      · exact (en a b).trans_eq (mul_one E).symm
  rw [det_updateCol_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    smul_eq_mul, map_mul, coreArithmeticDef_610, ← mul_assoc] at dl
  have d2 := dl.trans (mul_le_mul_of_nonneg_right tot constantZero)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos m0 δ), mul_assoc, mul_left_comm K] at d2
  exact le_of_mul_le_mul_left d2 (pow_pos m0 t)
