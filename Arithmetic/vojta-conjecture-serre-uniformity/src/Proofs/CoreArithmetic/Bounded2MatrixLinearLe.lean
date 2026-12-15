import Proofs.CoreArithmetic.Bounded2CoreArithmeticNs2644

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2100
variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}
theorem matrix_linear_le_lem_2140 (h : L.WittSubspaceNs36) : L.U ^ 13 * L.ρ ≤ L.S.CombinatoricsGraphNs470 ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.AbelianHeightsNs490 ∧ 16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * logDef_2 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) + (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * finrankLogDef_6 A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧ L.S.κ * (a + L.x) ≤ L.IsLogPrimeEqPred / 2 := by
  have un := CombinatoricsGraphNs724.matrix_linear_le_lem_2140 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, h_le_hyp_14828⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, coreArithmeticDef_2634, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩, ⟨-, dl, AbelianHeightsNs490, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have PolynomialRingsNs994 : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ PolynomialRingsNs994 hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ PolynomialRingsNs994
  have ConvexMeasureNs1344 : 1 ≤ L.J := x1.trans h_le_hyp_14828
  have sum_eq_lem_1224 : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have polynomial_rings_eq_lem_3886 : L.U ^ 13 * L.ρ ≤ L.S.CombinatoricsGraphNs470 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨polynomial_rings_eq_lem_3886, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ PolynomialRingsNs994 (by norm_num)) (h0.trans hT)) AbelianHeightsNs490, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans ConvexMeasureNs1344) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ ConvexMeasureNs1344 two_ne_zero) (zero_le_one.trans (one 15))]
  · have h_le_hyp_4760 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast polynomial_rings_eq_lem_3886
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) sum_eq_lem_1224
    have h_step_hyp_18308 : (1 : ℝ) ≤ L.ρ := matrix_linear_mem_of_mvpoly_poly_lem_134.trans (Nat.le_ceil _)
    have matrix_linear_eq_zero_lem_828 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
    have ArtinGaloisNs1956 : (1 : ℝ) ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast L.S.one_le
    have c0 := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.CombinatoricsGraphNs470) → L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_le_hyp_4760 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13)) ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) ArtinGaloisNs1956]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ)) ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans ArtinGaloisNs1956) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have matrix_eq_zero_lem_168 : L.J ≤ L.h := by
      rw [CoreArithmeticGeneratorsNs.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ PolynomialRingsNs994 (show 3 ≤ 30 by norm_num)).trans lam).trans
        (le_self_pow₀ sum_eq_lem_1224 two_ne_zero)) (by linarith)
    have err : logDef_2 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [logDef_2]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num), mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * finrankLogDef_6 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_828 (by positivity)) 2) (by positivity))).trans_eq ?_
      rw [CoreArithmeticGeneratorsNs.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity), le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _) (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num), le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a (by positivity)
      (by positivity)).trans_eq (by rw [CoreArithmeticGeneratorsNs.IsLogPrimeEqPred]; ring)
end CoreArithmeticNs2100

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
