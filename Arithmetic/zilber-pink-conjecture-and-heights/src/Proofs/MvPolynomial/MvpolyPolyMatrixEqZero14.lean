import Proofs.MvPolynomial.MvpolyComplexDerivEq3
import Proofs.Polynomial.PolyMatrixDet103

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix MvPolynomial Metric
variable {D : AuxStruct54}

theorem mvpoly_complex_eq_zero_lem_3 (aux_sym_8744 : mvpolyComplexNormDef_7) (k₀ : ℕ) : ∃ c : ℕ, ∀ (κ : Type) (θ : aux_sym_3583 D.n ℝ → κ → ℂ) V y e (X W : ℝ) (Y : ℕ), 2 ≤ X → Y ≤ X → 1 ≤ W →
    W ≤ Real.exp X → aux_sym_4937 θ V y e W Y → ∃ I : Fin (e + 1) → κ, ∀ (j : ℕ) (Φ : MvPolynomial (Fin (e + 1)) ℂ), Φ.IsHomogeneous j →
      (∀ α (N : ℕ), aux_sym_9324 D N α → ((k₀ * N : ℕ) : ℝ) ≤ Real.exp ((X + j) ^ c) → aux_sym_4062 α *ᵥ y - y ∈ aux_sym_4713 V →
        eval (θ (aux_sym_4062 α *ᵥ y) ∘ I) Φ = 0) → Φ = 0 := by
  choose c₀ h0 using mvpoly_complex_eq_zero_lem_22 aux_sym_8744
  obtain ⟨c₁, h1⟩ := Finite.exists_le fun m : Fin (D.n + 1) => c₀ m
  obtain ⟨c, hc⟩ := eval_le_of_poly_lem_4 (Polynomial.C (k₀ : ℝ) + Polynomial.C (D.n : ℝ) *
    (2 * (Polynomial.X * (12 + 3 * Polynomial.X + 2 * Polynomial.X + Polynomial.X ^ c₁ + 1) + Polynomial.X)))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hc
  refine ⟨c, fun κ θ V y e X W Y aux_sym_5471 h_step_7287 aux_sym_4170 h_step_44679 ⟨m, I, Ψ, aux_sym_6281, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have aux_sym_3336 : (0 : ℝ) ≤ j := j.cast_nonneg
  have aux_sym_1037 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace h_step_7287 : Y ≤ X + j := by linarith
  replace h_step_44679 : W ≤ Real.exp (X + j) := h_step_44679.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at aux_sym_1037 h_step_7287 h_step_44679 hc z
  have aux_sym_8455 : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ c₀ m) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ c₁) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) h_step_44679 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) aux_sym_1037 _).trans
          (pow_le_pow_right₀ (by linarith) (h1 ⟨m, Nat.lt_succ_of_le aux_sym_6281⟩)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ c₁ := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ c₁ = u at l1 u0 hc
  have aux_sym_1247 : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ aux_sym_4170 d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, aux_sym_6544, aux_sym_1186, s, -, aux_sym_9071⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [aux_sym_9071, aux_eq_lem_10476 hΦ, z α N aux_sym_6544 (le_trans ?_ (Real.exp_le_exp.2 hc)) aux_sym_1186, mul_zero]
  have aux_sym_2187 : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) aux_sym_1247 Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h_step_7287 (by positivity))))) h_step_44679 (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) aux_sym_2187 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)

end aux_sym_6671.aux_sym_2639.aux_sym_4937
