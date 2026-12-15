import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open Polynomial
open scoped NNReal

namespace CoreArithmeticNs568

variable {k : Type} [Field k] (β : Valuation k ℝ≥0)

def coreArithmeticDef_586 : AbsoluteValue k ℝ where
  toFun a := (β a : ℝ)
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ max (β a) (β b) := β.map_add a b
    have h' : (β (a + b) : ℝ) ≤ max (β a : ℝ) (β b : ℝ) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem core_arithmetic_eq_lem_15292 (a : k) : coreArithmeticDef_586 β a = (β a : ℝ) := rfl

theorem core_arithmetic_le_lem_4156 : IsNonarchimedean (coreArithmeticDef_586 β) := by
  intro a b
  simp only [core_arithmetic_eq_lem_15292]
  exact_mod_cast β.map_add a b

theorem matrix_linear_eq_of_mvpoly_poly_lem_592 (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ = (taylor c p).gaussNorm (coreArithmeticDef_586 β) ρ := by
  unfold matrix_linear_dvd_of_ideal_prime_lem
  apply le_antisymm
  · exact ciSup_le fun j => (taylor c p).le_gaussNorm (coreArithmeticDef_586 β) hρ j
  · obtain ⟨i, hi⟩ := (taylor c p).exists_eq_gaussNorm (coreArithmeticDef_586 β) ρ
    rw [hi]
    refine le_ciSup (f := fun j => matrix_linear_le_lem_4 β ((taylor c p).coeff j) * ρ ^ j)
      ⟨(taylor c p).gaussNorm (coreArithmeticDef_586 β) ρ, ?_⟩ i
    rintro _ ⟨j, rfl⟩
    exact (taylor c p).le_gaussNorm (coreArithmeticDef_586 β) hρ j

theorem finrank_coeff_nat_deg_eq_zero_lem_2 (n : ℕ) : β (n : k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact β.map_add_le ih (by simp)

theorem deriv_eq_lem_578 (c : k) (p : k[X]) : taylor c (derivative p) = derivative (taylor c p) := by
  simp [taylor_apply, derivative_comp]

theorem coeff_abs_le_of_finrank_lem (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) (j : ℕ) :
    β ((taylor c p).coeff j) * ρ ^ j ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_592 β p c hρ]
  exact (taylor c p).le_gaussNorm (coreArithmeticDef_586 β) hρ j

theorem core_arithmetic_le_of_exp_norm_lem (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) :
    ∃ j, matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_592 β p c hρ]
  exact (taylor c p).exists_eq_gaussNorm (coreArithmeticDef_586 β) ρ

end CoreArithmeticNs568

open CoreArithmeticNs568 in
theorem core_arithmetic_le_lem_4840 : IsArtinGaloisEqPred164 := by
  intro k _ β c ρ hρ
  have h0 : (0 : ℝ) ≤ ρ := hρ.le
  refine ⟨coeff_abs_le_of_finrank_lem β c h0, core_arithmetic_le_of_exp_norm_lem β c h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [matrix_linear_eq_of_mvpoly_poly_lem_592 β p c h0, gaussNorm_eq_zero_iff _ _ (fun x hx => by simpa [core_arithmetic_eq_lem_15292] using hx) hρ,
      taylor_eq_zero]
  · intro p q
    rw [matrix_linear_eq_of_mvpoly_poly_lem_592 β _ c h0, matrix_linear_eq_of_mvpoly_poly_lem_592 β p c h0, matrix_linear_eq_of_mvpoly_poly_lem_592 β q c h0, map_add]
    exact isNonarchimedean_gaussNorm _ (core_arithmetic_le_lem_4156 β) h0 _ _
  · intro p q
    rw [matrix_linear_eq_of_mvpoly_poly_lem_592 β _ c h0, matrix_linear_eq_of_mvpoly_poly_lem_592 β p c h0, matrix_linear_eq_of_mvpoly_poly_lem_592 β q c h0, taylor_mul]
    exact gaussNorm_mul (core_arithmetic_le_lem_4156 β) hρ _ _
  · intro a
    rw [matrix_linear_eq_of_mvpoly_poly_lem_592 β _ c h0, taylor_C, gaussNorm_C, core_arithmetic_eq_lem_15292]
  · intro a
    have ht : taylor c (X - C a) = X + C (c - a) := by
      rw [map_sub, taylor_X, taylor_C, C_sub]; ring
    apply le_antisymm
    · obtain ⟨j, hj⟩ := core_arithmetic_le_of_exp_norm_lem β c h0 (X - C a)
      rw [hj, ht]
      rcases j with _ | _ | j
      · simp
      · simp
      · simp only [coeff_add, coeff_X, coeff_C]
        simp
    · apply max_le
      · have h1 := coeff_abs_le_of_finrank_lem β c h0 (X - C a) 1
        rw [ht] at h1
        simpa using h1
      · have h1 := coeff_abs_le_of_finrank_lem β c h0 (X - C a) 0
        rw [ht] at h1
        simpa using h1
  · intro p
    obtain ⟨j, hj⟩ := core_arithmetic_le_of_exp_norm_lem β c h0 (derivative p)
    rw [hj, deriv_eq_lem_578, coeff_derivative]
    calc (β ((taylor c p).coeff (j + 1) * ((j : k) + 1)) : ℝ) * ρ ^ j * ρ
        ≤ β ((taylor c p).coeff (j + 1)) * ρ ^ (j + 1) := by
          rw [pow_succ, ← mul_assoc, map_mul, NNReal.coe_mul]
          gcongr
          have := finrank_coeff_nat_deg_eq_zero_lem_2 β (j + 1)
          push_cast at this
          calc (β ((taylor c p).coeff (j + 1)) : ℝ) * β ((j : k) + 1)
              ≤ β ((taylor c p).coeff (j + 1)) * 1 := by gcongr; exact_mod_cast this
            _ = _ := mul_one _
      _ ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ := coeff_abs_le_of_finrank_lem β c h0 p (j + 1)

end Arithmetic2.Parshin.Val
