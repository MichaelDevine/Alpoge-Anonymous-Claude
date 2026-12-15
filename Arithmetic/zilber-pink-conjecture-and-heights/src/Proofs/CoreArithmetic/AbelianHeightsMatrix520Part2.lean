module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def matrixDef_520 (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def matrixDef_670 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (matrixDef_520 N p ⬝ᵥ τ *ᵥ matrixDef_520 N p)) -
    2 * Real.pi * I * (matrixDef_520 N p ⬝ᵥ z)

private lemma core_arithmetic_eq_of_matrix_lem_802 (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ)
    (p q : Fin g → ℤ) :
    (K : ℂ) • matrixMatrixDef_236 τ p q =
      matrixMatrixDef_236 τ (fun j => (K : ℤ) * p j) (fun j => (K : ℤ) * q j) := by
  funext i
  simp only [matrixMatrixDef_236, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma core_arithmetic_eq_of_matrix_lem_138 (hQ : IsMatrixEqPred70) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    matrixMatrixDef_128 N τ (z + (N : ℂ) • matrixMatrixDef_236 τ p q) =
      exp (matrixDef_670 N τ p z) • matrixMatrixDef_128 N τ z := by
  funext c
  simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul]
  rw [core_arithmetic_eq_of_matrix_lem_802, hQ g N τ z _ _ c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (matrixDef_520 N p ⬝ᵥ z) + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [matrixDef_520, dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [h1, h2, matrixDef_670]
  unfold matrixDef_520
  push_cast
  ring

private lemma core_arithmetic_eq_of_diff_matrix_lem (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma core_arithmetic_eq_of_matrix_lem_248 (hI : IsMatrixExistsPred238) {τ : Matrix (Fin g) (Fin g) ℂ}
    {z z' : Fin g → ℂ} (hτ : Siegel τ) (h : IsMatrixExistsPred224 2 τ τ z z') :
    ∃ p q : Fin g → ℤ, z' = z + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q := by
  obtain ⟨p, q, hpq⟩ := hI g τ z z' hτ h
  exact ⟨p, q, by rw [hpq, Nat.cast_ofNat]⟩

theorem core_arithmetic_lt_lem_910 : IsPolynomialRingsEqPred1564 := by
  intro hD hV hI hQ hE g τ τ' R b hτ hτ' h_step_hyp_2004
  have h2 : (0 : ℕ) < 2 := by norm_num
  have h_step_hyp_13280 : 2 ∣ 2 := dvd_refl 2
  have val_fld_4070 : (2 : ℕ) ≠ 0 := by norm_num
  choose κ h_le_hyp_5262 hκ using h_step_hyp_2004
  have hθ : ∀ z, matrixMatrixDef_128 2 τ z ≠ 0 := fun z => hV g 2 τ z h2 h_step_hyp_13280 hτ
  have hcomp : ∀ z c, matrixDef_362 2 τ z c ≠ 0 →
      κ z = matrixDef_362 2 τ' (R *ᵥ z + b) c / matrixDef_362 2 τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, matrixDef_362 2 τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ z in nhds z0, matrixDef_362 2 τ z c ≠ 0 :=
      (hD g 2 τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => matrixDef_362 2 τ' (R *ᵥ z + b) c) z0 :=
      ((hD g 2 τ' c hτ').comp (core_arithmetic_eq_of_diff_matrix_lem R b)) z0
    have hden : DifferentiableAt ℂ (fun z => matrixDef_362 2 τ z c) z0 := hD g 2 τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        matrixMatrixDef_128 2 τ' (R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q)) =
        (κ (z + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q) * exp (matrixDef_670 2 τ p z) / κ z) •
          matrixMatrixDef_128 2 τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q) =
          R *ᵥ (z + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, core_arithmetic_eq_of_matrix_lem_138 hQ val_fld_4070 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [h_le_hyp_5262 z]
    obtain ⟨p', q', hpq⟩ := core_arithmetic_eq_of_matrix_lem_248 hI (z := R *ᵥ 0 + b)
      (z' := R *ᵥ 0 + b + R *ᵥ (((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q)) hτ'
      ⟨_, div_ne_zero (mul_ne_zero (h_le_hyp_5262 _) (exp_ne_zero _)) (h_le_hyp_5262 0), hshift 0⟩
    have h_step_hyp_27298 : R *ᵥ (((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q) =
        ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (matrixDef_520 2 p' ᵥ* R) +
        (2 * Real.pi * I) • matrixDef_520 2 p,
      -(Real.pi * I * (matrixDef_520 2 p' ⬝ᵥ τ' *ᵥ matrixDef_520 2 p')) -
        2 * Real.pi * I * (matrixDef_520 2 p' ⬝ᵥ b) +
        Real.pi * I * (matrixDef_520 2 p ⬝ᵥ τ *ᵥ matrixDef_520 2 p), fun z => ?_⟩
    have hz := hshift z
    rw [h_step_hyp_27298, core_arithmetic_eq_of_matrix_lem_138 hQ val_fld_4070 hτ'.1] at hz
    have mvpoly_poly_supp_mem_lem_114 := smul_left_injective ℂ (hV g 2 τ' (R *ᵥ z + b) h2 h_step_hyp_13280 hτ') hz
    have h_eq_hyp_322 : κ (z + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ p q) =
        exp (matrixDef_670 2 τ' p' (R *ᵥ z + b) - matrixDef_670 2 τ p z) * κ z := by
      rw [exp_sub, mvpoly_poly_supp_mem_lem_114]
      field_simp [h_le_hyp_5262 z, exp_ne_zero]
    rw [h_eq_hyp_322]
    congr 2
    simp only [matrixDef_670, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, h_coeff_nat_deg_eq_hyp⟩ := hE g 2 τ κ h2 hτ hdiff h_le_hyp_5262 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, h_coeff_nat_deg_eq_hyp z]⟩

end Arithmetic2.AbelianHeights
