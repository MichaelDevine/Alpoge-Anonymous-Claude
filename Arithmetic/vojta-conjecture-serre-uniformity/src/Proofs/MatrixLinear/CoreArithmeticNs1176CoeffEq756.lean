module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs1176CoeffEq380
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1176Poly80
public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1176TendstoNorm2
public import Proofs.CoreArithmetic.CoreArithmeticNs1176TendstoSum4
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1176CombinatoricsGraphEq
public import Proofs.MatrixLinear.CoreArithmeticNs1176MatrixLinearLe

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

theorem coeff_eq_lem_756 (m k : ℕ) :
    ∃ P : ℤ[X], ∀ τ,
      (prodDef_144 m τ).coeff k = (P.map (Int.castRingHom ℂ)).eval (discrDef_10 τ) := by
  obtain ⟨P₁, hint, h₁⟩ := coeff_eq_lem_380 m k
  obtain ⟨P₂, h₂⟩ := coeff_eq_lem_188 m k
  have hP : P₁ = P₂.map (algebraMap ℚ ℂ) := core_arithmetic_eq_lem_9590 fun τ ↦ by rw [← h₁, h₂]
  have hl : P₁ ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, hz⟩ := core_arithmetic_eq_lem_9426 (hint n)
      ⟨P₂.coeff n, by rw [hP, Polynomial.coeff_map]; rfl⟩
    exact ⟨z, by simp [hz]⟩
  obtain ⟨P, h_step_hyp_1450⟩ := Polynomial.mem_lifts _ |>.mp hl
  exact ⟨P, fun τ ↦ by rw [h_step_hyp_1450, h₁]⟩

def coeffDef_8 (m k : ℕ) : ℤ[X] :=
  (coeff_eq_lem_756 m k).choose

theorem coeff_eq_lem_546 (m k : ℕ) (τ : ℍ) :
    (prodDef_144 m τ).coeff k =
      ((coeffDef_8 m k).map (Int.castRingHom ℂ)).eval (discrDef_10 τ) :=
  (coeff_eq_lem_756 m k).choose_spec τ

def cardSumProdDef (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range ((coreArithmeticDef_1772 m).card + 1), X ^ k * coeffDef_8 m k

theorem prod_mem_lem_66 (m : ℕ) (τ : ℍ) :
    ((cardSumProdDef m).map (Int.castRingHom ℂ)).eval (discrDef_10 τ) =
      ∏ x ∈ coreArithmeticDef_1772 m, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ)) := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ x ∈ coreArithmeticDef_1772 m, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ)) =
      (prodDef_144 m τ).eval (discrDef_10 τ) := by
    simp [prodDef_144, Polynomial.eval_prod]
  rw [mvpoly_poly_tot_deg_le_lem_206, Polynomial.eval_eq_sum_range (p := prodDef_144 m τ), card_nat_deg_eq_lem_8]
  simp only [cardSumProdDef, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_eq_lem_546, mul_comm]

theorem matrix_linear_prop_lem_866 {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    IsUnit (cardSumProdDef m).leadingCoeff := by
  obtain ⟨a, c, hc, he⟩ := norm_prod_mem_lem_12 hm hsq
  obtain ⟨IsPolyCoeffNatDegLePred6, hcoeff⟩ := coeff_nat_deg_le_lem_126
    (P := (cardSumProdDef m).map (Int.castRingHom ℂ))
    (fun τ ↦ (prod_mem_lem_66 m τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hc0 : c 0 ≠ 0 := by
    intro h
    simp [h] at hc
  have h_tot_deg_le_hyp_62 : ((cardSumProdDef m).map (Int.castRingHom ℂ)).natDegree = a :=
    le_antisymm IsPolyCoeffNatDegLePred6 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc0))
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at h_tot_deg_le_hyp_62
  have hlc : (((cardSumProdDef m).leadingCoeff : ℤ) : ℂ) = c 0 := by
    rw [Polynomial.leadingCoeff, h_tot_deg_le_hyp_62, ← hcoeff, Polynomial.coeff_map]
    rfl
  have h1 : |((cardSumProdDef m).leadingCoeff : ℝ)| = 1 := by
    rw [← hc, ← hlc, Complex.norm_intCast]
  have h2 : |(cardSumProdDef m).leadingCoeff| = 1 := by exact_mod_cast h1
  rw [Int.isUnit_iff]
  rcases abs_eq zero_le_one |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem matrix_linear_prop_of_matrix_det_lem_84 (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬IsSquare A.det)
    (τ : ℍ) (hτ : (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1)) :
    IsIntegral ℤ (discrDef_10 τ) := by
  classical
  have diff_det_eq_of_matrix_lem_6 : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hy : 0 < τ.im := τ.im_pos
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hτ
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hτ
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
    sub_zero, add_zero] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have hc : A 1 0 ≠ 0 := by
    intro hc0
    have h_le_hyp_10988 : ((A 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
    rw [h_le_hyp_10988] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    have matrix_det_le_of_cont_lem : ((A 0 0 : ℤ) : ℝ) = A 1 1 := by
      have : (((A 0 0 : ℤ) : ℝ) - A 1 1) * τ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy.ne'
    have hb : ((A 0 1 : ℤ) : ℝ) = 0 := by linear_combination core_arithmetic_eq_of_has_deriv_lem_2 - τ.re * matrix_det_le_of_cont_lem
    apply hA
    refine ⟨A 0 0, ?_⟩
    rw [diff_det_eq_of_matrix_lem_6, hc0]
    have h1 : A 0 0 = A 1 1 := by exact_mod_cast matrix_det_le_of_cont_lem
    have h2 : A 0 1 = 0 := by exact_mod_cast hb
    rw [h1, h2]
    ring
  have hcR : ((A 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hx : ((A 0 0 : ℤ) : ℝ) - A 1 1 = 2 * A 1 0 * τ.re := by
    have : (((A 0 0 : ℤ) : ℝ) - A 1 1 - 2 * A 1 0 * τ.re) * τ.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hy.ne'
  have h4 : 4 * ((A.det : ℤ) : ℝ) =
      (((A 0 0 : ℤ) : ℝ) + A 1 1) ^ 2 + 4 * ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [diff_det_eq_of_matrix_lem_6]
    push_cast
    have hb : ((A 0 1 : ℤ) : ℝ) = -(A 1 0) * (τ.re ^ 2 + τ.im ^ 2) := by
      linear_combination core_arithmetic_eq_of_has_deriv_lem_2 - τ.re * hx
    rw [hb]
    have : ((A 0 0 : ℤ) : ℝ) = A 1 1 + 2 * A 1 0 * τ.re := by linarith
    rw [this]
    ring
  have h_det_lt_hyp_6 : 0 < A.det := by
    have : (0 : ℝ) < 4 * ((A.det : ℤ) : ℝ) := by
      rw [h4]
      have : 0 < ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      nlinarith [sq_nonneg (((A 0 0 : ℤ) : ℝ) + A 1 1)]
    have : (0 : ℝ) < ((A.det : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  set m := A.det.toNat with hm
  have h_det_ne_zero_hyp_50 : (m : ℤ) = A.det := Int.toNat_of_nonneg h_det_lt_hyp_6.le
  have hm0 : 0 < m := by omega
  have hsq : ¬IsSquare m := by
    rintro ⟨r, hr⟩
    apply hA
    exact ⟨r, by rw [← h_det_ne_zero_hyp_50, hr]; push_cast; ring⟩
  obtain ⟨γ, x, hxm, hγ⟩ := matrix_linear_eq_of_matrix_det_lem_88 A h_det_lt_hyp_6
  have hden : ((A 1 0 : ℂ) * τ + A 1 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.zero_im] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hcR h
    · exact hy.ne' h
  have hfix : γ • coreArithmeticDef_1466 x τ = τ := by
    apply UpperHalfPlane.ext
    rw [hγ τ, div_eq_iff hden, hτ]
  have h_step_hyp_38906 : discrDef_10 τ = discrDef_10 (coreArithmeticDef_1466 x τ) := by
    calc discrDef_10 τ = discrDef_10 (γ • coreArithmeticDef_1466 x τ) := by rw [hfix]
      _ = discrDef_10 (coreArithmeticDef_1466 x τ) := matrix_mem_lem_76 γ _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((cardSumProdDef m).map (Int.castRingHom ℂ)).eval (discrDef_10 τ) = 0 := by
    rw [prod_mem_lem_66]
    exact Finset.prod_eq_zero hxm (by rw [h_step_hyp_38906, sub_self])
  obtain ⟨u, hu⟩ := matrix_linear_prop_lem_866 hm0 hsq
  refine ⟨Polynomial.C (↑u⁻¹ : ℤ) * cardSumProdDef m, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, algebraMap_int_eq, witt_subspace_prop_of_mvpoly_poly_lem_138,
      mul_zero]

end CoreArithmeticNs1176
