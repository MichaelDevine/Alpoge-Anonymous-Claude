import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
import Proofs.MatrixLinear.MatrixLinearNs2660NormLeMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs630AbsEq972

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs2660 MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs630

variable {g : ℕ}

private def coreArithmeticDef_2416 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private def contDef_28 (n : Fin g → ℤ) : (complexAnalyticDef_90 g × (Fin g → ℂ)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => 2 * Real.pi * I * (coreArithmeticDef_2416 n ⬝ᵥ sym e.1 *ᵥ coreArithmeticDef_2416 n / 2 + coreArithmeticDef_2416 n ⬝ᵥ e.2)
      map_add' := fun e e' => by
        simp only [Prod.fst_add, Prod.snd_add, matrix_lt_lem_146, add_mulVec, dotProduct_add]
        ring
      map_smul' := fun c e => by
        simp only [Prod.smul_fst, Prod.smul_snd, matrix_eq_zero_lem_18, smul_mulVec, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }

private lemma core_arithmetic_eq_lem_24330 (n : Fin g → ℤ) (e : complexAnalyticDef_90 g × (Fin g → ℂ)) :
    contDef_28 n e = 2 * Real.pi * I * (coreArithmeticDef_2416 n ⬝ᵥ sym e.1 *ᵥ coreArithmeticDef_2416 n / 2 + coreArithmeticDef_2416 n ⬝ᵥ e.2) :=
  rfl

private def coreArithmeticDef_796 (y : PolynomialRingsNs1822 g → ℂ) : Fin g → ℂ := fun j => -y (.inr j)

private def coreArithmeticDef_2486 (y : PolynomialRingsNs1822 g → ℂ) : Fin g → ℂ := fun j => y (.inl j)

private def coreArithmeticDef_216 (v : complexAnalyticDef_90 g) (y : PolynomialRingsNs1822 g → ℂ) : ℂ :=
  ex (coreArithmeticDef_796 y ⬝ᵥ sym v *ᵥ coreArithmeticDef_796 y / 2 + coreArithmeticDef_796 y ⬝ᵥ coreArithmeticDef_2486 y / 2)

private def matrixSumDef_22 (v : complexAnalyticDef_90 g) (y : PolynomialRingsNs1822 g → ℂ) : Fin g → ℂ :=
  sym v *ᵥ coreArithmeticDef_796 y + coreArithmeticDef_2486 y

private lemma core_arithmetic_eq_lem_25638 (k : complexAnalyticDef_106 g) (q : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => p.1 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (complexAnalyticDef_90 g) (PolynomialRingsNs1822 g → ℂ))).analyticAt q

private lemma core_arithmetic_eq_lem_11652 (k : PolynomialRingsNs1822 g) (q : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => p.2 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (complexAnalyticDef_90 g) (PolynomialRingsNs1822 g → ℂ))).analyticAt q

private lemma core_arithmetic_eq_lem_25770 (i j : Fin g) (q : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => sym p.1 i j) q := by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left h]
    exact core_arithmetic_eq_lem_25638 _ q
  · simp only [sym, of_apply, dite_eq_right h]
    exact core_arithmetic_eq_lem_25638 _ q

private lemma core_arithmetic_eq_lem_17218 (q : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => matrixSumDef_22 p.1 p.2) q := by
  show AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => fun i => matrixSumDef_22 p.1 p.2 i) q
  refine AnalyticAt.pi fun i => ?_
  have h1 := fun j => core_arithmetic_eq_lem_25770 i j q
  have h2 := fun k => core_arithmetic_eq_lem_11652 (g := g) k q
  simp only [matrixSumDef_22, Pi.add_apply, mulVec, dotProduct, coreArithmeticDef_796, coreArithmeticDef_2486]
  fun_prop

private lemma core_arithmetic_eq_lem_10092 (q : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ)) :
    AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => coreArithmeticDef_216 p.1 p.2) q := by
  have h1 := fun i j => core_arithmetic_eq_lem_25770 (g := g) i j q
  have h2 := fun k => core_arithmetic_eq_lem_11652 (g := g) k q
  simp only [coreArithmeticDef_216, ex, mulVec, dotProduct, coreArithmeticDef_796, coreArithmeticDef_2486]
  fun_prop


private lemma norm_le_lem_520 (n : Fin g → ℤ) :
    ‖contDef_28 n‖ ≤ 2 * Real.pi * ((g : ℝ) ^ 2 * ‖coreArithmeticDef_2416 n‖ ^ 2 + g * ‖coreArithmeticDef_2416 n‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [core_arithmetic_eq_lem_24330]
  have hQ := (norm_sum_le_lem_132 (coreArithmeticDef_2416 n) (sym e.1 *ᵥ coreArithmeticDef_2416 n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le_lem_78 e.1 (coreArithmeticDef_2416 n))
      (norm_nonneg _)) (Nat.cast_nonneg g))
  have hL := norm_sum_le_lem_132 (coreArithmeticDef_2416 n) e.2
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hN := norm_nonneg (coreArithmeticDef_2416 n)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_eq_hyp_8490 : (g : ℝ) ^ 2 * ‖coreArithmeticDef_2416 n‖ ^ 2 * ‖e.1‖ ≤ (g : ℝ) ^ 2 * ‖coreArithmeticDef_2416 n‖ ^ 2 * ‖e‖ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2' : (g : ℝ) * ‖coreArithmeticDef_2416 n‖ * ‖e.2‖ ≤ (g : ℝ) * ‖coreArithmeticDef_2416 n‖ * ‖e‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have matrix_linear_le_lem_250 : ‖coreArithmeticDef_2416 n ⬝ᵥ sym e.1 *ᵥ coreArithmeticDef_2416 n / 2 + coreArithmeticDef_2416 n ⬝ᵥ e.2‖ ≤
      ‖coreArithmeticDef_2416 n ⬝ᵥ sym e.1 *ᵥ coreArithmeticDef_2416 n‖ / 2 + ‖coreArithmeticDef_2416 n ⬝ᵥ e.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖coreArithmeticDef_2416 n ⬝ᵥ sym e.1 *ᵥ coreArithmeticDef_2416 n‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  nlinarith

private lemma core_arithmetic_eq_lem_15642 (A : ArtinGaloisNs1088 g) (n : Fin g → ℤ) :
    (coreArithmeticDef_2416 n ⬝ᵥ A *ᵥ coreArithmeticDef_2416 n).im = (fun j => (n j : ℝ)) ⬝ᵥ A.map im *ᵥ fun j => (n j : ℝ) := by
  simp [dotProduct, mulVec, coreArithmeticDef_2416, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

private lemma norm_eq_lem_458 (n : Fin g → ℤ) : ‖(fun j => (n j : ℝ))‖ = ‖coreArithmeticDef_2416 n‖ := by
  have h : ∀ j, ‖(n j : ℝ)‖ = ‖coreArithmeticDef_2416 n j‖ := fun j => by simp [coreArithmeticDef_2416]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · rw [h j]
    exact norm_le_pi_norm (coreArithmeticDef_2416 n) j
  · rw [← h j]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) j

private lemma norm_le_lem_612 {v : complexAnalyticDef_90 g} {m : ℝ}
    (hm : ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (sym v).map im *ᵥ x) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    (contDef_28 n (v, z)).re ≤ -(Real.pi * m * ‖coreArithmeticDef_2416 n‖ ^ 2) + 2 * Real.pi * g * ‖z‖ * ‖coreArithmeticDef_2416 n‖ := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : (contDef_28 n (v, z)).re = -(Real.pi * (coreArithmeticDef_2416 n ⬝ᵥ sym v *ᵥ coreArithmeticDef_2416 n).im) -
      2 * Real.pi * (coreArithmeticDef_2416 n ⬝ᵥ z).im := by
    rw [core_arithmetic_eq_lem_24330]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hQ := hm (fun j => (n j : ℝ))
  rw [norm_eq_lem_458, ← core_arithmetic_eq_lem_15642] at hQ
  have hL : -(coreArithmeticDef_2416 n ⬝ᵥ z).im ≤ g * (‖coreArithmeticDef_2416 n‖ * ‖z‖) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_sum_le_lem_132 _ _))
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hQ hpi.le
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [core_arithmetic_eq_of_has_deriv_lem_2]
  nlinarith

private lemma core_arithmetic_eq_lem_3272 (v : complexAnalyticDef_90 g) (y η : PolynomialRingsNs1822 g → ℂ) (s : ℂ) :
    matrixSumDef_22 v (y + s • η) = matrixSumDef_22 v y + s • matrixSumDef_22 v η := by
  have h1 : coreArithmeticDef_796 (y + s • η) = coreArithmeticDef_796 y + s • coreArithmeticDef_796 η := by
    ext j; simp only [coreArithmeticDef_796, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : coreArithmeticDef_2486 (y + s • η) = coreArithmeticDef_2486 y + s • coreArithmeticDef_2486 η := by
    ext j; simp only [coreArithmeticDef_2486, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [matrixSumDef_22, h1, h2, mulVec_add, mulVec_smul, smul_add]
  abel

private lemma core_arithmetic_eq_lem_3514 (v : complexAnalyticDef_90 g) (y η : PolynomialRingsNs1822 g → ℂ) (s : ℂ) :
    coreArithmeticDef_216 v (y + s • η) = exp (2 * Real.pi * I *
      ((coreArithmeticDef_796 y ⬝ᵥ sym v *ᵥ coreArithmeticDef_796 y / 2 + coreArithmeticDef_796 y ⬝ᵥ coreArithmeticDef_2486 y / 2) +
        s * (coreArithmeticDef_796 η ⬝ᵥ sym v *ᵥ coreArithmeticDef_796 y +
          (coreArithmeticDef_796 η ⬝ᵥ coreArithmeticDef_2486 y + coreArithmeticDef_796 y ⬝ᵥ coreArithmeticDef_2486 η) / 2) +
        s ^ 2 * (coreArithmeticDef_796 η ⬝ᵥ sym v *ᵥ coreArithmeticDef_796 η / 2 + coreArithmeticDef_796 η ⬝ᵥ coreArithmeticDef_2486 η / 2))) := by
  have h1 : coreArithmeticDef_796 (y + s • η) = coreArithmeticDef_796 y + s • coreArithmeticDef_796 η := by
    ext j; simp only [coreArithmeticDef_796, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : coreArithmeticDef_2486 (y + s • η) = coreArithmeticDef_2486 y + s • coreArithmeticDef_2486 η := by
    ext j; simp only [coreArithmeticDef_2486, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := matrix_linear_eq_of_matrix_lem_204 (abs_eq_lem_972 v) (coreArithmeticDef_796 y) (coreArithmeticDef_796 η)
  rw [coreArithmeticDef_216, ex, h1, h2]
  congr 1
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

private lemma matrix_eq_lem_2566 (η X : PolynomialRingsNs1822 g → ℂ) :
    η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ X = (fun j => η (.inr j)) ⬝ᵥ (fun j => X (.inl j)) -
      (fun j => η (.inl j)) ⬝ᵥ (fun j => X (.inr j)) := by
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  ring
private lemma core_arithmetic_eq_lem_22432 (v : complexAnalyticDef_90 g) (y : PolynomialRingsNs1822 g → ℂ) (n : Fin g → ℤ) :
    matrixLinearDef_320 (sym v) y n = coreArithmeticDef_216 v y * exp (contDef_28 n (v, matrixSumDef_22 v y)) := by
  have hs := abs_eq_lem_972 v
  have e1 : coreArithmeticDef_796 y = fun j => -y (.inr j) := rfl
  have e2 : coreArithmeticDef_2486 y = fun j => y (.inl j) := rfl
  have matrix_linear_eq_lem_9940 : coreArithmeticDef_2416 n = fun j => (n j : ℂ) := rfl
  simp only [matrixLinearDef_320, coreArithmeticDef_216, core_arithmetic_eq_lem_24330, matrixSumDef_22, ex, e1, e2, matrix_linear_eq_lem_9940]
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ u w : Fin g → ℂ, u ⬝ᵥ sym v *ᵥ w = w ⬝ᵥ sym v *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  set a : Fin g → ℂ := fun j => -y (.inr j)
  set b : Fin g → ℂ := fun j => y (.inl j)
  set m : Fin g → ℂ := fun j => (n j : ℂ)
  have hu : (fun j => (n j : ℂ) - y (.inr j)) = m + a := by
    ext j; simp [m, a, sub_eq_add_neg]
  have hy : (fun j => y (.inr j)) = -a := by ext j; simp [a]
  rw [hu, hy, key (m + a) (m + a)]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, neg_dotProduct]
  rw [key a m]
  ring

private lemma sum_eq_lem_518 (v : complexAnalyticDef_90 g) (y : PolynomialRingsNs1822 g → ℂ) :
    artinGaloisDef_1422 (sym v) y = coreArithmeticDef_216 v y * ∑' n, exp (contDef_28 n (v, matrixSumDef_22 v y)) := by
  simp only [artinGaloisDef_1422, core_arithmetic_eq_lem_22432, tsum_mul_left]

private lemma exp_norm_eq_lem_2 {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (z : Fin g → ℂ) :
    ∃ r > 0, Summable fun n : Fin g → ℤ =>
      (1 + ‖coreArithmeticDef_2416 n‖) * Real.exp ((contDef_28 n (v, z)).re + r * ‖contDef_28 n‖) := by
  obtain ⟨-, hY⟩ : sym v ∈ absDef_314 g := core_arithmetic_eq_lem_15176
  obtain ⟨m, hm, h_witt_hyp_30⟩ := norm_le_of_matrix_lem_8 hY
  set r : ℝ := m / (4 * ((g : ℝ) ^ 2 + 1)) with hr
  have hr0 : 0 < r := by positivity
  have h_step_hyp_53530 : r * (g : ℝ) ^ 2 ≤ m / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g : ℝ)]
  set D : ℝ := 2 * Real.pi * g * (‖z‖ + r) with hD
  set c : ℝ := 1 / ((g : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcg : c * g ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set K : ℝ := (D + 2) ^ 2 / (2 * Real.pi * m) with hK
  have hpi := Real.pi_pos
  refine ⟨r, hr0, ((abs_prod_eq_lem_12 (fun x => (Real.exp_pos _).le)
    (exp_abs_eq_lem_4 hc0) g).mul_left (Real.exp K)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_⟩
  have val_fld_4070 : 0 ≤ ‖coreArithmeticDef_2416 n‖ := norm_nonneg _
  have hnorm := norm_le_lem_520 n
  have core_arithmetic_eq_of_has_deriv_lem_2 := norm_le_lem_612 h_witt_hyp_30 n z
  have hsum : c * ∑ j, |(n j : ℝ)| ≤ ‖coreArithmeticDef_2416 n‖ := by
    have hs1 : ∑ j, |(n j : ℝ)| ≤ g * ‖coreArithmeticDef_2416 n‖ :=
      calc ∑ j, |(n j : ℝ)| ≤ ∑ _j : Fin g, ‖coreArithmeticDef_2416 n‖ := Finset.sum_le_sum fun j _ => by
            have hj : |(n j : ℝ)| = ‖coreArithmeticDef_2416 n j‖ := by simp [coreArithmeticDef_2416]
            rw [hj]
            exact norm_le_pi_norm (coreArithmeticDef_2416 n) j
        _ = g * ‖coreArithmeticDef_2416 n‖ := by simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 hc0.le, mul_le_mul_of_nonneg_right hcg val_fld_4070]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, Real.exp (-(c * |(n j : ℝ)|)) = Real.exp (-(c * ∑ j, |(n j : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [mvpoly_poly_tot_deg_le_lem_206, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hnorm hr0.le
  have h2 : 2 * Real.pi * (r * (g : ℝ) ^ 2) * ‖coreArithmeticDef_2416 n‖ ^ 2 ≤
      2 * Real.pi * (m / 4) * ‖coreArithmeticDef_2416 n‖ ^ 2 := by gcongr
  have hsq : -(Real.pi * m / 2) * ‖coreArithmeticDef_2416 n‖ ^ 2 + (D + 2) * ‖coreArithmeticDef_2416 n‖ ≤ K := by
    rw [← sub_nonneg]
    have h : K - (-(Real.pi * m / 2) * ‖coreArithmeticDef_2416 n‖ ^ 2 + (D + 2) * ‖coreArithmeticDef_2416 n‖) =
        (Real.pi * m * ‖coreArithmeticDef_2416 n‖ - (D + 2)) ^ 2 / (2 * Real.pi * m) := by
      rw [hK]
      field_simp
      ring
    rw [h]
    positivity
  calc (1 + ‖coreArithmeticDef_2416 n‖) * Real.exp ((contDef_28 n (v, z)).re + r * ‖contDef_28 n‖)
      ≤ Real.exp ‖coreArithmeticDef_2416 n‖ * Real.exp ((contDef_28 n (v, z)).re + r * ‖contDef_28 n‖) := by
        gcongr
        linarith [Real.add_one_le_exp ‖coreArithmeticDef_2416 n‖]
    _ = Real.exp (‖coreArithmeticDef_2416 n‖ + ((contDef_28 n (v, z)).re + r * ‖contDef_28 n‖)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (K + -(c * ∑ j, |(n j : ℝ)|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hD] at hsq
        nlinarith

private lemma core_arithmetic_eq_of_exp_norm_lem_2 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ι → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {e e' : E} {r : ℝ}
    (hs : Summable fun n => ‖c n‖ * Real.exp ((ℓ n e).re + r * ‖ℓ n‖)) (he : e' ∈ Metric.ball e r) :
    Summable fun n => c n * exp (ℓ n e') := by
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have h1 : (ℓ n e').re = (ℓ n e).re + (ℓ n (e' - e)).re := by simp [map_sub]
  have h2 : (ℓ n (e' - e)).re ≤ ‖ℓ n‖ * ‖e' - e‖ :=
    (re_le_norm _).trans ((ℓ n).le_opNorm _)
  have h3 : ‖e' - e‖ < r := by rwa [← dist_eq_norm]
  nlinarith [norm_nonneg (ℓ n), norm_nonneg (e' - e)]

private lemma sum_eq_lem_890 (v : complexAnalyticDef_90 g) (y : PolynomialRingsNs1822 g → ℂ) (j : Fin g)
    (h1 : Summable fun n => exp (contDef_28 n (v, matrixSumDef_22 v y)))
    (h2 : Summable fun n => coreArithmeticDef_2416 n j * exp (contDef_28 n (v, matrixSumDef_22 v y))) :
    sumDef_598 (sym v) y j = coreArithmeticDef_216 v y * (∑' n, coreArithmeticDef_2416 n j * exp (contDef_28 n (v, matrixSumDef_22 v y)) +
      coreArithmeticDef_796 y j * ∑' n, exp (contDef_28 n (v, matrixSumDef_22 v y))) := by
  have h_abs_hyp_36 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * matrixLinearDef_320 (sym v) y n =
      coreArithmeticDef_216 v y * (coreArithmeticDef_2416 n j * exp (contDef_28 n (v, matrixSumDef_22 v y)) +
        coreArithmeticDef_796 y j * exp (contDef_28 n (v, matrixSumDef_22 v y))) := by
    intro n
    rw [core_arithmetic_eq_lem_22432]
    simp only [coreArithmeticDef_2416, coreArithmeticDef_796]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * matrixLinearDef_320 (sym v) y n = _
  simp_rw [h_abs_hyp_36]
  rw [tsum_mul_left, h2.tsum_add (h1.mul_left _), tsum_mul_left]

private lemma core_arithmetic_eq_lem_24390 (τ : ArtinGaloisNs1088 g) (y : PolynomialRingsNs1822 g → ℚ) : mvpolyPolyDef_720 τ y = artinGaloisDef_1422 τ fun i => (y i : ℂ) := by
  simp only [mvpolyPolyDef_720, artinGaloisDef_1422, matrixLinearDef_320]
  congr 1
  ext n
  congr 1
  have hu : (fun j => (n j : ℂ) + -((y (.inr j) : ℚ) : ℂ)) = fun j => (n j : ℂ) - ((y (.inr j) : ℚ) : ℂ) := by
    ext j; ring
  have ha : (fun j => -((y (.inr j) : ℚ) : ℂ)) = -fun j => ((y (.inr j) : ℚ) : ℂ) := rfl
  rw [hu, ha, neg_dotProduct]
  ring

private lemma core_arithmetic_eq_lem_15438 (hM : HasSumDerivExpStruct) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (y : PolynomialRingsNs1822 g → ℂ) :
    AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => artinGaloisDef_1422 (sym p.1) p.2) (v, y) := by
  obtain ⟨r, hr, hs⟩ := exp_norm_eq_lem_2 core_arithmetic_eq_lem_15176 (matrixSumDef_22 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((contDef_28 n (v, matrixSumDef_22 v y)).re + r * ‖contDef_28 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (coreArithmeticDef_2416 n)]
  have hG := (hM (complexAnalyticDef_90 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) contDef_28
    (v, matrixSumDef_22 v y) r hr hs1).1
  have hcomp : AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => (p.1, matrixSumDef_22 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (core_arithmetic_eq_lem_17218 _)
  refine ((core_arithmetic_eq_lem_10092 (v, y)).mul (hG.comp_of_eq hcomp rfl)).congr
    (Eventually.of_forall fun p => ?_)
  show coreArithmeticDef_216 p.1 p.2 * ∑' n, 1 * exp (contDef_28 n (p.1, matrixSumDef_22 p.1 p.2)) =
    artinGaloisDef_1422 (sym p.1) p.2
  rw [sum_eq_lem_518]
  simp only [one_mul]

private lemma core_arithmetic_eq_lem_7386 (hM : HasSumDerivExpStruct) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (y : PolynomialRingsNs1822 g → ℂ) (j : Fin g) :
    AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => sumDef_598 (sym p.1) p.2 j) (v, y) := by
  obtain ⟨r, hr, hs⟩ := exp_norm_eq_lem_2 core_arithmetic_eq_lem_15176 (matrixSumDef_22 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((contDef_28 n (v, matrixSumDef_22 v y)).re + r * ‖contDef_28 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (coreArithmeticDef_2416 n)]
  have hsj : Summable fun n : Fin g → ℤ =>
      ‖coreArithmeticDef_2416 n j‖ * Real.exp ((contDef_28 n (v, matrixSumDef_22 v y)).re + r * ‖contDef_28 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      gcongr
      linarith [norm_le_pi_norm (coreArithmeticDef_2416 n) j]
  have hG := (hM (complexAnalyticDef_90 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) contDef_28
    (v, matrixSumDef_22 v y) r hr hs1).1
  have hH := (hM (complexAnalyticDef_90 g × (Fin g → ℂ)) (Fin g → ℤ) (fun n => coreArithmeticDef_2416 n j) contDef_28
    (v, matrixSumDef_22 v y) r hr hsj).1
  have hcomp : AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => (p.1, matrixSumDef_22 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (core_arithmetic_eq_lem_17218 _)
  have hu : AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => coreArithmeticDef_796 p.2 j) (v, y) :=
    (core_arithmetic_eq_lem_11652 _ (v, y)).neg
  refine ((core_arithmetic_eq_lem_10092 (v, y)).mul ((hH.comp_of_eq hcomp rfl).add
    (hu.mul (hG.comp_of_eq hcomp rfl)))).congr ?_
  have hball : ∀ᶠ p in 𝓝 (v, y), (p.1, matrixSumDef_22 p.1 p.2) ∈ Metric.ball (v, matrixSumDef_22 v y) r :=
    hcomp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with p hp
  rw [sum_eq_lem_890 p.1 p.2 j (by simpa using core_arithmetic_eq_of_exp_norm_lem_2 hs1 hp) (core_arithmetic_eq_of_exp_norm_lem_2 hsj hp)]
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, one_mul]

private lemma matrix_deriv_eq_lem_12 (hM : HasSumDerivExpStruct) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (y : PolynomialRingsNs1822 g → ℂ) (η : PolynomialRingsNs1822 g → ℂ) :
    fderiv ℂ (artinGaloisDef_1422 (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : ArtinGaloisNs1088 g) *ᵥ sumDef_598 (sym v) y + (artinGaloisDef_1422 (sym v) y / 2) • y)) := by
  have hτ := abs_eq_lem_972 v
  obtain ⟨r, hr, hs⟩ := exp_norm_eq_lem_2 core_arithmetic_eq_lem_15176 (matrixSumDef_22 v y)
  set e0 : complexAnalyticDef_90 g × (Fin g → ℂ) := (v, matrixSumDef_22 v y) with he0
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ * Real.exp ((contDef_28 n e0).re + r * ‖contDef_28 n‖) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [norm_one]
    gcongr
    linarith [norm_nonneg (coreArithmeticDef_2416 n)]
  obtain ⟨hA, hD⟩ := hM (complexAnalyticDef_90 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => 1) contDef_28 e0 r hr hs1
  simp only [one_mul] at hA hD
  set G : complexAnalyticDef_90 g × (Fin g → ℂ) → ℂ := fun e => ∑' n, exp (contDef_28 n e) with hG
  have hsj : ∀ j, Summable fun n => coreArithmeticDef_2416 n j * exp (contDef_28 n e0) := fun j =>
    core_arithmetic_eq_of_exp_norm_lem_2 (c := fun n => coreArithmeticDef_2416 n j) (hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => by gcongr; exact (norm_le_pi_norm (coreArithmeticDef_2416 n) j).trans (le_add_of_nonneg_left zero_le_one)))
      (Metric.mem_ball_self hr)
  have hs0 : Summable fun n => exp (contDef_28 n e0) := by
    simpa using core_arithmetic_eq_of_exp_norm_lem_2 hs1 (Metric.mem_ball_self hr)
  set S : Fin g → ℂ := fun j => ∑' n, coreArithmeticDef_2416 n j * exp (contDef_28 n e0) with hS
  set P := coreArithmeticDef_216 v y with hP
  have hW : sumDef_598 (sym v) y = P • (S + G e0 • coreArithmeticDef_796 y) := by
    ext j
    rw [sum_eq_lem_890 v y j hs0 (hsj j)]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS, hG]
    ring
  have hT : artinGaloisDef_1422 (sym v) y = P * G e0 := sum_eq_lem_518 v y
  set w : complexAnalyticDef_90 g × (Fin g → ℂ) := (0, matrixSumDef_22 v η) with hw
  have h_le_hyp_2874 : fderiv ℂ G e0 w = 2 * Real.pi * I * (matrixSumDef_22 v η ⬝ᵥ S) := by
    refine (hD w).unique ?_
    have hsum := (hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsj j).hasSum.mul_left (matrixSumDef_22 v η j))).mul_left (2 * Real.pi * I)
    convert hsum using 1
    swap
    · simp only [dotProduct, hS]
    funext n
    rw [core_arithmetic_eq_lem_24330, hw, matrix_norm_eq_zero_lem, zero_mulVec, dotProduct_zero, zero_div, zero_add, dotProduct,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coreArithmeticDef_2416]
    ring
  have hdiff : DifferentiableAt ℂ (artinGaloisDef_1422 (sym v)) y := by
    have h := (core_arithmetic_eq_lem_15438 hM core_arithmetic_eq_lem_15176 y).differentiableAt
    have hc : DifferentiableAt ℂ (fun y' : PolynomialRingsNs1822 g → ℂ => ((v, y') : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ))) y := by fun_prop
    exact h.comp y hc
  have h_step_hyp_45128 : HasDerivAt (fun s : ℂ => y + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add y
  have h1 : HasDerivAt (fun s : ℂ => artinGaloisDef_1422 (sym v) (y + s • η)) (fderiv ℂ (artinGaloisDef_1422 (sym v)) y η) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_step_hyp_45128 (by simp)
  set CoreArithmeticNs3418 := coreArithmeticDef_796 y ⬝ᵥ sym v *ᵥ coreArithmeticDef_796 y / 2 + coreArithmeticDef_796 y ⬝ᵥ coreArithmeticDef_2486 y / 2 with h_ne_zero_hyp_604
  set CoreArithmeticNs1878 := coreArithmeticDef_796 η ⬝ᵥ sym v *ᵥ coreArithmeticDef_796 y +
    (coreArithmeticDef_796 η ⬝ᵥ coreArithmeticDef_2486 y + coreArithmeticDef_796 y ⬝ᵥ coreArithmeticDef_2486 η) / 2 with h_step_hyp_9322
  set IsValProdExistsPred := coreArithmeticDef_796 η ⬝ᵥ sym v *ᵥ coreArithmeticDef_796 η / 2 + coreArithmeticDef_796 η ⬝ᵥ coreArithmeticDef_2486 η / 2 with h_le_hyp_5894
  have h_eq_hyp_9734 : (fun s : ℂ => artinGaloisDef_1422 (sym v) (y + s • η)) =
      fun s => exp (2 * Real.pi * I * (CoreArithmeticNs3418 + s * CoreArithmeticNs1878 + s ^ 2 * IsValProdExistsPred)) * G (e0 + s • w) := by
    funext s
    rw [sum_eq_lem_518, core_arithmetic_eq_lem_3514, core_arithmetic_eq_lem_3272]
    simp only [he0, hw, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hG]
    rfl
  have hE : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (CoreArithmeticNs3418 + s * CoreArithmeticNs1878 + s ^ 2 * IsValProdExistsPred)))
      (exp (2 * Real.pi * I * CoreArithmeticNs3418) * (2 * Real.pi * I * CoreArithmeticNs1878)) 0 := by
    have hq : HasDerivAt (fun s : ℂ => 2 * Real.pi * I * (CoreArithmeticNs3418 + s * CoreArithmeticNs1878 + s ^ 2 * IsValProdExistsPred))
        (2 * Real.pi * I * CoreArithmeticNs1878) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).mul_const CoreArithmeticNs1878).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul_const IsValProdExistsPred)).const_add CoreArithmeticNs3418).const_mul (2 * Real.pi * I)
      convert this using 1
      · funext s; simp only [id, Pi.add_apply]; ring
      · simp
    convert hq.cexp using 1
    simp
  have h_has_deriv_hyp_2 : HasDerivAt (fun s : ℂ => e0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add e0
  have h_has_deriv_hyp_10 : HasDerivAt (fun s : ℂ => G (e0 + s • w)) (fderiv ℂ G e0 w) 0 :=
    hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_has_deriv_hyp_2 (by simp)
  have h2 : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (CoreArithmeticNs3418 + s * CoreArithmeticNs1878 + s ^ 2 * IsValProdExistsPred)) * G (e0 + s • w))
      (exp (2 * Real.pi * I * CoreArithmeticNs3418) * (2 * Real.pi * I * CoreArithmeticNs1878) * G e0 +
        exp (2 * Real.pi * I * CoreArithmeticNs3418) * fderiv ℂ G e0 w) 0 := by
    convert hE.mul h_has_deriv_hyp_10 using 1
    simp
  rw [← h_eq_hyp_9734] at h2
  rw [h1.unique h2, h_le_hyp_2874, hW, hT]
  have hPQ : exp (2 * Real.pi * I * CoreArithmeticNs3418) = P := rfl
  rw [hPQ, matrix_eq_lem_2566]
  have e1 : (fun j => η (Sum.inr j)) = -coreArithmeticDef_796 η := by ext j; simp [coreArithmeticDef_796]
  have e2 : (fun j => η (Sum.inl j)) = coreArithmeticDef_2486 η := rfl
  have matrix_linear_eq_lem_9940 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : ArtinGaloisNs1088 g) *ᵥ V + c • y) (Sum.inl j)) =
      sym v *ᵥ V + c • coreArithmeticDef_2486 y := by
    intro V c; ext j; simp [fromRows_mulVec, coreArithmeticDef_2486]
  have matrix_linear_eq_lem_662 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : ArtinGaloisNs1088 g) *ᵥ V + c • y) (Sum.inr j)) =
      V - c • coreArithmeticDef_796 y := by
    intro V c; ext j; simp [fromRows_mulVec, coreArithmeticDef_796, sub_eq_add_neg]
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h_step_hyp_9322]
  have linear_recurrence_eq_lem_486 : (sym v *ᵥ coreArithmeticDef_796 η) ⬝ᵥ S = coreArithmeticDef_796 η ⬝ᵥ sym v *ᵥ S := by
    rw [dotProduct_comm, matrix_linear_eq_of_matrix_lem_204 hτ]
  have linear_recurrence_eq_lem_500 : coreArithmeticDef_796 y ⬝ᵥ coreArithmeticDef_2486 η = coreArithmeticDef_2486 η ⬝ᵥ coreArithmeticDef_796 y := dotProduct_comm _ _
  simp only [matrixSumDef_22, add_dotProduct, dotProduct_add, dotProduct_sub, neg_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, smul_eq_mul, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
  ring

private lemma core_arithmetic_ne_zero_lem_652 {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (y : PolynomialRingsNs1822 g → ℂ) (t : Fin g → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      sumDef_598 (sym v) (y + fromRows (sym v) (1 : ArtinGaloisNs1088 g) *ᵥ t) = κ • (sumDef_598 (sym v) y - artinGaloisDef_1422 (sym v) y • t) := by
  obtain ⟨r, hr, hS⟩ := exp_norm_eq_lem_2 core_arithmetic_eq_lem_15176 (matrixSumDef_22 v y)
  have hle : ∀ (c : (Fin g → ℤ) → ℂ), (∀ n, ‖c n‖ ≤ 1 + ‖coreArithmeticDef_2416 n‖) →
      Summable fun n => c n * exp (contDef_28 n (v, matrixSumDef_22 v y)) := fun c hc =>
    core_arithmetic_eq_of_exp_norm_lem_2 (hS.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)) (Metric.mem_ball_self hr)
  have h1 : Summable fun n => exp (contDef_28 n (v, matrixSumDef_22 v y)) := by
    simpa using hle (fun _ => 1) (fun n => by simp)
  have h2 : ∀ j, Summable fun n => coreArithmeticDef_2416 n j * exp (contDef_28 n (v, matrixSumDef_22 v y)) := fun j =>
    hle (fun n => coreArithmeticDef_2416 n j) (fun n => (norm_le_pi_norm (coreArithmeticDef_2416 n) j).trans (le_add_of_nonneg_left zero_le_one))
  have s1 : Summable fun n => matrixLinearDef_320 (sym v) y n := by
    simp_rw [core_arithmetic_eq_lem_22432]
    exact h1.mul_left _
  have s2 : ∀ j, Summable fun n : Fin g → ℤ => ((n j : ℂ) - y (.inr j)) * matrixLinearDef_320 (sym v) y n := by
    intro j
    have h_abs_hyp_36 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * matrixLinearDef_320 (sym v) y n =
        coreArithmeticDef_216 v y * (coreArithmeticDef_2416 n j * exp (contDef_28 n (v, matrixSumDef_22 v y)) +
          coreArithmeticDef_796 y j * exp (contDef_28 n (v, matrixSumDef_22 v y))) := by
      intro n
      rw [core_arithmetic_eq_lem_22432]
      simp only [coreArithmeticDef_2416, coreArithmeticDef_796]
      ring
    simp_rw [h_abs_hyp_36]
    exact ((h2 j).add (h1.mul_left _)).mul_left _
  set τ := sym v
  set y' := y + fromRows τ (1 : ArtinGaloisNs1088 g) *ᵥ t with hy'
  set b : Fin g → ℂ := fun j => y (.inl j)
  set c : Fin g → ℂ := fun j => y (.inr j)
  have hsymm : ∀ p q : Fin g → ℂ, p ⬝ᵥ τ *ᵥ q = q ⬝ᵥ τ *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, (abs_eq_lem_972 v).eq]
  refine ⟨ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2), Complex.exp_ne_zero _, ?_⟩
  have hT : ∀ n : Fin g → ℤ, matrixLinearDef_320 τ y' n = ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) * matrixLinearDef_320 τ y n := by
    intro n
    set u : Fin g → ℂ := fun j => (n j : ℂ) - y (.inr j)
    have hu' : (fun j => (n j : ℂ) - y' (.inr j)) = u - t := by
      funext j
      simp [hy', u, fromRows_mulVec]
      ring
    have hb' : (fun j => y' (.inl j)) = b + τ *ᵥ t := by
      funext j
      simp [hy', b, fromRows_mulVec]
    have hc' : (fun j => y' (.inr j)) = c + t := by
      funext j
      simp [hy', c, fromRows_mulVec]
    simp only [matrixLinearDef_320, ex]
    rw [hu', hb', hc', ← Complex.exp_add]
    congr 1
    have h3 := hsymm t u
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub]
    linear_combination (-(2 * Real.pi * I) / 2) * h3
  funext j
  have hw : ∀ n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * matrixLinearDef_320 τ y' n =
      ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) *
        (((n j : ℂ) - y (.inr j)) * matrixLinearDef_320 τ y n - t j * matrixLinearDef_320 τ y n) := by
    intro n
    rw [hT]
    simp [hy', fromRows_mulVec]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * matrixLinearDef_320 τ y' n = _
  simp_rw [hw]
  rw [tsum_mul_left, (s2 j).tsum_sub (s1.mul_left _), tsum_mul_left]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sumDef_598, artinGaloisDef_1422]
  ring

theorem core_arithmetic_eq_lem_3310 : IsComplexAnalyticEqPred182 := fun hM _ =>
  ⟨fun τ y => core_arithmetic_eq_lem_24390 τ y, fun _ core_arithmetic_eq_lem_15176 y =>
    ⟨core_arithmetic_eq_lem_15438 hM core_arithmetic_eq_lem_15176 y, fun j => core_arithmetic_eq_lem_7386 hM core_arithmetic_eq_lem_15176 y j, fun η => matrix_deriv_eq_lem_12 hM core_arithmetic_eq_lem_15176 y η,
      fun t => core_arithmetic_ne_zero_lem_652 core_arithmetic_eq_lem_15176 y t⟩⟩

end MatrixLinearNs2372.MatrixLinearNs1428
