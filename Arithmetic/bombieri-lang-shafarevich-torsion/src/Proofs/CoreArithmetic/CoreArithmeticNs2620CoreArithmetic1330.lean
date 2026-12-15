import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730
import Proofs.MatrixLinear.IMatrixLinear564
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpNormLt
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.CoreArithmeticNs2620

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

def coreArithmeticDef_1330 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (α : ℂ → Fin n → ℂ) : ℂ → ℂ :=
  fun u => MatrixLinearNs1182 θ (α u i) (α u k)

def SchemesCurvesNs922 (g : SL(2, ℤ)) : ℝ :=
  |((g 0 0 : ℤ) : ℝ)| + |((g 0 1 : ℤ) : ℝ)| + |((g 1 0 : ℤ) : ℝ)| + |((g 1 1 : ℤ) : ℝ)|

theorem norm_exists_lem_142 (g : SL(2, ℤ)) : 0 ≤ SchemesCurvesNs922 g := by unfold SchemesCurvesNs922; positivity

theorem norm_le_lem_696 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, ‖ArtinGaloisNs2456 θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
  set T : ℝ := ∑ m : Fin 3, ∑ j : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ with hT
  have val_fld_2864 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨6 * T, by positivity, fun z w => ?_⟩
  have h_step_hyp_21172 := norm_nonneg z
  have hw0 := norm_nonneg w
  have core_arithmetic_eq_lem_15176 : ∀ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m‖ ≤ 2 * (1 + ‖z‖) ^ 2 := by
    intro m
    fin_cases m
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_pow]; nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, norm_neg,
        Complex.norm_ofNat]; nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, norm_one]; nlinarith
  have h_step_hyp_7972 : ∀ j : Fin 3, ‖sumDef_468 θ ![z ^ 2, -2 * z, 1] j‖ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
    intro j
    calc ‖sumDef_468 θ ![z ^ 2, -2 * z, 1] j‖
        ≤ ∑ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m * ((θ (Pi.single m 1) j : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin 3, 2 * (1 + ‖z‖) ^ 2 * ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          gcongr with m
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (core_arithmetic_eq_lem_15176 m) (norm_nonneg _)
      _ = 2 * (1 + ‖z‖) ^ 2 * ∑ m : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
          gcongr
          exact Finset.sum_le_sum fun m _ =>
            Finset.single_le_sum (f := fun j => ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  set p := sumDef_468 θ ![z ^ 2, -2 * z, 1] with hp
  have e : ArtinGaloisNs2456 θ z w = p 0 + p 1 * w + p 2 * w ^ 2 := rfl
  rw [e]
  have h0 := h_step_hyp_7972 0
  have h1 := h_step_hyp_7972 1
  have h2 := h_step_hyp_7972 2
  have hA : 0 ≤ 2 * (1 + ‖z‖) ^ 2 * T := by positivity
  calc ‖p 0 + p 1 * w + p 2 * w ^ 2‖ ≤ ‖p 0‖ + ‖p 1‖ * ‖w‖ + ‖p 2‖ * ‖w‖ ^ 2 := by
        calc _ ≤ ‖p 0 + p 1 * w‖ + ‖p 2 * w ^ 2‖ := norm_add_le _ _
          _ ≤ ‖p 0‖ + ‖p 1 * w‖ + ‖p 2 * w ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ 2 * (1 + ‖z‖) ^ 2 * T + 2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ +
          2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ ^ 2 := by gcongr
    _ ≤ 6 * T * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
        have hx : 1 + ‖w‖ + ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hx hA]

theorem norm_le_lem_552 (g : SL(2, ℤ)) (z : ℂ) :
    (1 + ‖artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z‖) * ‖(g 1 0 : ℂ) * z + (g 1 1 : ℂ)‖ ≤ SchemesCurvesNs922 g * (1 + ‖z‖) := by
  set D := (g 1 0 : ℂ) * z + (g 1 1 : ℂ) with hD
  set N := (g 0 0 : ℂ) * z + (g 0 1 : ℂ) with hN
  have hm : artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z = N / D := rfl
  have h1 : ‖artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z‖ * ‖D‖ ≤ ‖N‖ := by
    rw [hm, norm_div]
    rcases eq_or_ne ‖D‖ 0 with h | h
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]
  have h_le_hyp_4398 : ‖N‖ ≤ |((g 0 0 : ℤ) : ℝ)| * ‖z‖ + |((g 0 1 : ℤ) : ℝ)| := by
    calc ‖N‖ ≤ ‖(g 0 0 : ℂ) * z‖ + ‖((g 0 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have h_step_hyp_52604 : ‖D‖ ≤ |((g 1 0 : ℤ) : ℝ)| * ‖z‖ + |((g 1 1 : ℤ) : ℝ)| := by
    calc ‖D‖ ≤ ‖(g 1 0 : ℂ) * z‖ + ‖((g 1 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have a1 := abs_nonneg ((g 0 0 : ℤ) : ℝ)
  have a2 := abs_nonneg ((g 0 1 : ℤ) : ℝ)
  have a3 := abs_nonneg ((g 1 0 : ℤ) : ℝ)
  have polynomial_rings_le_lem_1128 := abs_nonneg ((g 1 1 : ℤ) : ℝ)
  have hz := norm_nonneg z
  unfold SchemesCurvesNs922
  nlinarith

theorem norm_le_lem_434 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) {K : ℝ} (h_le_hyp_3530 : 0 ≤ K)
    (hK : ∀ z w : ℂ, ‖ArtinGaloisNs2456 θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2) (g h : SL(2, ℤ))
    {z w : ℂ} (hz : z ∈ MatrixLinearNs4) (hw : w ∈ MatrixLinearNs4) :
    ‖MatrixLinearNs1182 θ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w)‖ ≤
      K ^ 6 * (SchemesCurvesNs922 g * (1 + ‖z‖)) ^ 12 * (SchemesCurvesNs922 h * (1 + ‖w‖)) ^ 12 * ‖discrDef_18 z‖ * ‖discrDef_18 w‖ := by
  set Dg := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  set contDerivSumDef := (h 1 0 : ℂ) * w + (h 1 1 : ℂ)
  have e : ‖MatrixLinearNs1182 θ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w)‖ =
      (‖ArtinGaloisNs2456 θ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖contDerivSumDef‖ ^ 12) * ‖discrDef_18 z‖ * ‖discrDef_18 w‖ := by
    simp only [MatrixLinearNs1182, MatrixLinearNs1636.matrix_linear_eq_lem_1634 g hz, MatrixLinearNs1636.matrix_linear_eq_lem_1634 h hw, norm_mul,
      norm_pow]
    ring
  have e2 : ‖ArtinGaloisNs2456 θ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖contDerivSumDef‖ ^ 12 ≤
      K ^ 6 * (SchemesCurvesNs922 g * (1 + ‖z‖)) ^ 12 * (SchemesCurvesNs922 h * (1 + ‖w‖)) ^ 12 := by
    have h1 := hK (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w)
    have h2 := norm_le_lem_552 g z
    have h3 := norm_le_lem_552 h w
    calc ‖ArtinGaloisNs2456 θ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖contDerivSumDef‖ ^ 12
        ≤ (K * (1 + ‖artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z‖) ^ 2 * (1 + ‖artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w‖) ^ 2) ^ 6 * ‖Dg‖ ^ 12 * ‖contDerivSumDef‖ ^ 12 := by
          gcongr
      _ = K ^ 6 * ((1 + ‖artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z‖) * ‖Dg‖) ^ 12 * ((1 + ‖artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w‖) * ‖contDerivSumDef‖) ^ 12 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) (norm_nonneg _)

theorem exp_norm_le_lem_122 {n : ℕ} (P : ArtinGaloisNs1844 n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ MatrixLinearNs4, ∀ j : Fin n,
      ‖discrDef_18 (P.β u j)‖ ≤ C * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
  obtain ⟨C, hC⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_2860.2.2.1 P.sumDef_200 P.val_fld_6608
  refine ⟨max C 0, le_max_right _ _, fun u hu j => ?_⟩
  have hb := PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu j
  have core_arithmetic_eq_of_has_deriv_lem := PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_le_lem_3652 P hu j
  have hφ := P.prop_fld_328 j (complexAnalyticDef_42 u) (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_lt_lem_606 hu)
  let τ : UpperHalfPlane := ⟨P.β u j, hb⟩
  have hΔ : discrDef_18 (P.β u j) = ModularForm.discriminant τ := by
    simp only [discrDef_18]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb]
  have h1 := hC τ core_arithmetic_eq_of_has_deriv_lem
  have hIm : (P.e j : ℝ) * u.im ≤ (P.β u j).im := by
    simp only [ArtinGaloisNs1844.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero]
    linarith [P.val_fld_6608]
  rw [hΔ]
  calc ‖ModularForm.discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := h1
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * τ.im) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right C 0)
        apply Real.exp_le_exp.mpr
        have hτ : τ.im = (P.β u j).im := rfl
        rw [hτ]
        nlinarith [Real.pi_pos]

theorem norm_abs_le_lem_10 {n : ℕ} (P : ArtinGaloisNs1844 n) {u : ℂ} (hu : u ∈ MatrixLinearNs4) (j : Fin n) :
    ‖P.β u j‖ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
  have h := P.bound j (complexAnalyticDef_42 u) (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_lt_lem_606 hu)
  calc ‖P.β u j‖ ≤ ‖(P.e j : ℂ) * u‖ + ‖P.φ j (complexAnalyticDef_42 u)‖ := norm_add_le _ _
    _ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact h.trans (le_abs_self _)


theorem exp_norm_abs_le_lem_28 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (γ : Fin n → SL(2, ℤ))
    (P : ArtinGaloisNs1844 n) :
    ∃ K : ℝ, (∀ u ∈ MatrixLinearNs4, |u.re| ≤ 1 → ‖coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u‖ ≤ K) ∧
      (1 ≤ P.e i → ∀ u ∈ MatrixLinearNs4, |u.re| ≤ 1 →
        ‖coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u‖ ≤ K * Real.exp (-u.im)) := by
  obtain ⟨K1, h_step_hyp_50624, hK1⟩ := norm_le_lem_696 θ
  obtain ⟨C, val_fld_5594, hC⟩ := exp_norm_le_lem_122 P
  have h_eq_hyp_4546 := norm_exists_lem_142 (γ i)
  have h_eq_hyp_8506 := norm_exists_lem_142 (γ k)
  set Q : ℝ := K1 ^ 6 * SchemesCurvesNs922 (γ i) ^ 12 * SchemesCurvesNs922 (γ k) ^ 12 * C ^ 2 with hQ
  have h_ne_zero_hyp_604 : 0 ≤ Q := by positivity
  set B' : ℝ := |P.B| with hB'
  have hB0 : 0 ≤ B' := abs_nonneg _
  set E : ℝ := (P.e i : ℝ) + (P.e k : ℝ) with hE
  set A : ℝ := 1 + B' + E with hA
  have coreArithmeticDef_1336 : (0 : ℝ) ≤ P.e i := Nat.cast_nonneg _
  have h_le_hyp_12408 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
  set K' : ℝ := Q * A ^ 24 * (Nat.factorial 24 : ℝ) * Real.exp 1 with hK'
  have h_le_hyp_6014 : 0 ≤ K' := by positivity
  set K0 : ℝ := Q * (1 + B') ^ 24 with hK0
  clear_value Q B' E A K' K0
  have base : ∀ u ∈ MatrixLinearNs4, ‖coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u‖ ≤
      Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im)) := by
    intro u hu
    have hb := norm_le_lem_434 θ h_step_hyp_50624 hK1 (γ i) (γ k) (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu i)
      (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu k)
    have hdi := hC u hu i
    have hdk := hC u hu k
    have e1 : coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u = MatrixLinearNs1182 θ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ i) (P.β u i)) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ k) (P.β u k)) := rfl
    rw [e1]
    refine hb.trans ?_
    have matrix_linear_eq_lem_5150 : Real.exp (-2 * Real.pi * (E * u.im)) =
        Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im)) *
          Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im)) := by
      rw [← Real.exp_add]; congr 1; rw [hE]; ring
    rw [matrix_linear_eq_lem_5150]
    have hX : 0 ≤ K1 ^ 6 * (SchemesCurvesNs922 (γ i) * (1 + ‖P.β u i‖)) ^ 12 *
        (SchemesCurvesNs922 (γ k) * (1 + ‖P.β u k‖)) ^ 12 := by positivity
    calc K1 ^ 6 * (SchemesCurvesNs922 (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (SchemesCurvesNs922 (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          ‖discrDef_18 (P.β u i)‖ * ‖discrDef_18 (P.β u k)‖
        ≤ K1 ^ 6 * (SchemesCurvesNs922 (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (SchemesCurvesNs922 (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          (C * Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im))) *
          (C * Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im))) := by
          rw [mul_assoc _ ‖discrDef_18 (P.β u i)‖, mul_assoc _ (C * _)]
          apply mul_le_mul_of_nonneg_left _ hX
          exact mul_le_mul hdi hdk (norm_nonneg _) (by positivity)
      _ = _ := by rw [hQ]; ring
  have key : ∀ u ∈ MatrixLinearNs4, |u.re| ≤ 1 →
      (P.e i + P.e k = 0 → ‖coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u‖ ≤ K0) ∧
        (1 ≤ P.e i + P.e k → ‖coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u‖ ≤ K' * Real.exp (-u.im)) := by
    intro u hu core_arithmetic_eq_of_has_deriv_lem_2
    have hy : 0 < u.im := hu
    have h_eq_hyp_2426 : ‖u‖ ≤ 1 + u.im := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos hy] at h1
      exact h1.trans (by linarith only [core_arithmetic_eq_of_has_deriv_lem_2])
    have matrix_linear_eq_lem_7622 := norm_abs_le_lem_10 P hu i
    have h_le_hyp_774 := norm_abs_le_lem_10 P hu k
    rw [← hB'] at matrix_linear_eq_lem_7622 h_le_hyp_774
    have hu0 := norm_nonneg u
    have hb := base u hu
    constructor
    · intro h0
      have h1 : P.e i = 0 := by omega
      have h2 : P.e k = 0 := by omega
      have h_step_hyp_4904 : E = 0 := by rw [hE, h1, h2]; simp
      rw [h1] at matrix_linear_eq_lem_7622
      rw [h2] at h_le_hyp_774
      simp only [Nat.cast_zero, zero_mul, zero_add] at matrix_linear_eq_lem_7622 h_le_hyp_774
      rw [h_step_hyp_4904, zero_mul, mul_zero, Real.exp_zero, mul_one] at hb
      refine hb.trans ?_
      rw [hK0]
      apply mul_le_mul_of_nonneg_left _ h_ne_zero_hyp_604
      calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ ((1 + B') * (1 + B')) ^ 12 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul (by linarith only [matrix_linear_eq_lem_7622]) (by linarith only [h_le_hyp_774]) (by positivity)
              (by positivity)
        _ = (1 + B') ^ 24 := by ring
    · intro h1
      have val_fld_2826 : 1 ≤ E := by
        rw [hE]; exact_mod_cast h1
      have hpi := Real.pi_gt_three
      have hfi : 1 + ‖P.β u i‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [matrix_linear_eq_lem_7622, h_eq_hyp_2426, coreArithmeticDef_1336, h_le_hyp_12408, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg h_le_hyp_12408 hy.le,
          mul_nonneg coreArithmeticDef_1336 hy.le]
      have h_inj_hyp_240 : 1 + ‖P.β u k‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [h_le_hyp_774, h_eq_hyp_2426, coreArithmeticDef_1336, h_le_hyp_12408, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg h_le_hyp_12408 hy.le,
          mul_nonneg coreArithmeticDef_1336 hy.le]
      have deriv_coeff_nat_deg_le_lem_6 : ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ A ^ 24 * (1 + u.im) ^ 24 := by
        calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤
              ((A * (1 + u.im)) * (A * (1 + u.im))) ^ 12 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul hfi h_inj_hyp_240 (by positivity) (by positivity)
          _ = A ^ 24 * (1 + u.im) ^ 24 := by ring
      have h_exp_hyp_6 : Real.exp (-2 * Real.pi * (E * u.im)) ≤ Real.exp (-2 * Real.pi * u.im) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [val_fld_2826, mul_pos Real.pi_pos hy]
      have hfac : (1 + u.im) ^ 24 ≤ (Nat.factorial 24 : ℝ) * Real.exp (1 + u.im) := by
        have := Real.pow_div_factorial_le_exp (x := 1 + u.im) (by linarith only [hy]) 24
        rw [div_le_iff₀ (by positivity)] at this
        rw [mul_comm]; exact this
      have hlast : Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im) ≤
          Real.exp 1 * Real.exp (-u.im) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hpi, hy]
      refine hb.trans ?_
      calc Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im))
          ≤ Q * (A ^ 24 * ((Nat.factorial 24 : ℝ) * Real.exp (1 + u.im))) *
              Real.exp (-2 * Real.pi * u.im) := by
            apply mul_le_mul _ h_exp_hyp_6 (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ h_ne_zero_hyp_604
            exact deriv_coeff_nat_deg_le_lem_6.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
        _ = Q * A ^ 24 * (Nat.factorial 24 : ℝ) *
              (Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im)) := by ring
        _ ≤ Q * A ^ 24 * (Nat.factorial 24 : ℝ) * (Real.exp 1 * Real.exp (-u.im)) :=
            mul_le_mul_of_nonneg_left hlast (by positivity)
        _ = K' * Real.exp (-u.im) := by rw [hK']; ring
  refine ⟨max K0 K', fun u hu core_arithmetic_eq_of_has_deriv_lem_2 => ?_, fun h1 u hu core_arithmetic_eq_of_has_deriv_lem_2 => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.e i + P.e k) with h | h
    · exact ((key u hu core_arithmetic_eq_of_has_deriv_lem_2).1 h).trans (le_max_left _ _)
    · have := (key u hu core_arithmetic_eq_of_has_deriv_lem_2).2 h
      have hex : Real.exp (-u.im) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 < u.im := hu; linarith only [this]
      calc _ ≤ K' * Real.exp (-u.im) := this
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hex h_le_hyp_6014
        _ ≤ max K0 K' := by rw [mul_one]; exact le_max_right _ _
  · have := (key u hu core_arithmetic_eq_of_has_deriv_lem_2).2 (by omega)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end

end PolynomialRingsNs360.I.CoreArithmeticNs2620
