import Proofs.WittSubspace.IntegralPointsWittSubspace888
import Proofs.CoreArithmetic.DMvpolyPolyEq
import Proofs.WittSubspace.DRenameWittSubspaceEq
import Proofs.WittSubspace.DDegreesWittSubspaceMem

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open D (CoreArithmeticNs626 mvpolyPolyDef_518 mvpolyPolyDerivDef_46 wittPrimeDef_4 wittPrimeDef_28 mvpolyPolySuppDef_10 wittMvpolyPolyDef_58 wittMvpolyPolyDef_18 weighted_homog_prop_of_mvpoly_poly_lem_36 witt_subspace_mem_lem_182)

namespace WittSubspaceNs1010

theorem polynomial_rings_le_lem_68 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * (matrixDef_200 a N + 1 + 2 * N * (polynomial_rings_ne_zero_lem_12 a N + 1)) + 2 * N * (matrixDef_200 a N + 1 + polynomial_rings_ne_zero_lem_12 a N) ≤ polynomialRingsDef_192 a N ∧ 30 * a * N ^ 2 ≤ polynomialRingsDef_192 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [matrixDef_200, MatrixLinearNs1090, polynomial_rings_ne_zero_lem_12, polynomialRingsDef_192, show M + 2 - 1 = M + 1 from rfl]
  constructor <;> ring_nf <;> omega

theorem exp_le_of_log_lem_10 (p : ℕ) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    p * (2 * N * (polynomial_rings_ne_zero_lem_12 a N + 1)) ≤ MatrixLinearNs1090 a N * (2 * N * PolynomialRingsNs1498 p a N + 2 * N * linear_recurrence_eq_lem_486 p N) := by
  have hk : p ≤ 8 * N * linear_recurrence_eq_lem_486 p N := by
    have h1 := Nat.div_add_mod (p + 8 * N - 1) (8 * N)
    have h2 := Nat.mod_lt (p + 8 * N - 1) (show 0 < 8 * N by omega)
    unfold linear_recurrence_eq_lem_486
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize linear_recurrence_eq_lem_486 p (M + 1) = k at hk ⊢
  have h2 : p * (2 * a * M + 1) ≤ MatrixLinearNs1090 a (M + 1) * k :=
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (8 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold MatrixLinearNs1090; ring
  have h3 := Nat.mul_le_mul_left (2 * (M + 1)) h2
  simp only [polynomial_rings_ne_zero_lem_12, PolynomialRingsNs1498, Nat.add_sub_cancel]
  nlinarith [h3]

end WittSubspaceNs1010

open WittSubspaceNs1010 in
theorem witt_subspace_le_lem_644 : WittSubspaceNs1010 := by
  intro h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 hL h_eq_hyp_32 h_step_hyp_43102 hP hF hW a N l p _ hp G m0 ζ hG
  have ha : 1 ≤ a := hG.data.a1
  have hN : 2 ≤ N := hG.data.N2
  have h_le_hyp_10858 : 30 * a * N ^ 2 < p := (polynomial_rings_le_lem_68 ha hN).2.trans_lt hp
  obtain ⟨h_eq_hyp_2418, h_prime_hyp_2, matrix_linear_eq_of_mvpoly_poly_lem_12, witt_subspace_eq_zero_lem_174, IsPolyCoeffNatDegLePred6, h_step_hyp_40868⟩ := hW p (AlgClosureLoc6 p) a N G m0 ζ
  replace IsPolyCoeffNatDegLePred6 := IsPolyCoeffNatDegLePred6 ha (by omega)
  obtain ⟨C0, val_fld_5594, hc0, hc1⟩ := h7 p (AlgClosureLoc6 p) a N G hG.shape
  obtain ⟨b, h_step_hyp_49488⟩ := h_dvd_hyp_98 p (AlgClosureLoc6 p) a N l _ C0 hG.data hG.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 val_fld_5594
  have hdl := hG.data.R 1 (one_dvd _) (one_dvd _)
  have hdisc : (norm_integral_eq_of_measurable_lem (G.map (mapRingHom wittPrimeDef_28)) (derivative (G.map (mapRingHom wittPrimeDef_28)))).eval
    (wittMvpolyPolyDef_18 ζ (0, 0) / wittMvpolyPolyDef_18 ζ (2, 0) ^ (2 * N)) ≠ 0 := hG.matrix_linear_eq_lem_10600
  generalize norm_integral_eq_of_measurable_lem (G.map (mapRingHom wittPrimeDef_28)) (derivative (G.map (mapRingHom wittPrimeDef_28))) = Δ at h_step_hyp_49488 hdl hdisc
  generalize G.map (mapRingHom wittPrimeDef_28) = IsNatDegLePred24 at h_step_hyp_49488 val_fld_5594 hc0 hc1
  have h_prod_ne_zero_hyp_6 := hc0 ▸ witt_subspace_eq_zero_lem_174 (hG.rel 0) 0 (by norm_num)
  have val_fld_3716 := hc1 ▸ witt_subspace_eq_zero_lem_174 (hG.rel 0) 1 (by norm_num)
  have hx : wittMvpolyPolyDef_18 ζ (0, 0) ≠ 0 := hG.x0
  have hw : wittMvpolyPolyDef_18 ζ (2, 0) ≠ 0 := hG.polynomial_rings_lt_lem_158
  obtain ⟨h_step_hyp_51706, h_step_hyp_46626, h_weighted_homog_hyp_6, h_weighted_homog_hyp_10, matrix_linear_exists_lem_288⟩ := hL p (AlgClosureLoc6 p) a N IsNatDegLePred24 b Δ C0 h_step_hyp_49488 val_fld_5594
  obtain ⟨hat, hg⟩ := matrix_linear_exists_lem_288 _ h_prod_ne_zero_hyp_6 hw hdisc
  obtain ⟨q, qs, core_arithmetic_eq_lem_856, R, R', h_step_hyp_11990, h_step_hyp_57186, coeff_ne_zero_of_val_lem⟩ := h5 (AlgClosureLoc6 p) p a N _ b _ _ h_step_hyp_49488 h_le_hyp_10858 _ _
    (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (lead p (2 * N) 0) / wittMvpolyPolyDef_18 ζ (2, 0) ^ (p * (2 * N + 1))) hat hdisc
  have h_sum_le_hyp_90 : CoreArithmeticNs3798 p a N Δ 0 R R' :=
    ⟨(D.core_arithmetic_eq_lem_22398 (AlgClosureLoc6 p) a).2.2.1 _ _ _ (by omega) h_step_hyp_57186.1, (D.core_arithmetic_eq_lem_22398 (AlgClosureLoc6 p) a).2.2.1 _ _ _ (by omega) h_step_hyp_57186.2⟩
  obtain ⟨q', h_step_hyp_59804, h_step_hyp_35726, ρ, -, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, d1, d2, d3⟩ := core_arithmetic_eq_lem_23628 (AlgClosureLoc6 p) p a N _ b _ _ h_step_hyp_49488 h_le_hyp_10858 q qs core_arithmetic_eq_lem_856 R R' h_step_hyp_11990 h_sum_le_hyp_90
  obtain ⟨h_step_hyp_16638, h_step_hyp_63258, h_step_hyp_33744⟩ := h_eq_hyp_32 p (AlgClosureLoc6 p) a N IsNatDegLePred24 b Δ C0 h_step_hyp_49488 val_fld_5594 h_le_hyp_10858 q' h_step_hyp_59804 h_step_hyp_35726 ρ R R' h_step_hyp_57186 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 d1 d2 d3
  have h_step_hyp_48448 := h_step_hyp_33744 _ h_prod_ne_zero_hyp_6 val_fld_3716 hw coeff_ne_zero_of_val_lem
  have hg0 : mvpolyPolyDerivDef_46 p (AlgClosureLoc6 p) (mvpolyPolyDef_518 (AlgClosureLoc6 p) (mvpolyPolyDef_1266 a N IsNatDegLePred24)) ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨h_eq_hyp_5818, α, β, log_height_le_lem_26, hα, hβ⟩ := h_step_hyp_43102 p (AlgClosureLoc6 p) a N (MatrixLinearNs1090 a N) (a * N * (N - 1)) (polynomial_rings_ne_zero_lem_12 a N + 1) Δ h_step_hyp_49488.ne h_step_hyp_49488.nat_deg_eq_fld_2
  have e1 : 2 * N * (a * (N - 1)) + wittSubspaceDef_888 a N 1 = 2 * N * (a * N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [wittSubspaceDef_888, Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  obtain ⟨V, A, PolynomialRingsNs1206, CoreArithmeticNs3744, hV, h_step_hyp_49104, h_step_hyp_53082, hA, h_step_hyp_4904, val_fld_2826⟩ := hP p (AlgClosureLoc6 p) (wittSubspaceDef_888 a N) _ _ _ _ (MatrixLinearNs1090 a N) _ _ _ _ _ rfl hg0 h_step_hyp_51706
    h_step_hyp_46626 (e1 ▸ h_weighted_homog_hyp_6) (e1 ▸ h_weighted_homog_hyp_10) h_step_hyp_16638 h_eq_hyp_5818 h_step_hyp_63258 (exp_le_of_log_lem_10 p ha hN)
  have e2 : MatrixLinearNs1090 a N * (2 * N * PolynomialRingsNs1498 p a N) + 2 * p * (2 * N * (a * (N - 1))) = p * (2 * N * polynomial_rings_ne_zero_lem_12 a N) := by
    unfold polynomial_rings_ne_zero_lem_12 PolynomialRingsNs1498; ring
  rw [e2] at hV hA h_step_hyp_4904 val_fld_2826
  obtain ⟨u, hu⟩ : ∃ u, MatrixLinearNs1090 a N * Δ.natDegree = u + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (by unfold MatrixLinearNs1090; positivity) (by omega))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, MatrixLinearNs1090 a N * (a * N * (N - 1)) = u + 1 + v :=
    Nat.exists_eq_add_of_le (hu ▸ Nat.mul_le_mul_left _ h_step_hyp_49488.nat_deg_eq_fld_2)
  have h_finrank_le_hyp_46 : matrixDef_200 a N = u + 1 + v + polynomial_rings_ne_zero_lem_12 a N := by unfold matrixDef_200; rw [core_arithmetic_eq_lem_15176]
  have matrix_linear_eq_lem_9940 : p * MatrixLinearNs1090 a N * (2 * N * Δ.natDegree) = p * (2 * N * (u + 1)) := by rw [← hu]; ring
  rw [matrix_linear_eq_lem_9940] at hA h_step_hyp_4904 val_fld_2826
  rw [core_arithmetic_eq_lem_15176, hu, show u + 1 + v + (polynomial_rings_ne_zero_lem_12 a N + 1) - (u + 1) = v + polynomial_rings_ne_zero_lem_12 a N + 1 by omega] at hα
  rw [core_arithmetic_eq_lem_15176] at hβ log_height_le_lem_26
  rw [show p * (2 * N * (u + 1)) + p * (2 * N * polynomial_rings_ne_zero_lem_12 a N) - p * (2 * N * (polynomial_rings_ne_zero_lem_12 a N + 1)) = p * (2 * N * u) from
    Nat.sub_eq_of_eq_add (by ring)] at hA
  have h_step_hyp_4492 := weighted_homog_prop_of_mvpoly_poly_lem_36 hα p
  have h_step_hyp_40060 : (α ^ p * A + β ^ p * V).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (p * (2 * N * matrixDef_200 a N)) := by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · convert h_step_hyp_4492.mul hA using 1
      rw [h_finrank_le_hyp_46]; ring
    · convert (weighted_homog_prop_of_mvpoly_poly_lem_36 hβ p).mul hV using 1
      rw [h_finrank_le_hyp_46]; ring
  have h_eq_hyp_7744 : MvPolynomial.X (2, 0) ^ (p * (2 * N * (polynomial_rings_ne_zero_lem_12 a N + 1))) * (α ^ p * A + β ^ p * V) =
      V * (MvPolynomial.X (0, 0) ^ p) ^ (matrixDef_200 a N + 1) + -(α ^ p * PolynomialRingsNs1206) * mvpolyPolyDef_518 (AlgClosureLoc6 p) (mvpolyPolyDef_1266 a N IsNatDegLePred24) ^ p +
        -(α ^ p * CoreArithmeticNs3744) * CoreArithmeticNs1616 p a N IsNatDegLePred24 C0 := by
    have h := congrArg (· ^ p) log_height_le_lem_26
    simp only [add_pow_char, mul_pow, ← pow_mul] at h
    rw [mul_comm (MatrixLinearNs1090 a N) p, mul_comm (2 * N * (polynomial_rings_ne_zero_lem_12 a N + 1)) p, mul_comm _ p] at h
    rw [← pow_mul, h_finrank_le_hyp_46, add_assoc (u + 1 + v), h]
    linear_combination (-α ^ p) * h_step_hyp_53082
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_eq_hyp_4600 : ∀ (e : ℕ) (E : CoreArithmeticNs626 (AlgClosureLoc6 p)), E.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) e →
      e ≤ p * (2 * N * (matrixDef_200 a N + 1 + polynomial_rings_ne_zero_lem_12 a N)) →
      wittMvpolyPolyDef_58 (AlgClosureLoc6 p) E ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) 1 ((2 * N * (matrixDef_200 a N + 1 + polynomial_rings_ne_zero_lem_12 a N) : ℕ) : ℝ) := by
    intro e E hE he
    refine witt_subspace_mem_lem_182 (IsPolyCoeffNatDegLePred6 e E hE).2 ?_
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have hE : ∀ {E : CoreArithmeticNs626 (AlgClosureLoc6 p)} {j : ℕ}, E.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p)
      (p * (2 * N * (u + 1)) + p * (2 * N * polynomial_rings_ne_zero_lem_12 a N) - j) →
      wittMvpolyPolyDef_58 (AlgClosureLoc6 p) (-(α ^ p * E)) ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) 1 ((2 * N * (matrixDef_200 a N + 1 + polynomial_rings_ne_zero_lem_12 a N) : ℕ) : ℝ) := by
    intro E j hE
    rw [map_neg]
    refine neg_mem (h_eq_hyp_4600 _ _ (h_step_hyp_4492.mul hE) ((Nat.add_le_add_left (Nat.sub_le _ _) _).trans (le_of_eq ?_)))
    rw [h_finrank_le_hyp_46]; ring
  have h_eq_hyp_4996 := h_eq_hyp_4600 _ _ h_step_hyp_40060 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have heq := congrArg (wittMvpolyPolyDef_58 (AlgClosureLoc6 p)) h_eq_hyp_7744
  rw [← hc0, ← hc1] at heq
  simp only [map_add (wittMvpolyPolyDef_58 (AlgClosureLoc6 p)) (_ + _), map_add (wittMvpolyPolyDef_58 (AlgClosureLoc6 p)) (V * _), map_mul (wittMvpolyPolyDef_58 (AlgClosureLoc6 p)) (-_),
    map_mul (wittMvpolyPolyDef_58 (AlgClosureLoc6 p)) V, map_mul (wittMvpolyPolyDef_58 (AlgClosureLoc6 p)) (MvPolynomial.X _ ^ _), map_pow] at heq
  rw [h_eq_hyp_2418 0 (by norm_num), h_eq_hyp_2418 1 (by norm_num), ← h_step_hyp_40868,
    show wittMvpolyPolyDef_58 (AlgClosureLoc6 p) (MvPolynomial.X (2, 0)) = MvPolynomial.X (mvpolyPolySuppDef_10 2 0) by simp [wittMvpolyPolyDef_58, D.wittSubspaceDef_716]] at heq
  have hk := (polynomial_rings_le_lem_68 ha hN).1
  refine ⟨wittMvpolyPolyDef_58 _ (α ^ p * A + β ^ p * V), witt_subspace_mem_lem_182 h_eq_hyp_4996 (Nat.cast_le.2 (by omega)), ?_,
    hF p (AlgClosureLoc6 p) (wittWittMvpolyDef_8 p (AlgClosureLoc6 p) a N G m0) (wittPrimeDef_28 m0) _ _ _ _ _ _ _ _ hG.m0' h_prime_hyp_2 h_eq_hyp_4996
      (h_eq_hyp_4600 _ _ hV (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (hE h_step_hyp_4904) (hE val_fld_2826) heq (by omega) hk, ?_⟩
  · refine witt_subspace_mem_lem_182 (IsPolyCoeffNatDegLePred6 _ _ h_step_hyp_40060).1 (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    intro h
    have h' := congrArg (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ)) h_eq_hyp_7744
    rw [map_mul, h, mul_zero] at h'
    simp only [map_add, map_mul, map_pow, h_prod_ne_zero_hyp_6, val_fld_3716, MvPolynomial.eval_X, zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero, add_zero, h_step_hyp_49104 _ h_prod_ne_zero_hyp_6] at h'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_step_hyp_48448)) (pow_ne_zero _ (pow_ne_zero _ hx)) h'.symm

end Arithmetic2.IntegralPoints
