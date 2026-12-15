import Proofs.PolynomialRings.CoreArithmeticNs1398CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs120CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs1398
open MvPolynomial PolynomialRingsNs274

theorem abelian_heights_le_lem_14 {t L R a : ℕ} (b : 1000 ≤ t) (r : R ≤ t) (n : a ≤ t) (l : L ≤ t) : t * ((1000 ^ R) ^ a * ((R + 1) * (L * t ^ R))) ≤ tensorPower^[3] t := by
  have p := matrix_linear_exists_lem_1464 t
  have p' := matrix_linear_exists_lem_1464 (tensorPower t)
  have e1 : (1000 ^ R) ^ a ≤ tensorPower (tensorPower t) := artin_galois_le_of_nat_deg_lem ((artin_galois_le_of_nat_deg_lem (by omega) (by omega)).trans le_self_add) (by omega)
  have e2 : t ^ R ≤ tensorPower t := artin_galois_le_of_nat_deg_lem (by omega) (by omega)
  refine le_trans ?_ (artin_galois_le_of_nat_deg_lem (a := tensorPower (tensorPower t) + 2) (b := 5) le_rfl (by omega))
  rw [pow_succ', pow_succ', pow_succ', sq]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
theorem norm_prod_le_of_diff_on_diff_lem {s a R : ℕ} {ζ : V s} {F} (o : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear R) (n : a ≤ R) {f : V a → ℂ} (h : CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 1000 a) f) {σ : ℤ} (u : σ * σ = 1)
    (d : DifferentiableOn ℂ (fun y => f y ^ σ) (MatrixLinearNs1610 1000 a)) : ∀ y ∈ MatrixLinearNs1610 900 a, ‖f y ^ σ‖ * ∏ j, ‖y j‖ ^ R ≤ (F^[2] R : ℕ) := fun y m => by
  obtain ⟨Q, z, q, e⟩ := h
  have r : R ≤ F R := o.core_arithmetic_le_lem_8 R
  have r' : 1000 ≤ F R := le_trans (by decide) (le_trans b r)
  have c0 : s ≤ F R := o.polynomial_rings_le_lem_132 0 R
  have l := z.matrixLinearDef_1552 (r.trans (matrix_linear_exists_lem_1464 _)) (by rw [Fintype.card_option, Fintype.card_fin]; nlinarith [sqrt_norm_sum_le_lem (F R)])
  obtain ⟨k, i, j⟩ := (optionEquivLeft ℂ _ Q).support.exists_max_image (fun i => σ * i)
    (Polynomial.support_nonempty.2 ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 q))
  have c : (optionEquivLeft ℂ _ Q).support.card ≤ R + 1 := (Polynomial.card_supp_le_succ_natDegree _).trans
    (Nat.succ_le_succ ((natDegree_optionEquivLeft ℂ Q).trans_le ((degreeOf_le_totalDegree _ _).trans z.deg_ne_lem)))
  have p : F R ≤ tensorPower^[2] (tensorPower (F R)) := (matrix_linear_exists_lem_1464 (F R)).trans (polynomial_rings_le_lem_1484 (Nat.zero_le 2) (tensorPower (F R)))
  refine (core_arithmetic_eq_lem_300 a _ _ ((R + 1 : ℕ) * ((tensorPower^[2] (tensorPower (F R)) : ℕ) * (F R : ℝ) ^ R)) (Polynomial.mem_support_iff.1 i) (l.coeff_eq_lem_6 k).deg_ne_lem
    (fun w => by rw [optionEquivLeft_coeff_coeff]; exact z.lo o) (Nat.cast_nonneg _) d (fun x m => (IsCoreArithmeticEqPred2272 (n := fun i => σ * i)
      (c := fun i => eval x ((optionEquivLeft ℂ _ Q).coeff i)) i (fun l c => (j l (Finset.mem_of_mem_erase c)).lt_of_ne fun e =>
        Finset.ne_of_mem_erase c (Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) e))) ?g1 fun i => (l.coeff_eq_lem_6 i).artin_galois_exists_lem_222
          (Nat.one_le_cast.2 (show 1 ≤ F R by omega)) (fun i => (o.up.2 i).trans (Nat.cast_le.2 (o.linear_recurrence_eq_lem_96 0 R)))
          fun i => (m i).2.le.trans (Nat.ofNat_le_cast.2 r')).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by positivity))) y m).trans ?g2
  case g1 =>
    simp only [← zpow_mul, ← mul_assoc, u, one_mul, zpow_natCast]
    rw [← e x m, optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  case g2 =>
    have := (Nat.mul_le_mul p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p R))))).trans
      (abelian_heights_le_lem_14 (r'.trans p) (r.trans p) ((n.trans r).trans p) le_rfl)
    replace this : _ ≤ F^[2] R := o.polynomial_rings_le_lem_388 (j := 6) (k := 1) b this
    exact_mod_cast this
theorem submodule_mem_lem_284 : IsMatrixExistsPred44 := fun _ _ _ _ o b _ n f d h => by
  simpa only [zpow_one] using norm_prod_le_of_diff_on_diff_lem o b n h (mul_one 1) (by simpa only [zpow_one] using d.differentiableOn)
end PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs1398
