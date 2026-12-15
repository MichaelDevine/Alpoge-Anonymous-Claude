import Proofs.WittSubspace.CoreArithmeticNs6WittSubspace320
import Proofs.PolynomialRings.OverLogNeZero
import Proofs.WittSubspace.CoreArithmeticNs6LogPrimeStruct4
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRingsEq
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings520
import Proofs.CoreArithmetic.AllDegreesFormDiscrFinrankLog
import Proofs.AbelianHeights.AllDegreesFormLogLe490
import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIrred
import Proofs.CoreArithmetic.AllDegreesFormFinrankLt68
import Proofs.WittSubspace.AllDegreesFormWittSubspaceNe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open NumberField Module MvPolynomial WittSubspaceNs82 WittSubspaceNs82.CoreArithmeticNs156

private lemma mvpoly_poly_eq_lem_372 (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]

private lemma mvpoly_poly_exp_le_lem_10 {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤ Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [mvpoly_poly_eq_lem_372, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem polynomial_rings_prop_lem_518 {e₀ n B : ℕ} (sumDef_264 : MvpolyPolyExpStruct2 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    PolynomialRingsStruct104 (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_496
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (polynomial_rings_le_of_finrank_log_lem e₀ F).2.2.2.2 B
  have hN := log_le_lem_490 ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : AbcStatement.ht ((a : F) / b) < artinGaloisDef_40 e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F) (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using mvpoly_poly_prop_lem_144 F
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, polynomial_rings_eq_lem_496, sub_eq_zero, hab]
  have key := sumDef_264 F _ 0 hhom hsq le_rfl mvpoly_poly_exp_le_lem_10 a b polynomial_rings_eq_lem_496 matrix_linear_eq_of_mvpoly_poly_lem_12 (by simpa using hlt)
  have h_integral_hyp_2 := abelian_heights_le_lem_672 a b ha0 polynomial_rings_eq_lem_496 hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have h_eq_hyp_1326 : AbcStatement.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * AbcStatement.logarithmicRadical ((a : F) / b) := calc
    AbcStatement.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        AbcStatement.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans h_integral_hyp_2) (by positivity)
  linarith

private lemma log_exp_le_lem_204 (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem discr_log_abs_le_lem_54 (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    artinGaloisDef_40 e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  set L : ℝ := Real.log |(discr F : ℝ)| with h_step_hyp_18942
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    rw [h_abs_hyp_130]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have h_finrank_le_hyp_120 : d ≤ 2 * (1 + L) := discr_finrank_log_le_lem_20 F
  have deriv_coeff_nat_deg_le_lem_6 := log_exp_le_lem_204 e₀ core_arithmetic_eq_lem_3242
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold artinGaloisDef_40 discrFinrankLogDef_4
  rw [← h_abs_hyp_130, ← h_step_hyp_18942]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg core_arithmetic_eq_lem_3242])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring

theorem polynomial_rings_le_lem_1086 {n : ℕ} (hn : 0 < n) : 1 ≤ polynomialRingsDef_530 n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.CoreArithmeticNs3914.coreArithmeticDef_50; omega) 2)

variable (slope : CoreArithmeticNs910)
include slope

theorem polynomial_rings_eq_lem_7316 {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsWittSubspaceNeZeroPred20 F ι κ) (polynomialRingsDef_530 n) n a (polynomialRingsDef_786 n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  polynomial_rings_eq_lem_3726 (polynomial_rings_le_lem_1086 hn) core_arithmetic_eq_lem_23668 hn hna
    (witt_subspace_eq_lem_1464 (polynomial_rings_le_lem_1086 hn) witt_subspace_ne_zero_lem_8 hn h₃
      (ConstantTuple.PolynomialRingsNs1018.Over.polynomial_rings_eq_lem_3838 hn (sq h₃) (witt_subspace_prop_lem_320 slope (sq (sq h₃)))))

theorem polynomial_rings_prop_lem_270 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    MvpolyPolyExpStruct2 q (1 / (t + 1)) (polynomialRingsDef_530 (polynomialRingsDef_1236 q t)) (mvpolyPolyMatrixDef_6 q t) :=
  polynomial_rings_prop_lem_88 (polynomial_rings_le_lem_1086 (Nat.succ_pos _)) (PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_4708 core_arithmetic_eq_lem_23668 witt_subspace_ne_zero_lem_8)
    _ _ _ _ q t hq (computable_eq_lem_776 q)
    (polynomial_rings_eq_lem_7316 slope (Nat.succ_pos _) (le_max_right _ _))

theorem polynomial_rings_eq_lem_4278 (t : ℕ) : PolynomialRingsStruct104 (1 / (t + 1)) (polynomialRingsDef_1242 t) (polynomialRingsDef_456 t) :=
  polynomial_rings_prop_lem_518 (polynomial_rings_prop_lem_270 slope le_rfl (t + 1))

theorem polynomial_rings_eq_lem_6462 : IsAbelianHeightsEqPred268 polynomialRingsDef_964 := fun t _ F _ _ _ x h0 h1 =>
  (polynomial_rings_eq_lem_4278 slope t F x h0 h1).trans (add_le_add le_rfl (discr_log_abs_le_lem_54 _ _ F))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
