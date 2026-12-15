import Proofs.WittSubspace.CoreArithmeticNs6WittSubspace320
import Proofs.WittSubspace.OverLogNeZero
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings520Part2
import Proofs.PolynomialRings.AllDegreesFormDiscrFinrankLog
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2
import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmeticLePart3
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLogPart3

section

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
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤
        Real.exp 0 := by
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
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
        ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F)
      (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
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
    MvpolyPolyExpStruct2 q (1 / (t + 1)) (polynomialRingsDef_530 (polynomialRingsDef_1236 q t)) (polynomialRingsDef_850 q t) :=
  polynomial_rings_prop_lem_88 (polynomial_rings_le_lem_1086 (Nat.succ_pos _))
      (PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_4708 core_arithmetic_eq_lem_23668 witt_subspace_ne_zero_lem_8)
    _ _ _ _ q t hq (computable_eq_lem_776 q)
    (polynomial_rings_eq_lem_7316 slope (Nat.succ_pos _) (le_max_right _ _))

theorem polynomial_rings_eq_lem_4278 (t : ℕ) : PolynomialRingsStruct104 (1 / (t + 1)) (polynomialRingsDef_1242 t) (polynomialRingsDef_456 t) :=
  polynomial_rings_prop_lem_518 (polynomial_rings_prop_lem_270 slope le_rfl (t + 1))

theorem polynomial_rings_eq_lem_6462 : IsAbelianHeightsEqPred268 polynomialRingsDef_964 :=
  fun t _ F _ _ _ x h0 h1 =>
  (polynomial_rings_eq_lem_4278 slope t F x h0 h1).trans (add_le_add le_rfl (discr_log_abs_le_lem_54 _ _ F))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6

end

end

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open E E.CoreArithmeticNs3956 WittSubspaceNs70 WittSubspaceNs82 WittSubspaceNs82.CoreArithmeticNs156 NumberField
open AbcStatement (tower)

open CoreArithmeticNs128 (core_arithmetic_le_lem_4556 core_arithmetic_le_lem_5468)
open TowerConstants (core_arithmetic_le_lem_1408)

theorem core_arithmetic_le_lem_5150 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : polynomialRingsDef_530 n ≤ 2 ^ (3 * x + 56) :=
  calc polynomialRingsDef_530 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((EffectiveAbcEngine.core_arithmetic_le_lem_5638 h₀).trans
              (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem core_arithmetic_prop_lem_3706 {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x)
    (ha : a ≤ 2 ^ x)
    (hk : Below 0 (2 * x + 100) 0 k) : Below 0 (36 * x + 460) 0 (polynomialRingsDef_786 n a k) := by
  have c := @core_arithmetic_eq_lem_1576 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold polynomialRingsDef_786 wittSubspaceDef_166 TowerConstants.coreArithmeticDef_2768 polynomialRingsDef_60 polynomialRingsDef_330 polynomialRingsDef_912
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : Below 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : Below 0 (9 * x + 145) 0 (MatrixLinearNs1664.coreArithmeticDef_2322 b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize MatrixLinearNs1664.coreArithmeticDef_2322 b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @core_arithmetic_eq_lem_1576 0 (9 * x + 145) (by omega)
  have h2 : Below 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega)
        (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := CoreArithmeticNs128.core_arithmetic_prop_lem_3454 (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).core_arithmetic_prop_lem_1400
  have m := ((core_arithmetic_le_lem_4556 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono
      (c' := 2) (by decide)
  have Q := ((core_arithmetic_le_lem_4556 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408 Q (core_arithmetic_le_lem_5150 h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @core_arithmetic_eq_lem_1576 0 (36 * x + 420) (by omega) 1
  have A := core_arithmetic_le_lem_4556 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  have A' := core_arithmetic_le_lem_4556 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  exact core_arithmetic_le_lem_4556 ((A'.mul (((A.mul (((M.add u).mul (core_arithmetic_le_lem_4556 T (by omega))).add u)).pow 2).add
      u)).mono
    (c' := 20) (by decide)) (by omega)

theorem core_arithmetic_le_lem_4770 {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    polynomialRingsDef_1242 t ≤ 2 ^ (3 * l + 83) ∧ Below 0 (36 * l + 784) 10 (polynomialRingsDef_456 t) := by
  have sum_eq_lem_1098 : wittSubspaceDef_768 3 = 61 := rfl
  have el : wittSubspaceDef_312 61 3 (t + 1) = l := by rw [wittSubspaceDef_312, ← hl]; ring
  have hr₂ : 2 * wittSubspaceDef_336 3 (t + 1) ≤ l := by rw [wittSubspaceDef_336]; omega
  have hy : 20 ≤ l := by omega
  rw [polynomialRingsDef_1242, polynomialRingsDef_456, polynomialRingsDef_850, polynomialRingsDef_356, polynomialRingsDef_1236, PolynomialRingsNs232.coreArithmeticDef_2116, PolynomialRingsNs232.polynomialRingsDef_354,
      PolynomialRingsNs232.polynomialRingsDef_208, matrixLinearDef_290, sum_eq_lem_1098, el]
  clear hl el
  generalize wittSubspaceDef_336 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @core_arithmetic_eq_lem_1576 0 l hy
  have n₁ := @core_arithmetic_eq_lem_1576 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, Below 0 l c x → c ≤ 60 → Below 0 (2 * l + 60) 0 x :=
      fun h hc => core_arithmetic_le_lem_4556 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : Below 0 l 0 l := core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le
  have R : Below 0 l 0 r := L.core_arithmetic_le_lem_78 hr
  have m0 : 2 * wittSubspaceDef_748 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl,
          ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [wittSubspaceDef_748, wittSubspaceDef_62, pow_succ]
    omega
  have M : Below 0 l 11 (wittSubspaceDef_748 3 l + 1) := (core_arithmetic_le_lem_2822 (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * wittSubspaceDef_748 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : Below 0 (2 * l + 60) 0 (wittSubspaceDef_264 3 l) := core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408
    ((((n₀ 2).mul (T.mul (L.add (n₀ (wittSubspaceDef_688 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30)
        (by decide)) S)
    (by omega)
  have P : Below 0 l 13 (wittSubspaceDef_242 3 (wittSubspaceDef_748 3 l)) := (n₀ (4 * 3)).mul M
  have A : Below 0 l 20 (wittSubspaceDef_772 3 61 l (wittSubspaceDef_748 3 l)) :=
      (P.mul (T.mul (L.core_arithmetic_le_lem_78 (Nat.sub_le _ _)))).mono (by decide)
  have C : Below 0 l 22 (wittSubspaceDef_902 61 l (wittSubspaceDef_748 3 l)) :=
      (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : Below 0 (2 * l + 60) 20 (IsCardLePred44 1 3 r 61 l (wittSubspaceDef_748 3 l) (wittSubspaceDef_264 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : wittSubspaceDef_748 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (wittSubspaceDef_748 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, Below 0 l c x → c ≤ 60 → Below 0 (36 * l + 784) 0 x :=
      fun h hc => core_arithmetic_le_lem_4556 h (by omega)
  have B := core_arithmetic_le_lem_4556 (core_arithmetic_prop_lem_3706 (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (core_arithmetic_le_lem_4556 Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(core_arithmetic_le_lem_5150 (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem core_arithmetic_le_lem_3514 (t : ℕ) : polynomialRingsDef_1242 t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (core_arithmetic_le_lem_4770 rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem core_arithmetic_le_lem_5558 (t : ℕ) : polynomialRingsDef_456 t ≤ tower 2 (2 ^ 16 * (t + 2)) :=
  le_trans (core_arithmetic_le_lem_4770 rfl).2 (core_arithmetic_le_lem_5722 2 (by omega))

theorem core_arithmetic_le_lem_6296 (t : ℕ) : polynomialRingsDef_964 t ≤ tower 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := core_arithmetic_le_lem_4770 (t := t) rfl
  have E' : Below 0 (36 * (1488 * (t + 2)) + 784) 0 (polynomialRingsDef_1242 t).factorial := core_arithmetic_le_lem_4556
    ((core_arithmetic_le_lem_1408 (core_arithmetic_le_lem_5468 E le_rfl) E).core_arithmetic_le_lem_78 (Nat.factorial_le_pow _))
        (by omega)
  exact le_trans ((((core_arithmetic_eq_lem_1576 (by omega) 9).mul C).mul E').mono (c' := 20) (by decide))
      (core_arithmetic_le_lem_5722 2 (by omega))

theorem core_arithmetic_prop_lem_854 (slope : CoreArithmeticNs910) (t : ℕ) :
    PolynomialRingsStruct104 (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (tower 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (polynomial_rings_eq_lem_4278 slope t F x h0 h1).trans (add_le_add le_rfl
    (((polynomial_rings_le_of_finrank_log_lem _ F).2.1 _ _ (core_arithmetic_le_lem_5558 t)).trans ?_))
  exact (polynomial_rings_le_of_finrank_log_lem _ F).2.2.2.1 _ _ (core_arithmetic_le_lem_3514 t)

theorem core_arithmetic_eq_lem_444 (slope : CoreArithmeticNs910) :
    IsAbelianHeightsEqPred268 fun t => tower 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (polynomial_rings_eq_lem_6462 slope t d F hd x h0 h1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (core_arithmetic_le_lem_6296 t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
