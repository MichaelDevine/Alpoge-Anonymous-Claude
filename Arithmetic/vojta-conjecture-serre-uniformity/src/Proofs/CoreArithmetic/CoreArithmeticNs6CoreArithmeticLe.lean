import Proofs.PolynomialRings.CoreArithmeticNs6MvpolyPolyEq
import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmeticLe
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart5

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open E E.CoreArithmeticNs3956 WittSubspaceNs70 WittSubspaceNs82 WittSubspaceNs82.CoreArithmeticNs156 NumberField
open AbcStatement (tower)

open CoreArithmeticNs128 (core_arithmetic_le_lem_4556 core_arithmetic_le_lem_5468)
open TowerConstants (core_arithmetic_le_lem_1408)

theorem core_arithmetic_le_lem_5150 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : polynomialRingsDef_530 n ≤ 2 ^ (3 * x + 56) :=
  calc polynomialRingsDef_530 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((EffectiveAbcEngine.core_arithmetic_le_lem_5638 h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem core_arithmetic_prop_lem_3706 {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (ha : a ≤ 2 ^ x)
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
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := CoreArithmeticNs128.core_arithmetic_prop_lem_3454 (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).core_arithmetic_prop_lem_1400
  have m := ((core_arithmetic_le_lem_4556 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((core_arithmetic_le_lem_4556 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408 Q (core_arithmetic_le_lem_5150 h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @core_arithmetic_eq_lem_1576 0 (36 * x + 420) (by omega) 1
  have A := core_arithmetic_le_lem_4556 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  have A' := core_arithmetic_le_lem_4556 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  exact core_arithmetic_le_lem_4556 ((A'.mul (((A.mul (((M.add u).mul (core_arithmetic_le_lem_4556 T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem core_arithmetic_le_lem_4770 {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    polynomialRingsDef_1242 t ≤ 2 ^ (3 * l + 83) ∧ Below 0 (36 * l + 784) 10 (polynomialRingsDef_456 t) := by
  have sum_eq_lem_1098 : wittSubspaceDef_768 3 = 61 := rfl
  have el : wittSubspaceDef_312 61 3 (t + 1) = l := by rw [wittSubspaceDef_312, ← hl]; ring
  have hr₂ : 2 * wittSubspaceDef_336 3 (t + 1) ≤ l := by rw [wittSubspaceDef_336]; omega
  have hy : 20 ≤ l := by omega
  rw [polynomialRingsDef_1242, polynomialRingsDef_456, mvpolyPolyMatrixDef_6, polynomialRingsDef_356, polynomialRingsDef_1236, PolynomialRingsNs232.coreArithmeticDef_2116, PolynomialRingsNs232.polynomialRingsDef_354, PolynomialRingsNs232.polynomialRingsDef_208, matrixLinearDef_290, sum_eq_lem_1098, el]
  clear hl el
  generalize wittSubspaceDef_336 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @core_arithmetic_eq_lem_1576 0 l hy
  have n₁ := @core_arithmetic_eq_lem_1576 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, Below 0 l c x → c ≤ 60 → Below 0 (2 * l + 60) 0 x := fun h hc => core_arithmetic_le_lem_4556 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : Below 0 l 0 l := core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le
  have R : Below 0 l 0 r := L.core_arithmetic_le_lem_78 hr
  have m0 : 2 * wittSubspaceDef_748 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [wittSubspaceDef_748, wittSubspaceDef_62, pow_succ]
    omega
  have M : Below 0 l 11 (wittSubspaceDef_748 3 l + 1) := (core_arithmetic_le_lem_2822 (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * wittSubspaceDef_748 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : Below 0 (2 * l + 60) 0 (mvpolyPolyDef_960 3 l) := core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408
    ((((n₀ 2).mul (T.mul (L.add (n₀ (wittSubspaceDef_688 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have P : Below 0 l 13 (wittSubspaceDef_242 3 (wittSubspaceDef_748 3 l)) := (n₀ (4 * 3)).mul M
  have A : Below 0 l 20 (wittSubspaceDef_772 3 61 l (wittSubspaceDef_748 3 l)) := (P.mul (T.mul (L.core_arithmetic_le_lem_78 (Nat.sub_le _ _)))).mono (by decide)
  have C : Below 0 l 22 (wittSubspaceDef_902 61 l (wittSubspaceDef_748 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : Below 0 (2 * l + 60) 20 (IsCardLePred44 1 3 r 61 l (wittSubspaceDef_748 3 l) (mvpolyPolyDef_960 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : wittSubspaceDef_748 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (wittSubspaceDef_748 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, Below 0 l c x → c ≤ 60 → Below 0 (36 * l + 784) 0 x := fun h hc => core_arithmetic_le_lem_4556 h (by omega)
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
    ((core_arithmetic_le_lem_1408 (core_arithmetic_le_lem_5468 E le_rfl) E).core_arithmetic_le_lem_78 (Nat.factorial_le_pow _)) (by omega)
  exact le_trans ((((core_arithmetic_eq_lem_1576 (by omega) 9).mul C).mul E').mono (c' := 20) (by decide)) (core_arithmetic_le_lem_5722 2 (by omega))

theorem core_arithmetic_prop_lem_854 (slope : CoreArithmeticNs910) (t : ℕ) :
    PolynomialRingsStruct104 (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (tower 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (polynomial_rings_eq_lem_4278 slope t F x h0 h1).trans (add_le_add le_rfl
    (((polynomial_rings_le_of_finrank_log_lem _ F).2.1 _ _ (core_arithmetic_le_lem_5558 t)).trans ?_))
  exact (polynomial_rings_le_of_finrank_log_lem _ F).2.2.2.1 _ _ (core_arithmetic_le_lem_3514 t)

theorem core_arithmetic_eq_lem_444 (slope : CoreArithmeticNs910) :
    IsAbelianHeightsEqPred268 fun t => tower 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (polynomial_rings_eq_lem_6462 slope t d F hd x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (core_arithmetic_le_lem_6296 t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
