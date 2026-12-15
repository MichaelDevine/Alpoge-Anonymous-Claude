import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.MatrixLinear.CoreArithmeticNs1418Mono

set_option autoImplicit false
namespace TorsionPoints.P.CoreArithmeticNs938
open CoreArithmeticNs1418

theorem core_arithmetic_eq_lem_18856 (k : ℕ) : ack 5 (ack 6 k) = ack 6 (k + 1) := (ack_succ_succ 5 k).symm

theorem core_arithmetic_eq_lem_19674 : ContainsSpecialLinear (ack 5 1) := by
  have e0 : ack 4 0 = 13 := by rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three] <;> norm_num
  have e1 : ack 4 1 = 65533 := by
    rw [show ack 4 1 = ack 3 (ack 4 0) from ack_succ_succ 3 0, e0, ack_three] <;> norm_num
  have e2 : ack 5 1 = ack 4 (ack 4 1) := by
    rw [show ack 5 1 = ack 4 (ack 5 0) from ack_succ_succ 4 0, show ack 5 0 = ack 4 1 from ack_succ_zero 4]
  have h := add_lt_ack 4 (ack 4 1)
  unfold ContainsSpecialLinear; rw [e2]; omega

theorem sum_eq_lem_20 {n a : ℕ} (hn : ContainsSpecialLinear n) (h : Le 99 n a) : a ≤ ack 5 (ack 5 n) := by
  have h2 : n + 99 ≤ ack 5 n := by
    have := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl n)
    rw [ack_two] at this; unfold ContainsSpecialLinear at hn; omega
  exact (h hn).trans ((abs_le_lem_336 99 n).trans (ack_le_ack (by norm_num) h2))

theorem IsPolynomialRingsLePred {z a : ℕ} (hz : ContainsSpecialLinear z) (h : Le 99 z a) : a ≤ ack 5 (z.factorial + 999) :=
  (h hz).trans ((abs_le_lem_336 99 z).trans (ack_le_ack (by norm_num) (by have := Nat.self_le_factorial z; omega)))

theorem core_arithmetic_le_lem_1918 {a b c R X Y : ℕ} (hR : ContainsSpecialLinear R) (hac : a < c) (hbc : b < c) (hX : X ≤ tensorPower b R Y) :
    tensorPower a R X ≤ tensorPower c R Y := by
  unfold tensorPower at *
  have hA : E a R ≤ E (max a b) R := core_arithmetic_le_lem_5820 (le_max_left a b) R
  have hB : E b R ≤ E (max a b) R := core_arithmetic_le_lem_5820 (le_max_right a b) R
  have hM : ContainsSpecialLinear (E (max a b) R) := hR.E _
  have h4 : absDef_436 (E (max a b) R) (E (max a b) R) ≤ E c R := by
    rw [← core_arithmetic_eq_lem_20330]; exact core_arithmetic_le_lem_5820 (Nat.succ_le_of_lt (max_lt hac hbc)) R
  generalize E (max a b) R = M at hA hB hM h4
  have IsConvexMeasureExistsPred82 : 2 ≤ Y + 2 := by omega
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have h1 : X + 2 ≤ (Y + 2) ^ M + 2 := by
    have := Nat.pow_le_pow_right (show 0 < Y + 2 by omega) hB
    omega
  have t : 2 ≤ (Y + 2) ^ M := IsConvexMeasureExistsPred82.trans ((pow_one (Y + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hM1))
  have h2 : (Y + 2) ^ M + 2 ≤ (Y + 2) ^ (M + 1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left ((Y + 2) ^ M) IsConvexMeasureExistsPred82]
  have h3 : (M + 1) * M ≤ absDef_436 M M := by
    have : Le 2 M ((M + 1) * M) := Le.mul (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 le_rfl)
    exact (this hM).trans (core_arithmetic_le_lem_1846 (le_trans (by norm_num) hM) M)
  calc (X + 2) ^ E a R ≤ ((Y + 2) ^ (M + 1)) ^ E a R := Nat.pow_le_pow_left (h1.trans h2) _
    _ ≤ ((Y + 2) ^ (M + 1)) ^ M := Nat.pow_le_pow_right (by positivity) hA
    _ = (Y + 2) ^ ((M + 1) * M) := (pow_mul _ _ _).symm
    _ ≤ (Y + 2) ^ E c R := Nat.pow_le_pow_right (by omega) (h3.trans h4)

theorem matrix_linear_exists_lem_400 (a R X : ℕ) (hR : ContainsSpecialLinear R) : X ≤ tensorPower a R X ∧ tensorPower a (E 1 R) X = tensorPower (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ tensorPower 1 R X ∧ X ^ n ≤ tensorPower 1 R X ∧
      (E 1 R * X * (E 1 R * X)) ^ 2 ≤ tensorPower 2 R X := by
  have hX : 1 ≤ X + 2 := by omega
  refine ⟨?_, by unfold tensorPower; rw [abs_le_lem_1444], fun n hn => ⟨?_, ?_, ?_⟩⟩
  · unfold tensorPower
    have h0 : 1 ≤ E a R := le_trans (le_trans (by norm_num) hR) (core_arithmetic_le_lem_4468 a R)
    calc X ≤ X + 2 := Nat.le_add_right X 2
      _ = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ E a R := Nat.pow_le_pow_right hX h0
  · unfold tensorPower
    have h4 : 4 ≤ (X + 2) ^ 2 := by nlinarith
    have hl : 2 * (n * n) + 1 ≤ E 1 R := matrix_linear_prop_of_surj_lem_4 hR (by
      repeat' first | exact Le.coreArithmeticDef_56 hn | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul)
    calc 4 ^ (n * n) * X ≤ (X + 2) ^ (2 * (n * n)) * (X + 2) ^ 1 := by
          rw [pow_mul (X + 2) 2 (n * n), pow_one]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.le_add_right X 2)
      _ = (X + 2) ^ (2 * (n * n) + 1) := (pow_add _ _ _).symm
      _ ≤ (X + 2) ^ E 1 R := Nat.pow_le_pow_right hX hl
  · unfold tensorPower
    exact (Nat.pow_le_pow_left (Nat.le_add_right X 2) n).trans
      (Nat.pow_le_pow_right hX (hn.trans (core_arithmetic_le_lem_4468 1 R)))
  · unfold tensorPower
    have hF : E 1 R * X ≤ (X + 2) ^ (E 1 R + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right X 2)
    have hl : (E 1 R + 1 + (E 1 R + 1)) * 2 ≤ E 2 R := matrix_linear_eq_lem_192 (k := 1) hR (by
      repeat' first | exact Le.coreArithmeticDef_56 le_rfl | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul)
    calc (E 1 R * X * (E 1 R * X)) ^ 2 ≤ ((X + 2) ^ (E 1 R + 1) * (X + 2) ^ (E 1 R + 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hF hF) 2
      _ = (X + 2) ^ ((E 1 R + 1 + (E 1 R + 1)) * 2) := by rw [← pow_add, ← pow_mul]
      _ ≤ (X + 2) ^ E 2 R := Nat.pow_le_pow_right hX hl

theorem core_arithmetic_eq_lem_8788 (H : ℕ) : Sc H (ack 5 ((ack 5 (H + 99)).factorial + 999)) := by
  have hz : ContainsSpecialLinear (ack 5 (H + 99)) := core_arithmetic_eq_lem_19674.mono (ack_mono_right 5 (by omega))
  have hh : ∀ h', h' ≤ H → h' ≤ ack 5 (H + 99) := fun h' h => by
    have := lt_ack_right 5 (H + 99); omega
  refine ⟨hz.mono ((Nat.self_le_factorial _).trans ((Nat.le_add_right _ 999).trans (lt_ack_right 5 _).le)),
    fun h' hh' => ⟨?_, ?_, ?_⟩⟩
  · show ack 5 ((ack 5 (h' + 99)).factorial + 999) ≤ _
    exact ack_mono_right 5 (Nat.add_le_add_right (Nat.factorial_le (ack_mono_right 5 (by omega))) 999)
  · have h1 := hh h' hh'
    refine IsPolynomialRingsLePred hz ?_
    unfold MatrixLinearNs2372.N.zmodZmodDef
    repeat' first | exact Le.coreArithmeticDef_56 h1 | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · exact IsPolynomialRingsLePred hz (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (hh h' hh')))

theorem core_arithmetic_le_lem_528 (g : ℕ) :
    E 99 (ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999)) ≤ ack 6 (g + 9) := by
  have hG : ContainsSpecialLinear (ack 6 g) := core_arithmetic_eq_lem_19674.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le g))
  have hg : g ≤ ack 6 g := (lt_ack_right 6 g).le
  have s1 : 32 * (g + 1) ^ 2 + 99 ≤ ack 6 (g + 1 + 1) := by
    rw [← core_arithmetic_eq_lem_18856, ← core_arithmetic_eq_lem_18856]
    refine sum_eq_lem_20 hG ?_
    repeat' first | exact Le.coreArithmeticDef_56 hg | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow
  have s2 : ack 5 (32 * (g + 1) ^ 2 + 99) ≤ ack 6 (g + 1 + 1 + 1) :=
    (ack_mono_right 5 s1).trans (core_arithmetic_eq_lem_18856 _).le
  have hz : ContainsSpecialLinear (ack 5 (32 * (g + 1) ^ 2 + 99)) := core_arithmetic_eq_lem_19674.mono (ack_mono_right 5 (by omega))
  have witt_subspace_eq_lem_2272 : (ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 1197 ≤ ack 6 (g + 1 + 1 + 1 + 1 + 1) := by
    rw [← core_arithmetic_eq_lem_18856, ← core_arithmetic_eq_lem_18856]
    exact sum_eq_lem_20 (hz.mono s2) (Le.add (Le.core_arithmetic_eq_lem_178 (Le.coreArithmeticDef_56 s2)) Le.abelian_heights_le_lem_14)
  calc E 99 _ ≤ ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999 + 2 * 99) := abs_le_lem_1778 le_rfl 99
    _ ≤ ack 5 (ack 6 (g + 1 + 1 + 1 + 1 + 1)) := ack_mono_right 5 (by omega)
    _ = ack 6 (g + 1 + 1 + 1 + 1 + 1 + 1) := core_arithmetic_eq_lem_18856 _
    _ ≤ ack 6 (g + 9) := ack_mono_right 6 (by omega)

theorem core_arithmetic_eq_lem_22472 (g : ℕ) : ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → tensorPower 99 R d ≤ bound g d := by
  refine ⟨_, core_arithmetic_eq_lem_8788 _, fun d hd => ?_⟩
  unfold tensorPower bound
  have hA : ContainsSpecialLinear (ack 6 (g + 9)) := core_arithmetic_eq_lem_19674.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le _))
  have has_deriv_eq_lem_62 : d + 2 ≤ ack 6 (g + 9) * d := by unfold ContainsSpecialLinear at hA; nlinarith
  exact (Nat.pow_le_pow_left has_deriv_eq_lem_62 _).trans (Nat.pow_le_pow_right (Nat.mul_pos (ack_pos 6 _) hd) (core_arithmetic_le_lem_528 g))

end TorsionPoints.P.CoreArithmeticNs938

theorem TorsionPoints.P.abelian_heights_le_lem_14 : TorsionPoints.CoreArithmeticNs938 :=
  ⟨fun _ _ _ _ _ _ hR hac hbc hX => TorsionPoints.P.CoreArithmeticNs938.core_arithmetic_le_lem_1918 hR hac hbc hX,
    fun a R X hR => TorsionPoints.P.CoreArithmeticNs938.matrix_linear_exists_lem_400 a R X hR, TorsionPoints.P.CoreArithmeticNs938.core_arithmetic_eq_lem_22472⟩
