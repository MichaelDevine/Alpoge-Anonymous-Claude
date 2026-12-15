import Proofs.CoreArithmetic.Sized2CoreArithmetic2158
import Proofs.CoreArithmetic.ConstantTupleAbsLe1012
import Proofs.MatrixLinear.ConstantTupleChainMatrixLinearEq

namespace Arithmetic2.ConstantTuple.Sized2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section val_lt_lem_38
variable {a : ℕ}

theorem core_arithmetic_le_lem_5994 {c : ℕ} (hc : c ≤ 3000) : c * (a * a) * 3 ^ (a * a) < 3 ^ (a ^ 2 + a + 8) := by
  have h₁ : a * a ≤ 2 * 3 ^ a := (abs_le_lem_1876 a).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by norm_num) a))
  have h₂ : c * (a * a) < 3 ^ a * 3 ^ 8 := by
    have := Nat.mul_le_mul hc h₁
    have : 0 < 3 ^ a := by positivity
    omega
  calc c * (a * a) * 3 ^ (a * a) < 3 ^ a * 3 ^ 8 * 3 ^ (a * a) := Nat.mul_lt_mul_of_pos_right h₂ (by positivity)
    _ = 3 ^ (a ^ 2 + a + 8) := by rw [sq]; ring

theorem core_arithmetic_lt_lem_290 (ha : 1 ≤ a) : a + (((4 * a + 14) * 3 ^ (a * a) + 8) * a + 2) < 3 ^ (a ^ 2 + a + 8) := by
  refine lt_of_le_of_lt ?_ (core_arithmetic_le_lem_5994 (c := 29) (by norm_num))
  have h₁ : 1 ≤ 3 ^ (a * a) := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ (a * a) = P at h₁
  have h₂ : a ≤ a * a := Nat.le_mul_self a
  have h₃ : a * P ≤ a * a * P := Nat.mul_le_mul_right P h₂
  have h₄ : a * a ≤ a * a * P := Nat.le_mul_of_pos_right _ h₁
  nlinarith

theorem core_arithmetic_lt_lem_892 (ha : 1 ≤ a) :
    4 * (a + 1) + (4 * a + 11) + (4 * a + 11 + 1) * ((4 * a ^ 2 + 2 * a + 1) * a) < 3 ^ (a ^ 2 + a + 8) := by
  refine lt_of_le_of_lt ?_ (core_arithmetic_le_lem_5994 (c := 135) (by norm_num))
  have h₁ : a * a ≤ 3 ^ (a * a) := (Nat.lt_pow_self (by norm_num)).le
  refine le_trans ?_ (Nat.mul_le_mul_left _ h₁)
  have h₂ : a ≤ a * a := Nat.le_mul_self a
  have h₃ : a * a ≤ a * a * a := Nat.le_mul_of_pos_right _ ha
  have h₄ : a * a * a ≤ a * a * a * a := Nat.le_mul_of_pos_right _ ha
  nlinarith
end val_lt_lem_38

section powers
variable {a k s : ℕ}

theorem core_arithmetic_le_lem_2904 (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem core_arithmetic_le_lem_4406 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := core_arithmetic_le_lem_2904 k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem core_arithmetic_le_lem_3716 {d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ a) (hd : d ≤ a) (hn : n ≤ a) :
    matrix_linear_eq_of_cont_lem_18 d n k s ≤ (2 * k + 2) ^ ((4 * a + 14) * 3 ^ (a * a)) := by
  have h₁ : matrix_linear_eq_of_cont_lem_18 d n k s ≤ absDef_420 (a * a) (polynomialRingsDef_390 k s) := core_arithmetic_eq_lem_7086.1 (n * d) (a * a) _ _ (Nat.mul_le_mul hn hd) le_rfl
  have h₂ : 8 * polynomialRingsDef_390 k s + 8 ≤ (2 * k + 2) ^ (4 * a + 14) := by
    have hX := Nat.mul_le_mul_left k (core_arithmetic_le_lem_4406 hk hs)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * a + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [core_arithmetic_eq_lem_14068 k s hk, show 4 * a + 14 = 3 + (4 * a + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (core_arithmetic_eq_lem_7086.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

theorem core_arithmetic_le_lem_2774 (hk : 1 ≤ k) (hs : s ≤ a) : polynomialRingsDef_984 k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * polynomialRingsDef_244 k) = 4 * (k : ℝ) ^ 4 := by unfold polynomialRingsDef_244; field_simp; ring
  have hc : mvpoly_poly_coeff_le_lem_92 k s 1 * polynomialRingsDef_244 k = 20 * (k : ℝ) ^ 2 * artinGaloisDef_1422 k s := by unfold artinGaloisDef_1422; field_simp
  have q := core_arithmetic_le_lem_2904 k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))) (core_arithmetic_le_lem_4406 hk hs)
  unfold polynomialRingsDef_984
  rw [he, hc, core_arithmetic_eq_lem_10264 k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

theorem core_arithmetic_eq_lem_18774 : CardStruct22 := by
  intro ι κ φ _ _ _ n s a k hι hκ hφ core_arithmetic_le_lem_1142 hn hs hak
  letI := coreArithmeticDef_2158 a
  have ha : 1 ≤ a := le_trans core_arithmetic_le_lem_1142 hn
  have hk : 1 ≤ k := ha.trans hak
  have hR : PolynomialRingsNs10.sz k = (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8) := rfl
  have q := core_arithmetic_le_lem_2904 k
  have hX := core_arithmetic_le_lem_4406 hk hs
  have hg := core_arithmetic_le_lem_3716 hk hs hι hn
  have hw := core_arithmetic_lt_lem_290 ha
  have hP : 1 ≤ 3 ^ (a * a) := Nat.one_le_pow _ _ (by norm_num)
  have hG : 4 * a + 14 ≤ (4 * a + 14) * 3 ^ (a * a) := Nat.le_mul_of_pos_right _ hP
  generalize (4 * a + 14) * 3 ^ (a * a) = G at hg hw hG
  have h_le_hyp_4510 : G + 8 ≤ (G + 8) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ 3 ^ (a ^ 2 + a + 8) → (2 * k + 2) ^ e ≤ PolynomialRingsNs10.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg2 : matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s + 2 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have h_norm_lt_hyp_42 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (core_arithmetic_le_lem_1522 k s hk))
  have h_eq_hyp_2772 := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs.trans hak, core_arithmetic_lt_lem_776 k s hk, core_arithmetic_le_lem_1822 k s hk (hs.trans hak), ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * a + 11 + 1) ≤ artinGaloisDef_1422 k s / 2 := by
      rw [core_arithmetic_eq_lem_10264 k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos h_norm_lt_hyp_42 two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * a + 11 + 1) := by exact_mod_cast h_eq_hyp_2772
      linarith
    have hc := Nat.mul_le_mul_left (4 * a + 11 + 1) (ConstantTuple.card_le_lem_1220 hι hκ hφ hn hs)
    have he := core_arithmetic_lt_lem_892 ha
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_2774 hk hs) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [core_arithmetic_eq_lem_10264 k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_norm_lt_hyp_42]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ PolynomialRingsNs10.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (h_eq_hyp_2772.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg2.trans (up (by omega)))
  · have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < ((matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s : ℝ) + 2) * (k + 1) by positivity)
    have heq : polynomialRingsDef_244 k / k * (PolynomialRingsNs10.sz k : ℝ) = (PolynomialRingsNs10.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by unfold polynomialRingsDef_244; field_simp
    have h₁ : (k + 1) * ((matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s + 2) * (k + 1)) ≤ (2 * k + 2) ^ (G + 3) :=
      calc _ ≤ (2 * k + 2) * ((2 *    k + 2) ^ (G + 1) * (2 * k + 2)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul hg2 (by omega))
        _ = _ := by rw [← pow_succ,   ← pow_succ']
    have h₂ : ((k + 1) * ((matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ PolynomialRingsNs10.sz k := by
      have h4 := four (G + 3)
      have h1 := one (G + 3)
      refine le_trans ?_ (up (e :=    G + 3 + 1 + 4) (by omega))
      rw [pow_add _ (G + 3 + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤
        PolynomialRingsNs10.sz k := by exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
    linarith
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ a :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
    have h₂ : (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 8) * a) := by
      have h_dvd_hyp_98 : matrixLinearDef_164 ι n s k + 1 ≤ (2 * k + 2) ^ (G + 8) :=
        (Nat.le_succ _).trans (hg2.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [pow_mul]
      exact (Nat.pow_le_pow_left h_dvd_hyp_98 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 8) * a)
    have h₄ := four ((G + 8) * a + 1)
    have h₅ := one ((G + 8) * a)
    refine le_trans ?_ (up hw.le)
    rw [pow_add _ a]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

end Arithmetic2.ConstantTuple.Sized2
