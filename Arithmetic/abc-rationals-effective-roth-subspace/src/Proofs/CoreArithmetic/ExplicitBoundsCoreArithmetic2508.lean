import Proofs.CoreArithmetic.ExplicitBoundsLogStruct44
import Proofs.CoreArithmetic.ExplicitBoundsExpLe324

namespace ExplicitBounds

def coreArithmeticDef_2508 (M n : ℕ) : ℕ := max (max n 10) M

def coreArithmeticDef_218 (M n : ℕ) : ℕ := 17 * 1755 ^ n + coreArithmeticDef_2508 M n + 5

def coreArithmeticDef_2728 (n : ℕ) : ℕ := 1729 * 2 ^ n

def coreArithmeticDef_704 (M n : ℕ) : ℕ :=
  max (coreArithmeticDef_218 M n * coreArithmeticDef_2728 n) (10 * ((n + 4) * 10 + 21))

def coreArithmeticDef_2328 (M n : ℕ) : ℕ :=
  coreArithmeticDef_704 M n + 10 * (coreArithmeticDef_218 M n + 30) +
    coreArithmeticDef_218 M n * coreArithmeticDef_2728 n

def coreArithmeticDef_374 (M n : ℕ) : ℕ :=
  coreArithmeticDef_2328 M n ^ 2 + 10 ^ 6 * (coreArithmeticDef_2508 M n + 1) ^ 3 + coreArithmeticDef_704 M n +
    11 * n + 20 + 10 ^ 30

def IsLogLePred66 (M n : ℕ) : ℕ := 3 ^ coreArithmeticDef_374 M n

theorem log_le_lem_1212 (M n : ℕ) (J : ℝ) (matrix_eq_zero_lem_168 : (IsLogLePred66 M n : ℝ) ≤ J) :
    coreArithmeticDef_1984 ≤ Real.log J ∧ 10 ^ 6 * ((coreArithmeticDef_2508 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧
    Real.log J ^ (coreArithmeticDef_218 M n * coreArithmeticDef_2728 n) ≤ J ∧
    ∀ c₀ : ℝ, c₀ ≤ M →
      LogStruct44 n (coreArithmeticDef_218 M n) (coreArithmeticDef_704 M n) c₀ J (Real.log J) := by
  set t := Real.log J
  have h_le_hyp_962 : (3 : ℝ) ^ coreArithmeticDef_374 M n ≤ J := by
    rw [IsLogLePred66, Nat.cast_pow, Nat.cast_ofNat] at matrix_eq_zero_lem_168
    exact matrix_eq_zero_lem_168
  have hJ₀ : 0 < J := lt_of_lt_of_le (by positivity) h_le_hyp_962
  have hR : (coreArithmeticDef_374 M n : ℝ) ≤ t := by
    have h := Real.log_le_log (by positivity) h_le_hyp_962
    rw [Real.log_pow] at h
    nlinarith [log_exp_le_lem_160, (coreArithmeticDef_374 M n).cast_nonneg (α := ℝ)]
  simp only [coreArithmeticDef_374, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at hR
  have hn := n.cast_nonneg (α := ℝ)
  have hC := (coreArithmeticDef_704 M n).cast_nonneg (α := ℝ)
  have hK : (0 : ℝ) ≤ (coreArithmeticDef_2328 M n : ℝ) ^ 2 := by positivity
  have hm : (coreArithmeticDef_2508 M n : ℝ) + 1 ≤ (coreArithmeticDef_2508 M n + 1) ^ 3 :=
    le_self_pow₀ (by linarith [(coreArithmeticDef_2508 M n).cast_nonneg (α := ℝ)]) (by norm_num)
  have ht : (10 : ℝ) ^ 30 ≤ t := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a ≤ coreArithmeticDef_2328 M n, t ^ a ≤ J := fun a ha =>
    (pow_le_pow_right₀ (by linarith) ha).trans <|
      (exp_le_lem_160 t _ (by linarith)).trans_eq (Real.exp_log hJ₀)
  have hsum : coreArithmeticDef_2328 M n = coreArithmeticDef_704 M n +
      10 * (coreArithmeticDef_218 M n + 30) + coreArithmeticDef_218 M n * coreArithmeticDef_2728 n := rfl
  refine ⟨ht, by linarith, deriv_coeff_nat_deg_le_lem_6 _ (by omega), fun c₀ hc₀ => ?_⟩
  have h_le_hyp_7586 : (20 : ℝ) ≤ J := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_log hJ₀] at h
    linarith
  have hb : 20 ≤ coreArithmeticDef_218 M n := by
    have : 10 ≤ coreArithmeticDef_2508 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold coreArithmeticDef_218
    omega
  have hM : (M : ℝ) ≤ coreArithmeticDef_2508 M n := by exact_mod_cast le_max_right _ _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  exact ⟨le_rfl, h_le_hyp_7586, hb, ⟨by linarith, by linarith, by linarith⟩, deriv_coeff_nat_deg_le_lem_6 _ (by omega),
    deriv_coeff_nat_deg_le_lem_6 _ (by omega)⟩

end ExplicitBounds
