module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326
open AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem log_le_lem_1434 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c) {M : ℕ} {T d : ℝ} (h_le_hyp_13692 : 100 ≤ T)
    (hn : (G.n : ℝ) ≤ T + 1) (hd : 0 ≤ d) (hM : G.M 0 ≤ M) (hQR : G.PolynomialRingsNs134 ≤ G.B₀) (diff_on_diff_exists_lem_8 : d * Real.log M ≤ T) :
    ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) ≤ T ^ 20 := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_card_le_hyp_130 : G.B₀ ≤ M := (Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)).trans hM
  have hx : G.S * G.u * G.B₀ * G.PolynomialRingsNs134 ≤ M ^ 3 := by
    have h1 : G.S * G.B₀ = G.M 0 := by simp only [CoreArithmeticNs3528.S, CoreArithmeticNs3528.M, Nat.sub_zero]
    have h2 : G.u ≤ M := (Nat.le_of_dvd G.core_arithmetic_lt_lem_826 G.val_fld_4676).trans h_card_le_hyp_130
    have h3 : G.PolynomialRingsNs134 ≤ M := hQR.trans h_card_le_hyp_130
    calc G.S * G.u * G.B₀ * G.PolynomialRingsNs134 = (G.S * G.B₀) * G.u * G.PolynomialRingsNs134 := by ring
      _ ≤ M * M * M := by rw [h1]; gcongr
      _ = M ^ 3 := by ring
  have hx0 : 0 < G.S * G.u * G.B₀ * G.PolynomialRingsNs134 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.core_arithmetic_lt_lem_826)
      (Nat.pos_of_ne_zero (NeZero.ne G.PolynomialRingsNs134))
  have hl : Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have h0 : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) := by exact_mod_cast hx0
    have hc : ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hx
    refine (Real.log_le_log h0 hc).trans (le_of_eq ?_)
    rw [Real.log_pow]
    norm_num
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hl hd
  have h7 : d * (3 * Real.log (M : ℝ)) ≤ 3 * T := by linarith only [diff_on_diff_exists_lem_8]
  have h_dvd_hyp_98 : (G.n : ℝ) + 2 ≤ 2 * T := by linarith only [hn, h_le_hyp_13692]
  have h_eq_hyp_32 : 0 ≤ d * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) := by exact_mod_cast hx0
    exact mul_nonneg hd (Real.log_nonneg this)
  calc ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ)
      = ((G.n : ℝ) + 2) * (d * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ)) := by ring
    _ ≤ (2 * T) * (3 * T) := mul_le_mul h_dvd_hyp_98 (core_arithmetic_eq_lem_23628.trans h7) h_eq_hyp_32 (by positivity)
    _ = 6 * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := by gcongr; linarith
    _ = T ^ 3 := by ring
    _ ≤ T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)

theorem core_arithmetic_le_lem_6588 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c) (hn : 1 ≤ G.n) (k : ℕ) :
    G.CoreArithmeticNs3984 k ≤ G.M 0 := by
  simp only [CoreArithmeticNs3528.CoreArithmeticNs3984, CoreArithmeticNs3528.M, Nat.sub_zero]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right G.q₀.2.pos
  have h1 : 2 * G.e * (G.n - k - 1) ≤ 2 * G.e * (G.n - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : G.e + 2 * G.e * (G.n - 1) ≤ 2 * G.e * G.n := by
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring_nf
    omega
  omega

theorem core_arithmetic_le_lem_1318 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c) (k : ℕ) : G.M k ≤ G.M 0 := by
  simp only [CoreArithmeticNs3528.M, Nat.sub_zero]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.q₀.2.pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326
