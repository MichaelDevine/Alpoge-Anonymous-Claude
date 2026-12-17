module

public import Proofs.Weierstrass.WeierstrassPrimeComplex2
import Proofs.Calculus.ComplexDerivNhdsLt2

@[expose] public section

namespace AuxNs3019

private lemma exp_le_lem_324 (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma aux_le_lem_8935 (A n : ℕ) : 0 < auxDef_14237 A n ∧
    auxDef_14237 A n ≤ 1 / 2 ∧
    6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) * auxDef_14237 A n = 1 := by
  have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < 6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  refine ⟨by rw [auxDef_14237]; positivity, ?_, by rw [auxDef_14237]; field_simp⟩
  rw [auxDef_14237, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [mul_nonneg h_step_37854 aux_sym_1930]

private lemma aux_le_lem_8653 (A n : ℕ) :
    (1 - auxDef_14237 A n / (4 - auxDef_14237 A n)) /
      (1 - (1 - auxDef_14237 A n / (4 - auxDef_14237 A n))) ≤
      24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by
  obtain ⟨hη, h_step_21851, h_step_24164⟩ := aux_le_lem_8935 A n
  generalize auxDef_14237 A n = η at hη h_step_21851 h_step_24164 ⊢
  have h_step_40032 : 4 - η ≠ 0 := by linarith
  have h_step_20961 : (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) * η = 4 - 2 * η := by
    rw [sub_sub_cancel]
    field_simp
    ring
  generalize (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) = k at h_step_20961 ⊢
  nlinarith

private lemma exp_le_lem_135 (A n : ℕ) :
    (1 / ((n : ℝ) + 1) / 2 * auxDef_14237 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ ≤
      192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_54137 : Real.exp 25 ≤ 3 ^ 25 := by
    have := exp_le_lem_324 25
    rwa [Nat.cast_ofNat] at this
  have h_step_28278 : Real.exp 25 * Real.exp 25 ≤ 3 ^ 50 := by
    calc Real.exp 25 * Real.exp 25 ≤ (3 : ℝ) ^ 25 * 3 ^ 25 :=
          mul_le_mul h_step_54137 h_step_54137 (Real.exp_pos _).le (by positivity)
      _ = 3 ^ 50 := by norm_num
  have heq : (1 / ((n : ℝ) + 1) / 2 * auxDef_14237 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ =
      192 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [auxDef_14237]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h_step_28278 (by norm_num)) (by positivity)) (by positivity)

private lemma exp_le_lem_160 (A n : ℕ) :
    Real.exp (3 * ((A : ℝ) + 1 + 1 + ((A : ℝ) + 1) ^ 2) + 6 + 3 ^ 25 *
      (192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) ^
        (24 * ((A : ℝ) + 1) * ((n : ℝ) + 1))) ≤ auxDef_854 A n := by
  have hK : 24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) = ((24 * (A + 1) * (n + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hK, Real.rpow_natCast, auxDef_854, Nat.cast_pow, Nat.cast_ofNat]
  convert exp_le_lem_324 (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
      3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1))) using 2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem aux_lem_21148 : auxDef_3073 := by
  intro A n G m hm hG hz h4 hA s hs
  have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨hη, h_step_21851, h_step_24164⟩ := aux_le_lem_8935 A n
  have h_step_9693 : 6 * ((A : ℝ) + 1) * auxDef_14237 A n ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_step_8187 : (1 : ℝ) ≤ 192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith))) (one_le_pow₀ hn)
  have hbound := norm_exp_le_of_complex_lem_20 (by linarith) hm hη h_step_21851 (by positivity)
    (by rw [div_le_one (by linarith)]; exact hn) h_step_9693 h_step_8187 (exp_le_lem_135 A n)
    (aux_le_lem_8653 A n) hG hz h4 (fun s h0 h12 => (hA s h0 h12).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.im]))) hs
  rw [show 1 / ((n : ℝ) + 1) * m = m / ((n : ℝ) + 1) by ring] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (exp_le_lem_160 A n) (Real.exp_pos _).le)

end AuxNs3019
