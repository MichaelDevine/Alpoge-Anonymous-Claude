module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326

theorem core_arithmetic_prop_lem_1510 {T β Y artinGaloisDef_1328 q d M : ℝ} {n R c₁ c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hY : 1 ≤ Y)
    (h_ne_hyp_148 : 1 ≤ artinGaloisDef_1328) (prop_fld_2202 : artinGaloisDef_1328 ≤ T) (polynomial_rings_eq_lem_774 : 1 ≤ q) (hq : q ≤ T) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hd : d ≤ T) (hR : R ≤ n + 1)
    (hn : (n : ℝ) ≤ T) (hc : 120 * c₁ + 80 ≤ c) (hM : Y ^ n * (β * T) ^ (c * (n + 2)) ≤ M) :
    (T * ((T ^ 20) ^ c₁ * (artinGaloisDef_1328 ^ 4 * (artinGaloisDef_1328 ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) *
        (32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1) * (artinGaloisDef_1328 ^ 4 * (artinGaloisDef_1328 ^ 2 * q ^ 2) + 4 * d * β) ≤ M := by
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, B = β * T := ⟨_, rfl⟩
  rw [← h_step_hyp_21066] at hM
  have h_step_hyp_44922 : T ≤ B := by rw [h_step_hyp_21066]; nlinarith
  have h_le_hyp_13302 : β ≤ B := by rw [h_step_hyp_21066]; nlinarith
  have h_le_hyp_5546 : 100 ≤ B := le_trans hT h_step_hyp_44922
  have hB1 : 1 ≤ B := by linarith
  have h_mem_hyp_620 : artinGaloisDef_1328 ≤ B := prop_fld_2202.trans h_step_hyp_44922
  have h_step_hyp_45578 : q ≤ B := hq.trans h_step_hyp_44922
  have h_step_hyp_38314 : d ≤ B := hd.trans h_step_hyp_44922
  have h_le_hyp_3060 : (R : ℝ) ≤ n + 1 := by exact_mod_cast hR
  have h_dvd_hyp_98 : 8 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h32 : 32 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h_step_hyp_32994 : 1 ≤ Y ^ n := one_le_pow₀ hY
  have val_fld_1424 : T * ((T ^ 20) ^ c₁ * (artinGaloisDef_1328 ^ 4 * (artinGaloisDef_1328 ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β)) ≤
      B ^ (20 * c₁ + 13) := by
    calc T * ((T ^ 20) ^ c₁ * (artinGaloisDef_1328 ^ 4 * (artinGaloisDef_1328 ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))
        ≤ B * ((B ^ 20) ^ c₁ * (B ^ 4 * (B ^ 2 * B ^ 2)) * (B ^ 2 * B * B)) := by
          gcongr
      _ = B ^ (20 * c₁ + 13) := by ring
  have hE : 4 * R + 1 ≤ 5 * (n + 1) := by omega
  have h_eq_hyp_2802 : (T * ((T ^ 20) ^ c₁ * (artinGaloisDef_1328 ^ 4 * (artinGaloisDef_1328 ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) ≤
      (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) :=
    (pow_le_pow_left₀ (by positivity) val_fld_1424 _).trans (pow_le_pow_right₀ (one_le_pow₀ hB1) hE)
  have h_mem_hyp_3552 : β * T ^ 20 ≤ B ^ 20 := by
    rw [h_step_hyp_21066, mul_pow]
    gcongr
    exact le_self_pow₀ hβ (by norm_num)
  have hP : 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ (20 * c₁ + 4) := by
    calc 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ 2 * B * B * (B ^ 20) ^ c₁ := by
          gcongr
      _ = B ^ (20 * c₁ + 4) := by ring
  have hk : B ^ (20 * c₁ + 4) + 1 ≤ B ^ (20 * c₁ + 5) := by
    have h1 : 1 ≤ B ^ (20 * c₁ + 4) := one_le_pow₀ hB1
    have h2 : B ^ (20 * c₁ + 5) = B ^ (20 * c₁ + 4) * B := by ring
    rw [h2]
    nlinarith
  have val_fld_2760 : 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1 ≤ Y ^ n * B ^ (20 * c₁ + 5) := by
    have h0 : 0 ≤ 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ := by positivity
    calc 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1
        = Y ^ n * (32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁) + 1 := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 4) + Y ^ n := by gcongr
      _ = Y ^ n * (B ^ (20 * c₁ + 4) + 1) := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 5) := by gcongr
  have val_fld_6084 : artinGaloisDef_1328 ^ 4 * (artinGaloisDef_1328 ^ 2 * q ^ 2) + 4 * d * β ≤ B ^ 9 := by
    have h1 : artinGaloisDef_1328 ^ 4 * (artinGaloisDef_1328 ^ 2 * q ^ 2) ≤ B ^ 4 * (B ^ 2 * B ^ 2) := by gcongr
    have h2 : 4 * d * β ≤ 4 * B * B := by gcongr
    have h3 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : B ^ 9 = B * B ^ 8 := by ring
    nlinarith
  have matrix_linear_eq_lem_5150 : (20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9 ≤ c * (n + 2) := by
    have : (120 * c₁ + 80) * (n + 2) ≤ c * (n + 2) := Nat.mul_le_mul_right _ hc
    nlinarith
  calc _ ≤ (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) * (Y ^ n * B ^ (20 * c₁ + 5)) * B ^ 9 := by
        gcongr
    _ = Y ^ n * B ^ ((20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9) := by ring
    _ ≤ Y ^ n * B ^ (c * (n + 2)) := by gcongr
    _ ≤ M := hM

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326
