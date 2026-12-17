module
public import Proofs.NumberField.NumberFieldFinsetSumDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs617

theorem aux_le_lem_4016 {T β Y aux_sym_9065 q d M : ℝ} {n R c₁ c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hY : 1 ≤ Y)
    (h_step_18879 : 1 ≤ aux_sym_9065) (aux_sym_10160 : aux_sym_9065 ≤ T) (aux_sym_1386 : 1 ≤ q) (hq : q ≤ T) (aux_sym_1538 : 1 ≤ d) (hd : d ≤ T) (hR : R ≤ n + 1)
    (hn : (n : ℝ) ≤ T) (hc : 120 * c₁ + 80 ≤ c) (hM : Y ^ n * (β * T) ^ (c * (n + 2)) ≤ M) :
    (T * ((T ^ 20) ^ c₁ * (aux_sym_9065 ^ 4 * (aux_sym_9065 ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) *
        (32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1) * (aux_sym_9065 ^ 4 * (aux_sym_9065 ^ 2 * q ^ 2) + 4 * d * β) ≤ M := by
  obtain ⟨B, h_step_18648⟩ : ∃ B : ℝ, B = β * T := ⟨_, rfl⟩
  rw [← h_step_18648] at hM
  have h_step_39657 : T ≤ B := by rw [h_step_18648]; nlinarith
  have h_step_47962 : β ≤ B := by rw [h_step_18648]; nlinarith
  have h_step_19943 : 100 ≤ B := le_trans hT h_step_39657
  have hB1 : 1 ≤ B := by linarith
  have h_step_7592 : aux_sym_9065 ≤ B := aux_sym_10160.trans h_step_39657
  have h_step_40234 : q ≤ B := hq.trans h_step_39657
  have h_step_33835 : d ≤ B := hd.trans h_step_39657
  have h_step_11261 : (R : ℝ) ≤ n + 1 := by exact_mod_cast hR
  have h_step_21241 : 8 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h32 : 32 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h_step_29079 : 1 ≤ Y ^ n := one_le_pow₀ hY
  have aux_sym_2568 : T * ((T ^ 20) ^ c₁ * (aux_sym_9065 ^ 4 * (aux_sym_9065 ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β)) ≤
      B ^ (20 * c₁ + 13) := by
    calc T * ((T ^ 20) ^ c₁ * (aux_sym_9065 ^ 4 * (aux_sym_9065 ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))
        ≤ B * ((B ^ 20) ^ c₁ * (B ^ 4 * (B ^ 2 * B ^ 2)) * (B ^ 2 * B * B)) := by
          gcongr
      _ = B ^ (20 * c₁ + 13) := by ring
  have hE : 4 * R + 1 ≤ 5 * (n + 1) := by omega
  have h_step_16127 : (T * ((T ^ 20) ^ c₁ * (aux_sym_9065 ^ 4 * (aux_sym_9065 ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) ≤
      (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) :=
    (pow_le_pow_left₀ (by positivity) aux_sym_2568 _).trans (pow_le_pow_right₀ (one_le_pow₀ hB1) hE)
  have h_step_45884 : β * T ^ 20 ≤ B ^ 20 := by
    rw [h_step_18648, mul_pow]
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
  have aux_sym_4641 : 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1 ≤ Y ^ n * B ^ (20 * c₁ + 5) := by
    have h0 : 0 ≤ 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ := by positivity
    calc 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1
        = Y ^ n * (32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁) + 1 := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 4) + Y ^ n := by gcongr
      _ = Y ^ n * (B ^ (20 * c₁ + 4) + 1) := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 5) := by gcongr
  have aux_sym_9959 : aux_sym_9065 ^ 4 * (aux_sym_9065 ^ 2 * q ^ 2) + 4 * d * β ≤ B ^ 9 := by
    have h1 : aux_sym_9065 ^ 4 * (aux_sym_9065 ^ 2 * q ^ 2) ≤ B ^ 4 * (B ^ 2 * B ^ 2) := by gcongr
    have h2 : 4 * d * β ≤ 4 * B * B := by gcongr
    have h3 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : B ^ 9 = B * B ^ 8 := by ring
    nlinarith
  have aux_sym_4200 : (20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9 ≤ c * (n + 2) := by
    have : (120 * c₁ + 80) * (n + 2) ≤ c * (n + 2) := Nat.mul_le_mul_right _ hc
    nlinarith
  calc _ ≤ (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) * (Y ^ n * B ^ (20 * c₁ + 5)) * B ^ 9 := by
        gcongr
    _ = Y ^ n * B ^ ((20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9) := by ring
    _ ≤ Y ^ n * B ^ (c * (n + 2)) := by gcongr
    _ ≤ M := hM

end aux_sym_9833.Field.AuxNs305.AuxNs617
