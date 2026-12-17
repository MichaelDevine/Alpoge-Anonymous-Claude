module
public import Proofs.NumberField.NumberFieldFinrankPrimeLe3
public import Proofs.NumberField.NumberFieldLogLe8
public import Proofs.NumberField.NumberFieldLogLt3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

theorem aux_lem_16687 (c γ : ℕ) (hE : weierstrassNumberFieldFinrankDef_17 c γ) (hC : numberFieldLogDef_22)
    (hS : weierstrassNumberFieldRingHomDef_2) : weierstrassNumberFieldFinrankDef_27 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W p hΔ aux_sym_7610 hp hp'
  by_contra h_step_34892
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨-, h_step_40367, hM2, h_step_37040⟩ := log_le_lem_673 hd hκ₁ hκ ha hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_step_43670 := aux_lem_31371 hC F κ a hκ₁ hκ ha habc (aux_sym_4971 W) p hp h_step_37040
    (hS F W (Classical.arbitrary _) p _ hΔ (aux_sym_7610 _) hp h_step_40367 hM hM2 h_step_34892)
  have hh : 0 ≤ ht (aux_sym_4971 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + a) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  have hlt := lt_of_log_lem_8 hd hκ₁ hκ ha hh hp' (by linarith)
  have hle := hE F W p hΔ aux_sym_7610 hp h_step_34892
  linarith

theorem aux_lem_2291 (c γ : ℕ) (hE : weierstrassNumberFieldFinrankDef_17 c γ)
    (hCE : weierstrassNumberFieldFinrankDef_78 c γ) (hR : numberFieldLogDef_5) (hC : numberFieldLogDef_22)
    (hS : weierstrassNumberFieldRingHomDef_2)
    (h_step_5293 : weierstrassNumberFieldPrimeDef_17) (h_step_48455 : weierstrassNumberFieldFinrankDef_57) (h_step_37681 : weierstrassNumberFieldDef_4) :
    weierstrassNumberFieldFinrankDef_49 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W₁ W₂ p hΔ₁ h_step_12010 hp hp' hcong
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨h_step_31010, h_step_40367, hM2, h_step_37040⟩ := log_le_lem_673 hd hκ₁ hκ ha hp'
  by_cases hnl : weierstrassRingHomComplexDef_2 W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h_step_43670 := aux_lem_12379 hR F κ a hκ₁ hκ ha habc (aux_sym_4971 W₁) (aux_sym_4971 W₂) p hp h_step_37040
      (h_step_5293 F W₁ W₂ p _ hΔ₁ h_step_12010 hnl hp h_step_40367 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (aux_sym_4971 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (aux_sym_4971 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hlt := lt_of_log_lem_8 hd hκ₁ hκ ha (add_nonneg hh₁ hh₂) hp' (by linarith)
    have hle := hCE F W₁ W₂ p hΔ₁ h_step_12010 hp hnl hcong
    rw [add_assoc] at hle
    linarith
  · exact h_step_37681 F W₁ W₂ hΔ₁ h_step_12010 (h_step_48455 F W₁ W₂ p hΔ₁ h_step_12010 hp h_step_31010 hcong hnl fun aux_sym_7610 ↦
      aux_lem_16687 c γ hE hC hS F κ a hκ₁ hκ ha habc W₁ p hΔ₁ aux_sym_7610 hp hp')

end AuxNs3019
