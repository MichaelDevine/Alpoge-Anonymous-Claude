module
public import Proofs.Topology.PrimeFilterExpEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Real
noncomputable section
namespace aux_sym_9833.Field.AuxNs305

theorem prime_log_le_lem_14 {x x' Z : ℝ} {m : ℕ} {sh : ℕ → ℝ} (h_step_45126 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) (hx : 1 ≤ x)
    (aux_sym_4595 : √x ≤ m) (hms : (m : ℝ) < √x + 1) (aux_sym_5944 : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (integralDef_11 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          integralDef_11 (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have aux_sym_4717 := prime_log_le_lem_17 (κ := integralDef_11)
    (fun y₀ y₁ h₀ h₁ => log_le_lem_311 h₀ h₁) hx0 hlo hhi aux_sym_5944
  rw [prime_finset_eq_lem, prime_finset_eq_lem, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) aux_sym_4717
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  obtain ⟨h_step_31340, h_step_24277⟩ := h_step_45126 p
  set A := integralDef_11 (x / p) / x
  set B := integralDef_11 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2
  set C := integralDef_11 (x' / p) / x'
  have hT : 0 ≤ log (p : ℝ) * |B - A| := mul_nonneg hl (abs_nonneg _)
  have hy : log (p : ℝ) * (A - B) ≤ log (p : ℝ) * |B - A| := by
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [abs_sub_comm]
    exact le_abs_self _
  calc sh p * log (p : ℝ) * (A - C) - sh p * log (p : ℝ) * (B - C)
      = sh p * (log (p : ℝ) * (A - B)) := by ring
    _ ≤ sh p * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_left hy h_step_31340
    _ ≤ 1 * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_right h_step_24277 hT
    _ = log (p : ℝ) * |B - A| := one_mul _

end aux_sym_9833.Field.AuxNs305
