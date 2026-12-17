import Proofs.MvPolynomial.MvpolyPrimeLog10

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable [AuxNs32]

theorem log_card_le_lem_70 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : aux_decl_998 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ AuxNs32.sz k ∧ 2 / (AuxNs32.sz k : ℝ) ≤ aux_sym_319.auxDef_13324 k / k ∧ aux_sym_319.auxDef_13324 k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((aux_sym_319.aux_sym_9927 (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ aux_sym_319.auxDef_13324 k / k * AuxNs32.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_9068 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : aux_sym_319.auxDef_13324 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold aux_sym_319.auxDef_13324; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_step_43846 : 24 * (k:ℝ) ^ 3 ≤ AuxNs32.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith










end aux_sym_4781.AuxNs6241
