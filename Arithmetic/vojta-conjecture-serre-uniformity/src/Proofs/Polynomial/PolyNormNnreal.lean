module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open Polynomial

theorem aux_lem_3140 : polyCoeffDef_7 := by
  intro X b s q y hX hq h_step_36023 hy χ r hr hT
  have h_step_55049 : (2 : ℝ) ≤ (X : ℝ) * r := by
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hM : (1 : ℝ) ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ (by linarith)
  have hq' : (q.map χ).Monic := hq.map χ
  have hlt := Polynomial.IsRoot.norm_lt_cauchyBound hq'.ne_zero (hy.map (f := χ))
  have hcb : Polynomial.cauchyBound (q.map χ) ≤ ⟨((X : ℝ) * r) ^ b, by positivity⟩ + 1 := by
    rw [Polynomial.cauchyBound, hq'.leadingCoeff, nnnorm_one, div_one]
    refine add_le_add (Finset.sup_le fun k _ => ?_) le_rfl
    simp only [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mk, Polynomial.coeff_map]
    exact h_step_36023 k χ r hr hT
  have h1 : ‖χ y‖ < ((X : ℝ) * r) ^ b + 1 := by
    have h := NNReal.coe_lt_coe.2 (hlt.trans_le hcb)
    simp only [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, coe_nnnorm] at h
    exact h
  calc ‖χ y‖ ≤ ((X : ℝ) * r) ^ b + 1 := h1.le
    _ ≤ ((X : ℝ) * r) ^ b * ((X : ℝ) * r) := by
      nlinarith [mul_le_mul_of_nonneg_left h_step_55049 (by linarith : (0 : ℝ) ≤ ((X : ℝ) * r) ^ b)]
    _ = ((X : ℝ) * r) ^ (b + 1) := (pow_succ _ _).symm

end aux_sym_5167.aux_sym_10678.AuxNs6472
