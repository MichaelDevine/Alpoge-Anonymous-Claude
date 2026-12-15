module
public import Proofs.ArtinGalois.ArtinGaloisNs2960MvpolyPoly380

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Polynomial

theorem core_arithmetic_le_lem_694 : IsPolyCoeffLePred := by
  intro X b s q y hX hq h_step_hyp_40776 hy χ r hr hT
  have h_step_hyp_62182 : (2 : ℝ) ≤ (X : ℝ) * r := by
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hM : (1 : ℝ) ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ (by linarith)
  have hq' : (q.map χ).Monic := hq.map χ
  have hlt := Polynomial.IsRoot.norm_lt_cauchyBound hq'.ne_zero (hy.map (f := χ))
  have hcb : Polynomial.cauchyBound (q.map χ) ≤ ⟨((X : ℝ) * r) ^ b, by positivity⟩ + 1 := by
    rw [Polynomial.cauchyBound, hq'.leadingCoeff, nnnorm_one, div_one]
    refine add_le_add (Finset.sup_le fun k _ => ?_) le_rfl
    simp only [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mk, Polynomial.coeff_map]
    exact h_step_hyp_40776 k χ r hr hT
  have h1 : ‖χ y‖ < ((X : ℝ) * r) ^ b + 1 := by
    have h := NNReal.coe_lt_coe.2 (hlt.trans_le hcb)
    simp only [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, coe_nnnorm] at h
    exact h
  calc ‖χ y‖ ≤ ((X : ℝ) * r) ^ b + 1 := h1.le
    _ ≤ ((X : ℝ) * r) ^ b * ((X : ℝ) * r) := by
      nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_62182 (by linarith : (0 : ℝ) ≤ ((X : ℝ) * r) ^ b)]
    _ = ((X : ℝ) * r) ^ (b + 1) := (pow_succ _ _).symm

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
