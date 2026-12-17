import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe96
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Galois.GaloisNumberFieldPlaceEq50

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem card_of_number_field_complex_lem {K : Type} [Field K] [NumberField K] (c : aux_sym_851 K)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun s => c.aux_sym_146 s * c.complexCoeffDef s) s =
      Core.complexLogDef_8 0 (nrRealPlaces K - c.aux_sym_4017.card + nrComplexPlaces K)
        (c.aux_sym_4017.card + nrComplexPlaces K) 1 s - LSeries c.aux_sym_184 s := by
  have h0 : 0 < s.re := by linarith
  have h1 : 0 < (s + 1).re := by simp; linarith
  have aux_sym_3888 : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := fun hz => by
    have h := (differentiable_Gammaℝ_inv _).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    convert h using 1
    funext w
    simp
  have h_step_40910 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s := by
    have h := (aux_sym_3888 h1).comp s (differentiableAt_id.add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  have h_step_55675 : (fun s => c.aux_sym_146 s * c.complexCoeffDef s) = fun s =>
      (Gammaℝ s ^ (nrRealPlaces K - c.aux_sym_4017.card + nrComplexPlaces K) *
        Gammaℝ (s + 1) ^ (c.aux_sym_4017.card + nrComplexPlaces K)) * c.complexCoeffDef s := by
    funext z
    rw [card_eq_of_number_field_complex_lem]
  rw [h_step_55675]
  have aux_sym_4 := pow_ne_zero (nrRealPlaces K - c.aux_sym_4017.card + nrComplexPlaces K)
    (Gammaℝ_ne_zero_of_re_pos h0)
  have aux_sym_6050 := pow_ne_zero (c.aux_sym_4017.card + nrComplexPlaces K) (Gammaℝ_ne_zero_of_re_pos h1)
  have dA := (aux_sym_3888 h0).pow (nrRealPlaces K - c.aux_sym_4017.card + nrComplexPlaces K)
  have h_step_10505 := h_step_40910.pow (c.aux_sym_4017.card + nrComplexPlaces K)
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.aux_sym_4017.card +
      nrComplexPlaces K) * Gammaℝ (z + 1) ^ (c.aux_sym_4017.card + nrComplexPlaces K))
      (g := c.complexCoeffDef) s (mul_ne_zero aux_sym_4 aux_sym_6050) (aux_sym_851.ne_zero_of_complex_lem_62 c hs) (dA.mul h_step_10505)
      (aux_sym_851.complex_deriv_lem_121 c hs)]
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.aux_sym_4017.card +
      nrComplexPlaces K)) (g := fun z => Gammaℝ (z + 1) ^ (c.aux_sym_4017.card + nrComplexPlaces K))
      s aux_sym_4 aux_sym_6050 dA h_step_10505, logDeriv_fun_pow (aux_sym_3888 h0), logDeriv_fun_pow h_step_40910]
  have hB : logDeriv (fun z => Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  have hL : logDeriv c.complexCoeffDef s = -LSeries c.aux_sym_184 s := by
    rw [logDeriv_apply, ← aux_sym_851.deriv_eq_of_complex_lem_8 c hs, neg_div, neg_neg]
  rw [hB, hL]
  simp [Core.complexLogDef_8, sub_eq_add_neg]

end

end AuxNs4586
end AuxNs288
