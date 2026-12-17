import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankEq45
import Proofs.NumberField.NumberFieldPlaceComplexEq5
import Proofs.NumberField.NumberFieldPlaceComplexLe5
import Proofs.NumberField.NumberFieldPlaceComplexNeZero2
import Proofs.NumberField.NumberFieldPlaceComplexEq8

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_193

private lemma complex_deriv_lem_7 {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun t : ℂ ↦ (Gammaℝ t)⁻¹)⁻¹ = Gammaℝ := by
    funext t
    simp
  rwa [he] at h

private lemma complex_deriv_eq_lem_55 {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℂ s / Gammaℂ s = logDeriv Gammaℝ s + logDeriv Gammaℝ (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have h_step_55675 : Gammaℂ = Gammaℝ * (Gammaℝ ∘ fun t : ℂ ↦ t + 1) := by
    funext t
    simp [Gammaℝ_mul_Gammaℝ_add_one]
  have hg : DifferentiableAt ℂ (fun t : ℂ ↦ t + 1) s := by fun_prop
  rw [← logDeriv_apply, h_step_55675, logDeriv_mul s (Gammaℝ_ne_zero_of_re_pos hs)
    (by simpa using Gammaℝ_ne_zero_of_re_pos hs1) (complex_deriv_lem_7 hs)
    ((complex_deriv_lem_7 hs1).comp s hg)]
  have hc := logDeriv_comp (f := Gammaℝ) (g := fun t : ℂ ↦ t + 1)
    (complex_deriv_lem_7 hs1) hg
  rw [hc]
  simp

theorem complex_of_number_field_lem (hL : numberFieldComplexDerivDef_5) (hFE : numberFieldComplexDerivDef) (hO : CompletedCharacterGrowth) (K : Type) [Field K]
    [NumberField K] :
    Core.complexDerivNormDef_18 (aux_sym_7919 hFE K) (fun n ↦ (aux_sym_3132 K n : ℂ)) 1
      (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) |(discr K : ℝ)| := by
  refine ⟨complex_deriv_lem_117 hFE K, complex_norm_le_of_number_field_lem_2 hFE hO K, fun s h ↦ aux_sym_4701 hL hFE K h,
    ?_, ?_, ?_⟩
  · have hd : discr K ≠ 0 := discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hd
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  · intro n
    have hrank := card_add_two_mul_card_eq_rank K
    rw [Complex.norm_real, Real.norm_of_nonneg (aux_le_lem_4888 n)]
    refine (finrank_le_lem_47 n).trans (le_of_eq ?_)
    rw [← hrank]
    push_cast
    ring
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [logDeriv_apply, complex_deriv_eq_lem_18 hFE K hs, complex_deriv_eq_lem_55 hs0, ← logDeriv_apply]
    unfold Core.complexLogDef_8
    push_cast
    ring

theorem of_number_field_lem_75 (hFE : numberFieldComplexDerivDef) (K : Type) [Field K] [NumberField K] :
    Core.auxDef_214 (aux_sym_7919 hFE K) := by
  intro s
  rw [eq_of_complex_lem_531 hFE K, complex_eq_of_number_field_lem_2 hFE K, Complex.norm_conj]

end aux_sym_193

end AuxNs288
