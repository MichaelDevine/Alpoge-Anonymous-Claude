module
public import Proofs.PolynomialRings.CorollariesCoreArithmeticNs1940Part2

@[expose] public section
namespace Corollaries

open UpperHalfPlane
open scoped Manifold

private lemma core_arithmetic_eq_lem_25178 {l : ℕ} (hl : 0 < l) (τ : ℍ) :
    (mvpolyPolyAbsDef_84 l none τ : ℂ) = (l : ℂ) * τ := by
  have core_arithmetic_eq_of_has_deriv_lem : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  simp only [mvpolyPolyAbsDef_84]
  rw [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]

private lemma core_arithmetic_prop_lem_414 {l : ℕ} (hl : 0 < l) :
    MDiff (mvpolyPolyAbsDef_84 l none) := by
  intro τ
  have core_arithmetic_eq_of_has_deriv_lem : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  have hmul : MDiff fun σ : ℍ => (l : ℂ) * σ := by
    rw [mdifferentiable_iff]
    exact (differentiable_id.const_mul (l : ℂ)).differentiableOn.congr fun z hz => by
      simp [ofComplex_apply_of_im_pos hz]
  exact (mdifferentiableAt_ofComplex core_arithmetic_eq_of_has_deriv_lem).comp τ (hmul τ)

private lemma core_arithmetic_eq_lem_9894 (N l : ℕ) (z : ℂ) :
    Function.Periodic.qParam N ((l : ℂ) * z) = Function.Periodic.qParam N z ^ l := by
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem PolynomialRingsNs2194.core_arithmetic_dvd_lem_158 {N A l : ℕ} (hl : 0 < l) {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : PolynomialRingsNs2194 N A f β) :
    PolynomialRingsNs2194 N (l * A) (fun τ => f (mvpolyPolyAbsDef_84 l none τ)) fun n =>
      if l ∣ n then β (n / l) else 0 := by
  refine ⟨fun τ => (h.1 _).comp τ (core_arithmetic_prop_lem_414 hl τ), fun τ => ?_⟩
  have hs := h.2 (mvpolyPolyAbsDef_84 l none τ)
  rw [core_arithmetic_eq_lem_25178 hl, core_arithmetic_eq_lem_9894] at hs
  have hinj : Function.Injective fun m : ℕ => l * m := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hl hab
  rw [← hinj.hasSum_iff]
  · rw [pow_mul]
    convert hs using 1
    funext m
    simp [Function.comp, Nat.mul_div_cancel_left m hl, pow_mul]
  · intro n hn
    have : ¬ l ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [this]

theorem CoreArithmeticNs1940.core_arithmetic_dvd_lem_158 {N l : ℕ} (hl : 0 < l) {I : AddSubgroup ℂ} {f : ℍ → ℂ}
    (h : CoreArithmeticNs1940 N I f) : CoreArithmeticNs1940 N I fun τ => f (mvpolyPolyAbsDef_84 l none τ) := by
  obtain ⟨A, β, hβ, hA⟩ := h
  refine ⟨l * A, _, fun n => ?_, hA.core_arithmetic_dvd_lem_158 hl⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem

end Corollaries
