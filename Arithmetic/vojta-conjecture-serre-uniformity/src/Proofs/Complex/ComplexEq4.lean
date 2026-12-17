module
public import Proofs.MvPolynomial.MvpolyMatrixSubring3

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane
open scoped Manifold

private lemma complex_eq_lem_737 {l : ℕ} (hl : 0 < l) (τ : ℍ) :
    (aux_sym_10341 l none τ : ℂ) = (l : ℂ) * τ := by
  have aux_sym_6739 : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  simp only [aux_sym_10341]
  rw [ofComplex_apply_of_im_pos aux_sym_6739]

private lemma aux_lem_3157 {l : ℕ} (hl : 0 < l) :
    MDiff (aux_sym_10341 l none) := by
  intro τ
  have aux_sym_6739 : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  have hmul : MDiff fun σ : ℍ => (l : ℂ) * σ := by
    rw [mdifferentiable_iff]
    exact (differentiable_id.const_mul (l : ℂ)).differentiableOn.congr fun z hz => by
      simp [ofComplex_apply_of_im_pos hz]
  exact (mdifferentiableAt_ofComplex aux_sym_6739).comp τ (hmul τ)

private lemma complex_eq_lem_303 (N l : ℕ) (z : ℂ) :
    Function.Periodic.qParam N ((l : ℂ) * z) = Function.Periodic.qParam N z ^ l := by
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem AuxNs6518.of_complex_lem_832 {N A l : ℕ} (hl : 0 < l) {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : AuxNs6518 N A f β) :
    AuxNs6518 N (l * A) (fun τ => f (aux_sym_10341 l none τ)) fun n =>
      if l ∣ n then β (n / l) else 0 := by
  refine ⟨fun τ => (h.1 _).comp τ (aux_lem_3157 hl τ), fun τ => ?_⟩
  have hs := h.2 (aux_sym_10341 l none τ)
  rw [complex_eq_lem_737 hl, complex_eq_lem_303] at hs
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

theorem AuxNs3300.of_complex_lem_832 {N l : ℕ} (hl : 0 < l) {I : AddSubgroup ℂ} {f : ℍ → ℂ}
    (h : AuxNs3300 N I f) : AuxNs3300 N I fun τ => f (aux_sym_10341 l none τ) := by
  obtain ⟨A, β, hβ, hA⟩ := h
  refine ⟨l * A, _, fun n => ?_, hA.of_complex_lem_832 hl⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem

end AuxNs3019
