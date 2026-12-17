module

public import Proofs.Complex.AlgHomComplexEq
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

open Complex

noncomputable section

namespace aux_sym_3002

variable {l : ℕ}

theorem of_ideal_prime_lem_5 (hl : l.Prime) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) {n : ℤ}
    (hn : (n : integralClosure ℤ ℂ) ∈ Ideal.span {1 - ζ}) : (l : ℤ) ∣ n := by
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have hprim : IsPrimitiveRoot ζ l := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, hζ]
    exact Complex.isPrimitiveRoot_exp l hl.ne_zero
  have aux_sym_8200 :
      (l : integralClosure ℤ ℂ) = ∏ μ ∈ primitiveRoots l (integralClosure ℤ ℂ), (1 - μ) := by
    have h := congrArg (Polynomial.eval 1)
      (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim)
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at h
    simpa using h
  have hdvd : ∀ μ ∈ primitiveRoots l (integralClosure ℤ ℂ), 1 - μ ∣ 1 - ζ := by
    intro μ hμ
    obtain ⟨i, -, hi⟩ := ((mem_primitiveRoots hl.pos).1 hμ).eq_pow_of_pow_eq_one hprim.pow_eq_one
    rw [← hi]
    exact one_sub_dvd_one_sub_pow μ i
  have h_step_25211 : (l : integralClosure ℤ ℂ) ∈ Ideal.span {1 - ζ} := by
    rw [Ideal.mem_span_singleton, aux_sym_8200]
    exact Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hl.pos).2 hprim)
  by_contra hnd
  obtain ⟨a, b, hab⟩ :=
    (Nat.prime_iff_prime_int.mp hl).irreducible.coprime_iff_not_dvd.2 hnd
  have h1 : ((a * l + b * n : ℤ) : integralClosure ℤ ℂ) = 1 := by rw [hab, Int.cast_one]
  push_cast at h1
  have aux_sym_3753 : (1 : integralClosure ℤ ℂ) ∈ Ideal.span {1 - ζ} := by
    have h := Ideal.add_mem _ (Ideal.mul_mem_left _ (a : integralClosure ℤ ℂ) h_step_25211)
      (Ideal.mul_mem_left _ (b : integralClosure ℤ ℂ) hn)
    rwa [h1] at h
  have hu : IsUnit (1 - ζ) :=
    Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 aux_sym_3753)
  have hlu : IsUnit (l : integralClosure ℤ ℂ) := by
    rw [aux_sym_8200]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      fun μ hμ => isUnit_of_dvd_unit (hdvd μ hμ) hu
  obtain ⟨u, h_step_55305⟩ := hlu.exists_right_inv
  have hc : (l : ℂ) * (u : ℂ) = 1 := by
    have := congrArg Subtype.val h_step_55305
    simpa using this
  have hq : ∃ r : ℚ, (u : ℂ) = r :=
    ⟨1 / l, by rw [eq_one_div_of_mul_eq_one_right hc]; push_cast; rfl⟩
  obtain ⟨m, hm⟩ := eq_of_complex_lem_393 u.2 hq
  rw [hm] at hc
  have hlm : (l : ℤ) * m = 1 := by exact_mod_cast hc
  exact (Nat.prime_iff_prime_int.mp hl).not_dvd_one ⟨m, hlm.symm⟩

end aux_sym_3002
