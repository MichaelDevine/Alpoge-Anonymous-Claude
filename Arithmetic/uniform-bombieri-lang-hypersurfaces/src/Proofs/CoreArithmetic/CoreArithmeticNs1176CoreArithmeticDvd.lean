module

public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmeticEq
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

open Complex

noncomputable section

namespace CoreArithmeticNs1176

variable {l : ℕ}

theorem core_arithmetic_dvd_of_ideal_prime_lem (hl : l.Prime) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) {n : ℤ}
    (hn : (n : integralClosure ℤ ℂ) ∈ Ideal.span {1 - ζ}) : (l : ℤ) ∣ n := by
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have hprim : IsPrimitiveRoot ζ l := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, hζ]
    exact Complex.isPrimitiveRoot_exp l hl.ne_zero
  have mvpoly_poly_tot_deg_le_lem_206 :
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
  have h_step_hyp_28514 : (l : integralClosure ℤ ℂ) ∈ Ideal.span {1 - ζ} := by
    rw [Ideal.mem_span_singleton, mvpoly_poly_tot_deg_le_lem_206]
    exact Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hl.pos).2 hprim)
  by_contra hnd
  obtain ⟨a, b, hab⟩ :=
    (Nat.prime_iff_prime_int.mp hl).irreducible.coprime_iff_not_dvd.2 hnd
  have h1 : ((a * l + b * n : ℤ) : integralClosure ℤ ℂ) = 1 := by rw [hab, Int.cast_one]
  push_cast at h1
  have matrix_linear_le_lem_796 : (1 : integralClosure ℤ ℂ) ∈ Ideal.span {1 - ζ} := by
    have h := Ideal.add_mem _ (Ideal.mul_mem_left _ (a : integralClosure ℤ ℂ) h_step_hyp_28514)
      (Ideal.mul_mem_left _ (b : integralClosure ℤ ℂ) hn)
    rwa [h1] at h
  have hu : IsUnit (1 - ζ) :=
    Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 matrix_linear_le_lem_796)
  have hlu : IsUnit (l : integralClosure ℤ ℂ) := by
    rw [mvpoly_poly_tot_deg_le_lem_206]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      fun μ hμ => isUnit_of_dvd_unit (hdvd μ hμ) hu
  obtain ⟨u, h_le_hyp_15216⟩ := hlu.exists_right_inv
  have hc : (l : ℂ) * (u : ℂ) = 1 := by
    have := congrArg Subtype.val h_le_hyp_15216
    simpa using this
  have hq : ∃ r : ℚ, (u : ℂ) = r :=
    ⟨1 / l, by rw [eq_one_div_of_mul_eq_one_right hc]; push_cast; rfl⟩
  obtain ⟨m, hm⟩ := core_arithmetic_eq_lem_9426 u.2 hq
  rw [hm] at hc
  have hlm : (l : ℤ) * m = 1 := by exact_mod_cast hc
  exact (Nat.prime_iff_prime_int.mp hl).not_dvd_one ⟨m, hlm.symm⟩

end CoreArithmeticNs1176
