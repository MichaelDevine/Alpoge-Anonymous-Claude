module

public import Proofs.NumberField.NumberFieldPrimeComplexLt
public import Proofs.Calculus.ComplexDerivExpNeZero
public import Proofs.Calculus.PrimeComplexDeriv
public import Proofs.Calculus.ComplexDerivNormLe4
public import Proofs.Calculus.ComplexDerivNhdsLt4

@[expose] public section

namespace aux_sym_9833.AuxNs1361

theorem ne_zero_of_complex_lem_40 (hB : galoisNumberFieldDef) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 := by
  obtain ⟨G, h_step_43943, h_step_25590⟩ := complex_deriv_lt_lem_17 hB hχ
  obtain ⟨h, h_step_3438, h_step_38204⟩ := complex_deriv_lt_lem_14 χ
  have hP : ∀ w : ℂ, 1 < w.re →
      HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, χ (p : ℕ) * (p : ℂ) ^ (-z))
        (-(G w + ((0 : ℕ) : ℂ) / (w - 1))) w := by
    intro w hw
    have hd := complex_deriv_of_prime_lem (a := fun n : ℕ => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ _) hw
    rw [h_step_25590 w hw]
    simpa using hd
  obtain ⟨Z, h_step_38057, h_step_1431, hZne⟩ := complex_deriv_ne_zero_of_exp_lem 0 h_step_3438 h_step_43943 hP h_step_38204
  have hL : DifferentiableOn ℂ χ.LFunction {w : ℂ | 1 / 2 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have h_step_12015 := complex_lt_of_deriv_lem (by norm_num) h_step_38057 hL
    (fun w hw => by simpa using h_step_1431 w hw)
  rw [← h_step_12015 hs]
  exact hZne s hs

end aux_sym_9833.AuxNs1361
