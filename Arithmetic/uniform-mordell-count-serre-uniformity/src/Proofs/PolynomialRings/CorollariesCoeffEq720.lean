module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart101

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

private theorem coeff_eq_lem_720 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (coeffDef_24 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [coeffDef_24, coeff_mk]

private theorem core_arithmetic_eq_lem_4804 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeffDef_24 (fun s ↦ f s + g s) = coeffDef_24 f + coeffDef_24 g := by
  ext n
  rw [map_add, coeff_eq_lem_720, coeff_eq_lem_720, coeff_eq_lem_720,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem polynomial_rings_eq_lem_6098 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeffDef_24 (fun s ↦ f s - g s) = coeffDef_24 f - coeffDef_24 g := by
  ext n
  rw [map_sub, coeff_eq_lem_720, coeff_eq_lem_720, coeff_eq_lem_720,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem coeff_abs_ne_zero_lem_2 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeffDef_24 (fun s ↦ f s * g s) = coeffDef_24 f * coeffDef_24 g := by
  ext n
  rw [coeff_eq_lem_720, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_eq_lem_720, coeff_eq_lem_720]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem coeff_eq_lem_452 (c : ℂ) : coeffDef_24 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_eq_lem_720, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem coeff_eq_lem_382 : coeffDef_24 (fun s ↦ s) = X := by
  ext n
  rw [coeff_eq_lem_720, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem polynomial_rings_eq_lem_1432 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeffDef_24 (fun s ↦ f s ^ n) = coeffDef_24 f ^ n := by
  induction n with
  | zero => simpa using coeff_eq_lem_452 1
  | succ n ih =>
    simp only [pow_succ]
    rw [coeff_abs_ne_zero_lem_2 (by fun_prop) hf, ih]

private theorem deriv_eq_lem_808 (f : ℂ → ℂ) :
    coeffDef_24 (deriv f) = d⁄dX (coeffDef_24 f) := by
  ext n
  rw [coeff_derivative, coeff_eq_lem_720, coeff_eq_lem_720, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

private theorem polynomial_rings_eq_zero_lem_244 {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    coeffDef_24 f = 0 := by
  ext n
  rw [coeff_eq_lem_720, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem polynomial_rings_eq_lem_6530 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : coeffDef_24 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_eq_lem_720, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

theorem polynomial_rings_prop_of_deriv_lem_2 {j₀ u : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0)
    (h1 : deriv ψ 0 = u) (h_eventually_hyp_212 : ∀ᶠ s in 𝓝 0, derivDef_86 j₀ ψ s = 0) :
    IsMvpolyPolyCoeffEqZeroPred2 j₀ u (coeffDef_24 ψ) := by
  have d1 : AnalyticAt ℂ (deriv ψ) 0 := hψ.deriv
  have d2 : AnalyticAt ℂ (deriv (deriv ψ)) 0 := d1.deriv
  have d3 : AnalyticAt ℂ (deriv (deriv (deriv ψ))) 0 := d2.deriv
  have hT : coeffDef_24 (derivDef_86 j₀ ψ) = 0 := polynomial_rings_eq_zero_lem_244 h_eventually_hyp_212
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_720]
    simp [h0]
  · rw [coeff_eq_lem_720]
    simp [h1]
  · intro x y hx hy
    subst hx hy
    rw [← sub_eq_zero, ← hT]
    symm
    change coeffDef_24 (fun s ↦ derivDef_86 j₀ ψ s) = _
    simp only [derivDef_86]
    repeat (first | rw [polynomial_rings_eq_lem_6098] | rw [core_arithmetic_eq_lem_4804] | rw [coeff_abs_ne_zero_lem_2] |
      rw [polynomial_rings_eq_lem_1432] | rw [coeff_eq_lem_452] | rw [coeff_eq_lem_382] |
      rw [deriv_eq_lem_808])
    all_goals try fun_prop
    simp only [map_ofNat]

private theorem mvpoly_poly_eq_lem_1288 {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) 0 ∧
      coeffDef_24 (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) =
        MvPolynomial.aeval ![C j₀ + X, C j₀ + coeffDef_24 ψ] A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C]
    exact ⟨analyticAt_const, by rw [coeff_eq_lem_452]; rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, by rw [core_arithmetic_eq_lem_4804 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hx : coeffDef_24 (fun s ↦ j₀ + s) = C j₀ + X :=
        (core_arithmetic_eq_lem_4804 analyticAt_const analyticAt_id).trans
          (by rw [coeff_eq_lem_452]; exact congrArg (C j₀ + ·) coeff_eq_lem_382)
      rw [coeff_abs_ne_zero_lem_2 hp.1 (by fun_prop), hp.2, hx]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hy : coeffDef_24 (fun s ↦ j₀ + ψ s) = C j₀ + coeffDef_24 ψ :=
        (core_arithmetic_eq_lem_4804 analyticAt_const hψ).trans (by rw [coeff_eq_lem_452])
      rw [coeff_abs_ne_zero_lem_2 hp.1 (by fun_prop), hp.2, hy]

theorem mvpoly_poly_eventually_lem_16 {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {A : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.aeval ![C j₀ + X, C j₀ + coeffDef_24 ψ] A = 0) :
    ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0 := by
  obtain ⟨ha, ht⟩ := mvpoly_poly_eq_lem_1288 (j₀ := j₀) hψ A
  exact polynomial_rings_eq_lem_6530 ha (ht.trans h)

end Corollaries
