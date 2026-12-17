module
public import Proofs.General.AuxModule139

@[expose] public section

namespace AuxNs3019

open PowerSeries Complex Filter Topology

private theorem coeff_eq_lem_140 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (aux_sym_2409 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [aux_sym_2409, coeff_mk]

private theorem aux_eq_lem_3241 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    aux_sym_2409 (fun s ↦ f s + g s) = aux_sym_2409 f + aux_sym_2409 g := by
  ext n
  rw [map_add, coeff_eq_lem_140, coeff_eq_lem_140, coeff_eq_lem_140,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem eq_of_complex_analytic_lem_12 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    aux_sym_2409 (fun s ↦ f s - g s) = aux_sym_2409 f - aux_sym_2409 g := by
  ext n
  rw [map_sub, coeff_eq_lem_140, coeff_eq_lem_140, coeff_eq_lem_140,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem aux_lem_16942 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    aux_sym_2409 (fun s ↦ f s * g s) = aux_sym_2409 f * aux_sym_2409 g := by
  ext n
  rw [coeff_eq_lem_140, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_eq_lem_140, coeff_eq_lem_140]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem aux_sym_4931 (c : ℂ) : aux_sym_2409 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_eq_lem_140, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem aux_eq_lem_5920 : aux_sym_2409 (fun s ↦ s) = X := by
  ext n
  rw [coeff_eq_lem_140, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem eq_of_complex_analytic_lem_5 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    aux_sym_2409 (fun s ↦ f s ^ n) = aux_sym_2409 f ^ n := by
  induction n with
  | zero => simpa using aux_sym_4931 1
  | succ n ih =>
    simp only [pow_succ]
    rw [aux_lem_16942 (by fun_prop) hf, ih]

private theorem deriv_eq_of_complex_lem_26 (f : ℂ → ℂ) :
    aux_sym_2409 (deriv f) = d⁄dX (aux_sym_2409 f) := by
  ext n
  rw [coeff_derivative, coeff_eq_lem_140, coeff_eq_lem_140, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

private theorem eq_zero_of_complex_nhds_lem_2 {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    aux_sym_2409 f = 0 := by
  ext n
  rw [coeff_eq_lem_140, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem nhds_of_complex_analytic_lem_7 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : aux_sym_2409 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_eq_lem_140, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

theorem aux_sym_2385 {j₀ u : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0)
    (h1 : deriv ψ 0 = u) (h_step_51180 : ∀ᶠ s in 𝓝 0, aux_sym_7445 j₀ ψ s = 0) :
    auxDef_9398 j₀ u (aux_sym_2409 ψ) := by
  have d1 : AnalyticAt ℂ (deriv ψ) 0 := hψ.deriv
  have d2 : AnalyticAt ℂ (deriv (deriv ψ)) 0 := d1.deriv
  have d3 : AnalyticAt ℂ (deriv (deriv (deriv ψ))) 0 := d2.deriv
  have hT : aux_sym_2409 (aux_sym_7445 j₀ ψ) = 0 := eq_zero_of_complex_nhds_lem_2 h_step_51180
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_140]
    simp [h0]
  · rw [coeff_eq_lem_140]
    simp [h1]
  · intro x y hx hy
    subst hx hy
    rw [← sub_eq_zero, ← hT]
    symm
    change aux_sym_2409 (fun s ↦ aux_sym_7445 j₀ ψ s) = _
    simp only [aux_sym_7445]
    repeat (first | rw [eq_of_complex_analytic_lem_12] | rw [aux_eq_lem_3241] | rw [aux_lem_16942] |
      rw [eq_of_complex_analytic_lem_5] | rw [aux_sym_4931] | rw [aux_eq_lem_5920] |
      rw [deriv_eq_of_complex_lem_26])
    all_goals try fun_prop
    simp only [map_ofNat]

private theorem mvpoly_complex_lem_14 {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) 0 ∧
      aux_sym_2409 (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) =
        MvPolynomial.aeval ![C j₀ + X, C j₀ + aux_sym_2409 ψ] A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C]
    exact ⟨analyticAt_const, by rw [aux_sym_4931]; rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, by rw [aux_eq_lem_3241 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hx : aux_sym_2409 (fun s ↦ j₀ + s) = C j₀ + X :=
        (aux_eq_lem_3241 analyticAt_const analyticAt_id).trans
          (by rw [aux_sym_4931]; exact congrArg (C j₀ + ·) aux_eq_lem_5920)
      rw [aux_lem_16942 hp.1 (by fun_prop), hp.2, hx]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hy : aux_sym_2409 (fun s ↦ j₀ + ψ s) = C j₀ + aux_sym_2409 ψ :=
        (aux_eq_lem_3241 analyticAt_const hψ).trans (by rw [aux_sym_4931])
      rw [aux_lem_16942 hp.1 (by fun_prop), hp.2, hy]

theorem aux_sym_4201 {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {A : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.aeval ![C j₀ + X, C j₀ + aux_sym_2409 ψ] A = 0) :
    ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0 := by
  obtain ⟨ha, ht⟩ := mvpoly_complex_lem_14 (j₀ := j₀) hψ A
  exact nhds_of_complex_analytic_lem_7 ha (ht.trans h)

end AuxNs3019
