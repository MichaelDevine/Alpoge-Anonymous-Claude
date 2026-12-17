module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries2

@[expose] public section

namespace AuxNs3019

open PowerSeries Filter Topology

private theorem coeff_eq_lem_140 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (aux_sym_2409 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [aux_sym_2409, coeff_mk]

private theorem eq_of_complex_nhds_lem_7 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    aux_sym_2409 f = aux_sym_2409 g := by
  ext n
  rw [coeff_eq_lem_140, coeff_eq_lem_140, h.iteratedDeriv_eq n]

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

private theorem nhds_of_complex_analytic_lem_7 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : aux_sym_2409 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_eq_lem_140, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

private theorem eq_of_complex_analytic_lem_5 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    aux_sym_2409 (fun s ↦ f s ^ n) = aux_sym_2409 f ^ n := by
  induction n with
  | zero => simpa using aux_sym_4931 1
  | succ n ih =>
    simp only [pow_succ]
    rw [aux_lem_16942 (by fun_prop) hf, ih]

private theorem aux_eq_lem_5920 : aux_sym_2409 (fun s ↦ s) = X := by
  ext n
  rw [coeff_eq_lem_140, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp


private theorem poly_complex_eq_lem_3 {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (Q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ Q.eval (u t)) 0 ∧
      aux_sym_2409 (fun t ↦ Q.eval (u t)) = Polynomial.aeval (aux_sym_2409 u) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add]
    exact ⟨hP.1.add hQ.1, by rw [aux_eq_lem_3241 hP.1 hQ.1, hP.2, hQ.2]⟩
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq]
    have hk : AnalyticAt ℂ (fun t ↦ u t ^ k) 0 := hu.pow k
    refine ⟨analyticAt_const.mul hk, ?_⟩
    rw [aux_lem_16942 (f := fun _ ↦ a) analyticAt_const hk, aux_sym_4931,
      eq_of_complex_analytic_lem_5 hu]

private theorem poly_power_series_eq_lem_2 (P : Polynomial ℂ) (n : ℕ) :
    coeff n (Polynomial.aeval (X : ℂ⟦X⟧) P) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, PowerSeries.algebraMap_eq,
      coeff_C_mul_X_pow]
    split_ifs <;> simp_all

private theorem poly_complex_eq_zero_lem_7 {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (μ : ℕ) :
    ∃ (P : Polynomial ℂ) (h : ℂ → ℂ), (∀ n, μ ≤ n → P.coeff n = 0) ∧ AnalyticAt ℂ h 0 ∧
      ∀ w, ψ w = P.eval w + w ^ μ * h w := by
  induction μ with
  | zero => exact ⟨0, ψ, fun n _ ↦ by simp, hψ, fun w ↦ by simp⟩
  | succ μ ih =>
    obtain ⟨P, h, hP, hh, h_step_31336⟩ := ih
    obtain ⟨q, hq⟩ := hh
    refine ⟨P + Polynomial.C (h 0) * Polynomial.X ^ μ, dslope h 0, fun n hn ↦ ?_,
      ⟨_, hq.has_fpower_series_dslope_fslope⟩, fun w ↦ ?_⟩
    · rw [Polynomial.coeff_add, hP n (by omega), Polynomial.coeff_C_mul_X_pow]
      simp [show n ≠ μ by omega]
    · have hd := sub_smul_dslope h 0 w
      rw [sub_zero, smul_eq_mul] at hd
      rw [h_step_31336 w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
      linear_combination (-(w ^ μ)) * hd

private theorem aeval_lem_18 {U : ℂ⟦X⟧} (hU : constantCoeff U = 0) (Q : Polynomial ℂ) :
    constantCoeff (Polynomial.aeval U Q) = Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, hU, Polynomial.coeff_monomial,
      PowerSeries.algebraMap_eq, constantCoeff_C]
    rcases k with _ | k <;> simp

private theorem eq_zero_of_poly_power_series_lem {U : ℂ⟦X⟧} (hU : U ≠ 0) (h_step_23455 : constantCoeff U = 0)
    {D : Polynomial ℂ} {μ : ℕ} (hD : ∀ n, μ ≤ n → D.coeff n = 0)
    (hdvd : U ^ μ ∣ Polynomial.aeval U D) : D = 0 := by
  by_contra aux_sym_8036
  set k := D.natTrailingDegree
  have hk : D.coeff k ≠ 0 := by
    rw [← Polynomial.trailingCoeff]
    exact mt Polynomial.trailingCoeff_eq_zero.mp aux_sym_8036
  have h_step_3449 : k < μ := by
    by_contra h
    exact hk (hD k (by omega))
  obtain ⟨D', hD'⟩ : Polynomial.X ^ k ∣ D := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : D'.coeff 0 ≠ 0 := by
    have := Polynomial.coeff_X_pow_mul D' k 0
    rw [zero_add, ← hD'] at this
    rwa [← this]
  obtain ⟨w, hw⟩ := hdvd
  rw [hD', map_mul, map_pow, Polynomial.aeval_X,
    show μ = k + (μ - k) by omega, pow_add, mul_assoc] at hw
  have hw' := mul_left_cancel₀ (pow_ne_zero k hU) hw
  have := congrArg constantCoeff hw'
  rw [aeval_lem_18 h_step_23455, map_mul, map_pow, h_step_23455, zero_pow (by omega), zero_mul] at this
  exact h0 this

theorem aux_lem_4041 : polyPowerSeriesComplexDef := by
  intro j₀ F G ψ φ hF hG hψ h_step_41509 h_step_42222 h_step_34442 hφ
  set u : ℂ → ℂ := fun t ↦ G t - j₀ with h_step_24134
  have hu : AnalyticAt ℂ u 0 := hG.sub analyticAt_const
  have hU : aux_sym_2409 u = aux_sym_2409 G - C j₀ := by
    rw [h_step_24134, eq_of_complex_analytic_lem_12 hG analyticAt_const, aux_sym_4931]
  have h_step_23455 : constantCoeff (aux_sym_2409 u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_140]
    simp [h_step_24134, h_step_41509]
  have hUne : aux_sym_2409 u ≠ 0 := by
    intro h
    have hz := nhds_of_complex_analytic_lem_7 hu h
    obtain ⟨t, ht, ht'⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and h_step_42222).exists
    exact ht' (sub_eq_zero.mp ht)
  have hu0 : u 0 = 0 := by simp [h_step_24134, h_step_41509]
  have key : ∀ μ, trunc μ (aux_sym_2409 ψ) = trunc μ φ := by
    intro μ
    obtain ⟨P, h, hP, hh, h_step_31336⟩ := poly_complex_eq_zero_lem_7 hψ μ
    have h_step_21538 : AnalyticAt ℂ (fun t ↦ h (u t)) 0 := by
      rw [← hu0] at hh
      exact hh.comp hu
    have h_step_32599 := poly_complex_eq_lem_3 hu P
    have h_step_41677 := poly_complex_eq_lem_3 (u := fun s ↦ s) analyticAt_id P
    have h_step_18869 := poly_complex_eq_lem_3 (u := fun s ↦ s) analyticAt_id
      (Polynomial.X ^ μ)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
      aux_eq_lem_5920] at h_step_18869
    rw [aux_eq_lem_5920] at h_step_41677
    have h_step_33229 : AnalyticAt ℂ (fun t ↦ u t ^ μ) 0 := hu.pow μ
    have h_step_49925 : trunc μ (aux_sym_2409 ψ) = P := by
      have hs : aux_sym_2409 ψ = Polynomial.aeval (X : ℂ⟦X⟧) P + X ^ μ * aux_sym_2409 h := by
        have h_step_55675 : ψ = fun w ↦ P.eval w + w ^ μ * h w := funext h_step_31336
        rw [h_step_55675, aux_eq_lem_3241 (f := fun w ↦ P.eval w) (g := fun w ↦ w ^ μ * h w) h_step_41677.1
          (h_step_18869.1.mul hh), aux_lem_16942 (f := fun w ↦ w ^ μ) h_step_18869.1 hh, h_step_41677.2,
          h_step_18869.2]
      ext n
      rw [coeff_trunc, hs]
      split_ifs with hn
      · rw [map_add, poly_power_series_eq_lem_2, coeff_X_pow_mul']
        simp [show ¬ μ ≤ n by omega]
      · exact (hP n (by omega)).symm
    have hcomp : aux_sym_2409 F - C j₀ - Polynomial.aeval (aux_sym_2409 u) P =
        aux_sym_2409 u ^ μ * aux_sym_2409 (fun t ↦ h (u t)) := by
      have aux_sym_398 : F =ᶠ[𝓝 0] fun t ↦ j₀ + (P.eval (u t) + u t ^ μ * h (u t)) := by
        filter_upwards [h_step_34442] with t ht
        rw [ht, h_step_31336]
      have h_step_38512 := poly_complex_eq_lem_3 hu (Polynomial.X ^ μ)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at h_step_38512
      rw [eq_of_complex_nhds_lem_7 aux_sym_398,
        aux_eq_lem_3241 (f := fun _ ↦ j₀) (g := fun t ↦ P.eval (u t) + u t ^ μ * h (u t))
          analyticAt_const (h_step_32599.1.add (h_step_33229.mul h_step_21538)),
        aux_eq_lem_3241 (f := fun t ↦ P.eval (u t)) (g := fun t ↦ u t ^ μ * h (u t)) h_step_32599.1
          (h_step_33229.mul h_step_21538),
        aux_lem_16942 (f := fun t ↦ u t ^ μ) h_step_33229 h_step_21538, aux_sym_4931,
        h_step_32599.2, h_step_38512.2]
      ring
    obtain ⟨g, hg⟩ := hφ μ
    rw [← hU] at hg
    have hD : aux_sym_2409 u ^ μ ∣
        Polynomial.aeval (aux_sym_2409 u) (trunc μ (aux_sym_2409 ψ) - trunc μ φ) := by
      refine ⟨g - aux_sym_2409 (fun t ↦ h (u t)), ?_⟩
      rw [h_step_49925, map_sub, mul_sub, ← hg, ← hcomp]
      ring
    have hz := eq_zero_of_poly_power_series_lem hUne h_step_23455 (D := trunc μ (aux_sym_2409 ψ) - trunc μ φ)
      (μ := μ) (fun n hn ↦ by
        rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc]
        simp [show ¬ n < μ by omega]) hD
    exact sub_eq_zero.mp hz
  ext n
  have hn := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) (key (n + 1))
  simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at hn
  exact hn.symm

end AuxNs3019
