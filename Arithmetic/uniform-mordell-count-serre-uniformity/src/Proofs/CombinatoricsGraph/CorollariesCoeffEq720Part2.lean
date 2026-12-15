module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe

@[expose] public section

namespace Corollaries

open PowerSeries Filter Topology

private theorem coeff_eq_lem_720 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (coeffDef_24 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [coeffDef_24, coeff_mk]

private theorem combinatorics_graph_eq_lem_5036 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    coeffDef_24 f = coeffDef_24 g := by
  ext n
  rw [coeff_eq_lem_720, coeff_eq_lem_720, h.iteratedDeriv_eq n]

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

private theorem polynomial_rings_eq_lem_6530 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : coeffDef_24 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_eq_lem_720, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

private theorem polynomial_rings_eq_lem_1432 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeffDef_24 (fun s ↦ f s ^ n) = coeffDef_24 f ^ n := by
  induction n with
  | zero => simpa using coeff_eq_lem_452 1
  | succ n ih =>
    simp only [pow_succ]
    rw [coeff_abs_ne_zero_lem_2 (by fun_prop) hf, ih]

private theorem coeff_eq_lem_382 : coeffDef_24 (fun s ↦ s) = X := by
  ext n
  rw [coeff_eq_lem_720, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp


private theorem poly_eq_lem_8 {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (Q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ Q.eval (u t)) 0 ∧
      coeffDef_24 (fun t ↦ Q.eval (u t)) = Polynomial.aeval (coeffDef_24 u) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add]
    exact ⟨hP.1.add hQ.1, by rw [core_arithmetic_eq_lem_4804 hP.1 hQ.1, hP.2, hQ.2]⟩
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq]
    have hk : AnalyticAt ℂ (fun t ↦ u t ^ k) 0 := hu.pow k
    refine ⟨analyticAt_const.mul hk, ?_⟩
    rw [coeff_abs_ne_zero_lem_2 (f := fun _ ↦ a) analyticAt_const hk, coeff_eq_lem_452,
      polynomial_rings_eq_lem_1432 hu]

private theorem poly_coeff_eq_lem_20 (P : Polynomial ℂ) (n : ℕ) :
    coeff n (Polynomial.aeval (X : ℂ⟦X⟧) P) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, PowerSeries.algebraMap_eq,
      coeff_C_mul_X_pow]
    split_ifs <;> simp_all

private theorem poly_coeff_exists_lem_20 {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (μ : ℕ) :
    ∃ (P : Polynomial ℂ) (h : ℂ → ℂ), (∀ n, μ ≤ n → P.coeff n = 0) ∧ AnalyticAt ℂ h 0 ∧
      ∀ w, ψ w = P.eval w + w ^ μ * h w := by
  induction μ with
  | zero => exact ⟨0, ψ, fun n _ ↦ by simp, hψ, fun w ↦ by simp⟩
  | succ μ ih =>
    obtain ⟨P, h, hP, hh, h_integrable_hyp_106⟩ := ih
    obtain ⟨q, hq⟩ := hh
    refine ⟨P + Polynomial.C (h 0) * Polynomial.X ^ μ, dslope h 0, fun n hn ↦ ?_,
      ⟨_, hq.has_fpower_series_dslope_fslope⟩, fun w ↦ ?_⟩
    · rw [Polynomial.coeff_add, hP n (by omega), Polynomial.coeff_C_mul_X_pow]
      simp [show n ≠ μ by omega]
    · have hd := sub_smul_dslope h 0 w
      rw [sub_zero, smul_eq_mul] at hd
      rw [h_integrable_hyp_106 w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
      linear_combination (-(w ^ μ)) * hd

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_352 {U : ℂ⟦X⟧} (hU : constantCoeff U = 0) (Q : Polynomial ℂ) :
    constantCoeff (Polynomial.aeval U Q) = Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, hU, Polynomial.coeff_monomial,
      PowerSeries.algebraMap_eq, constantCoeff_C]
    rcases k with _ | k <;> simp

private theorem combinatorics_graph_eq_zero_of_poly_coeff_lem {U : ℂ⟦X⟧} (hU : U ≠ 0) (h_le_hyp_6554 : constantCoeff U = 0)
    {D : Polynomial ℂ} {μ : ℕ} (hD : ∀ n, μ ≤ n → D.coeff n = 0)
    (hdvd : U ^ μ ∣ Polynomial.aeval U D) : D = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  set k := D.natTrailingDegree
  have hk : D.coeff k ≠ 0 := by
    rw [← Polynomial.trailingCoeff]
    exact mt Polynomial.trailingCoeff_eq_zero.mp coeff_ne_zero_of_val_lem
  have h_step_hyp_3918 : k < μ := by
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
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_352 h_le_hyp_6554, map_mul, map_pow, h_le_hyp_6554, zero_pow (by omega), zero_mul] at this
  exact h0 this

theorem combinatorics_graph_eq_lem_680 : IsPolyEventuallyPred := by
  intro j₀ F G ψ φ hF hG hψ h_ne_zero_hyp_1506 h_nonempty_hyp_28 h_step_hyp_38974 hφ
  set u : ℂ → ℂ := fun t ↦ G t - j₀ with h_step_hyp_27284
  have hu : AnalyticAt ℂ u 0 := hG.sub analyticAt_const
  have hU : coeffDef_24 u = coeffDef_24 G - C j₀ := by
    rw [h_step_hyp_27284, polynomial_rings_eq_lem_6098 hG analyticAt_const, coeff_eq_lem_452]
  have h_le_hyp_6554 : constantCoeff (coeffDef_24 u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_720]
    simp [h_step_hyp_27284, h_ne_zero_hyp_1506]
  have hUne : coeffDef_24 u ≠ 0 := by
    intro h
    have hz := polynomial_rings_eq_lem_6530 hu h
    obtain ⟨t, ht, ht'⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and h_nonempty_hyp_28).exists
    exact ht' (sub_eq_zero.mp ht)
  have hu0 : u 0 = 0 := by simp [h_step_hyp_27284, h_ne_zero_hyp_1506]
  have key : ∀ μ, trunc μ (coeffDef_24 ψ) = trunc μ φ := by
    intro μ
    obtain ⟨P, h, hP, hh, h_integrable_hyp_106⟩ := poly_coeff_exists_lem_20 hψ μ
    have h_log_height_hyp_38 : AnalyticAt ℂ (fun t ↦ h (u t)) 0 := by
      rw [← hu0] at hh
      exact hh.comp hu
    have h_val_hyp_196 := poly_eq_lem_8 hu P
    have h_mem_hyp_3228 := poly_eq_lem_8 (u := fun s ↦ s) analyticAt_id P
    have h_eq_hyp_3300 := poly_eq_lem_8 (u := fun s ↦ s) analyticAt_id
      (Polynomial.X ^ μ)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
      coeff_eq_lem_382] at h_eq_hyp_3300
    rw [coeff_eq_lem_382] at h_mem_hyp_3228
    have h_step_hyp_37632 : AnalyticAt ℂ (fun t ↦ u t ^ μ) 0 := hu.pow μ
    have h_step_hyp_56414 : trunc μ (coeffDef_24 ψ) = P := by
      have hs : coeffDef_24 ψ = Polynomial.aeval (X : ℂ⟦X⟧) P + X ^ μ * coeffDef_24 h := by
        have h_eq_hyp_9734 : ψ = fun w ↦ P.eval w + w ^ μ * h w := funext h_integrable_hyp_106
        rw [h_eq_hyp_9734, core_arithmetic_eq_lem_4804 (f := fun w ↦ P.eval w) (g := fun w ↦ w ^ μ * h w) h_mem_hyp_3228.1
          (h_eq_hyp_3300.1.mul hh), coeff_abs_ne_zero_lem_2 (f := fun w ↦ w ^ μ) h_eq_hyp_3300.1 hh, h_mem_hyp_3228.2,
          h_eq_hyp_3300.2]
      ext n
      rw [coeff_trunc, hs]
      split_ifs with hn
      · rw [map_add, poly_coeff_eq_lem_20, coeff_X_pow_mul']
        simp [show ¬ μ ≤ n by omega]
      · exact (hP n (by omega)).symm
    have hcomp : coeffDef_24 F - C j₀ - Polynomial.aeval (coeffDef_24 u) P =
        coeffDef_24 u ^ μ * coeffDef_24 (fun t ↦ h (u t)) := by
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : F =ᶠ[𝓝 0] fun t ↦ j₀ + (P.eval (u t) + u t ^ μ * h (u t)) := by
        filter_upwards [h_step_hyp_38974] with t ht
        rw [ht, h_integrable_hyp_106]
      have h_eq_hyp_6708 := poly_eq_lem_8 hu (Polynomial.X ^ μ)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at h_eq_hyp_6708
      rw [combinatorics_graph_eq_lem_5036 matrix_linear_eq_of_mvpoly_poly_lem_12,
        core_arithmetic_eq_lem_4804 (f := fun _ ↦ j₀) (g := fun t ↦ P.eval (u t) + u t ^ μ * h (u t))
          analyticAt_const (h_val_hyp_196.1.add (h_step_hyp_37632.mul h_log_height_hyp_38)),
        core_arithmetic_eq_lem_4804 (f := fun t ↦ P.eval (u t)) (g := fun t ↦ u t ^ μ * h (u t)) h_val_hyp_196.1
          (h_step_hyp_37632.mul h_log_height_hyp_38),
        coeff_abs_ne_zero_lem_2 (f := fun t ↦ u t ^ μ) h_step_hyp_37632 h_log_height_hyp_38, coeff_eq_lem_452,
        h_val_hyp_196.2, h_eq_hyp_6708.2]
      ring
    obtain ⟨g, hg⟩ := hφ μ
    rw [← hU] at hg
    have hD : coeffDef_24 u ^ μ ∣
        Polynomial.aeval (coeffDef_24 u) (trunc μ (coeffDef_24 ψ) - trunc μ φ) := by
      refine ⟨g - coeffDef_24 (fun t ↦ h (u t)), ?_⟩
      rw [h_step_hyp_56414, map_sub, mul_sub, ← hg, ← hcomp]
      ring
    have hz := combinatorics_graph_eq_zero_of_poly_coeff_lem hUne h_le_hyp_6554 (D := trunc μ (coeffDef_24 ψ) - trunc μ φ)
      (μ := μ) (fun n hn ↦ by
        rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc]
        simp [show ¬ n < μ by omega]) hD
    exact sub_eq_zero.mp hz
  ext n
  have hn := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) (key (n + 1))
  simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at hn
  exact hn.symm

end Corollaries
