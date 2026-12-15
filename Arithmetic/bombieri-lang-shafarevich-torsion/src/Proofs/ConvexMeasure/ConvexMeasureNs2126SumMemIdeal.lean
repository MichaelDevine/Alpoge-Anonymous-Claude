import Mathlib
set_option autoImplicit false

noncomputable section
namespace SmoothHypersurfaces.CoreArithmeticNs3214.ConvexMeasureNs2126
open MeasureTheory Set Real

def sum_mem_of_ideal_lem_10 : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun r => .ofReal (exp (-r))
def convexMeasureDef_704 : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))
instance : SFinite sum_mem_of_ideal_lem_10 := by unfold sum_mem_of_ideal_lem_10; infer_instance
instance : IsFiniteMeasure convexMeasureDef_704 := Measure.smul_finite _ (by simp [pi_pos])

theorem integrable_eq_lem_124 (k : ℕ) : Integrable (fun r => √r ^ k) sum_mem_of_ideal_lem_10 := by
  rw [sum_mem_of_ideal_lem_10, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (GammaIntegral_convergent (s := k / 2 + 1) (by positivity)).congr_fun (fun r hr => ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (mem_Ioi.1 hr).le]
  congr 2
  ring

theorem integral_eq_lem_350 (a : ℕ) : ∫ r, √r ^ (a + a) ∂sum_mem_of_ideal_lem_10 = a.factorial := by
  rw [sum_mem_of_ideal_lem_10, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), ← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, add_sub_cancel_right, rpow_natCast, pow_add, ← mul_pow, mul_self_sqrt (mem_Ioi.1 hr).le]

theorem convex_measure_exists_of_integral_lem (m : ℤ) : ∫ θ : ℝ, Complex.exp (m * Complex.I * θ) ∂convexMeasureDef_704 = if m = 0 then 1 else 0 := by
  rw [convexMeasureDef_704, integral_smul_measure, ← intervalIntegral.integral_of_le two_pi_pos.le]
  split_ifs with h
  · simp [h, pi_pos.le]
    field_simp
  · rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.2 h) Complex.I_ne_zero), show (m * Complex.I * (2 * π : ℝ) : ℂ) = m * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem mvpoly_poly_eq_lem : ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧ ∀ a b : ℕ, Integrable (fun z => z ^ a * starRingEnd ℂ z ^ b) ν ∧
    ∫ z, z ^ a * starRingEnd ℂ z ^ b ∂ν = if a = b then (a.factorial : ℂ) else 0 := by
  let φ : ℝ × ℝ → ℂ := fun q => √q.1 * Complex.exp (Complex.I * q.2)
  have c : Continuous φ := by fun_prop
  have e : ∀ (a b : ℕ) q, φ q ^ a * starRingEnd ℂ (φ q) ^ b = ((√q.1 ^ (a + b) : ℝ) : ℂ) * Complex.exp ((a - b : ℤ) * Complex.I * q.2) := fun a b q => by
    simp only [φ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_pow, ← Complex.exp_nat_mul]
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← pow_add]
    push_cast
    congr 2
    ring
  have m : ∀ a b : ℕ, AEStronglyMeasurable (fun z : ℂ => z ^ a * starRingEnd ℂ z ^ b) ((sum_mem_of_ideal_lem_10.prod convexMeasureDef_704).map φ) := fun a b =>
    ((continuous_pow a).mul (Complex.continuous_conj.pow b)).aestronglyMeasurable
  have i : ∀ a b : ℕ, Integrable (fun z => z ^ a * starRingEnd ℂ z ^ b) ((sum_mem_of_ideal_lem_10.prod convexMeasureDef_704).map φ) := fun a b => by
    rw [integrable_map_measure (m a b) c.aemeasurable]
    refine ((integrable_eq_lem_124 (a + b)).ofReal.mul_prod (g := fun θ : ℝ => Complex.exp ((a - b : ℤ) * Complex.I * θ)) (.of_bound (by fun_prop) 1 (.of_forall fun θ => ?_))).congr
      (.of_forall fun q => (e a b q).symm)
    simp [Complex.norm_exp]
  refine ⟨_, (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℂ))).1 (by simpa using i 0 0), fun a b => ⟨i a b, ?_⟩⟩
  rw [integral_map c.aemeasurable (m a b)]
  simp only [e]
  rw [integral_prod_mul (fun r : ℝ => ((√r ^ (a + b) : ℝ) : ℂ)) fun θ : ℝ => Complex.exp ((a - b : ℤ) * Complex.I * θ), convex_measure_exists_of_integral_lem, integral_complex_ofReal]
  by_cases h : a = b
  · simp [h, integral_eq_lem_350]
  · simp [h, sub_eq_zero]

theorem all (n : ℕ) : ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ, Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0 := by
  obtain ⟨ν, _, h⟩ := mvpoly_poly_eq_lem
  refine ⟨Measure.pi fun _ => ν, fun α β => ⟨Integrable.fintype_prod (f := fun i z => z ^ α i * starRingEnd ℂ z ^ β i) fun i => (h _ _).1, ?_⟩⟩
  rw [integral_fintype_prod_eq_prod (f := fun i z => z ^ α i * starRingEnd ℂ z ^ β i)]
  simp only [(h _ _).2, Finset.prod_ite_zero, Finset.mem_univ, forall_const, funext_iff]
end SmoothHypersurfaces.CoreArithmeticNs3214.ConvexMeasureNs2126
