module
public import Proofs.TorusFourier.AbelianHeightsNs338MultiTorusFourier

public section

namespace Arithmetic2.TorusFourierNs28.AbelianHeightsNs338

open UnitAddTorus MeasureTheory Arithmetic2.TorusFourierNs28
open scoped ComplexConjugate

namespace TorusFourierNs8

private noncomputable def torusDef_4 (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

private theorem torus_eq_lem_4 (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))) = torusDef_4 d := by
  rw [volume_pi, torusDef_4]
  congr 1
  funext _
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private theorem fourier_integral_eq_zero_lem (d : ℕ) (m : Fin d → ℤ) :
    ∫ t, mFourier m t ∂torusDef_4 d = if m = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) 0 m
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  have e : (if m = 0 then (1 : ℂ) else 0) = if 0 = m then 1 else 0 := by simp [eq_comm]
  rw [e, ← h]
  rfl

private theorem fourier_norm_mem_of_torus_lem {d : ℕ} (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ((‖∑ x ∈ s, a x * mFourier x t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
        a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * mFourier (x₁ + x₂ + -x₃ + -x₄) t := by
  set f := ∑ x ∈ s, a x * mFourier x t
  have hc : conj f = ∑ x ∈ s, conj (a x) * mFourier (-x) t := by
    simp only [f, map_sum, map_mul, mFourier_neg]
  have h4 : ((‖f‖ ^ 4 : ℝ) : ℂ) = conj f * conj f * f * f := by
    have := Complex.mul_conj' f
    push_cast
    linear_combination (-(f * conj f + (‖f‖ : ℂ) ^ 2)) * this
  rw [h4, hc]
  simp only [f, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
    Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
  rw [mFourier_add, mFourier_add, mFourier_add]
  ring

private theorem fourier_integrable_eq_lem (d : ℕ) (c : ℂ) (k : Fin d → ℤ) :
    Integrable (fun t => c * mFourier k t) (torusDef_4 d) := by
  have : IsProbabilityMeasure (torusDef_4 d) := by rw [torusDef_4]; infer_instance
  exact ((mFourier k).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul c

private theorem fourier_norm_sum_eq_zero_lem (d : ℕ) (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ((∫ t, ‖∑ x ∈ s, a x * mFourier x t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
        a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * if x₁ + x₂ + -x₃ + -x₄ = 0 then 1 else 0 := by
  have hi := fourier_integrable_eq_lem d
  refine integral_ofReal.symm.trans ?_
  rw [torus_eq_lem_4]
  refine (integral_congr_ae (g := fun t => ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
      a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * mFourier (x₁ + x₂ + -x₃ + -x₄) t)
    (Filter.Eventually.of_forall fun t => fourier_norm_mem_of_torus_lem s a t)).trans ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [integral_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  rw [integral_const_mul, fourier_integral_eq_zero_lem]

private theorem coeff_norm_le_of_poly_lem {d : ℕ} (a : (Fin d → ℤ) → ℂ) (x₁ x₂ x₃ x₄ : Fin d → ℤ)
    {_ : Decidable (x₁ + x₂ = x₃ + x₄)} :
    ‖a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * if x₁ + x₂ + -x₃ + -x₄ = 0 then (1 : ℂ) else 0‖ ≤
      if x₁ + x₂ = x₃ + x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0 := by
  have e : x₁ + x₂ + -x₃ + -x₄ = 0 ↔ x₁ + x₂ = x₃ + x₄ := by
    rw [show x₁ + x₂ + -x₃ + -x₄ = x₁ + x₂ - (x₃ + x₄) by abel, sub_eq_zero]
  by_cases h : x₁ + x₂ = x₃ + x₄
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (e.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt e.mp h)), ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero, norm_zero]

end TorusFourierNs8

open TorusFourierNs8 in
theorem norm_integral_le_lem : TorusFourierNs8 := by
  intro d n a
  have h0 : 0 ≤ ∫ t, ‖multiTorusFourierSum d n a t‖ ^ 4 := integral_nonneg fun _ => by positivity
  calc ∫ t, ‖multiTorusFourierSum d n a t‖ ^ 4 = ‖((∫ t, ‖multiTorusFourierSum d n a t‖ ^ 4 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h0]
    _ ≤ derivIntegralDef d n a := by
        simp only [multiTorusFourierSum]
        rw [fourier_norm_sum_eq_zero_lem, derivIntegralDef, coreArithmeticDef_2580]
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₁ _ => (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun x₂ _ => (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₃ _ =>
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₄ _ => coeff_norm_le_of_poly_lem a x₁ x₂ x₃ x₄

end Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
