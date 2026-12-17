module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace AuxNs3019

open PowerSeries

variable {R : Type*} [CommRing R]

theorem power_series_eval_of_poly_lem (P : Polynomial R) (t₀ : R) (n : ℕ) :
    t₀ ^ n ∣ P.eval t₀ - (trunc n (P : R⟦X⟧)).eval t₀ := by
  have h : (Polynomial.X : Polynomial R) ^ n ∣ P - trunc n (P : R⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_trunc, hd]
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q.eval t₀, ?_⟩
  rw [← Polynomial.eval_sub, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

noncomputable def idealDef_59 (t₀ : R) (n : ℕ) : R⟦X⟧ →+* R ⧸ Ideal.span {t₀ ^ n} where
  toFun φ := Ideal.Quotient.mk _ ((trunc n φ).eval t₀)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton, ← dvd_neg, neg_sub]
    simpa using power_series_eval_of_poly_lem (1 : Polynomial R) t₀ n
  map_mul' φ ψ := by
    rw [← map_mul, ← Polynomial.eval_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ← dvd_neg, neg_sub]
    exact power_series_eval_of_poly_lem _ t₀ n
  map_zero' := by simp
  map_add' φ ψ := by simp [map_add]

theorem ideal_eval_eq_of_power_series_lem (t₀ : R) (n : ℕ) (φ : R⟦X⟧) :
    idealDef_59 t₀ n φ = Ideal.Quotient.mk _ ((trunc n φ).eval t₀) :=
  rfl

theorem power_series_ideal_eq_of_poly_lem (t₀ : R) (n : ℕ) (P : Polynomial R) :
    idealDef_59 t₀ n (P : R⟦X⟧) = Ideal.Quotient.mk _ (P.eval t₀) := by
  rw [ideal_eval_eq_of_power_series_lem, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact power_series_eval_of_poly_lem P t₀ n

theorem ideal_eq_lem_49 (t₀ : R) (n : ℕ) (r : R) :
    idealDef_59 t₀ n (C r) = Ideal.Quotient.mk _ r := by
  simpa using power_series_ideal_eq_of_poly_lem t₀ n (Polynomial.C r)

theorem ideal_eq_lem_25 (t₀ : R) (n : ℕ) : idealDef_59 t₀ n X = Ideal.Quotient.mk _ t₀ := by
  simpa using power_series_ideal_eq_of_poly_lem t₀ n Polynomial.X

theorem of_ideal_lem_88 {t₀ x y : R} {n : ℕ}
    (h : Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) x = Ideal.Quotient.mk _ y) : t₀ ^ n ∣ x - y := by
  rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h

theorem ideal_eq_lem_22 {t₀ x y : R} {n : ℕ} (h : t₀ ^ n ∣ x - y) :
    Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) x = Ideal.Quotient.mk _ y := by
  rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton]

end AuxNs3019
