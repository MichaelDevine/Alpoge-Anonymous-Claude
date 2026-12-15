module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace Corollaries

open PowerSeries

variable {R : Type*} [CommRing R]

theorem core_arithmetic_dvd_of_poly_lem (P : Polynomial R) (t₀ : R) (n : ℕ) :
    t₀ ^ n ∣ P.eval t₀ - (trunc n (P : R⟦X⟧)).eval t₀ := by
  have h : (Polynomial.X : Polynomial R) ^ n ∣ P - trunc n (P : R⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_trunc, hd]
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q.eval t₀, ?_⟩
  rw [← Polynomial.eval_sub, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

noncomputable def wittDef_48 (t₀ : R) (n : ℕ) : R⟦X⟧ →+* R ⧸ Ideal.span {t₀ ^ n} where
  toFun φ := Ideal.Quotient.mk _ ((trunc n φ).eval t₀)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton, ← dvd_neg, neg_sub]
    simpa using core_arithmetic_dvd_of_poly_lem (1 : Polynomial R) t₀ n
  map_mul' φ ψ := by
    rw [← map_mul, ← Polynomial.eval_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ← dvd_neg, neg_sub]
    exact core_arithmetic_dvd_of_poly_lem _ t₀ n
  map_zero' := by simp
  map_add' φ ψ := by simp [map_add]

theorem ideal_eq_lem_324 (t₀ : R) (n : ℕ) (φ : R⟦X⟧) :
    wittDef_48 t₀ n φ = Ideal.Quotient.mk _ ((trunc n φ).eval t₀) :=
  rfl

theorem ideal_eq_of_poly_lem_2 (t₀ : R) (n : ℕ) (P : Polynomial R) :
    wittDef_48 t₀ n (P : R⟦X⟧) = Ideal.Quotient.mk _ (P.eval t₀) := by
  rw [ideal_eq_lem_324, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact core_arithmetic_dvd_of_poly_lem P t₀ n

theorem ideal_eq_lem_340 (t₀ : R) (n : ℕ) (r : R) :
    wittDef_48 t₀ n (C r) = Ideal.Quotient.mk _ r := by
  simpa using ideal_eq_of_poly_lem_2 t₀ n (Polynomial.C r)

theorem poly_ideal_dvd_lem (t₀ : R) (n : ℕ) : wittDef_48 t₀ n X = Ideal.Quotient.mk _ t₀ := by
  simpa using ideal_eq_of_poly_lem_2 t₀ n Polynomial.X

theorem core_arithmetic_dvd_of_ideal_lem_2 {t₀ x y : R} {n : ℕ}
    (h : Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) x = Ideal.Quotient.mk _ y) : t₀ ^ n ∣ x - y := by
  rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h

theorem ideal_eq_lem_168 {t₀ x y : R} {n : ℕ} (h : t₀ ^ n ∣ x - y) :
    Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) x = Ideal.Quotient.mk _ y := by
  rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton]

end Corollaries
