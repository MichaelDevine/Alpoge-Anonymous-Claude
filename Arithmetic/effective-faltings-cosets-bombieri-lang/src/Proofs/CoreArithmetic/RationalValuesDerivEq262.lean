module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial
namespace CoreArithmeticNs2496

namespace CoreArithmeticNs2974

theorem deriv_eq_lem_262 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (R : BinaryPolynomial) : φ (aevalAeval x y R) = aevalAeval (φ x) (φ y) R := by
  have h : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congrArg (fun f : BinaryPolynomial →ₐ[ℚ] B => f R) h

theorem core_arithmetic_eq_lem_2250 (R : BinaryPolynomial) (q : ℚ[X]) : R.eval q = aevalAeval X q R := by
  have h : ((aeval q : BinaryPolynomial →ₐ[ℚ[X]] ℚ[X]).restrictScalars ℚ) = aevalAeval X q :=
    (aevalAevalEquiv ℚ ℚ[X]).symm.injective (by simp)
  simpa [aeval_def] using congrArg (fun f : BinaryPolynomial →ₐ[ℚ] ℚ[X] => f R) h

theorem core_arithmetic_eq_of_inj_lem_2 (K : Type*) [Field K] [CharZero K] :
    Function.Injective fun n : ℕ => 1 / (n : K) := by
  intro m n h
  simpa using h

end CoreArithmeticNs2974

open CoreArithmeticNs2974 in
theorem core_arithmetic_eq_zero_lem_540 (R : BinaryPolynomial) (η : PowerSeries ℂ) (h : aevalAeval PowerSeries.X η R = 0) (p : ℂ[X])
    (hp : (p : PowerSeries ℂ) = η) (s : ℂ) : aevalAeval s (p.eval s) R = 0 := by
  let c : ℂ[X] →ₐ[ℚ] PowerSeries ℂ := (coeToPowerSeries.algHom ℂ).restrictScalars ℚ
  have hc : ∀ f : ℂ[X], c f = (f : PowerSeries ℂ) := fun f => by simp [c]
  have hF : aevalAeval (X : ℂ[X]) p R = 0 := by
    apply coe_injective ℂ
    rw [← hc, deriv_eq_lem_262, hc, hc, coe_X, hp, h]
    simp
  have := deriv_eq_lem_262 ((aeval s : ℂ[X] →ₐ[ℂ] ℂ).restrictScalars ℚ) X p R
  rw [hF] at this
  simpa [aeval_def] using this.symm

open CoreArithmeticNs2974 in
theorem abs_exists_lem_282 (R : BinaryPolynomial) (hq : ∀ q : ℚ[X], R.eval q ≠ 0) (p : ℂ[X])
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ s : ℂ, aevalAeval s (p.eval s) R = 0) :
    {n : ℕ | ∃ r : ℚ, p.eval (1 / (n : ℂ)) = r}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (p.natDegree + 1)
  choose! r hr using fun n (hn : n ∈ t) => ht hn
  let v : ℕ → ℚ := fun n => 1 / (n : ℚ)
  have core_arithmetic_eq_lem_15176 : Set.InjOn v t := (core_arithmetic_eq_of_inj_lem_2 ℚ).injOn
  set q : ℚ[X] := Lagrange.interpolate t v r
  have hqp : q.map (algebraMap ℚ ℂ) = p := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq t
      (v := fun n : ℕ => 1 / (n : ℂ)) (core_arithmetic_eq_of_inj_lem_2 ℂ).injOn ?_ ?_ ?_
    · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt r core_arithmetic_eq_lem_15176)
    · rw [hcard]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · intro n hn
      have h1 : (1 / (n : ℂ)) = algebraMap ℚ ℂ (v n) := by simp [v]
      rw [h1, eval_map, eval₂_at_apply, Lagrange.eval_interpolate_at_node r core_arithmetic_eq_lem_15176 hn, ← h1, hr n hn]
      simp
  apply hq q
  apply map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [Polynomial.map_zero]
  refine Polynomial.funext fun s => ?_
  rw [eval_zero, eval_map_algebraMap, core_arithmetic_eq_lem_2250]
  have := deriv_eq_lem_262 ((aeval s : ℚ[X] →ₐ[ℚ] ℂ)) X q R
  simp only [aeval_X] at this
  rw [this, ← eval_map_algebraMap, hqp, witt_subspace_prop_of_mvpoly_poly_lem_138]

end CoreArithmeticNs2496
end Arithmetic2.Deduction.RationalValues
