import Proofs.CoreArithmetic.LinearRecurrenceNs130Sum462

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : Plane k d}

private theorem separable_eventually_of_irred_nat_deg_lem {F : ℂ[X][X]} (hF : F.Monic) (h0 : F.natDegree ≠ 0) (hi : Irreducible F) :
    ∀ᶠ T in cofinite, (F.map (evalRingHom T)).Separable := by
  let ι := algebraMap ℂ[X] (FractionRing ℂ[X])
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (F.map ι).Separable := (hF.irreducible_iff_irreducible_map_fraction_map.1 hi).separable
  have hr : F.resultant F.derivative ≠ 0 := fun h => resultant_ne_zero _ _ hs (by
    rw [derivative_map, natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι, resultant_map_map, h,
      map_zero])
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative le_rfl le_rfl (Or.inl h0)
  refine (finite_setOfPred_isRoot hr).subset fun T hT => by_contra fun coeff_ne_zero_of_val_lem => hT ?_
  have h := congrArg (Polynomial.map (evalRingHom T)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h
  refine ⟨C (evalRingHom T (F.resultant F.derivative))⁻¹ * p.map (evalRingHom T),
    C (evalRingHom T (F.resultant F.derivative))⁻¹ * q.map (evalRingHom T), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (p.map _), mul_comm (q.map _), h, ← C_mul, coe_evalRingHom,
    inv_mul_cancel₀ coeff_ne_zero_of_val_lem, C_1]

theorem separable_eventually_lem (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) (hu : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) :
    ∀ᶠ T in cofinite, (u.F T).Separable := by
  have det_exists_lem_30 : RingHom.ker (subst φ f) = Ideal.span {sumDef_462 u} := Ideal.ext fun P => by
    rw [RingHom.mem_ker, core_arithmetic_iff_lem_428 hk hφ hf hu, Ideal.mem_span_singleton]
  have hp : Prime (sumDef_462 u) :=
    (Ideal.span_singleton_prime (nat_deg_lt_lem_4 hk u).ne_zero).1 (det_exists_lem_30 ▸ RingHom.ker_isPrime _)
  simpa only [poly_sum_eq_lem_2] using separable_eventually_of_irred_nat_deg_lem (nat_deg_lt_lem_4 hk u)
    ((deg_nat_deg_lt_lem_4 hk u).trans_ne hk.ne') hp.irreducible

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
