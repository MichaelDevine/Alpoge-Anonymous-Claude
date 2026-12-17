import Proofs.Polynomial.PolyLaurentRingHom

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : AuxNs1909 k d}

private theorem eventually_of_poly_complex_lem {F : ℂ[X][X]} (hF : F.Monic) (h0 : F.natDegree ≠ 0) (hi : Irreducible F) :
    ∀ᶠ T in cofinite, (F.map (evalRingHom T)).Separable := by
  let ι := algebraMap ℂ[X] (FractionRing ℂ[X])
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (F.map ι).Separable := (hF.irreducible_iff_irreducible_map_fraction_map.1 hi).separable
  have hr : F.resultant F.derivative ≠ 0 := fun h => resultant_ne_zero _ _ hs (by
    rw [derivative_map, natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι, resultant_map_map, h,
      map_zero])
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative le_rfl le_rfl (Or.inl h0)
  refine (finite_setOfPred_isRoot hr).subset fun T hT => by_contra fun aux_sym_8036 => hT ?_
  have h := congrArg (Polynomial.map (evalRingHom T)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h
  refine ⟨C (evalRingHom T (F.resultant F.derivative))⁻¹ * p.map (evalRingHom T),
    C (evalRingHom T (F.resultant F.derivative))⁻¹ * q.map (evalRingHom T), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (p.map _), mul_comm (q.map _), h, ← C_mul, coe_evalRingHom,
    inv_mul_cancel₀ aux_sym_8036, C_1]

theorem eventually_lem_22 (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) (hu : aux_decl_124 u.1 φ f = 0) :
    ∀ᶠ T in cofinite, (u.F T).Separable := by
  have aux_sym_5181 : RingHom.ker (subst φ f) = Ideal.span {polyComplexSumDef_6 u} := Ideal.ext fun P => by
    rw [RingHom.mem_ker, iff_of_poly_complex_lem_2 hk hφ hf hu, Ideal.mem_span_singleton]
  have hp : Prime (polyComplexSumDef_6 u) :=
    (Ideal.span_singleton_prime (poly_lem_16 hk u).ne_zero).1 (aux_sym_5181 ▸ RingHom.ker_isPrime _)
  simpa only [eq_of_complex_lem_580] using eventually_of_poly_complex_lem (poly_lem_16 hk u)
    ((poly_eq_lem_121 hk u).trans_ne hk.ne') hp.irreducible

end aux_sym_5167.aux_sym_7962.AuxNs5282
