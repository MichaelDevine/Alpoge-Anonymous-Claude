module
public import Proofs.MatrixLinear.ExplicitInequalitiesSpecialise

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 {c ι B K : Type} [CommRing B] [CommRing K] [Algebra B K]
    (w : ι → B) (y : c → K) (P : MvPolynomial (c ⊕ ι) ℤ) :
    aeval y (specialise c w P) = aeval (Sum.elim y fun i => algebraMap B K (w i)) P := by
  have h : (aeval y : MvPolynomial c B →ₐ[B] K).toRingHom.comp (specialise c w) =
      (aeval (Sum.elim y fun i => algebraMap B K (w i))).toRingHom :=
    ringHom_ext (fun r => by simp [specialise]) fun v => by cases v <;> simp [specialise]
  exact RingHom.congr_fun h P

theorem ideal_eq_lem_246 : IsMatrixLinearEqPred72 := by
  intro h_step_hyp_50840 c ι κ B K _ _ _ N n w y f hgen hN hn hf hrel
  refine le_antisymm (fun F hF => ?_) ((Ideal.span_le).2 ?_)
  · obtain ⟨k, P, hP⟩ := h_step_hyp_50840 c ι B N w hgen F
    have hP0 : aeval (Sum.elim y fun i => algebraMap B K (w i)) P = 0 := by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1264, ← hP, map_mul, RingHom.mem_ker.1 hF, mul_zero]
    obtain ⟨e, he⟩ := hrel P hP0
    have hmem := Ideal.mem_map_of_mem (specialise c w) he
    rw [Ideal.map_span, ← Set.range_comp, map_nsmul, ← hP, nsmul_eq_mul, ← mul_assoc] at hmem
    refine (Ideal.unit_mul_mem_iff_mem _ ?_).1 hmem
    have hunit : IsUnit ((n : MvPolynomial c B) ^ e * (N : MvPolynomial c B) ^ k) := by
      rw [← map_natCast (C : B →+* MvPolynomial c B), ← map_natCast (C : B →+* MvPolynomial c B)]
      exact ((hn.map C).pow e).mul ((hN.map C).pow k)
    simpa using hunit
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, polynomial_rings_eq_of_mvpoly_poly_lem_1264, hf j]

end Arithmetic2.AbelianHeights.ExplicitInequalities
