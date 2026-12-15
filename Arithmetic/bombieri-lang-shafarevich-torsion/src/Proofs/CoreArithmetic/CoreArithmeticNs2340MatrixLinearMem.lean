import Proofs.PolynomialRings.SmoothHypersurfacesDefsConvexMeasureNs88
set_option autoImplicit false

noncomputable section

open SmoothHypersurfaces

namespace ProjectiveVarieties.CoreArithmeticNs2340
variable (k : Type) {L : Type} [Field k] [Field L] [CharZero L] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k L]

theorem up (artin_galois_eq_lem_276 : PolynomialRingsStruct350) (D : Derivation ℚ L L) : ∃ D' : Derivation k L L, ∀ x, D' x = D x := by
  have z : ∀ c : k, D (algebraMap k L c) = 0 := fun c =>
    ((artin_galois_eq_lem_276 ℚ L).1 ∅ _).1 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap.tower_top _) D fun _ h => h.elim
  exact ⟨Derivation.mk' ⟨⟨D, D.map_add⟩, fun c x => by
    show D (c • x) = c • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, z, smul_zero, add_zero, smul_eq_mul]⟩ D.leibniz, fun _ => rfl⟩

theorem matrix_linear_mem_lem_1994 {O : ValuationSubring L} (h : Over ℚ O) : Over k O := fun c => by
  obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := L)).1
    (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap (A := L)).isIntegral.map_of_comp_eq
      ((algebraMap ℚ L).codRestrict O h) (RingHom.id L) (RingHom.ext fun _ => rfl))
  exact (show (y : L) = algebraMap k L c from e) ▸ y.2

theorem propIndicator {ι : Type} {τ : ι → L} (h : AlgebraicIndependent ℚ τ) : AlgebraicIndependent k τ := h.extendScalars k

omit [Algebra.IsAlgebraic ℚ k] in
theorem ideal_prime_eq_zero_lem (D : Derivation k L L) : ∃ D' : Derivation ℚ L L, ∀ x, D' x = D x := ⟨D.restrictScalars ℚ, fun _ => rfl⟩

theorem IsCoreArithmeticEqPred10 (L : Type) [Field L] [CharZero L] [IsAlgClosed L] : Nonempty (Algebra (AlgebraicClosure ℚ) L) :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] L).toRingHom.toAlgebra⟩

example (artin_galois_eq_lem_276 : PolynomialRingsStruct350) [Algebra (AlgebraicClosure ℚ) L] (D : Derivation ℚ L L) :
    ∃ D' : Derivation (AlgebraicClosure ℚ) L L, ∀ x, D' x = D x := up _ artin_galois_eq_lem_276 D

end ProjectiveVarieties.CoreArithmeticNs2340
