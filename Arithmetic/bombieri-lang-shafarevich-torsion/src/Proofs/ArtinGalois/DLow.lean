import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsEqPart24
import Proofs.ArtinGalois.SmoothHypersurfacesPolynomialRingsEq
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial SmoothHypersurfaces
theorem ArtinGaloisNs94.low {p : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] (j : K →+* L) (τ : Fin p → K) {z : L} (h : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (j ∘ τ))) z) :
    ∃ Q : Polynomial (MvPolynomial (Fin p) ℚ), aeval τ Q.leadingCoeff ≠ 0 ∧ Q.eval₂ (j.comp (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom) z = 0 := by
  obtain ⟨q, q0, hq⟩ := IntermediateField.isAlgebraic_adjoin_iff.1 h
  have e := Algebra.adjoin_range_eq_range_aeval ℚ (j ∘ τ)
  have c : ∀ P : MvPolynomial (Fin p) ℚ, j (aeval τ P) = aeval (j ∘ τ) P := fun P => comp_aeval_apply τ j.toRatAlgHom P
  let π : MvPolynomial (Fin p) ℚ →+* Algebra.adjoin ℚ (Set.range (j ∘ τ)) := (j.comp (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom).codRestrict _ fun P => e.ge ⟨P, (c P).symm⟩
  obtain ⟨Q, rfl, d⟩ := Polynomial.exists_degree_eq_of_mem_lifts ((Polynomial.mem_lifts q).2 (Polynomial.map_surjective π (fun a => (e.le a.2).imp fun P r => Subtype.ext ((c P).trans r)) q))
  refine ⟨Q, fun n => Polynomial.leadingCoeff_ne_zero.2 q0 ?_, (Polynomial.eval₂_map π (algebraMap _ L) z).symm.trans hq⟩
  rw [Polynomial.leadingCoeff, ← Polynomial.natDegree_eq_of_degree_eq d, Polynomial.coeff_map]
  exact Subtype.ext ((congrArg j n).trans (map_zero j))
attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518 in
theorem artin_galois_eq_lem_3850 : CoreArithmeticStruct316 → IsMvpolyPolyCoeffExistsPred36 := by
  intro o s n d p K _ _ x τ g u₀ w gen hw lo
  choose Q hQ using fun α => ArtinGaloisNs94.low _ τ (lo α)
  clear lo
  obtain ⟨u, u0, h⟩ := CoreArithmeticNs3954.polynomial_rings_eq_lem_4332 K (AlgebraicClosure K) (IsMatrixSumEqPred s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ IsMatrixSumEqPred s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun Ω _ _ _ v => ⟨(CoreArithmeticNs3954.fin (IsMatrixSumEqPred s n d) fun α => ((Q α.1).map (aeval v : MvPolynomial (Fin p) ℚ →ₐ[ℚ] Ω).toRingHom).roots).toFinset, fun y hy n0 core_arithmetic_eq_lem_15176 => ?_⟩⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, matrix_linear_ne_zero_lem_350, hP⟩ := h Ω y hy (left_ne_zero_of_mul n0)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at matrix_linear_ne_zero_lem_350
  obtain ⟨G, z, hz⟩ := PolynomialRingsNs2336.IsCoreArithmeticEqPred2 o.matrixSumMatrixDef_20 j (RingHom.id Ω) x y g A ψ matrix_linear_ne_zero_lem_350.2.1 matrix_linear_ne_zero_lem_350.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  rw [MvPolynomial.map_id] at hz
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨fun α => ?_, fun α a => by rw [(hz α).2.1, (hz α).2.2 a, map_zero]⟩⟩
  have k := PolynomialRingsNs1852.matrix_linear_prop_of_matrix_lem j (RingHom.id Ω) ψ hw (right_ne_zero_of_mul n0) matrix_linear_ne_zero_lem_350.1 hP (z α.1) (hQ α.1).1 (matrix_linear_ne_zero_lem_350.2.2.2 α.1 α.2) (by
    rw [(hz α.1).1]
    exact (hQ α.1).2)
  obtain rfl : v = fun a => RingHom.id Ω (aeval y (w a) / aeval y u₀) := funext core_arithmetic_eq_lem_15176
  rw [(hz α.1).2.1]
  exact CoreArithmeticNs3954.IsMvpolyPolyCoeffNeZeroPred k.1 k.2
end ProjectiveVarieties.D
