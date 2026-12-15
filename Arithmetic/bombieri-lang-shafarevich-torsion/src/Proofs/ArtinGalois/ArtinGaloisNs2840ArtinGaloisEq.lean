import Proofs.ArtinGalois.ArtinGaloisNs2840ArtinGaloisEqPart2
import Proofs.ArtinGalois.ArtinGaloisNs2840MvpolyPolySubmodule
import Proofs.ArtinGalois.ArtinGaloisNs2840SubmoduleMatrixMatrix
import Proofs.ArtinGalois.ArtinGaloisNs2840Conj
import Proofs.ArtinGalois.ArtinGaloisNs2840CoreArithmeticEq
import Proofs.ArtinGalois.ArtinGaloisNs2840MatrixLinearExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ArtinGaloisNs2890.ArtinGaloisNs2840
open MvPolynomial hiding funext
open IntermediateField Matrix ArtinGaloisNs3042
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
theorem artin_galois_eq_zero_lem_700 : IsPolyDiffExistsPred := fun k ι _ _ _ _ _ k₀ d e l F G hc hF convexMeasureDef_642 hG ⟨g, G', matrixLinearDef_936, h1, h2, h3⟩ => by
  refine hF.finrank_exists_of_card_abs_lem hc matrixLinearDef_936 fun c ⟨a, b, lt, p⟩ i => hc.convex_measure_mem_lem_12 fun D hD => ?_
  have z : ∀ j, diff_deriv_eq_lem D (G' j) = 0 := fun j => MvPolynomial.ext _ _ fun α => (mvpoly_poly_coeff_eq_lem_94 D _ α).trans (hD _ (h2 j α))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero convexMeasureDef_642.ne'
  have q : Function.IsPeriodicPt (MatrixLinearNs98 F) n ((MatrixLinearNs98 F)^[b] (g *ᵥ c)) := (Function.iterate_add_apply _ _ _ _).symm.trans p
  exact h1.mvpoly_poly_matrix_exists_lem_18 D z c ((CoreArithmeticNs228.conj matrixLinearDef_936 h3 c).1 ⟨n + b, b, lt, by
    rw [hG, ← Function.iterate_mul, ← Function.iterate_mul, mul_add, Function.iterate_add_apply, add_one_mul l b,
      Function.iterate_add_apply]
    exact (q.apply_iterate _).const_mul _⟩) i

section
variable {τ Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω} {v : τ → Ω}
theorem Lift.finrank_exists_of_card_abs_lem [Nontrivial ι] (l : Lift F x φ) (h : ArtinGaloisNs82 d F) (hc : ArtinGaloisNs1262 k₀)
    (core_arithmetic_eq_lem_15176 : ∀ r ∈ linear_recurrence_le_lem x, IsAlgebraic (adjoin k (Set.range v)) r) (H : ∀ D, ArtinGaloisNs2824 k₀ D → ∃ E : MatrixLinearRingNs4 Ω,
      (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ((∀ c, (val_lt_lem_128 (RingEquiv.ofBijective φ (l.convex_measure_eq_of_bij_lem h)) E - E)
        (algebraMap k Ω c) = 0) → ∀ i, (val_lt_lem_128 (RingEquiv.ofBijective φ (l.convex_measure_eq_of_bij_lem h)) E - E) (v i) = 0)) : IsPolynomialRingsExistsPred112 k₀ d F := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine h.desc' hc fun D hD => ?_
  obtain ⟨E, e1, e2⟩ := H D hD
  have matrix_linear_eq_lem_9940 : ∀ c, (val_lt_lem_128 (RingEquiv.ofBijective φ (l.convex_measure_eq_of_bij_lem h)) E - E) (algebraMap k Ω c) = 0 := fun c => (artin_galois_iff_lem_398 _ _ _ _).2 (by
    rw [zero_add]
    show E (φ (algebraMap k Ω c)) = φ (E (algebraMap k Ω c))
    rw [φ.commutes, e1, φ.commutes])
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := l.IsSubmoduleMatrixMatrixIffPred h D E e1 fun r hr => by
    have := (artin_galois_iff_lem_398 _ _ _ _).1 (matrix_linear_eq_zero_of_det_lem _ matrix_linear_eq_lem_9940 (Set.forall_mem_range.2 (e2 matrix_linear_eq_lem_9940)) (core_arithmetic_eq_lem_15176 r hr))
    rw [zero_add] at this
    exact this
  obtain ⟨η, h1, h2⟩ := h.witt_subspace_eq_of_mvpoly_poly_lem _ (fun i => mvpoly_poly_supp_eq_zero_lem_34 D (h.hom i)) u u1 core_arithmetic_eq_lem_20322
  exact h.matrix_eq_of_mvpoly_poly_lem_14 D η h1 h2
end

theorem artin_galois_eq_lem_540 : IsMvpolyPolyMemPred14 := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l core_arithmetic_eq_lem_15176 hp => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine l.finrank_exists_of_card_abs_lem h hc core_arithmetic_eq_lem_15176 fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun _ i => (artin_galois_iff_lem_398 _ _ _ _).2 ?_⟩
  rw [show E (v i) = 0 from e.2 (.inl i), add_zero, map_zero]
  exact e.2 (.inr i)

theorem artin_galois_eq_lem_3230 : IsPolynomialRingsEqPred1598 := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l core_arithmetic_eq_lem_15176 hp hk ht ⟨s, s0, hs⟩ => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_cases c : ∀ ξ : MatrixLinearRingNs4 Ω, (∀ c, ξ (algebraMap k Ω c) = 0) → (∀ i, ∃ c : k, ξ (v i) = c • v i) → ∀ i, ξ (v i) = 0
  · refine .inl (l.finrank_exists_of_card_abs_lem h hc core_arithmetic_eq_lem_15176 fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun z => c _ z fun i => ?_⟩)
    obtain ⟨j, a, ha⟩ := hk i
    refine ⟨D a / a, (artin_galois_iff_lem_398 _ _ _ _).2 ?_⟩
    have a0 : D a / a * a = D a := div_mul_cancel_of_imp fun z => by rw [z, map_zero]
    rw [e.2 i, add_zero]
    show E (φ (v i)) = φ ((D a / a) • v i)
    have m : φ ((D a / a) • v i) = (D a / a) • φ (v i) := φ.toLinearMap.map_smul _ _
    rw [m, ha, smul_smul, a0, Algebra.smul_def, Algebra.smul_def, E.leibniz, e.2, e.1, smul_zero, zero_add,
      smul_eq_mul, mul_comm]
  push Not at c
  obtain ⟨ξ, x1, core_arithmetic_le_lem_5742, i₀, core_arithmetic_le_lem_5916⟩ := c
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := artin_galois_exists_of_prod_lem_2 ht s s0 hs ξ x1 core_arithmetic_le_lem_5742 i₀ core_arithmetic_le_lem_5916
  exact .inr ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84 (RingEquiv.ofBijective φ (l.convex_measure_eq_of_bij_lem h)) (.refl k) φ.commutes hk, wittMvpolyPolyDef_84⟩

end
end ArtinGaloisNs2890.ArtinGaloisNs2840
