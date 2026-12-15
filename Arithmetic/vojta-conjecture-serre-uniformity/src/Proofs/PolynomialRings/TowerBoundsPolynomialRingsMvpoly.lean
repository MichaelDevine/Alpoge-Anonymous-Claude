module
public import Proofs.PolynomialRings.TowerBoundsPolynomialRingsEq
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.TowerBounds
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs896

theorem polynomial_rings_prop_of_mvpoly_poly_lem_24 {τ K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (t : τ → K) (θ : S)
    (H : MvPolynomial (Option τ) ℤ) :
    aeval t (map (aeval (R := ℤ) fun _ : Unit => θ).toRingHom
      (sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H))) =
      aeval (fun o : Option τ => o.elim (θ : K) t) H := by
  have h : (aeval t).toRingHom.comp ((map (aeval (R := ℤ) fun _ : Unit => θ).toRingHom).comp
      ((sumAlgEquiv ℤ τ Unit).toRingEquiv.toRingHom.comp (rename (Equiv.optionEquivSumPUnit τ)).toRingHom)) =
      (aeval fun o : Option τ => o.elim (θ : K) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sumAlgEquiv_C_inl]
    · intro o
      cases o <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact DFunLike.congr_fun h H

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1310 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (θ : S) (c : MvPolynomial Unit ℤ) :
    ((aeval fun _ : Unit => θ) c : K) = aeval (fun _ : Unit => (θ : K)) c := by
  have h : S.val.toRingHom.comp (aeval (R := ℤ) fun _ : Unit => θ).toRingHom = (aeval (R := ℤ) fun _ : Unit => (θ : K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h c

end PolynomialRingsNs896

open PolynomialRingsNs896 in
theorem polynomial_rings_eq_lem_1566 : PolynomialRingsNs896 := by
  intro g K τ _ _ t θ ht hθ hsize
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_2294⟩ := hsize
  have h_mem_hyp_2630 : θ ∈ Subalgebra.algebraicClosure ℚ K := (Subalgebra.mem_algebraicClosure ℚ K).2 hθ
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure ℚ K) t := ht.subalgebraAlgebraicClosure
  obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := combinatorics_graph_eq_lem_6106 (Option τ) (τ ⊕ Unit) g g H H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := combinatorics_graph_eq_lem_6106 τ Unit g g 0 0
  have hb2 := h_eq_hyp_9790 h_step_hyp_60686 (Equiv.optionEquivSumPUnit τ)
  have h_step_hyp_49376 : sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H) ≠ 0 := by
    intro h
    apply h_ne_zero_hyp_280
    have h1 : rename (Equiv.optionEquivSumPUnit τ) H = 0 :=
      (sumAlgEquiv ℤ τ Unit).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  obtain ⟨m, hm⟩ := ne_zero_iff.1 h_step_hyp_49376
  have hQ : map (aeval (R := ℤ) fun _ : Unit => (⟨θ, h_mem_hyp_2630⟩ : Subalgebra.algebraicClosure ℚ K)).toRingHom
      (sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H)) = 0 := by
    refine (injective_iff_map_eq_zero
      (aeval t : MvPolynomial τ (Subalgebra.algebraicClosure ℚ K) →ₐ[_] K)).1 hS _ ?_
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_24]
    exact h_mem_hyp_2294
  refine ⟨_, hm, hsum _ hb2 m, ?_⟩
  have h1 := congrArg (fun q : MvPolynomial τ (Subalgebra.algebraicClosure ℚ K) => q.coeff m) hQ
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  have h2 := congrArg Subtype.val h1
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_1310 _ ⟨θ, h_mem_hyp_2630⟩ _).symm.trans h2

end Arithmetic2.TowerBounds
