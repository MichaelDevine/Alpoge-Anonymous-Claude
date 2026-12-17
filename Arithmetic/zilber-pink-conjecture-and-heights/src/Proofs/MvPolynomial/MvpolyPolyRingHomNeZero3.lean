import Proofs.IntermediateField.IntermediateFieldMvpolyPoly160
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_3199.aux_sym_7646
open Filter Topology MvPolynomial
variable {n : ℕ} {K : Subfield ℂ} {a : Fin n → ℂ}

theorem poly_eval_ne_zero_of_complex_lem_2 (hind : AlgebraicIndependent K a) {κ : Type} (x : κ → ℂ)
    (hmax : ∀ k, ¬ AlgebraicIndependent K fun o : Option (Fin n) => o.elim (x k) a) :
    ∀ k, ∃ P : Polynomial (aux_sym_2504 n K), P ≠ 0 ∧ P.eval₂ (aux_sym_18 hind) (x k) = 0 := by
  intro k
  have h1 : ¬ Transcendental (Algebra.adjoin K (Set.range a)) (x k) := fun ht =>
    hmax k (AlgebraicIndependent.option_iff.2 ⟨hind, ht⟩)
  obtain ⟨P, hP, hPe⟩ := not_not.1 h1
  let aux_sym_5027 : Algebra.adjoin K (Set.range a) →+* aux_sym_2504 n K :=
    (algebraMap (MvPolynomial (Fin n) K) (aux_sym_2504 n K)).comp hind.aevalEquiv.symm.toRingEquiv.toRingHom
  have h_step_1004 : Function.Injective aux_sym_5027 :=
    (IsFractionRing.injective (MvPolynomial (Fin n) K) (aux_sym_2504 n K)).comp hind.aevalEquiv.symm.injective
  have hcomp : (aux_sym_18 hind).comp aux_sym_5027 = (Algebra.adjoin K (Set.range a)).val.toRingHom := by
    refine RingHom.ext fun s => ?_
    show aux_sym_18 hind (algebraMap _ _ (hind.aevalEquiv.symm s)) = (s : ℂ)
    rw [alg_hom_aeval_eq_of_mvpoly_lem_12, ← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨P.map aux_sym_5027, (Polynomial.map_ne_zero_iff h_step_1004).2 hP, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  rw [Polynomial.aeval_def] at hPe
  exact hPe

end aux_sym_2832.aux_sym_3199.aux_sym_7646
