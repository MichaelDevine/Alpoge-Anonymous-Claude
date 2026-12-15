import Proofs.ArtinGalois.ProjectiveVarietiesMatrixLinearNs718
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.BinaryPolynomial.ProjectiveVarieties
open Filter Topology MvPolynomial
variable {n : ℕ} {K : Subfield ℂ} {a : Fin n → ℂ}

theorem poly_ne_zero_lem_34 (hind : AlgebraicIndependent K a) {κ : Type} (x : κ → ℂ)
    (hmax : ∀ k, ¬ AlgebraicIndependent K fun o : Option (Fin n) => o.elim (x k) a) :
    ∀ k, ∃ P : Polynomial (MatrixLinearNs718 n K), P ≠ 0 ∧ P.eval₂ (IsSuppAbsLePred hind) (x k) = 0 := by
  intro k
  have h1 : ¬ Transcendental (Algebra.adjoin K (Set.range a)) (x k) := fun ht =>
    hmax k (AlgebraicIndependent.option_iff.2 ⟨hind, ht⟩)
  obtain ⟨P, hP, hPe⟩ := not_not.1 h1
  let schemesCurvesDef_408 : Algebra.adjoin K (Set.range a) →+* MatrixLinearNs718 n K :=
    (algebraMap (MvPolynomial (Fin n) K) (MatrixLinearNs718 n K)).comp hind.aevalEquiv.symm.toRingEquiv.toRingHom
  have h_ne_zero_hyp_34 : Function.Injective schemesCurvesDef_408 :=
    (IsFractionRing.injective (MvPolynomial (Fin n) K) (MatrixLinearNs718 n K)).comp hind.aevalEquiv.symm.injective
  have hcomp : (IsSuppAbsLePred hind).comp schemesCurvesDef_408 = (Algebra.adjoin K (Set.range a)).val.toRingHom := by
    refine RingHom.ext fun s => ?_
    show IsSuppAbsLePred hind (algebraMap _ _ (hind.aevalEquiv.symm s)) = (s : ℂ)
    rw [artin_galois_eq_of_mvpoly_poly_lem_182, ← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨P.map schemesCurvesDef_408, (Polynomial.map_ne_zero_iff h_ne_zero_hyp_34).2 hP, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  rw [Polynomial.aeval_def] at hPe
  exact hPe

end OptimalSubvarieties.BinaryPolynomial.ProjectiveVarieties
