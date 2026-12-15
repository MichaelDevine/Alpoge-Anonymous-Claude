import Mathlib
import Proofs.ArtinGalois.CNatDegAbs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C

noncomputable section

namespace ArtinGaloisNs866

open MvPolynomial

theorem artin_galois_eq_of_mvpoly_poly_lem_136 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (σ : ℂ →+* ℂ)
    (g : MvPolynomial (Fin n) K) (x : Fin n → ℂ)
    (hσ : ∀ d ∈ g.support, σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d)) :
    aeval (fun a => σ (x a)) g = σ (aeval x g) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, map_prod, hσ d hd]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]

open Classical in
def mvpolyPolyDef_422 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (G : Finset (MvPolynomial (Fin n) K)) :
    Finset ℂ :=
  G.biUnion (fun g => g.support.image (fun d => algebraMap K ℂ (g.coeff d)))

theorem coeff_mem_of_mvpoly_poly_lem_26 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (G : Finset (MvPolynomial (Fin n) K)) (g : MvPolynomial (Fin n) K) (hg : g ∈ G)
    (d : Fin n →₀ ℕ) (hd : d ∈ g.support) : algebraMap K ℂ (g.coeff d) ∈ mvpolyPolyDef_422 G := by
  classical
  unfold mvpolyPolyDef_422
  rw [Finset.mem_biUnion]
  exact ⟨g, hg, Finset.mem_image.2 ⟨d, hd, rfl⟩⟩

theorem sum_exists_lem (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    ∀ s ∈ S, IsAlgebraic (MatrixLinearNs972 t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have h_step_hyp_39884 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset h_step_hyp_39884
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun s hs => ?_⟩
  have h_step_hyp_45786 : MatrixLinearNs972 t = IntermediateField.adjoin ℚ u := by
    unfold MatrixLinearNs972
    rw [hr]
  by_cases artin_galois_eq_lem_9628 : s ∈ u
  · have hmem : s ∈ MatrixLinearNs972 t := by
      rw [h_step_hyp_45786]
      exact IntermediateField.subset_adjoin ℚ u artin_galois_eq_lem_9628
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : MatrixLinearNs972 t)
  · by_contra hna
    have matrix_linear_mem_lem_1702 : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [h_step_hyp_45786]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have h_mem_hyp_2722 := hui.insert matrix_linear_mem_lem_1702
    have hle := hu.2 ⟨h_mem_hyp_2722, Set.insert_subset (Finset.mem_coe.2 hs) h_step_hyp_39884⟩ (Set.subset_insert s u)
    exact artin_galois_eq_lem_9628 (hle (Set.mem_insert s u))

end ArtinGaloisNs866

theorem artin_galois_eq_lem_2550 : MvpolyPolyIdealStruct18 := by
  intro K _ _ n p
  classical
  obtain ⟨G, hG⟩ : p.FG := IsNoetherian.noetherian p
  obtain ⟨r, t, ht, halg⟩ := ArtinGaloisNs866.sum_exists_lem (ArtinGaloisNs866.mvpolyPolyDef_422 G)
  refine ⟨r, t, ht, IntermediateField.adjoin (MatrixLinearNs972 t) (↑(ArtinGaloisNs866.mvpolyPolyDef_422 G) : Set ℂ), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  · intro σ x hx
    have hfix : ∀ g ∈ G, ∀ d ∈ g.support,
        σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d) := by
      intro g hg d hd
      have hmem : algebraMap K ℂ (g.coeff d) ∈
          IntermediateField.adjoin (MatrixLinearNs972 t) (↑(ArtinGaloisNs866.mvpolyPolyDef_422 G) : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ (ArtinGaloisNs866.coeff_mem_of_mvpoly_poly_lem_26 G g hg d hd)
      exact σ.commutes (⟨_, hmem⟩ : IntermediateField.adjoin (MatrixLinearNs972 t) (↑(ArtinGaloisNs866.mvpolyPolyDef_422 G) : Set ℂ))
    intro F hF
    have hle : p ≤ RingHom.ker (MvPolynomial.aeval (fun a => σ (x a)) :
        MvPolynomial (Fin n) K →ₐ[K] ℂ).toRingHom := by
      rw [← hG]
      refine Submodule.span_le.2 fun g hg => ?_
      have hgp : g ∈ p := by
        rw [← hG]
        exact Submodule.subset_span hg
      show MvPolynomial.aeval (fun a => σ (x a)) g = 0
      have h1 := ArtinGaloisNs866.artin_galois_eq_of_mvpoly_poly_lem_136 (σ : ℂ →+* ℂ) g x (hfix g hg)
      simp only [AlgHom.coe_toRingHom] at h1
      rw [h1, hx g hgp, map_zero]
    exact hle hF

end

end PolynomialRingsNs360.C
