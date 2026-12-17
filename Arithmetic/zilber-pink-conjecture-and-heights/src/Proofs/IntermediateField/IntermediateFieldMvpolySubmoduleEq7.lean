import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C

noncomputable section

namespace AuxNs2065

open MvPolynomial

theorem aeval_eq_of_mvpoly_ring_hom_lem_13 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (σ : ℂ →+* ℂ)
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
def coeffDef_19 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (G : Finset (MvPolynomial (Fin n) K)) :
    Finset ℂ :=
  G.biUnion (fun g => g.support.image (fun d => algebraMap K ℂ (g.coeff d)))

theorem coeff_mem_lem_20 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (G : Finset (MvPolynomial (Fin n) K)) (g : MvPolynomial (Fin n) K) (hg : g ∈ G)
    (d : Fin n →₀ ℕ) (hd : d ∈ g.support) : algebraMap K ℂ (g.coeff d) ∈ coeffDef_19 G := by
  classical
  unfold coeffDef_19
  rw [Finset.mem_biUnion]
  exact ⟨g, hg, Finset.mem_image.2 ⟨d, hd, rfl⟩⟩

theorem aux_lem_44 (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    ∀ s ∈ S, IsAlgebraic (aux_sym_3604 t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have h_step_35209 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset h_step_35209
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
  have h_step_40429 : aux_sym_3604 t = IntermediateField.adjoin ℚ u := by
    unfold aux_sym_3604
    rw [hr]
  by_cases aux_sym_10045 : s ∈ u
  · have hmem : s ∈ aux_sym_3604 t := by
      rw [h_step_40429]
      exact IntermediateField.subset_adjoin ℚ u aux_sym_10045
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : aux_sym_3604 t)
  · by_contra hna
    have aux_sym_6778 : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [h_step_40429]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have h_step_35346 := hui.insert aux_sym_6778
    have hle := hu.2 ⟨h_step_35346, Set.insert_subset (Finset.mem_coe.2 hs) h_step_35209⟩ (Set.subset_insert s u)
    exact aux_sym_10045 (hle (Set.mem_insert s u))

end AuxNs2065

theorem aux_lem_8282 : intermediateFieldMvpolyIdealDef_2 := by
  intro K _ _ n p
  classical
  obtain ⟨G, hG⟩ : p.FG := IsNoetherian.noetherian p
  obtain ⟨r, t, ht, halg⟩ := AuxNs2065.aux_lem_44 (AuxNs2065.coeffDef_19 G)
  refine ⟨r, t, ht, IntermediateField.adjoin (aux_sym_3604 t) (↑(AuxNs2065.coeffDef_19 G) : Set ℂ), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  · intro σ x hx
    have hfix : ∀ g ∈ G, ∀ d ∈ g.support,
        σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d) := by
      intro g hg d hd
      have hmem : algebraMap K ℂ (g.coeff d) ∈
          IntermediateField.adjoin (aux_sym_3604 t) (↑(AuxNs2065.coeffDef_19 G) : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ (AuxNs2065.coeff_mem_lem_20 G g hg d hd)
      exact σ.commutes (⟨_, hmem⟩ : IntermediateField.adjoin (aux_sym_3604 t) (↑(AuxNs2065.coeffDef_19 G) : Set ℂ))
    intro F hF
    have hle : p ≤ RingHom.ker (MvPolynomial.aeval (fun a => σ (x a)) :
        MvPolynomial (Fin n) K →ₐ[K] ℂ).toRingHom := by
      rw [← hG]
      refine Submodule.span_le.2 fun g hg => ?_
      have hgp : g ∈ p := by
        rw [← hG]
        exact Submodule.subset_span hg
      show MvPolynomial.aeval (fun a => σ (x a)) g = 0
      have h1 := AuxNs2065.aeval_eq_of_mvpoly_ring_hom_lem_13 (σ : ℂ →+* ℂ) g x (hfix g hg)
      simp only [AlgHom.coe_toRingHom] at h1
      rw [h1, hx g hgp, map_zero]
    exact hle hF

end

end aux_sym_1422.C
