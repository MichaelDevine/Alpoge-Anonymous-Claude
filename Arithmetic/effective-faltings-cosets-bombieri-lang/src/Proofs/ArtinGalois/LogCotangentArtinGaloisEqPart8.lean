module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial PolynomialRingsNs1216

namespace ArtinGaloisNs1248
variable (S : MatrixLinearNs708)

theorem artin_galois_eq_of_mvpoly_poly_lem_364 (τ : S.E ≃ₐ[S.k] S.E) (x : Fin (S.r + 1) → S.E) (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval (fun l => τ (x l)) (map (τ : S.E →+* S.E) q) = τ (aeval x q) := by
  rw [aeval_def, aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]
  exact (eval₂_comp_left (τ : S.E →+* S.E) (RingHom.id S.E) x q).symm

theorem matrix_linear_eq_of_mvpoly_poly_lem_572 (τ : S.E ≃ₐ[S.k] S.E) (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    map (τ : S.E →+* S.E) (map (τ.symm : S.E →+* S.E) q) = q := by
  rw [MvPolynomial.map_map]
  convert map_id q
  ext t
  simp

theorem artin_galois_eq_lem_6828 (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.CoreArithmeticNs62 S.E) : (S.arithmeticAction τ p).ConvexMeasureNs74 fun l => τ (p.1.rep l) :=
  S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p)

end ArtinGaloisNs1248

theorem artinGaloisDef_1174 : ArtinGaloisNs1248 := by
  intro S K _ _ _ _ P
  classical
  let s : Set (MvPolynomial (Fin (S.r + 1)) S.E) := {q | ∃ e, q.IsHomogeneous e ∧ aeval P.1.rep q = 0}
  obtain ⟨Q, hQs, hQ⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Fin (S.r + 1)) S.E) s).1
    (IsNoetherian.noetherian _)
  let F := IntermediateField.adjoin S.k ((Q.biUnion coeffs : Finset S.E) : Set S.E)
  have hfix : ∀ τ ∈ F.fixingSubgroup, ∀ g ∈ Q, map (τ : S.E →+* S.E) g = g := by
    intro τ hτ g hg
    ext m
    rw [coeff_map]
    by_cases hm : g.coeff m = 0
    · rw [hm, map_zero]
    · exact (mem_fixingSubgroup_iff _).1 hτ _
        (IntermediateField.subset_adjoin _ _ (Finset.mem_biUnion.2 ⟨g, hg, coeff_mem_coeffs m hm⟩))
  have h_ideal_mem_hyp_36 : ∀ τ ∈ F.fixingSubgroup, ∀ q ∈ Ideal.span (Q : Set (MvPolynomial (Fin (S.r + 1)) S.E)),
      map (τ : S.E →+* S.E) q ∈ Ideal.span (Q : Set (MvPolynomial (Fin (S.r + 1)) S.E)) := by
    intro τ hτ q hq
    have h1 := Ideal.mem_map_of_mem (MvPolynomial.map (τ : S.E →+* S.E)) hq
    rwa [Ideal.map_span, show (MvPolynomial.map (τ : S.E →+* S.E)) '' (Q : Set _) = Q from
      Set.ext fun g => ⟨by rintro ⟨g', hg', rfl⟩; rwa [hfix τ hτ g' hg'], fun hg => ⟨g, hg, hfix τ hτ g hg⟩⟩] at h1
  have det_exists_lem_30 : ∀ {M : Type} [Field M] [Algebra S.E M] (x : Fin (S.r + 1) → M), (∀ g ∈ Q, aeval x g = 0) →
      ∀ q ∈ Ideal.span (Q : Set (MvPolynomial (Fin (S.r + 1)) S.E)), aeval x q = 0 := by
    intro M _ _ x hx q hq
    have hle : Ideal.span (Q : Set (MvPolynomial (Fin (S.r + 1)) S.E)) ≤
        RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] M).toRingHom :=
      Ideal.span_le.2 fun g hg => hx g hg
    exact hle hq
  have h_step_hyp_6244 : ∀ q e, q.IsHomogeneous e → aeval P.1.rep q = 0 →
      q ∈ Ideal.span (Q : Set (MvPolynomial (Fin (S.r + 1)) S.E)) := by
    intro q e hq h0
    show q ∈ Submodule.span _ _
    rw [← hQ]
    exact Submodule.subset_span ⟨e, hq, h0⟩
  have hQP : ∀ g ∈ Q, aeval P.1.rep g = 0 := fun g hg => (hQs hg).choose_spec.2
  have h_eq_hyp_8360 : ∀ p : S.G.CoreArithmeticNs62 S.E, p ∈ S.abelianHeightsDef_224 P ↔ ∀ g ∈ Q, aeval p.1.rep g = 0 := by
    intro p
    constructor
    · intro hp g hg
      obtain ⟨e, he, h0⟩ := hQs hg
      exact hp g e he h0
    · intro hp q e hq h0
      exact det_exists_lem_30 p.1.rep hp q (h_step_hyp_6244 q e hq h0)
  refine ⟨F, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_, ?_⟩
  · intro τ hτ p
    rw [h_eq_hyp_8360, h_eq_hyp_8360]
    refine forall₂_congr fun g hg => ?_
    obtain ⟨e, he, -⟩ := hQs hg
    have h := ArtinGaloisNs1248.artin_galois_eq_of_mvpoly_poly_lem_364 S τ p.1.rep g
    rw [hfix τ hτ g hg] at h
    rw [PolynomialRingsNs1484.artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) (ArtinGaloisNs1248.artin_galois_eq_lem_6828 S τ p) he, h,
      map_eq_zero_iff _ (EquivLike.injective τ)]
  · intro A A' hA hA' q e hq h_mem_hyp_1406
    let T : Set (MvPolynomial (Fin (S.r + 1)) S.E) :=
      {q' | ∃ τ ∈ F.fixingSubgroup, q' = map (τ.symm : S.E →+* S.E) q}
    have hT : T.Finite := by
      let ψ : MvPolynomial (Fin (S.r + 1)) S.E → (q.support → S.E) := fun q' m => q'.coeff m
      refine Set.Finite.of_finite_image (f := ψ) ?_ ?_
      · refine (Set.Finite.pi (t := fun m : q.support => (minpoly S.k (q.coeff (m : Fin (S.r + 1) →₀ ℕ))).rootSet S.E)
          fun m => Polynomial.rootSet_finite _ _).subset ?_
        rintro _ ⟨q', ⟨τ, -, rfl⟩, rfl⟩ m -
        simp only [ψ, coeff_map]
        rw [Polynomial.mem_rootSet]
        refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
        have := Polynomial.aeval_algHom_apply (τ.symm : S.E →ₐ[S.k] S.E) (q.coeff (m : Fin (S.r + 1) →₀ ℕ))
          (minpoly S.k (q.coeff (m : Fin (S.r + 1) →₀ ℕ)))
        rw [minpoly.aeval, map_zero] at this
        exact this
      · rintro _ ⟨τ₁, -, rfl⟩ _ ⟨τ₂, -, rfl⟩ h12
        ext m
        simp only [coeff_map]
        by_cases hm : m ∈ q.support
        · have h := congrFun h12 ⟨m, hm⟩
          dsimp only [ψ] at h
          rwa [coeff_map, coeff_map] at h
        · rw [notMem_support_iff.1 hm, map_zero, map_zero]
    have h_ne_zero_hyp_1368 : ∀ p ∈ A, aeval p.1.rep (∏ q' ∈ hT.toFinset, q') = 0 := by
      intro p hp
      obtain ⟨τ, hτ, h_val_le_hyp_26⟩ := hA' p hp
      have h1 := h_mem_hyp_1406 _ h_val_le_hyp_26
      have h2 := ArtinGaloisNs1248.artin_galois_eq_of_mvpoly_poly_lem_364 S τ p.1.rep (map (τ.symm : S.E →+* S.E) q)
      rw [ArtinGaloisNs1248.matrix_linear_eq_of_mvpoly_poly_lem_572] at h2
      rw [PolynomialRingsNs1484.artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) (ArtinGaloisNs1248.artin_galois_eq_lem_6828 S τ p) hq, h2,
        map_eq_zero_iff _ (EquivLike.injective τ)] at h1
      rw [map_prod]
      exact Finset.prod_eq_zero (hT.mem_toFinset.2 ⟨τ, hτ, rfl⟩) h1
    have hP := hA _ _ (IsHomogeneous.prod hT.toFinset (fun q' => q') (fun _ => e) fun q' hq' => by
      obtain ⟨τ, -, rfl⟩ := hT.mem_toFinset.1 hq'
      exact hq.map _) h_ne_zero_hyp_1368
    rw [map_prod, Finset.prod_eq_zero_iff] at hP
    obtain ⟨q', hq', h0⟩ := hP
    obtain ⟨τ, hτ, rfl⟩ := hT.mem_toFinset.1 hq'
    have hm := h_ideal_mem_hyp_36 τ hτ _ (h_step_hyp_6244 _ e (hq.map _) h0)
    rw [ArtinGaloisNs1248.matrix_linear_eq_of_mvpoly_poly_lem_572] at hm
    exact det_exists_lem_30 P.1.rep hQP q hm

end Corollaries.LogCotangent
