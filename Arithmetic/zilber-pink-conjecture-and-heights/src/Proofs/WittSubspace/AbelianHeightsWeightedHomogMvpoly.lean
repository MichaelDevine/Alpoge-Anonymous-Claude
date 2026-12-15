module
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

private theorem weighted_homog_prop_of_mvpoly_poly_lem_22 {g M k : ℕ}
    {G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M ⊕ Frame g M)
      G).IsWeightedHomogeneous (polynomialRingsDef_156 g M) k := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  have h := hG hu
  simp only [Finsupp.weight_apply, Pi.one_apply] at h
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • polynomialRingsDef_156 g M i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simpa [polynomialRingsDef_156] using h

private theorem witt_subspace_eq_of_mvpoly_poly_lem_172 {g M : ℕ} (G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ)
    (u : CoreArithmeticNs3768 g M → ℂ) (v : Frame g M → ℂ) :
    aeval (Sum.elim u v) (rename Sum.inl G) = eval u G := by
  rw [aeval_rename]
  rfl

theorem witt_subspace_eq_lem_1604 : IsWittSubspaceEqPred876 := by
  intro hV g M hM prop_fld_1538 L hL
  obtain ⟨ρ, hρ⟩ := hV g M hM prop_fld_1538 L hL
  refine ⟨ρ, fun k G hk hG hF τ hτ => ?_⟩
  have key := hρ k (rename Sum.inl G) hk (weighted_homog_prop_of_mvpoly_poly_lem_22 hG) (fun σ ζ hζ => by
    obtain ⟨a, ha, hs⟩ := hF σ ζ hζ
    exact ⟨a, ha, fun τ hτ => by rw [witt_subspace_eq_of_mvpoly_poly_lem_172]; exact hs τ hτ⟩) τ hτ
  rwa [matrixDef_196, witt_subspace_eq_of_mvpoly_poly_lem_172] at key

end Arithmetic2.AbelianHeights
