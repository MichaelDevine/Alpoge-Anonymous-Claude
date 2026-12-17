module
public import Proofs.MvPolynomial.MvpolyMatrixDet32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

private theorem of_mvpoly_complex_lem_24 {g M k : ℕ}
    {G : MvPolynomial (aux_sym_10374 g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : aux_sym_10374 g M → aux_sym_10374 g M ⊕ Frame g M)
      G).IsWeightedHomogeneous (auxDef_1708 g M) k := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  have h := hG hu
  simp only [Finsupp.weight_apply, Pi.one_apply] at h
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • auxDef_1708 g M i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simpa [auxDef_1708] using h

private theorem aeval_eval_eq_of_mvpoly_lem_31 {g M : ℕ} (G : MvPolynomial (aux_sym_10374 g M) ℂ)
    (u : aux_sym_10374 g M → ℂ) (v : Frame g M → ℂ) :
    aeval (Sum.elim u v) (rename Sum.inl G) = eval u G := by
  rw [aeval_rename]
  rfl

theorem aux_lem_15083 : auxDef_7700 := by
  intro hV g M hM aux_sym_7333 L hL
  obtain ⟨ρ, hρ⟩ := hV g M hM aux_sym_7333 L hL
  refine ⟨ρ, fun k G hk hG hF τ hτ => ?_⟩
  have key := hρ k (rename Sum.inl G) hk (of_mvpoly_complex_lem_24 hG) (fun σ ζ hζ => by
    obtain ⟨a, ha, hs⟩ := hF σ ζ hζ
    exact ⟨a, ha, fun τ hτ => by rw [aeval_eval_eq_of_mvpoly_lem_31]; exact hs τ hτ⟩) τ hτ
  rwa [aux_sym_2204, aeval_eval_eq_of_mvpoly_lem_31] at key

end aux_sym_5167.aux_sym_6953
