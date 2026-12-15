module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart14
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm


open ArtinGaloisNs2970 in
theorem polynomial_rings_eq_lem_6886 : ArtinGaloisNs2970 := by
  intro hAC hIS G G' matrix_eq_zero_lem_168 hT hRS h_step_hyp_12104 h_mem_hyp_1024 val_fld_656 S g θ hS K₀ _ _ _ _ Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82 h_step_hyp_21332 Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  classical
  obtain ⟨q, hqb, h_ne_zero_hyp_50, matrix_linear_mem_lem_1702⟩ :=
    artin_galois_prop_lem_1340 hAC hIS matrix_eq_zero_lem_168 hT hRS h_step_hyp_12104 h_mem_hyp_1024 S g θ hS K₀ Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82 h_step_hyp_21332 Ω C P o ξ Γ
  have coreArithmeticDef_2274 : id ≤ G := fun x => polynomial_rings_le_lem_804 matrix_eq_zero_lem_168.1 x
  have hg3 : g ≤ G^[3] g := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (Nat.zero_le 3) g
  obtain ⟨N, s, artinGaloisDef_1116, hN, hs, hcov⟩ :=
    val_fld_656 S (G^[3] g) θ (artin_galois_prop_lem_2314 hg3 hS) K₀ Z h_eq_hyp_7248 ζ T₀ (artin_galois_prop_lem_350 hg3 IsConvexMeasureExistsPred82) h_step_hyp_21332 q hqb h_ne_zero_hyp_50
  have h4 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  let J : Finset (Fin N) := Finset.univ.filter fun j =>
    ∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction τ (s j))).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0
  have hJt := fun j : J => matrix_linear_mem_lem_1702 (s j) (artinGaloisDef_1116 j) (hs j).1 (fun l => h4 ▸ (hs j).2 l) (Finset.mem_filter.1 j.2).2
  choose n o' y hn h_ne_zero_hyp_784 hy hyS h_mem_hyp_2138 h_mem_hyp_2612 using hJt
  let e := J.equivFin
  refine ⟨J.card, fun i => n (e.symm i), fun i => o' (e.symm i), fun i => y (e.symm i), ?_,
    fun i => ⟨hn _, h_ne_zero_hyp_784 _, hy _, hyS _, h_mem_hyp_2138 _⟩, fun O hE h_mem_hyp_2202 => ?_⟩
  · exact (Finset.card_le_univ J).trans ((Fintype.card_fin N).le.trans (hN.trans (h4 ▸ abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by have := artin_galois_le_lem_3614 matrix_eq_zero_lem_168.1 g; omega))))
  · obtain ⟨j, hj⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_808 S P ξ Γ.convex_measure_prop_lem_1812 O hE h_mem_hyp_2202 s h_eq_hyp_7248 q hcov
    have h_mem_hyp_632 : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => by
      obtain ⟨x, h1, h2, h3, -⟩ := hj τ
      exact ⟨x, h1, h2, h3⟩⟩
    refine ⟨e ⟨j, h_mem_hyp_632⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact h_mem_hyp_2612 ⟨j, h_mem_hyp_632⟩ O hE hj

end Corollaries.LogCotangent
