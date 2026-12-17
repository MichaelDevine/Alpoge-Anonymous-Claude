module
public import Proofs.MvPolynomial.MvpolyLocalRingRingHomEq
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037


open AuxNs6488 in
theorem aux_lem_30942 : AuxNs6488 := by
  intro hAC hIS G G' aux_sym_5952 hT hRS h_step_10666 h_step_12641 aux_sym_1388 S g θ hS K₀ _ _ _ _ Z h_step_41578 ζ T₀ aux_sym_5944 h_step_18853 Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  classical
  obtain ⟨q, hqb, h_step_1351, aux_sym_6778⟩ :=
    derivation_mvpoly_ne_zero_of_finset_lem hAC hIS aux_sym_5952 hT hRS h_step_10666 h_step_12641 S g θ hS K₀ Z h_step_41578 ζ T₀ aux_sym_5944 h_step_18853 Ω C P o ξ Γ
  have aux_sym_8526 : id ≤ G := fun x => aux_le_lem_4312 aux_sym_5952.1 x
  have hg3 : g ≤ G^[3] g := Function.monotone_iterate_of_id_le aux_sym_8526 (Nat.zero_le 3) g
  obtain ⟨N, s, aux_sym_7479, hN, hs, hcov⟩ :=
    aux_sym_1388 S (G^[3] g) θ (aux_lem_24726 hg3 hS) K₀ Z h_step_41578 ζ T₀ (of_finset_lem_41 hg3 aux_sym_5944) h_step_18853 q hqb h_step_1351
  have h4 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  let J : Finset (Fin N) := Finset.univ.filter fun j =>
    ∀ τ, ∃ x, (P - S.const Ω (S.aux_sym_47 τ (s j))).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0
  have hJt := fun j : J => aux_sym_6778 (s j) (aux_sym_7479 j) (hs j).1 (fun l => h4 ▸ (hs j).2 l) (Finset.mem_filter.1 j.2).2
  choose n o' y hn h_step_22317 hy hyS h_step_27721 h_step_33697 using hJt
  let e := J.equivFin
  refine ⟨J.card, fun i => n (e.symm i), fun i => o' (e.symm i), fun i => y (e.symm i), ?_,
    fun i => ⟨hn _, h_step_22317 _, hy _, hyS _, h_step_27721 _⟩, fun O hE h_step_28739 => ?_⟩
  · exact (Finset.card_le_univ J).trans ((Fintype.card_fin N).le.trans (hN.trans (h4 ▸ aux_le_lem_10398 aux_sym_5952 (by have := aux_le_lem_10256 aux_sym_5952.1 g; omega))))
  · obtain ⟨j, hj⟩ := aeval_ne_zero_of_mvpoly_alg_hom_lem_2 S P ξ Γ.aux_sym_10975 O hE h_step_28739 s h_step_41578 q hcov
    have h_step_7750 : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => by
      obtain ⟨x, h1, h2, h3, -⟩ := hj τ
      exact ⟨x, h1, h2, h3⟩⟩
    refine ⟨e ⟨j, h_step_7750⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact h_step_33697 ⟨j, h_step_7750⟩ O hE hj

end AuxNs3019.AuxNs3294
