module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmoduleExists

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5613
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem exists_of_intermediate_field_lem_4 (P : Pair) {ι : Type} [Finite ι] (y : ι → P.K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    ∃ S : Fin P.n → ι, IsTranscendenceBasis ℚ (y ∘ S) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) P.K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hy, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Finite t := ((Set.finite_range y).subset aux_sym_1270).to_subtype
  let e := (Finite.equivFin t).symm
  have hT : IsTranscendenceBasis ℚ (((↑) : t → P.K) ∘ e) := ht.comp_equiv e
  obtain ⟨b⟩ := aux_sym_5167.AuxNs3151.AuxNs4317.derivation_nonempty_lem hT
  have hc : Nat.card t = P.n := by
    have := Module.Finite.of_basis P.aux_sym_1508
    have h := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis P.aux_sym_1508)
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  choose S hS using fun j : Fin (Nat.card t) => aux_sym_1270 (e j).2
  refine ⟨S ∘ finCongr hc.symm, ?_⟩
  have hyS : y ∘ (S ∘ finCongr hc.symm) = (((↑) : t → P.K) ∘ e) ∘ finCongr hc.symm := by
    funext j
    exact hS _
  rw [hyS]
  exact hT.comp_equiv _

end aux_sym_5167.AuxNs890.AuxNs5613
