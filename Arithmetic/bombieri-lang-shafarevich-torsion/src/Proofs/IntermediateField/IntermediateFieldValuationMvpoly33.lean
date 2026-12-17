import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3
import Proofs.IntermediateField.IntermediateFieldValuationDerivation28
import Proofs.MvPolynomial.MvpolySubmoduleLinIndepEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs3441
open IntermediateField GT aux_sym_10583 Set MvPolynomial

theorem aux_sym_5818 (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) : aux_sym_9017.auxDef_7142 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j aux_sym_4889 aux_sym_5389 ge fr τ σ _ _ _ _ h_step_47882 u i z aux_sym_3308 un tb
  obtain ⟨aux_sym_8177, aux_sym_2578, -, -, -, aux_sym_4713⟩ := aux_sym_1466 k F aux_sym_5389 τ h_step_47882 u i aux_sym_3308
  let _ : Algebra k h_step_47882 := ((algebraMap k F).codRestrict h_step_47882 aux_sym_8177.2).toAlgebra
  obtain ⟨L', _, _, _, _, j', fr'⟩ := aux_sym_4751.2 k K aux_sym_4889 (IsLocalRing.ResidueField h_step_47882)
  obtain ⟨O, hc, hP, hs⟩ := aux_lem_31273 j j' h_step_47882 (fun _ => rfl) ⟨IsLocalRing.residue h_step_47882, fun _ => rfl⟩
    (fun a h => (IsLocalRing.residue_eq_zero_iff a).2 ((h_step_47882.valuation_lt_one_iff a).2 h))
    (aux_sym_4751.1 k F L K j aux_sym_4889 ge fr).2.1 (aux_sym_4751.1 k _ L' K j' aux_sym_4889 ge fr').2.1
  have E : h_step_47882.valuation.IsEquiv (O.valuation.comap (algebraMap F L)) := Valuation.isEquiv_of_val_le_one (by
    intro x
    rw [h_step_47882.valuation_le_one_iff, Valuation.comap_apply, O.valuation_le_one_iff, ← hc]
    rfl)
  have le : ∀ a b, h_step_47882.valuation a ≤ h_step_47882.valuation b ↔ O.valuation (algebraMap F L a) ≤ O.valuation (algebraMap F L b) := E
  have lt : ∀ a, h_step_47882.valuation a < 1 ↔ O.valuation (algebraMap F L a) < 1 := fun a => by
    simpa only [map_one] using lt_iff_lt_of_le_iff_le (le 1 a)
  have aux_sym_2124 : ∀ p ∈ Algebra.adjoin F (range j), ∃ a, O.valuation p = O.valuation (algebraMap F L a) := fun p hp => by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (submodule_mem_lem_46 j hp)
    obtain ⟨a, -, e, -⟩ := hs _ c.support c _ (Module.Basis.ofVectorSpace k K).linearIndependent
    exact ⟨a, e⟩
  refine ⟨O, hc, ⟨alg_hom_lem_93 aux_sym_3308.1 (AuxNs572.aux_decl_19 fr.1 fr.2 tb), (lt _).1 aux_sym_3308.2.1, fun P P0 aux_sym_6589 => ?_⟩,
    ⟨(map_ne_zero _).2 un.1, (lt _).1 un.2.1, fun x hx => ?_⟩, fun ι _ a f hf => ?_⟩
  · have w := (aux_sym_4713 (IsLocalRing.ResidueField h_step_47882) (IsLocalRing.residue h_step_47882) (fun n => IsLocalRing.residue h_step_47882 ⟨u n.1, aux_sym_2578 _⟩)
      IsLocalRing.residue_surjective inferInstance (fun c => ⟨aux_sym_8177.2 c, rfl⟩) fun n => ⟨aux_sym_2578 _, rfl⟩).2
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Sum.map (Subtype.val : {n // n ≠ i} → τ) (id : σ → σ))
      (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩) (by
        rintro (n | n) m
        · exact ⟨.inl ⟨n, fun e => aux_sym_6589 (e ▸ m)⟩, rfl⟩
        · exact ⟨.inr n, rfl⟩)
    have := hP {n // n ≠ i} σ (fun n => ⟨u n.1, aux_sym_2578 _⟩) z Q fun h => P0 (by
      rw [algebraicIndependent_iff.1 (alg_hom_lem_93 w (AuxNs572.aux_decl_19 fr'.1 fr'.2 tb)).1 Q h, map_zero])
    rw [aeval_rename, Sum.elim_comp_map]
    exact this
  · obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (mem_top (x := x)))
    obtain ⟨a, aux_sym_10896⟩ := aux_sym_2124 p hp
    obtain ⟨b, aux_sym_8738⟩ := aux_sym_2124 q hq
    have e : O.valuation (p / q) = O.valuation (algebraMap F L (a / b)) := by rw [map_div₀, map_div₀, map_div₀, aux_sym_10896, aux_sym_8738]
    rw [e] at hx ⊢
    exact (le _ _).1 (un.2.2 _ ((lt _).2 hx))
  · obtain ⟨a₀, h0, e, m⟩ := hs ι Finset.univ a f hf
    rw [e]
    refine le_antisymm ?_ (Finset.sup_le m)
    rcases h0 with rfl | ⟨l, rfl⟩
    · rw [map_zero, map_zero]; exact zero_le
    · exact aux_le_lem_10472 O (algebraMap F L ∘ a) l

end aux_sym_9017.AuxNs3441
