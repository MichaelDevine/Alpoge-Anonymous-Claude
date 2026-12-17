import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs605

theorem of_subalgebra_lem_10 {R K : Type} [CommRing R] [Field K] [Algebra R K] {𝒜 : Set (Subalgebra R K × K)}
    {S T : Set (ValuationSubring K)} (h : AuxNs5212 𝒜 T) (hST : S ⊆ T) : AuxNs5212 𝒜 S := by
  intro c hc
  obtain ⟨J, aux_sym_5952, hu⟩ := h c hc
  exact ⟨J, fun f hf P hP h_step_48520 => aux_sym_5952 f hf P (hST hP) h_step_48520, hu⟩

theorem aux_sym_7164 {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (O : ValuationSubring F)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  have h_step_31364 : O = (w.maximalIdeal.valuation F).valuationSubring := by
    ext a
    rw [hO, Valuation.mem_valuationSubring_iff, ← w.norm_embedding_eq,
      NumberField.FinitePlace.norm_embedding',
      ← NNReal.coe_one, NNReal.coe_le_coe,
      WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  subst h_step_31364
  show IsDiscreteValuationRing (w.maximalIdeal.valuation F).integer
  infer_instance

end AuxNs605

theorem AuxNs605 : auxDef_1756 := by
  intro b h_step_35588 aux_sym_7754 aux_sym_1372 ta F _ _ P w O j hO hj h_step_52168
  have := AuxNs605.aux_sym_7164 w O hO
  obtain ⟨𝒳, Z, t, i, z, aux_sym_4595, h_step_1732, hpb, hci, het, hpre⟩ := h_step_52168
  obtain ⟨hint, e, he, hloc⟩ := aux_sym_1372 F P.C O 𝒳 t i aux_sym_4595 hpb
  have := b.aux_sym_5962 F P.C O 𝒳 t i aux_sym_4595 hpb
  obtain ⟨𝒜, h_step_41585, h_step_6903⟩ := ta O P.C.field 𝒳 Z t z e (fun a => by rw [he a]; rfl)
  obtain ⟨-, -, hgen, aux_sym_2418, h_step_54643⟩ := b.words' F P.C
  obtain ⟨eL, h_step_47537⟩ := (b.aux_sym_9771 F P.C).2
  have h_step_35653 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = aux_sym_5398 y →
      W = (eL y).1 :=
    fun y W hW => ValuationSubring.toSubring_injective (hW.trans (h_step_47537 y).1.symm)
  have hinj : ∀ y y' : P.C.X, aux_sym_5398 y = aux_sym_5398 y' → y = y' := by
    intro y y' h
    apply eL.injective
    exact Subtype.ext (ValuationSubring.toSubring_injective
      ((h_step_47537 y).1.trans (h.trans (h_step_47537 y').1.symm)))
  refine h_step_35588 F P.C.field P.C.aux_sym_2928 w O j hO hgen hj.1 𝒜 (aux_sym_2418 P.x).1 (aux_decl_41 (P.Δ : Set P.C.X)) h_step_41585
    (fun f => (hj.2 f).trans (by rw [← h_step_54643 P.x]; exact Iff.rfl)) ?_ ?_ ?_ ?_
  · refine Set.Finite.subset (P.Δ.finite_toSet.biUnion
      (t := fun y => {W : ValuationSubring P.C.field | W.toSubring = aux_sym_5398 y})
      fun y _ => Set.Subsingleton.finite fun W₁ h₁ W₂ h₂ =>
        ValuationSubring.toSubring_injective (h₁.trans h₂.symm)) ?_
    rintro W ⟨y, hy, hW⟩
    exact Set.mem_biUnion hy hW
  · rintro ⟨y, hy, hW⟩
    have := hinj _ _ ((h_step_54643 P.x).symm.trans hW)
    exact P.off (this ▸ hy)
  · rintro W ⟨y, hy, hW⟩
    refine ⟨?_, ((aux_sym_7754 F P.C y W hW).2.1).1 (P.closed y hy)⟩
    rw [h_step_35653 y W hW]
    exact (eL y).2
  · refine AuxNs605.of_subalgebra_lem_10 h_step_6903 ?_
    have key : ∀ y ∈ (insert P.x.aux_decl_415 (P.Δ : Set P.C.X)), ∀ W : ValuationSubring P.C.field,
        W.toSubring = aux_sym_5398 y →
          ∃ y' ∈ Set.range z, (W : Set P.C.field) = e '' aux_sym_5398 y' := by
      intro y hy W hW
      have hy' : y ∈ i ⁻¹' Set.range z := by rw [hpre]; simpa using hy
      refine ⟨i y, hy', ?_⟩
      rw [hloc y, ← hW]
      rfl
    rintro W hW
    rcases hW with rfl | ⟨y, hy, hW⟩
    · exact key P.x.aux_decl_415 (Set.mem_insert _ _) _ (h_step_54643 P.x)
    · exact key y (Set.mem_insert_of_mem _ hy) W hW

end aux_sym_5167.AuxNs2369
