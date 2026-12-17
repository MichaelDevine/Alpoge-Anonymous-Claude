import Proofs.Derivation.DerivationKaehlerMvpoly3

namespace aux_sym_5167.AuxNs5459.AuxNs4058

open TensorProduct aux_sym_5167.V.aux_sym_956

theorem finrank_eq_lem_71 {S M F : Type} [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module S M] [Module.Flat S M] [Module.Finite S M] [Field F] [Algebra S F] :
    Module.finrank F (F ⊗[S] M) = Module.rankAtStalk M (⊥ : PrimeSpectrum S) := by
  calc Module.finrank F (F ⊗[S] M) = Module.rankAtStalk (F ⊗[S] M) (⊥ : PrimeSpectrum F) :=
        (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := F) (M := F ⊗[S] M)) ⊥).symm
    _ = Module.rankAtStalk M ((⊥ : PrimeSpectrum F).comap (algebraMap S F)) :=
        Module.rankAtStalk_baseChange _
    _ = Module.rankAtStalk M (⊥ : PrimeSpectrum S) :=
        (Module.rankAtStalk_eq_of_le_of_finite_of_flat M bot_le).symm

theorem finrank_eq_lem_27 {k S L F : Type} [Field k] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.Smooth k S] [Field L] [Algebra S L] [Field F] [Algebra S F] {d : ℕ}
    (hd : Module.finrank L (L ⊗[S] Ω[S⁄k]) = d) : Module.finrank F (F ⊗[S] Ω[S⁄k]) = d := by
  rw [finrank_eq_lem_71, ← hd, finrank_eq_lem_71]

theorem aux_lem_4906 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
    (b : Fin (Y.M + 1)) : IsFractionRing (Y.aux_sym_7565 b) K := by
  set T : Set K := Set.range fun i => Y.x i / Y.x b
  have htop : IntermediateField.adjoin k T = ⊤ := by
    rw [eq_top_iff, ← Y.intermediate_field_fld_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hx : Y.x i = (Y.x i / Y.x b) / (Y.x 0 / Y.x b) := by
      rw [Y.x_zero, div_div_div_cancel_right₀ (Y.x_ne b), div_one]
    rw [hx]
    exact div_mem (IntermediateField.subset_adjoin k T ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin k T ⟨0, rfl⟩)
  refine .of_field _ _ fun z => ?_
  have hz : z ∈ IntermediateField.adjoin k T := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, c, hc, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨a, ha⟩, ⟨c, hc⟩, rfl⟩

theorem finrank_eq_lem_31 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}
    (Y : AuxNs400 k K) (hK : HasTrdeg2 k K n) (b : Fin (Y.M + 1)) :
    Module.finrank K (K ⊗[Y.aux_sym_7565 b] Ω[Y.aux_sym_7565 b⁄k]) = n := by
  have := aux_lem_4906 Y b
  have : Algebra.FormallyEtale (Y.aux_sym_7565 b) K :=
    .of_isLocalization (nonZeroDivisors (Y.aux_sym_7565 b))
  obtain ⟨ξ, hξ⟩ := hK
  obtain ⟨B, -⟩ := aux_eq_lem_11632 hξ
  rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k (Y.aux_sym_7565 b) K).equiv.finrank_eq,
    Module.finrank_eq_card_basis B, Fintype.card_fin]

end aux_sym_5167.AuxNs5459.AuxNs4058
