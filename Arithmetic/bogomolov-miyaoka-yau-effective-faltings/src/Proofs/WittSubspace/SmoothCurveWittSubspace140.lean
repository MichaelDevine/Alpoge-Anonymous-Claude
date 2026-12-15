import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace WittSubspaceNs104

theorem witt_subspace_prop_lem_140 {R K : Type} [CommRing R] [Field K] [Algebra R K] {𝒜 : Set (Subalgebra R K × K)}
    {S T : Set (ValuationSubring K)} (h : ArtinGaloisNs2378 𝒜 T) (hST : S ⊆ T) : ArtinGaloisNs2378 𝒜 S := by
  intro c hc
  obtain ⟨J, matrix_eq_zero_lem_168, hu⟩ := h c hc
  exact ⟨J, fun f hf P hP h_step_hyp_54798 => matrix_eq_zero_lem_168 f hf P (hST hP) h_step_hyp_54798, hu⟩

theorem val_exists_of_mvpoly_poly_lem {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (O : ValuationSubring F)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  have h_step_hyp_35576 : O = (w.maximalIdeal.valuation F).valuationSubring := by
    ext a
    rw [hO, Valuation.mem_valuationSubring_iff, ← w.norm_embedding_eq,
      NumberField.FinitePlace.norm_embedding',
      ← NNReal.coe_one, NNReal.coe_le_coe,
      WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  subst h_step_hyp_35576
  show IsDiscreteValuationRing (w.maximalIdeal.valuation F).integer
  infer_instance

end WittSubspaceNs104

theorem WittSubspaceNs104 : IsCoreArithmeticEqPred352 := by
  intro b h_step_hyp_40314 matrix_det_eq_lem_252 artin_galois_iff_lem_86 ta F _ _ P w O j hO hj h_step_hyp_58940
  have := WittSubspaceNs104.val_exists_of_mvpoly_poly_lem w O hO
  obtain ⟨𝒳, Z, t, i, z, polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_2004, hpb, hci, het, hpre⟩ := h_step_hyp_58940
  obtain ⟨hint, e, he, hloc⟩ := artin_galois_iff_lem_86 F P.C O 𝒳 t i polynomial_rings_eq_of_mvpoly_poly_lem_560 hpb
  have := b.val_fld_3560 F P.C O 𝒳 t i polynomial_rings_eq_of_mvpoly_poly_lem_560 hpb
  obtain ⟨𝒜, h_step_hyp_47064, h_eq_hyp_1204⟩ := ta O P.C.field 𝒳 Z t z e (fun a => by rw [he a]; rfl)
  obtain ⟨-, -, hgen, coreArithmeticDef_660, h_mem_hyp_4246⟩ := b.words' F P.C
  obtain ⟨eL, h_mem_hyp_3708⟩ := (b.val_fld_5968 F P.C).2
  have h_eq_hyp_6194 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing y →
      W = (eL y).1 :=
    fun y W hW => ValuationSubring.toSubring_injective (hW.trans (h_mem_hyp_3708 y).1.symm)
  have hinj : ∀ y y' : P.C.X, localRing y = localRing y' → y = y' := by
    intro y y' h
    apply eL.injective
    exact Subtype.ext (ValuationSubring.toSubring_injective
      ((h_mem_hyp_3708 y).1.trans (h.trans (h_mem_hyp_3708 y').1.symm)))
  refine h_step_hyp_40314 F P.C.field P.C.genus w O j hO hgen hj.1 𝒜 (coreArithmeticDef_660 P.x).1 (IsFinPlaceAbsSchemeExistsPred (P.Δ : Set P.C.X)) h_step_hyp_47064
    (fun f => (hj.2 f).trans (by rw [← h_mem_hyp_4246 P.x]; exact Iff.rfl)) ?_ ?_ ?_ ?_
  · refine Set.Finite.subset (P.Δ.finite_toSet.biUnion
      (t := fun y => {W : ValuationSubring P.C.field | W.toSubring = localRing y})
      fun y _ => Set.Subsingleton.finite fun W₁ h₁ W₂ h₂ =>
        ValuationSubring.toSubring_injective (h₁.trans h₂.symm)) ?_
    rintro W ⟨y, hy, hW⟩
    exact Set.mem_biUnion hy hW
  · rintro ⟨y, hy, hW⟩
    have := hinj _ _ ((h_mem_hyp_4246 P.x).symm.trans hW)
    exact P.off (this ▸ hy)
  · rintro W ⟨y, hy, hW⟩
    refine ⟨?_, ((matrix_det_eq_lem_252 F P.C y W hW).2.1).1 (P.closed y hy)⟩
    rw [h_eq_hyp_6194 y W hW]
    exact (eL y).2
  · refine WittSubspaceNs104.witt_subspace_prop_lem_140 h_eq_hyp_1204 ?_
    have key : ∀ y ∈ (insert P.x.polynomial_rings_prop_lem_22 (P.Δ : Set P.C.X)), ∀ W : ValuationSubring P.C.field,
        W.toSubring = localRing y →
          ∃ y' ∈ Set.range z, (W : Set P.C.field) = e '' localRing y' := by
      intro y hy W hW
      have hy' : y ∈ i ⁻¹' Set.range z := by rw [hpre]; simpa using hy
      refine ⟨i y, hy', ?_⟩
      rw [hloc y, ← hW]
      rfl
    rintro W hW
    rcases hW with rfl | ⟨y, hy, hW⟩
    · exact key P.x.polynomial_rings_prop_lem_22 (Set.mem_insert _ _) _ (h_mem_hyp_4246 P.x)
    · exact key y (Set.mem_insert_of_mem _ hy) W hW

end Arithmetic2.SmoothCurve
