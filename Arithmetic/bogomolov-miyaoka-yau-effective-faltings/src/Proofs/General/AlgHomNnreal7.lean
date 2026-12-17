import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_30080 : auxDef_2761 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' π hπ
  have hV := hM.toAuxStruct159
  have hW := hM'.toAuxStruct159
  have A : ∀ i, ∃ φ : S.K i ≃ₐ[L] S'.K (π i), ∀ f, M.v i f ≤ 1 → M'.red (π i) f = φ (M.red i f) := by
    intro i
    choose g g1 g2 using hV.fld_1338 i
    have le : ∀ {f}, M.v i f ≤ 1 → M'.v (π i) f ≤ 1 := fun h => hπ i ▸ h
    have wd : ∀ f, M.v i f ≤ 1 → M'.red (π i) (g (M.red i f)) = M'.red (π i) f := fun f hf =>
      (hW.aux_iff_lem_1135 (le (g1 _)) (le hf)).mpr (hπ i ▸ (hV.aux_iff_lem_1135 (g1 _) hf).mp (g2 _))
    have aux_sym_2745 : ∀ c, M'.red (π i) (g (algebraMap L _ c)) = algebraMap L _ c := fun c => by
      rw [← hV.aux_sym_4371, wd _ ((hV.ext i _).le.trans (b.alg_hom_le_lem c)), hW.aux_sym_4371]
    let ψ : S.K i →ₐ[L] S'.K (π i) :=
      { toFun := fun y => M'.red (π i) (g y)
        map_one' := by simpa using aux_sym_2745 1
        map_zero' := by simpa using aux_sym_2745 0
        map_mul' := fun y y' => by
          rw [← hW.aux_sym_6601 _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.aux_le_lem_6363 (g1 y) (g1 y')),
            hV.aux_sym_6601 _ _ _ (g1 y) (g1 y'), g2, g2]
        map_add' := fun y y' => by
          rw [← hW.aux_sym_3771 _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.aux_le_lem_9934 (g1 y) (g1 y')),
            hV.aux_sym_3771 _ _ _ (g1 y) (g1 y'), g2, g2]
        commutes' := aux_sym_2745 }
    refine ⟨.ofBijective ψ ⟨ψ.toRingHom.injective, fun y => ?_⟩, fun f hf => (wd f hf).symm⟩
    obtain ⟨f, hf, rfl⟩ := hW.fld_1338 _ y
    exact ⟨M.red i f, wd f (hπ i ▸ hf)⟩
  choose φ hφ using A
  refine ⟨⟨π, φ⟩, rfl, hφ, .ofBijective _ ((K.skel L S).2.2.2.2.2.2 S' ⟨π, φ⟩).1, rfl,
    fun β => ⟨hπ β.1, fun f hf => ?_⟩⟩
  have := G.aux_sym_5632.fld_2163 _ _ _ ⟨(φ β.1).toRingEquiv, .refl L, (φ β.1).commutes⟩ β.2 (M.red β.1 f)
  exact ⟨(congrArg _ (hφ β.1 f hf)).trans this.1, (congrArg _ (hφ β.1 f hf)).trans this.2⟩

end aux_sym_5167.AuxNs6291.AuxNs2339
