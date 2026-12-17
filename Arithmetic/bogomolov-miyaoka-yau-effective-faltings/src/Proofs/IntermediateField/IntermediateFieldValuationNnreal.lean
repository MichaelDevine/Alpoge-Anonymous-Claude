import Proofs.IntermediateField.IntermediateFieldValuationMatrix21
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.Valuation.ValuationAlgHomSubringEq2

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem AuxStruct41.aux_sym_5298 (k : AuxStruct41) (h : AuxNs311 L t) : GaloisFinrankAlgHomStruct L t := k.fld_761.mean L Ω t h

theorem AuxStruct41.aux_lem_516 (k : AuxStruct41) (h : AuxNs311 L t) (b : aux_sym_3292 L t) : AuxNs2722 L b.1 := k.fld_2937 L Ω t h b

theorem AuxStruct41.aux_decl_80 (k : AuxStruct41) (h : AuxNs311 L t) (b : aux_sym_3292 L t) : ValuationPolyMatrixStruct L b.1 := k.aux_sym_5036 L Ω b.1 (k.aux_lem_516 h b)

theorem AuxStruct41.aux_lem_18890 (k : AuxStruct41) (h : AuxNs311 L t) : Nonempty (aux_sym_3292 L t) := by
  obtain ⟨hc, π, hπ, -⟩ := (k.aux_sym_5298 h).aux_sym_7738 ⟨⊥, inferInstance⟩
  obtain ⟨P⟩ := (@k.aux_sym_5632.fld_2430 L _ _ _ _ hc).nonempty
  exact ⟨(hπ P).choose⟩

theorem AuxStruct41.aux_lem_30523 (k : AuxStruct41) [h : AuxNs699 Ω F] : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx, -⟩ := h.aux_sym_1031
  obtain ⟨D, hD⟩ := k.aux_sym_5632.aux_sym_4124 Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem AuxStruct41.aux_decl_222 (k : AuxStruct41) [AuxNs699 Ω F] (h : AuxNs311 L t) {b : aux_sym_3292 L t} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}
    (hM : AuxNs4937 b.1 M) : M.toAuxStruct285.AuxStruct41 b.1 :=
  k.fld_2705 L Ω F b.1 S M.toAuxStruct285 (k.aux_lem_516 h b) hM.toAuxStruct159

theorem AuxStruct41.aux_sym_21 (k : AuxStruct41) [AuxNs699 Ω F] (h : AuxNs311 L t) (X : Frame Ω F) {b : aux_sym_3292 L t} {S : AuxNs5357 L}
    {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b.1 M) : AuxNs6188 X b.1 M :=
  k.loc.fill L Ω F t h X b S M hM

theorem AuxStruct41.AuxNs336 (k : AuxStruct41) [AuxNs699 Ω F] (h : AuxNs311 L t) {b : aux_sym_3292 L t} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}
    (hM : AuxNs4937 b.1 M) (β : S.aux_sym_10325) {a : F} (ha : a ≠ 0) : ∑ᶠ (x) (_ : M.Over x β), x.aux_sym_61 a =
      M.aux_sym_120 Ω β a + if β ∈ S.aux_decl_114 then M.aux_sym_120 Ω (S.aux_sym_2786 β) a else 0 := by
  obtain ⟨c, hc⟩ := (k.aux_decl_222 h hM).scale β.1 a ha
  obtain ⟨c', hc'⟩ := (k.aux_decl_222 h hM).scale (S.aux_sym_2786 β).1 a ha
  rw [hM.slope β a c c' hc hc', (k.aux_decl_222 h hM).aux_sym_7887 β a c hc, (k.aux_decl_222 h hM).aux_sym_7887 _ a c' hc']

theorem aux_lem_15111 (b : Valuation Ω ℝ≥0) : AuxNs1608 b (⊤ : ValuationSubring F) := fun _ _ => trivial

theorem AuxNs1035.mono {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {Φ Φ' : Finset F} (h : AuxNs1035 M Φ') (hΦ : Φ ⊆ Φ') : AuxNs1035 M Φ :=
  fun u hu => h u (hΦ hu)

theorem aux_lem_28579 (k : AuxStruct41) [AuxNs699 Ω F] {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) : AuxStruct59 M fun _ => 1 := by
  have h : ∀ x : aux_sym_9762 Ω F, x.aux_sym_61 (1 : F) = 0 := fun x => by simpa using k.aux_sym_5632.fld_124 Ω F x 1 one_ne_zero
  refine ⟨fun _ => one_ne_zero, fun β => ⟨fun x _ => Or.inr ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩ <;> simp [h]

end aux_sym_5167.AuxNs6225
