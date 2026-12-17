import Proofs.General.AuxLemmas836
import Proofs.General.AuxLemmas734

namespace aux_sym_5167.V.aux_sym_956
open AuxNs4306

theorem aux_lem_16545 : sheafNumberFieldDef_2 :=
  aux_lem_32938 (aux_lem_18422 aux_lem_31357 aux_lem_13368
    aux_lem_29675 aux_lem_2576 aux_lem_660 aux_lem_15098 aux_lem_3695)
    aux_lem_29675 aux_lem_32660 aux_lem_25244 aux_lem_3001

theorem intermediate_field_number_field_ne_zero_lem : AuxNs4531 schemeSheafDef_31 ∧
    (∀ i, matrixDef_191.sheafIdealAlgHomDef schemeSheafDef_31 0 (kaehlerDef_4 i)) ∧
    (∃ (g : ℕ) (d : matrixDef_191.AuxNs484 schemeSheafDef_31)
      (T : Fin matrixDef_191.dim → Fin (matrixDef_191.M + 1)), sheafNumberFieldKaehlerDef g d T kaehlerDef_4) ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      ∃ (P : matrixDef_191.AuxStruct13 (IntermediateField.adjoin ℚ {x})) (ξ : IntermediateField.adjoin ℚ {x}),
        (ξ : F) = x ∧ P.pt ∉ schemeSheafDef_31.support ∧ algHomDef_65 P matrixDef_191.coord ![1, ξ] ∧
          algHomDef_65 P kaehlerDef_4 ![1, ξ] := by
  have aux_sym_7565 := aux_lem_9916
  have aux_sym_4716 := aux_lem_14627 (aux_lem_16908 aux_sym_7565)
  have aux_sym_2968 : AuxNs4531 schemeSheafDef_31 := fun y =>
    ⟨aux_lem_33382 aux_sym_7565 y, aux_lem_26163 aux_sym_7565 aux_sym_4716 y⟩
  obtain ⟨g, d, T, h⟩ := aux_lem_16545 ℚ matrixDef_191 schemeSheafDef_31 aux_sym_2968 _ kaehlerDef_4
  refine ⟨aux_sym_2968, aux_lem_30110 aux_sym_4716, ⟨g, d, T, h.1, h.2.1, h.2.2.2⟩, fun F _ _ x h₀ h₁ => ?_⟩
  obtain ⟨P, s, hs, hP⟩ := aux_lem_24692 aux_sym_7565 F x
  exact ⟨P, _, rfl, aux_lem_3707 aux_sym_4716 _ P s _ hs hP (fun h => h₀ (congrArg Subtype.val h))
    (fun h => h₁ (congrArg Subtype.val h)), aux_lem_21139 _ P s _ hs hP⟩

theorem aux_lem_14687 (G : ℕ → ℕ) (h : auxDef_12152 G) : aux_sym_4157.auxDef_2601 :=
  aux_lem_11604 (aux_lem_5478 aux_lem_16545 G h)

end aux_sym_5167.V.aux_sym_956
