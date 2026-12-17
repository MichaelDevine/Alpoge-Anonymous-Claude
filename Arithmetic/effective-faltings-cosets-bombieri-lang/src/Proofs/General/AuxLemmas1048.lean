module
public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open aux_sym_4157

theorem aux_lem_32018 (h_step_47016 : auxDef_8874) (h_step_19766 : numberFieldDef_217)
    (h_step_10585 : derivationDef_58) (h_step_54047 : numberFieldDerivationMatrixDef_2) (hLog : matrixDetSumDef_7)
    (h_step_10895 : auxDef_3084) (h_step_12801 : numberFieldAlgHomSubalgebraDef_2) : numberFieldDef_83 := by
  intro k _ _ V n hn Y hY F _ _ _
  obtain ⟨A, hA, hE⟩ := h_step_10895 h_step_47016 h_step_19766 h_step_10585 h_step_54047 hLog k V.auxDef_212 n Y hn hY F
  exact h_step_12801 k V F A hA hE

theorem aux_lem_19547 (h_step_51424 : localizationDef_6) (h_step_42384 : auxDef_5759)
    (hDiv : subalgebraDef_36) (h_step_31185 : kaehlerSubalgebraSumDef) (h_step_7842 : auxDef_9994)
    (h_step_3579 : auxDef_1895) : subalgebraDef_18 :=
  h_step_3579 (h_step_42384 h_step_51424) hDiv h_step_31185 h_step_7842

theorem aux_lem_2167 {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {S T : Set K}
    (hST : S ⊆ T) {ω : PluriFormInternal k K n m} (hω : auxDef_11757 k n m S ω) :
    auxDef_11757 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => hST (hc a), fun a e i => hST (hz a e i), rfl⟩

theorem aux_lem_8130 (h_step_11635 : algHomSubalgebraDef_4) (hMod : auxDef_7471)
    (h_step_24630 : algHomSubalgebraDef_9) (h_step_3579 : subalgebraDef_18) (h_step_23016 : numberFieldDef_83) :
    auxDef_8873 := by
  intro k _ _ V n hn h_step_13020 F _ _ _
  obtain ⟨hT, m, ω, h_step_23585, hω⟩ := h_step_13020
  obtain ⟨J, A, hA, hcov⟩ := h_step_11635 k V.auxDef_212 n hT (hMod k V)
  obtain ⟨Y, hY⟩ := h_step_24630 k V.auxDef_212 (hMod k V) J A (fun j => (hA j).1) hcov
  refine h_step_23016 k V n hn Y ⟨hT, m, ω, h_step_23585, fun i b q => ?_⟩ F
  obtain ⟨j, p, hp⟩ := hY b q
  exact aux_lem_2167 hp (h_step_3579 k _ n m (A j) (hA j) hT (ω i) (hω i) p)

theorem aux_lem_19005 (hMod : auxDef_7471) (aux_sym_5794 : algHomDef_266)
    (h_step_23016 : numberFieldDef_83) : numberFieldDef_14 := by
  intro k _ _ V n hn h_step_13020 F _ _ _
  obtain ⟨hT, m, ω, h_step_23585, hω⟩ := h_step_13020
  obtain ⟨Y, hY⟩ := aux_sym_5794 k V.auxDef_212 n m (n + 1) ω (hMod k V) hω
  exact h_step_23016 k V n hn Y ⟨hT, m, ω, h_step_23585, hY⟩ F

theorem aux_lem_27190 (h_step_47016 : auxDef_8874) (h_step_11635 : algHomSubalgebraDef_4)
    (h_step_19766 : numberFieldDef_217) (h_step_10585 : derivationDef_58) (h_step_54047 : numberFieldDerivationMatrixDef_2)
    (hLog : matrixDetSumDef_7) (h_step_10895 : auxDef_3084) (h_step_12801 : numberFieldAlgHomSubalgebraDef_2)
    (hMod : auxDef_7471) (h_step_24630 : algHomSubalgebraDef_9) (h_step_51424 : localizationDef_6)
    (h_step_42384 : auxDef_5759) (hDiv : subalgebraDef_36) (h_step_31185 : kaehlerSubalgebraSumDef)
    (h_step_7842 : auxDef_9994) (h_step_3579 : auxDef_1895) : auxDef_8873 :=
  aux_lem_8130 h_step_11635 hMod h_step_24630
    (aux_lem_19547 h_step_51424 h_step_42384 hDiv h_step_31185 h_step_7842 h_step_3579)
    (aux_lem_32018 h_step_47016 h_step_19766 h_step_10585 h_step_54047 hLog h_step_10895 h_step_12801)

end aux_sym_5167.V.aux_sym_956
