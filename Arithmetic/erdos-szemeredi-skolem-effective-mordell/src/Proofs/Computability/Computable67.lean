module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

theorem aux_lem_28083 (h_step_8058 : polySumDef_25)
    (h_step_303 : auxDef_6753) (h_step_46907 : auxDef_14160) (hRoot : numberFieldAevalDef_2)
    (h_step_25514 : auxDef_8250) (h_step_18518 : auxDef_13589) (h_step_8008 : numberFieldPolyCoeffDef_4)
    (h_step_44460 : numberFieldLogDef_8) (h_step_1523 : numberFieldPolyCoeffDef_8) (h_step_47261 : auxDef_12256)
    (h_step_12518 : auxDef_10524) (h_step_5485 : auxDef_4729) (h_step_4496 : auxDef_3600)
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : auxDef_11647 A C := fun hA hC =>
  h_step_4496 A C h_step_5485 <| h_step_12518 A C (h_step_18518 h_step_303 h_step_46907 hRoot (h_step_25514 h_step_8058)) <|
    h_step_47261 A C h_step_8008 h_step_44460 h_step_1523 hA hC

theorem aux_lem_27578 (h_step_8058 : polySumDef_25)
    (h_step_303 : auxDef_6753) (h_step_46907 : auxDef_14160) (hRoot : numberFieldAevalDef_2)
    (h_step_25514 : auxDef_8250) (h_step_18518 : auxDef_13589) (h_step_8008 : numberFieldPolyCoeffDef_4)
    (h_step_44460 : numberFieldLogDef_8) (h_step_1523 : numberFieldPolyCoeffDef_8) (h_step_47261 : auxDef_12256)
    (h_step_12518 : auxDef_10524) (h_step_5485 : auxDef_4729) (h_step_4496 : auxDef_3600)
    (h_step_38945 : auxDef_2802) (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) :
    auxDef_1607 A C := fun hA hC =>
  h_step_38945 _ _ (aux_lem_28083 h_step_8058 h_step_303 h_step_46907 hRoot h_step_25514 h_step_18518
    h_step_8008 h_step_44460 h_step_1523 h_step_47261 h_step_12518 h_step_5485 h_step_4496 A C hA hC)

private theorem computable_lem_234 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun q : ℕ × ℕ × ℕ => (fun n e d => A (n, e, d)) q.1 q.2.1 q.2.2 :=
  hA.of_eq fun _ => rfl

private theorem computable_lem_305 {C : ℕ × ℕ → ℕ} (hC : Computable C) :
    Computable fun q : ℕ × ℕ => (fun n d => C (n, d)) q.1 q.2 :=
  hC.of_eq fun _ => rfl

theorem aux_lem_6550 (h_step_8058 : polySumDef_25)
    (h_step_303 : auxDef_6753) (h_step_46907 : auxDef_14160) (hRoot : numberFieldAevalDef_2)
    (h_step_25514 : auxDef_8250) (h_step_18518 : auxDef_13589) (h_step_8008 : numberFieldPolyCoeffDef_4)
    (h_step_44460 : numberFieldLogDef_8) (h_step_1523 : numberFieldPolyCoeffDef_8) (h_step_47261 : auxDef_12256)
    (h_step_12518 : auxDef_10524) (h_step_5485 : auxDef_4729) (h_step_4496 : auxDef_3600)
    (h_step_38945 : auxDef_2802) (hComp : computableDef_131) : auxDef_10488 := by
  rintro ⟨A, h_step_30459, hA⟩ ⟨C, h_step_10688, hC⟩
  exact ⟨auxDef_10030 (fun n e d => A (n, e, d)) (fun n d => C (n, d)),
    (hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_lem_234 h_step_30459) (computable_lem_305 h_step_10688)).2.2,
    aux_lem_27578 h_step_8058 h_step_303 h_step_46907 hRoot h_step_25514 h_step_18518 h_step_8008 h_step_44460 h_step_1523
      h_step_47261 h_step_12518 h_step_5485 h_step_4496 h_step_38945 _ _ hA hC⟩

theorem aux_lem_6448 (h_step_8058 : polySumDef_25)
    (h_step_303 : auxDef_6753) (h_step_46907 : auxDef_14160) (hRoot : numberFieldAevalDef_2)
    (h_step_25514 : auxDef_8250) (h_step_18518 : auxDef_13589) (h_step_8008 : numberFieldPolyCoeffDef_4)
    (h_step_44460 : numberFieldLogDef_8) (h_step_1523 : numberFieldPolyCoeffDef_8) (h_step_47261 : auxDef_12256)
    (h_step_12518 : auxDef_10524) (h_step_5485 : auxDef_4729) (h_step_4496 : auxDef_3600)
    (h_step_38945 : auxDef_2802) (hComp : computableDef_131)
    (aux_sym_2782 : computableListDef_2) (h_step_23211 : computableDef_73) : auxDef_10704 :=
  fun hA hC => by
    obtain ⟨B, hBc, hB⟩ := aux_lem_6550 h_step_8058 h_step_303 h_step_46907 hRoot h_step_25514 h_step_18518
      h_step_8008 h_step_44460 h_step_1523 h_step_47261 h_step_12518 h_step_5485 h_step_4496 h_step_38945 hComp hA hC
    exact h_step_23211 aux_sym_2782 B hBc hB

theorem aux_lem_10777 (h_step_8058 : polySumDef_25)
    (h_step_303 : auxDef_6753) (h_step_46907 : auxDef_14160) (hRoot : numberFieldAevalDef_2)
    (h_step_25514 : auxDef_8250) (h_step_18518 : auxDef_13589) (h_step_8008 : numberFieldPolyCoeffDef_4)
    (h_step_44460 : numberFieldLogDef_8) (h_step_1523 : numberFieldPolyCoeffDef_8) (h_step_47261 : auxDef_12256)
    (h_step_12518 : auxDef_10524) (h_step_5485 : auxDef_4729) (h_step_4496 : auxDef_3600)
    (hComp : computableDef_131) (aux_sym_2782 : computableListDef_2)
    (h_step_49823 : computableDef_181) : auxDef_14274 := by
  rintro ⟨A, h_step_30459, hA⟩ ⟨C, h_step_10688, hC⟩
  have hc := hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_lem_234 h_step_30459) (computable_lem_305 h_step_10688)
  exact h_step_49823 aux_sym_2782 _ _ hc.1 hc.2.1
    (aux_lem_28083 h_step_8058 h_step_303 h_step_46907 hRoot h_step_25514 h_step_18518 h_step_8008
      h_step_44460 h_step_1523 h_step_47261 h_step_12518 h_step_5485 h_step_4496 _ _ hA hC)

end aux_sym_5167.AuxNs191.AuxNs380
