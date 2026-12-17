module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly68
public import Proofs.Calculus.TracePrimeDeriv
public import Proofs.Computability.ComputableDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_956
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs4306

theorem aux_lem_10900 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : Lift G (aux_sym_1727 G) :=
  ⟨hG, fun b => by simpa using hG.aux_sym_1554 (i := 1) (by norm_num) b⟩

theorem aux_lem_25870 (generator : auxDef_5451)
    (comparison : auxDef_4994) {G : ℕ → ℕ} (hG : aux_sym_8606 G) :
    intermediateFieldNumberFieldFinrankDef_41 (aux_sym_1727 G) ∧ sheafNumberFieldMvpolyDef_4 (aux_sym_1727 G) := by
  have gb := hG.aux_lem_28837 0 fun _ h => generator _ _ h
  have aux_sym_4323 := hG.aux_lem_28837 1 fun _ h => comparison _ _ h (gb.at hG 1)
  have top : ∀ b, (aux_sym_1727 G)^[99 ^ 0] b ≤ aux_sym_1727 G b := fun b => by
    rw [pow_zero, Function.iterate_one]
  exact ⟨(gb.next hG) _ top, (aux_sym_4323.next hG) _ top⟩

theorem aux_lem_9728 (generator : auxDef_5451) (comparison : auxDef_4994)
    (aux_sym_7556 : auxDef_2776) (bound : auxDef_1397) (aux_sym_10633 : sheafNumberFieldDef_3)
    (wedge : kaehlerAlgHomSumDef) (aux_sym_4531 : numberFieldDerivationLinearMapDef) (points : numberFieldAlgHomSubalgebraDef)
    (value : sheafNumberFieldMvpolyDef_5) (aux_sym_1529 : computableDef_3) (aux_sym_7928 : computableDef_40)
    (aux_sym_4663 : computableDef_67) (weak : AuxNs890.auxDef_190) (aux_sym_8652 : AuxNs890.aux_sym_6479) :
    computableDef_12 := by
  obtain ⟨aux_sym_10449, -, aux_sym_8248⟩ := aux_sym_7928
  obtain ⟨aux_sym_7356, -, aux_sym_7758⟩ := aux_sym_4663
  have hw := aux_sym_10449.aux_sym_1727
  have hs := aux_sym_7356.aux_sym_1727
  obtain ⟨h_step_20102, h_step_54554⟩ := aux_lem_25870 generator comparison aux_sym_10449
  obtain ⟨h_step_36721, h_step_716⟩ := aux_lem_25870 generator comparison aux_sym_7356
  have lw : AuxNs32.AuxNs263 AuxNs890.auxDef_9936 := (aux_sym_8248 _ fun b => by
    simpa [AuxNs890.auxDef_9936] using aux_sym_10449.aux_sym_1554 (i := 0) (by norm_num) b).aux_sym_5867.1
  have aux_sym_2767 : AuxNs32.AuxNs263 AuxNs890.auxDef_1633 := (aux_sym_7758 _ fun b => by
    simpa [AuxNs890.auxDef_1633] using aux_sym_7356.aux_sym_1554 (i := 0) (by norm_num) b).weak.aux_sym_5867.1
  have f := aux_sym_7556 aux_sym_10633 wedge
  exact ⟨⟨aux_sym_1529 _ aux_sym_8652.1,
      (bound aux_sym_4531 points value f _ _ (aux_lem_10900 hs) aux_sym_2767 h_step_36721 h_step_716).1 aux_sym_8652.2.1⟩,
    aux_sym_1529 _ weak.1,
    (bound aux_sym_4531 points value f _ _ (aux_lem_10900 hw) lw h_step_20102 h_step_54554).2 weak.2.1⟩

theorem aux_lem_24163 (model : auxDef_3137)
    (trdeg : numberFieldDef_217) (aux_sym_1170 : derivationDef_58)
    (evaluation : numberFieldDerivationMatrixDef_2) (aux_sym_6468 : matrixDetSumDef_7) (aux_sym_1529 : computableDef_3)
    (aux_sym_7928 : computableDef_40) (weak : AuxNs890.auxDef_190) : computableDef_79 := by
  obtain ⟨aux_sym_10449, -, aux_sym_8248⟩ := aux_sym_7928
  have hw := aux_sym_10449.aux_sym_1727
  have aux_sym_5867 := (aux_sym_8248 _ fun b => by simpa using aux_sym_10449.aux_sym_1554 (i := 0) (by norm_num) b).aux_sym_5867
  exact ⟨aux_sym_1529 _ weak.1, model trdeg aux_sym_1170 evaluation aux_sym_6468 _ _ (aux_lem_10900 hw)
    aux_sym_5867.1 aux_sym_5867.2.2.2.2.2.2.2.1 aux_sym_5867.2.2.1 weak.2.2.2.1⟩

theorem aux_lem_31650 (sized : auxDef_1564) (aux_sym_1882 : sheafNumberFieldDef)
    (rank : auxDef_12092) (h_step_49080 : auxDef_9275) (dense : auxDef_5427)
    (parameters : numberFieldKaehlerAlgHomDef_2) (aux_sym_9504 : auxDef_6220)
    (h : computableDef_12) : sheafNumberFieldFinrankDef_2 :=
  aux_sym_9504 (sized aux_sym_1882 rank h_step_49080 dense parameters) _ h.1.2

theorem aux_lem_7185 (aux_sym_9504 : auxDef_3424)
    (h : computableDef_79) : numberFieldDef_83 :=
  aux_sym_9504 _ h.2

end aux_sym_5167.V.aux_sym_956
