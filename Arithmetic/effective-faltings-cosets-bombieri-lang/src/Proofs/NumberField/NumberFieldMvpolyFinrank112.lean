import Proofs.NumberField.NumberFieldPlaceMvpoly19
import Proofs.NumberField.NumberFieldMvpolyMatrix6
import Proofs.NumberField.NumberFieldFinrankRingHomLe
import Proofs.Measure.MeasureNumberFieldPlace5
import Proofs.NumberField.NumberFieldIdealLogEq
import Proofs.NumberField.NumberFieldPlaceFinrankEq14
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe3

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

theorem aux_lem_8270 (h_step_28934 : numberFieldDef_80) (aux_sym_9300 : AuxNs5622) (hB : AuxNs4149) (hN : numberFieldMvpolyFinrankDef_103)
    (hL : numberFieldMvpolyFinrankDef_32) (hA : numberFieldMvpolyFinrankDef_115) : numberFieldFinrankDef_95 auxDef_4765 := by
  intro F _ _ d q r K' hd hq hr G hG hsq B hB0 h_step_36023 a b hb hab h_step_34892
  subst hd
  obtain ⟨R, hR⟩ := h_step_28934 F q r G B a b hq hr hG hsq hB0 h_step_36023 hb hab
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554⟩ := hB F q r G B a b R hq hr hB0 hR h_step_34892
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := hN F q r G B a b R hq hr hB0 hR h_step_34892
  refine ⟨aux_sym_4157.ht ((a : F) / b), R.aux_sym_198 G, R.fld_1189, R.aux_sym_8073, R.fld_1899, R.aux_decl_251 G,
    aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F, R.aux_sym_2772 G K', le_rfl, ?_⟩
  have hle : (0 : ℝ) ≤ auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B) := by
    have : (1 : ℝ) ≤ aux_sym_7133 F := aux_le_lem_4573 F
    positivity
  exact {
    rel := aux_sym_9300 F q r K' G B a b R hR
    aux_sym_5556 := hR.aux_sym_5556
    coeff := h1
    aux_sym_8326 := ⟨R.aux_sym_1869, R.poly_fld_12, R.poly_fld_8, rfl, hR.aux_sym_8326⟩
    ne := ⟨hR.fld_798.1, hR.fld_798.2.1, hR.fld_798.2.2.1, h7, aux_sym_10106⟩
    const := ⟨h2, h3, h4, h5⟩
    small := ⟨hle, h_step_34892⟩
    point := ⟨h_step_21241, h_step_256⟩
    norm_a := h_step_42554
    mean := ⟨n1, aux_sym_6544⟩
    beta := aux_sym_1186
    core := aux_sym_9071
    lead := hL F q r K' G B a b R hq hr hB0 hR h_step_34892
    all := hA F q r K' G B a b R hq hr hB0 hR h_step_34892 }

theorem aux_lem_19856 (h_step_10557 : numberFieldPlaceFinrankDef_33) (hPL : numberFieldPlaceFinrankDef_81) (hSC : AuxNs5858)
    (hSA : AuxNs4181) (aux_sym_10652 : mvpolyDef_58) (h_step_46992 : numberFieldMvpolyLogDef_3) (h_step_47409 : numberFieldMvpolyPolyDef_19) (hTS : AuxNs4851)
    (h_step_29015 : numberFieldMvpolyDef_2) (h_step_38269 : numberFieldFinrankLogDef_116) (h_step_27543 : AuxNs1212) (h_step_41594 : AuxNs1152)
    (h_step_26073 : AuxNs4324) (hRE : AuxNs5835) (aux_sym_9300 : AuxNs5622) (hB : AuxNs4149) (hN : AuxNs1059)
    (hL : AuxNs5218) (hA : AuxNs4885) : numberFieldFinrankDef_95 auxDef_4765 :=
  aux_lem_8270
    (hRE (h_step_26073 h_step_10557 hPL hSC hSA h_step_46992 aux_lem_7820) h_step_47409 hSA aux_sym_10652 hTS h_step_29015 h_step_38269 h_step_27543 (AuxNs3475 aux_lem_18237 aux_lem_23573 aux_lem_7820) aux_sym_1393)
    aux_sym_9300 hB (hN h_step_41594 aux_lem_7820) (hL aux_lem_7820) (hA h_step_41594 aux_lem_7820)

end aux_sym_5167.AuxNs477
