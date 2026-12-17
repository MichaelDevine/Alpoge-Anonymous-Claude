module
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_4130 (hAn : matrixComplexDef_198) (h_step_1423 : measureComplexDef_3)
    (h_step_13641 : auxDef_11246) (h_step_42634 : auxDef_13691)
    (hQP : matrixComplexExpDef_31) (h_step_877 : matrixLinIndepComplexDef) (h_step_38945 : mvpolyMatrixFinrankDef)
    (h_step_53560 : numberFieldMvpolyIdealDef_12) (h_step_12015 : mvpolyIdealComplexDef_52) (h_step_46356 : auxDef_11222)
    (h_step_49823 : auxDef_3191) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    numberFieldMvpolyMatrixDef_58 g M hM := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h_step_49823 M hM
  · exact h_step_46356 hAn h_step_1423 (h_step_13641 hAn) (h_step_42634 hAn hQP h_step_877 h_step_38945) h_step_53560 h_step_12015 g M hM hg
      (Nat.le_of_dvd hM h2) h2

theorem aux_lem_25170 (hAn : matrixComplexDef_198) (h_step_1423 : measureComplexDef_3)
    (h_step_13641 : auxDef_11246) (h_step_42634 : auxDef_13691)
    (hQP : matrixComplexExpDef_31) (h_step_877 : matrixLinIndepComplexDef) (h_step_38945 : mvpolyMatrixFinrankDef)
    (h_step_53560 : numberFieldMvpolyIdealDef_12) (h_step_12015 : mvpolyIdealComplexDef_52) (h_step_46356 : auxDef_11222)
    (h_step_49823 : auxDef_3191) (hRI : auxDef_6604)
    (h_step_48495 : auxDef_9123) : numberFieldMvpolyMatrixDef_46 :=
  hRI (fun _ => ⟨2, two_pos, fun M hM aux_sym_2075 =>
    aux_lem_4130 hAn h_step_1423 h_step_13641 h_step_42634 hQP h_step_877 h_step_38945 h_step_53560 h_step_12015 h_step_46356 h_step_49823
      _ M hM aux_sym_2075⟩) h_step_48495

theorem aux_lem_6932 (hAn : matrixComplexDef_198) (h_step_1423 : measureComplexDef_3)
    (h_step_13641 : auxDef_11246) (h_step_42634 : auxDef_13691)
    (hQP : matrixComplexExpDef_31) (h_step_877 : matrixLinIndepComplexDef) (h_step_38945 : mvpolyMatrixFinrankDef)
    (h_step_53560 : numberFieldMvpolyIdealDef_12) (h_step_12015 : mvpolyIdealComplexDef_52) (h_step_46356 : auxDef_11222)
    (h_step_49823 : auxDef_3191) (h_step_4894 : auxDef_4009)
    (h_step_35870 : auxDef_10497) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    numberFieldMvpolyMatrixDef_8 g M hM :=
  h_step_4894 hAn h_step_1423 g M hM
    (aux_lem_4130 hAn h_step_1423 h_step_13641 h_step_42634 hQP h_step_877 h_step_38945 h_step_53560 h_step_12015 h_step_46356 h_step_49823
      g M hM h2)
    (h_step_35870 (h_step_13641 hAn) g M hM)

end aux_sym_5167.aux_sym_6953
