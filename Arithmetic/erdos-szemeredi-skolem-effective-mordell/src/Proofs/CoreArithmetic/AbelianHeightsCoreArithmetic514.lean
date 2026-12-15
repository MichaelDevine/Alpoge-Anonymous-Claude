module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_514 (hAn : IsAnalyticMatrixEqPred) (h_step_hyp_1640 : IsAnalyticAbsExistsPred2)
    (h_step_hyp_15452 : IsMatrixLinearEqPred1578) (h_step_hyp_48186 : IsMatrixLinearEqPred1942)
    (hQP : IsMatrixEqPred70) (h_step_hyp_1060 : IsLinIndepMatrixDerivLtPred) (h_step_hyp_44092 : IsMvpolyPolyFinrankExistsPred114)
    (h_step_hyp_60522 : MvpolyPolyIdealStruct168) (h_zmod_eq_hyp_14 : MvpolyPolyIdealStruct134) (h_step_hyp_52380 : IsMatrixLinearLePred124)
    (h_step_hyp_56286 : IsMatrixLinearLtPred16) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    IsMvpolyPolyMatrixEqPred16 g M hM := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h_step_hyp_56286 M hM
  · exact h_step_hyp_52380 hAn h_step_hyp_1640 (h_step_hyp_15452 hAn) (h_step_hyp_48186 hAn hQP h_step_hyp_1060 h_step_hyp_44092) h_step_hyp_60522 h_zmod_eq_hyp_14 g M hM hg
      (Nat.le_of_dvd hM h2) h2

theorem core_arithmetic_prop_lem_2952 (hAn : IsAnalyticMatrixEqPred) (h_step_hyp_1640 : IsAnalyticAbsExistsPred2)
    (h_step_hyp_15452 : IsMatrixLinearEqPred1578) (h_step_hyp_48186 : IsMatrixLinearEqPred1942)
    (hQP : IsMatrixEqPred70) (h_step_hyp_1060 : IsLinIndepMatrixDerivLtPred) (h_step_hyp_44092 : IsMvpolyPolyFinrankExistsPred114)
    (h_step_hyp_60522 : MvpolyPolyIdealStruct168) (h_zmod_eq_hyp_14 : MvpolyPolyIdealStruct134) (h_step_hyp_52380 : IsMatrixLinearLePred124)
    (h_step_hyp_56286 : IsMatrixLinearLtPred16) (hRI : IsMatrixLinearExistsPred268)
    (h_step_hyp_54766 : IsMatrixLinearExistsPred394) : IsMvpolyPolyMatrixExistsPred118 :=
  hRI (fun _ => ⟨2, two_pos, fun M hM log_height_le_lem_26 =>
    core_arithmetic_prop_lem_514 hAn h_step_hyp_1640 h_step_hyp_15452 h_step_hyp_48186 hQP h_step_hyp_1060 h_step_hyp_44092 h_step_hyp_60522 h_zmod_eq_hyp_14 h_step_hyp_52380 h_step_hyp_56286
      _ M hM log_height_le_lem_26⟩) h_step_hyp_54766

theorem core_arithmetic_prop_lem_820 (hAn : IsAnalyticMatrixEqPred) (h_step_hyp_1640 : IsAnalyticAbsExistsPred2)
    (h_step_hyp_15452 : IsMatrixLinearEqPred1578) (h_step_hyp_48186 : IsMatrixLinearEqPred1942)
    (hQP : IsMatrixEqPred70) (h_step_hyp_1060 : IsLinIndepMatrixDerivLtPred) (h_step_hyp_44092 : IsMvpolyPolyFinrankExistsPred114)
    (h_step_hyp_60522 : MvpolyPolyIdealStruct168) (h_zmod_eq_hyp_14 : MvpolyPolyIdealStruct134) (h_step_hyp_52380 : IsMatrixLinearLePred124)
    (h_step_hyp_56286 : IsMatrixLinearLtPred16) (h_step_hyp_5580 : IsMatrixLinearLtPred22)
    (h_step_hyp_40590 : IsMatrixLinearLtPred58) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    IsMvpolyPolyMatrixExistsPred18 g M hM :=
  h_step_hyp_5580 hAn h_step_hyp_1640 g M hM
    (core_arithmetic_prop_lem_514 hAn h_step_hyp_1640 h_step_hyp_15452 h_step_hyp_48186 hQP h_step_hyp_1060 h_step_hyp_44092 h_step_hyp_60522 h_zmod_eq_hyp_14 h_step_hyp_52380 h_step_hyp_56286
      g M hM h2)
    (h_step_hyp_40590 (h_step_hyp_15452 hAn) g M hM)

end Arithmetic2.AbelianHeights
