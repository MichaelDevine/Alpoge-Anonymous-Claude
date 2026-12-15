import Proofs.MatrixLinear.CoreArithmeticNs3662FinrankEq6

namespace Arithmetic2.CoreArithmeticNs3662

theorem core_arithmetic_eq_lem_24056 : IsArtinGaloisEqPred1656 := by
  intro hR1 h_eq_hyp_1614 h_step_hyp_53930 hN hI hL hC k F _ _ _ _ Φ E
  obtain ⟨γ, hγ⟩ := hR1 k F
  have h0 := (hγ 0).2
  rw [h_eq_hyp_1614 k F Φ 0, sub_zero, finrank_eq_lem_6 hN hI hC] at h0
  have hd : (0 : SchemesCurvesNs8 k F).deg_ne_lem = 0 := by unfold SchemesCurvesNs8.deg_ne_lem; simp
  rw [hd] at h0
  have hg : (genus k F : ℤ) = γ := by
    unfold genus
    rw [h_step_hyp_53930 k F Φ]
    push_cast at h0
    linarith
  have hE := (hγ E).2
  rw [h_eq_hyp_1614 k F Φ E] at hE
  rw [hg]
  exact hE

end Arithmetic2.CoreArithmeticNs3662
