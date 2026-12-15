module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

public section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MatrixLinearNs2248

private theorem card_eq_zero_lem_42 (hloc : PolynomialRingsStruct38.{u})
    (hlift : PolynomialRingsStruct112.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B] {C : MatrixLinearNs2248 ι B} {j : ℕ}
    {d₀ : ℤ} (hC : C.IsMatrixLinearExistsPred138 j d₀) {n : ℕ} {m : ℤ}
    {w : Finset ι → Fin (C.rank (j + 1)) → matrixLinearDef_856 ι B} (hn : 1 ≤ n) (hw : CoreArithmeticNs2174 n w)
    (h_step_hyp_18508 : CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef (j + 1) m) w) (hw0 : C.matrixLinearDef_1014 j w = 0)
    (J : Finset ι) :
    ∃ v : Fin (C.rank (j + 2)) → matrixLinearDef_856 ι B, (J.card ≠ n → v = 0) ∧
      (∀ l, ConvexMeasureConeNs26 J (v l)) ∧ (∀ l, IsSuppCoeffSumMemPred (C.mvpolyPolySubmoduleDef (j + 2) m l) (v l)) ∧
      ((C.diff (j + 1)).map (mvpolyPolyDef_992 ι B)).mulVec v = w J := by
  by_cases matrix_eq_zero_lem_168 : J.card = n
  · obtain ⟨v, h_step_hyp_5540, core_arithmetic_eq_lem_15176⟩ := hloc ι B C j d₀ hC J (Finset.card_pos.1 (by omega)) m (w J)
      (hw.convex_measure_prop_lem_1182 J) (h_step_hyp_18508 J) (congrFun hw0 J)
    obtain ⟨v', h_step_hyp_35578, h_step_hyp_51190, hv'⟩ := hlift ι B C (j + 1) J m v h_step_hyp_5540 (core_arithmetic_eq_lem_15176 ▸ h_step_hyp_18508 J)
    exact ⟨v', fun h => absurd matrix_eq_zero_lem_168 h, h_step_hyp_35578, h_step_hyp_51190, hv'.trans core_arithmetic_eq_lem_15176⟩
  · have h_ideal_hyp_148 : w J = 0 := not_imp_comm.1 (hw.card_eq J) matrix_eq_zero_lem_168
    refine ⟨0, fun _ => rfl, fun l => ?_, fun l => ?_, by simp [h_ideal_hyp_148]⟩ <;>
      simp [ConvexMeasureConeNs26, IsSuppCoeffSumMemPred]

theorem combinatorics_graph_eq_lem_1162 : IsPolynomialRingsEqPred570 := by
  intro hloc hlift ι B _ _ _ C j d₀ hC n m w hn hw h_step_hyp_18508 hw0
  choose v abs_sum_le_lem_246 h_step_hyp_5540 h_step_hyp_46954 core_arithmetic_eq_lem_15176 using card_eq_zero_lem_42 hloc hlift hC hn hw h_step_hyp_18508 hw0
  exact ⟨v, ⟨fun J matrix_eq_zero_lem_168 => not_imp_comm.1 (abs_sum_le_lem_246 J) matrix_eq_zero_lem_168, h_step_hyp_5540⟩, h_step_hyp_46954, funext core_arithmetic_eq_lem_15176⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs8
