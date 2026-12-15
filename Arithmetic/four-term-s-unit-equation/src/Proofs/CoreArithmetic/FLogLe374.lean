import Proofs.WittSubspace.FLogNorm

namespace Arithmetic2.F
open NumberField

theorem log_le_lem_374 (hL : IsLogLePred30) (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ AbcStatement.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem core_arithmetic_ne_zero_lem_788 : IsWittSubspaceEqPred1098 := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have h_ne_zero_hyp_1154 : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, h_tot_deg_le_hyp_96⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : AbcStatement.ht Y ≤ AbcStatement.ht X + 3 * Real.log 2 := h_tot_deg_le_hyp_96 ▸ log_le_lem_374 hL F X
  have h_step_hyp_3866 : IsSuppAbsLePred X = -(Y ^ 2) + 1 := by
    rw [h_tot_deg_le_hyp_96]; simp only [IsSuppAbsLePred]; field_simp; ring
  have h_mem_hyp_2592 : Y ^ 2 = -(IsSuppAbsLePred X) + 1 := by rw [h_step_hyp_3866]; ring
  have h_le_hyp_11368 : Y + 1 = 2 * (X + 1)⁻¹ := by rw [h_tot_deg_le_hyp_96]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [h_le_hyp_11368]; field_simp; ring
  have h_log_le_hyp_1170 : AbcStatement.ht X ≤ AbcStatement.ht Y + 3 * Real.log 2 := hXY ▸ log_le_lem_374 hL F Y
  have S := (hL F Y).2.2.2.1
  have PolynomialRingsNs994 := (hL F (-(Y ^ 2))).1
  have PolynomialRingsNs2000 := (hL F (Y ^ 2)).2.2.2.2
  have PolynomialRingsNs1990 := (hL F (-(IsSuppAbsLePred X))).1
  have MatrixLinearNs1474 := (hL F (IsSuppAbsLePred X)).2.2.2.2
  rw [← h_step_hyp_3866] at PolynomialRingsNs994
  rw [← h_mem_hyp_2592] at PolynomialRingsNs1990
  constructor <;> linarith

end Arithmetic2.F
