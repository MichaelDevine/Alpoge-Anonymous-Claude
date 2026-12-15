import Proofs.WittSubspace.OneWittSubspaceNs76
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510
import Proofs.AbelianHeights.AllDegreesFormLogLe490

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.One
open PlacedTensorLiouville NumberField Module Arithmetic2.AllDegreesForm Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

namespace CoreArithmeticNs2094

theorem card_eq_lem_546 (r : ℕ) : Fintype.card (WittSubspaceNs76 r) = 3 * (r ^ 2 + 1) := by
  simp [WittSubspaceNs76, Fintype.card_prod, Fintype.card_option]

theorem card_eq_lem_280 (r : ℕ) : Fintype.card (CoreArithmeticNs2806 r) = 2 + 9 * (r ^ 2 + 1) := by
  simp [CoreArithmeticNs2806, WittSubspaceNs76, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

theorem core_arithmetic_le_lem_1630 (t : ℕ) : IsConvexMeasureLePred64 (t + 1) = 18 * (t + 2) := by
  unfold IsConvexMeasureLePred64 wittSubspaceDef_336
  ring

theorem core_arithmetic_le_lem_3070 (t : ℕ) :
    order t ≤ wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) := by
  have hs : 0 < wittSubspaceDef_768 3 := by norm_num [wittSubspaceDef_768, wittSubspaceDef_688, wittSubspaceDef_62, wittSubspaceDef_584]
  have h : 1 ≤ IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) := by
    unfold IsCoeffNatDegTotDegLePred WittSubspaceNs70.MatrixLinearNs1090
    exact Nat.mul_pos (by positivity) (by omega)
  unfold order wittSubspaceDef_902
  exact Nat.le_mul_of_pos_right _ h

theorem core_arithmetic_le_lem_790 (t : ℕ) : count_2 t ≤ degree_2 t := by
  have h1 := core_arithmetic_le_lem_3070 t
  have h0 : 1 ≤ order t := by unfold order; omega
  have hm : 1 ≤ IsConvexMeasureLePred64 t := by simp only [IsConvexMeasureLePred64, wittSubspaceDef_336]; omega
  have hq : 1 ≤ IsConvexMeasureLePred64 t ^ 2 := Nat.one_le_pow _ _ hm
  have he : 1 ≤ wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) := le_trans h0 h1
  have linear_recurrence_eq_lem_486 := Nat.mul_le_mul_left (IsConvexMeasureLePred64 t ^ 2) he
  have linear_recurrence_eq_lem_500 := Nat.mul_le_mul_right (wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t))) hq
  unfold count_2 degree_2
  apply max_le <;> nlinarith

theorem card_le_lem_1032 (t : ℕ) : Fintype.card (CoreArithmeticNs2806 (IsConvexMeasureLePred64 (t + 1))) ≤ count_2 (t + 1) := by
  rw [card_eq_lem_280, core_arithmetic_le_lem_1630]
  unfold count_2
  refine le_trans ?_ (le_max_left _ _)
  rw [core_arithmetic_le_lem_1630]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_le_lem_776 (t : ℕ) : Fintype.card (WittSubspaceNs76 (IsConvexMeasureLePred64 (t + 1))) ≤ count_2 (t + 1) := by
  rw [card_eq_lem_546, core_arithmetic_le_lem_1630]
  unfold count_2
  refine le_trans ?_ (le_max_left _ _)
  rw [core_arithmetic_le_lem_1630]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_le_lem_124 (t : ℕ) :
    Fintype.card (WittSubspaceNs76 (IsConvexMeasureLePred64 (t + 1))) * (Fintype.card Unit + 1) ≤ count_2 (t + 1) := by
  rw [card_eq_lem_546, Fintype.card_unit, core_arithmetic_le_lem_1630]
  unfold count_2
  refine le_trans ?_ (le_max_left _ _)
  rw [core_arithmetic_le_lem_1630]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem finrank_log_eq_lem_6 (t : ℕ) (F : Type) [Field F] [NumberField F] :
    (artin_galois_eq_lem_56 (t + 1) : ℝ) * idealFinrankLogDef_2 (order (t + 1)) F =
      (wittSubspaceDef_136 t : ℝ) * ((1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F) := by
  simp only [idealFinrankLogDef_2, wittSubspaceDef_136]
  push_cast
  ring

theorem core_arithmetic_le_lem_6754 (u N h : ℝ) (hu : 0 < u) (hN : (1 + 1 / u) * N ≤ h) : N ≤ (1 - 1 / (u + 1)) * h := by
  have hc : 0 ≤ 1 - 1 / (u + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have e : (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) = N := by
    field_simp
    ring
  calc N = (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) := e.symm
    _ ≤ (1 - 1 / (u + 1)) * h := mul_le_mul_of_nonneg_left hN hc

end CoreArithmeticNs2094

open CoreArithmeticNs2094 in
theorem discr_finrank_log_eq_lem : CoreArithmeticNs2094 := by
  intro hcov E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have h_log_abs_hyp_20 : Real.log |(discr F : ℝ)| / finrank ℚ F = discrFinrankLogDef_4 F := rfl
  rw [h_log_abs_hyp_20] at hlt
  push_cast at hlt
  set l : ℝ := 1 + Real.log (finrank ℚ F)
  set L : ℝ := discrFinrankLogDef_4 F
  set D : ℝ := (wittSubspaceDef_136 t : ℝ)
  set K : ℝ := (C t (degree_2 (t + 1)) : ℝ)
  have hN := log_le_lem_490 x
  have hL : 0 ≤ L := log_le_lem_1510 F
  have hd : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : l ^ 2 ≤ l ^ E t := pow_le_pow_right₀ hd (hE t)
  have h_step_hyp_61424 : 0 ≤ l ^ 2 := by positivity
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) * AbcStatement.logarithmicRadical x := mul_nonneg (by positivity) hN
  have hDL : 0 ≤ D * L := mul_nonneg hD0 hL
  have hDX : D * l ^ 2 ≤ D * l ^ E t := mul_le_mul_of_nonneg_left hX hD0
  have hKX : 0 ≤ K * l ^ E t := mul_nonneg hK0 (le_trans h_step_hyp_61424 hX)
  have h_step_hyp_15220 : AbcStatement.logarithmicRadical x ≤ (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) * AbcStatement.ht x := by
    push_cast
    exact core_arithmetic_le_lem_6754 _ _ _ hu (by nlinarith)
  have hsize : (artin_galois_eq_lem_56 (t + 1) : ℝ) * idealFinrankLogDef_2 (order (t + 1)) F ≤ AbcStatement.ht x := by
    rw [finrank_log_eq_lem_6]
    nlinarith
  obtain ⟨c, h_cont_hyp_188, h_step_hyp_45128, hgen⟩ := hcov F x (t + 1) hx0 hx1 hsize h_step_hyp_15220
  have hθ := hC t F (CoreArithmeticNs2806 (IsConvexMeasureLePred64 (t + 1))) (WittSubspaceNs76 (IsConvexMeasureLePred64 (t + 1))) (WittSubspaceNs76 (IsConvexMeasureLePred64 (t + 1))) Unit (degree_2 (t + 1)) c
    Sum.inl (card_le_lem_1032 t) (card_le_lem_776 t) (card_le_lem_124 t) (core_arithmetic_le_lem_790 (t + 1)) h_step_hyp_45128 hgen
  nlinarith

end Arithmetic2.Flat.One
