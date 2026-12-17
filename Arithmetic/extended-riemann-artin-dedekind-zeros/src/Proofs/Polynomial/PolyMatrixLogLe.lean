module

public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Polynomial.PolyMatrixDet57
public import Proofs.Polynomial.PolyMatrixDetEq34
public import Proofs.Matrix.MatrixSubmoduleLogEq
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Matrix.MatrixEnnrealEqZero2
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Matrix.MatrixDetSubmoduleEq23

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

theorem log_le_lem_387 {H : ℕ} (hH : 1 ≤ H) :
    Real.log (4 * H) ≤ 2 * Real.log (2 * H) := by
  have h_step_47210 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [← Real.log_rpow (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith

theorem log_le_lem_305 {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    Real.log (((4 * H) ^ n : ℕ) : ℝ) ≤ n * (2 * Real.log (2 * H)) := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (log_le_lem_387 hH) (Nat.cast_nonneg n)

theorem aux_le_lem_7074 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (U h_step_3945 : Fin k → Fin (2 * b) → A.M.Sub Unit),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b →
    (∀ v, Monotone (U v)) → (∀ v, Monotone (h_step_3945 v)) → (∀ v m, h_step_3945 v m ≤ U v m) →
    (∀ v m, A.AuxNs457 (U v m)) → (∀ v m, A.AuxNs457 (h_step_3945 v m)) →
      |AuxNs5395 node d b (auxDef_7028 U) - AuxNs5395 node d b (auxDef_7028 h_step_3945)| ≤
        (aux_sym_3844.aux_sym_6360 (auxDef_7028 U) - aux_sym_3844.aux_sym_6360 (auxDef_7028 h_step_3945)) * (C * k * b * Real.log (2 * H)) +
          C * aux_sym_9945 (6 * k * b) := by
  refine ⟨40, ?_⟩
  intro A d k node H b U h_step_3945 hinj hH hn _hb hU hU'' hle hW h_step_36139
  classical
  have h_step_11801 : A.AuxNs457 (auxDef_7028 U) := aux_sym_279.aux_lem_31152 fun v => aux_sym_279.aux_lem_25029 fun m => hW v m
  have h_step_14632 : A.AuxNs457 (auxDef_7028 h_step_3945) := aux_sym_279.aux_lem_31152 fun v => aux_sym_279.aux_lem_25029 fun m => h_step_36139 v m
  have h_step_29619 : auxDef_7028 h_step_3945 ≤ auxDef_7028 U := AuxStruct26.Sub.aux_le_lem_84 fun v => aux_sym_10033.aux_le_lem_1151 fun m => hle v m
  obtain ⟨h_step_9001, h_step_24441⟩ := aux_eq_lem_10930 node hinj b hU
  obtain ⟨h_step_41837, h_step_38442⟩ := aux_eq_lem_10930 node hinj b hU''
  have h_step_27727 : A.AuxNs457 (pull node b (auxDef_7028 U)) := aux_sym_279.of_matrix_lem_107 _ h_step_11801
  have h_step_7739 : A.AuxNs457 (pull node b (auxDef_7028 h_step_3945)) := aux_sym_279.of_matrix_lem_107 _ h_step_14632
  have h_step_53244 : pull node b (auxDef_7028 h_step_3945) ≤ pull node b (auxDef_7028 U) := AuxStruct26.Sub.aux_lem_427 _ h_step_29619
  have h_step_208 : matrixDef_16 (aux_sym_9362 ℚ (aux_sym_5800 node b)) (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := aux_le_lem_8684 node hH hn b x y
    simp only [aux_sym_9362, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have h_step_38920 : matrixDef_16 (aux_sym_9362 ℚ (aux_sym_2849 node b)) (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := aux_le_lem_3752 node hH hn b x y
    simp only [aux_sym_9362, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have h_step_20593 : 1 ≤ (4 * H) ^ (20 * k * b) := Nat.one_le_pow _ _ (by omega)
  have h_step_29161 : 1 ≤ (4 * H) ^ (6 * k * b) := Nat.one_le_pow _ _ (by omega)
  have aux_sym_7677 := aux_sym_9833.log_card_le_of_matrix_lem_6 d h_step_11801 h_step_14632 h_step_29619 (aux_sym_5800 node b) (matrix_injective_lem_7 node hinj b) h_step_20593 h_step_208
  have h_step_10205 := aux_sym_9833.log_card_le_of_matrix_lem_6 d h_step_27727 h_step_7739 h_step_53244 (aux_sym_2849 node b) (matrix_injective_lem_17 node hinj b) h_step_29161 h_step_38920
  have h_step_20903 : aux_sym_279.aux_sym_4418 (aux_sym_5800 node b) (auxDef_7028 U) = pull node b (auxDef_7028 U) := h_step_9001
  have h_step_25171 : aux_sym_279.aux_sym_4418 (aux_sym_5800 node b) (auxDef_7028 h_step_3945) = pull node b (auxDef_7028 h_step_3945) := h_step_41837
  have h_step_43384 : aux_sym_279.aux_sym_4418 (aux_sym_2849 node b) (pull node b (auxDef_7028 U)) = auxDef_7028 U := h_step_24441
  have h_step_34340 : aux_sym_279.aux_sym_4418 (aux_sym_2849 node b) (pull node b (auxDef_7028 h_step_3945)) = auxDef_7028 h_step_3945 := h_step_38442
  rw [h_step_20903, h_step_25171] at aux_sym_7677
  rw [h_step_43384, h_step_34340] at h_step_10205
  have h_step_3456 : aux_sym_3844.aux_sym_6360 (pull node b (auxDef_7028 U)) = aux_sym_3844.aux_sym_6360 (auxDef_7028 U) := by
    rw [← AuxNs5466.eq_of_matrix_lem_280 (matrix_injective_lem_17 node hinj b), h_step_43384]
  have h_step_54151 : aux_sym_3844.aux_sym_6360 (pull node b (auxDef_7028 h_step_3945)) = aux_sym_3844.aux_sym_6360 (auxDef_7028 h_step_3945) := by
    rw [← AuxNs5466.eq_of_matrix_lem_280 (matrix_injective_lem_17 node hinj b), h_step_34340]
  rw [h_step_3456, h_step_54151] at h_step_10205
  have hcard : Fintype.card (Fin (2 * b) × Fin k) + 2 * Fintype.card (Fin (2 * b) × Fin k) = 6 * k * b := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at aux_sym_7677 h_step_10205
  have hD : 0 ≤ aux_sym_3844.aux_sym_6360 (auxDef_7028 U) - aux_sym_3844.aux_sym_6360 (auxDef_7028 h_step_3945) := sub_nonneg.2 (aux_sym_3844.aux_le_lem_1915 h_step_29619)
  have hM : 0 ≤ aux_sym_9945 (6 * k * b) := aux_le_lem_949 _
  have hL : 0 ≤ Real.log (2 * H) := by
    have : (1 : ℝ) ≤ 2 * H := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    exact Real.log_nonneg this
  have aux_sym_8911 := log_le_lem_305 hH (20 * k * b)
  have h_step_48776 := log_le_lem_305 hH (6 * k * b)
  have aux_sym_8713 : (0 : ℝ) ≤ (k : ℝ) * b := by positivity
  have aux_sym_9583 : (aux_sym_3844.aux_sym_6360 (auxDef_7028 U) - aux_sym_3844.aux_sym_6360 (auxDef_7028 h_step_3945)) * Real.log (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) ≤
      (aux_sym_3844.aux_sym_6360 (auxDef_7028 U) - aux_sym_3844.aux_sym_6360 (auxDef_7028 h_step_3945)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (aux_sym_8911.trans_eq ?_) hD
    push_cast
    ring
  have aux_sym_1120 : (aux_sym_3844.aux_sym_6360 (auxDef_7028 U) - aux_sym_3844.aux_sym_6360 (auxDef_7028 h_step_3945)) * Real.log (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) ≤
      (aux_sym_3844.aux_sym_6360 (auxDef_7028 U) - aux_sym_3844.aux_sym_6360 (auxDef_7028 h_step_3945)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (h_step_48776.trans ?_) hD
    push_cast
    nlinarith [mul_nonneg aux_sym_8713 hL]
  unfold AuxNs5395
  rw [abs_le]
  constructor <;> nlinarith

end AuxNs6776

end aux_sym_10207.aux_sym_4778
