import Proofs.MatrixLinear.CoreArithmeticNs1312MatrixLinear1212

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312


private theorem core_arithmetic_lt_lem_228 {d : ℕ} (κ : ℕ) (hd : 1 ≤ d) : κ < Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) :=
  Nat.lt_of_lt_of_le κ.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem core_arithmetic_eq_lem_15280 (d r s l m κ : ℕ) :
    Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ =
      d * (100 * (r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1))) + 100 * (r ^ 4 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d +
          1))) := by
  rw [Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802]; ring

private theorem core_arithmetic_le_lem_6416 (r s l m : ℕ) :
    matrixLinearDef_686 r s l m ≤ 36 * (r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1))) :=
  calc matrixLinearDef_686 r s l m = 36 * (r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s))) :=
      by rw [matrixLinearDef_686]; ring
    _ ≤ 36 * (r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1))) := by gcongr 36 * (_ * (_ * ?_)); omega

theorem combinatorics_graph_le_lem_2138 (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    r ^ 2 < Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ ∧ κ < Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ ∧ matrixLinearDef_686 r s l m ≤
        Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ := by
  have hG := core_arithmetic_lt_lem_228 κ hd
  have norm_le_lem_480 : r ^ 2 ≤ r ^ 4 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hκ : κ < r ^ 4 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) :=
    hG.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hA := core_arithmetic_eq_lem_15280 d r s l m κ ▸ Nat.le_mul_of_pos_left
    (100 * (r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1))) + 100 * (r ^ 4 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1)))
        hd
  have hK := core_arithmetic_le_lem_6416 r s l m
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem core_arithmetic_le_lem_6488 (d r s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : δ ≤ κ) :
    d * (matrixLinearDef_686 r s l m + 2 * matrixLinearDef_1140 r s l m + (r + 1) * δ) ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m
        κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hF : matrixLinearDef_1140 r s l m ≤ r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1)) :=
    calc matrixLinearDef_1140 r s l m ≤ Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (r * (l + s + 1)) := by
          rw [matrixLinearDef_1140]; gcongr
          exact (Nat.sub_le _ _).trans (by gcongr <;> omega)
      _ = r * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1)) := by ring
      _ ≤ r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1)) := by gcongr
  have h_le_hyp_576 : (r + 1) * δ ≤ 2 * (r ^ 4 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1)) :=
    calc (r + 1) * δ ≤ (2 * r ^ 4) * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) :=
          Nat.mul_le_mul (by omega) (hδ.trans (core_arithmetic_lt_lem_228 κ hd).le)
      _ = 2 * (r ^ 4 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1)) := by ring
  have hK := core_arithmetic_le_lem_6416 r s l m
  rw [core_arithmetic_eq_lem_15280, show ∀ x y : ℕ, d * (100 * x + 100 * y) = 2 * (d * (50 * x + 50 * y)) by
    intros; ring, Nat.mul_div_cancel_left _ two_pos]
  exact Nat.mul_le_mul_left _ (by omega)

theorem core_arithmetic_le_lem_2776 (d r s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (matrixLinearDef_686 r s l m + Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l - (2 * s + 1))) ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m
        κ := by
  have hT : Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l - (2 * s + 1)) ≤ r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hK := core_arithmetic_le_lem_6416 r s l m
  rw [core_arithmetic_eq_lem_15280]
  exact Nat.mul_le_mul_left _ (by omega)

end ExplicitBounds.CoreArithmeticNs1312
