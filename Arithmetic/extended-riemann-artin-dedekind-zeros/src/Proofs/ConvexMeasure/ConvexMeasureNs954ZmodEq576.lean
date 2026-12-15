module

public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs626ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1564ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1232CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.ConvexMeasureNs626

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace ConvexMeasureNs1950

theorem zmod_eq_lem_576 {Q : ℕ} (y : ZMod q) :
    ((((-1 - y).val : ℤ)) : ZMod Q) = (q : ZMod Q) - 1 - (((y.val : ℤ)) : ZMod Q) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hm1 : ((-1 : ZMod q)).val = q - 1 := by
    have e : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hq, ZMod.natCast_self]
      ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
  have h := ZMod.val_add y (-1 - y)
  rw [show y + (-1 - y) = -1 by ring, hm1] at h
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt (-1 - y)
  have hsum : (-1 - y).val + y.val + 1 = q := by
    by_cases hs : y.val + (-1 - y).val < q
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hc := congrArg (Nat.cast : ℕ → ZMod Q) hsum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [Int.cast_natCast, Int.cast_natCast]
  linear_combination hc

end ConvexMeasureNs1950

theorem convex_measure_le_of_log_zmod_lem_14 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.ConvexMeasureNs1206 sc Q a) {ζ : ZmodLogZmodStruct w sc q a} (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ)
    {Y : towerBound → ZMod q} (hY : MatrixLinearNs1134 Y) :
    dist (ζ.Y fun o => -1 - Y o) (ζ.Y Y) ≤ 2 / sc.T + 100 * sc.e := by
  classical
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_log_le_hyp_440 : Real.log Q ≤ sc.T / 2 := by
    have h1 := CoreArithmeticNs1232.core_arithmetic_le_lem_2454 hT
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864 _
    linarith
  obtain ⟨B, hB, val_fld_1154⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q) hY.1
  obtain ⟨h_step_hyp_33668, h_step_hyp_10404⟩ := Indep.wittSubspaceDef_454 hY val_fld_1154.symm fun _ : ZMod Q => Equiv.subLeft (-1 : ZMod q)
  obtain ⟨Y', h_step_hyp_51092⟩ : ∃ Y' : towerBound → ZMod q, Y' = fun o => -1 - Y o := ⟨_, rfl⟩
  have h_step_hyp_3738 : MatrixLinearNs1134 Y' := by rw [h_step_hyp_51092]; exact h_step_hyp_33668
  have h_step_hyp_45516 : Indep Y' B := by rw [h_step_hyp_51092]; exact h_step_hyp_10404
  obtain ⟨h_step_hyp_13554, h_step_hyp_33686⟩ := Indep.wittSubspaceDef_454 hB val_fld_1154 fun _ : ZMod q => Equiv.subLeft (1 - (q : ZMod Q))
  obtain ⟨B', h_step_hyp_10286⟩ : ∃ B' : towerBound → ZMod Q, B' = fun o => 1 - (q : ZMod Q) - B o := ⟨_, rfl⟩
  have h_step_hyp_40208 : MatrixLinearNs1134 B' := by rw [h_step_hyp_10286]; exact h_step_hyp_13554
  have h_step_hyp_10970 : Indep B' Y := by rw [h_step_hyp_10286]; exact h_step_hyp_33686
  obtain ⟨h_le_hyp_6386, -⟩ := Indep.wittSubspaceDef_454 h_step_hyp_40208 h_step_hyp_10970 fun y : ZMod q => Equiv.addRight (((y.val : ℤ)) : ZMod Q)
  have h_eq_hyp_5130 : MatrixLinearNs1134 (mvpolyPolyDef_12 B' (core_arithmetic_iff_lem_206 Y)) := h_le_hyp_6386
  have h_step_hyp_17004 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Y) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_40208, hY, h_step_hyp_10970⟩
  have h_step_hyp_19294 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B Y') := convex_measure_iff_lem_102.2 ⟨hB, h_step_hyp_3738, h_step_hyp_45516.symm⟩
  have hshift : mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 Y') = fun o => -(mvpolyPolyDef_12 B' (core_arithmetic_iff_lem_206 Y) o) := by
    rw [h_step_hyp_51092, h_step_hyp_10286]
    funext o
    simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    rw [ConvexMeasureNs1950.zmod_eq_lem_576]
    ring
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B := by
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · rw [h_step_hyp_10286]
      exact congrArg (fun b => 1 - (q : ZMod Q) - b) h
    · rw [h_step_hyp_10286] at h
      simpa only [sub_right_inj] using h
  set IsFinrankExistsPred178 := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with h_step_hyp_48964
  have c1 : dist (_J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 Y')) ⊞₂ IsFinrankExistsPred178) (ζ.Y Y' ⊞₂ IsFinrankExistsPred178) ≤ 1 / sc.T := ζ.cell Q hQ h_log_le_hyp_440 _J B Y' h_step_hyp_19294
  have c2 := ζ.cell Q hQ h_log_le_hyp_440 _J B' Y h_step_hyp_17004
  rw [h_step_hyp_45158] at c2
  have matrix_linear_eq_lem_12938 := convex_measure_le_of_log_zmod_lem_2 hT h_step_hyp_55370 _J h_eq_hyp_5130
  rw [← hshift] at matrix_linear_eq_lem_12938
  have h_eq_hyp_6766 : dist (_J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 Y')) ⊞₂ IsFinrankExistsPred178) (_J.Y (mvpolyPolyDef_12 B' (core_arithmetic_iff_lem_206 Y)) ⊞₂ IsFinrankExistsPred178) ≤ 100 * sc.e := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact matrix_linear_eq_lem_12938
  have key : dist (ζ.Y Y' ⊞₂ IsFinrankExistsPred178) (ζ.Y Y ⊞₂ IsFinrankExistsPred178) ≤ 2 / sc.T + 100 * sc.e := by
    have t := dist_triangle4 (ζ.Y Y' ⊞₂ IsFinrankExistsPred178) (_J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 Y')) ⊞₂ IsFinrankExistsPred178) (_J.Y (mvpolyPolyDef_12 B' (core_arithmetic_iff_lem_206 Y)) ⊞₂ IsFinrankExistsPred178)
      (ζ.Y Y ⊞₂ IsFinrankExistsPred178)
    rw [dist_comm] at c1
    have h2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [h2]
    linarith
  have h_step_hyp_33554 : IsConvexMeasureEqPred184 Y' Y := by
    intro ω ω' h
    rw [h_step_hyp_51092]
    exact congrArg (fun y => -1 - y) h
  have fx : ConvexMeasureConeNs2 Y (ζ.Y Y') := ConvexMeasureNs1564.convex_measure_prop_lem_1572 h_step_hyp_33554 (ζ.fix Y' h_step_hyp_3738)
  have fx' : ConvexMeasureConeNs2 Y (ζ.Y Y) := ζ.fix Y hY
  have hc := convex_measure_eq_lem_1168 (w := w) val_fld_1154.symm (ζ.mean Y' h_step_hyp_3738) (ζ.mean Y hY) fx fx' (convex_measure_eq_lem_6708 hB.1)
  rw [hc, h_step_hyp_51092] at key
  exact key

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
