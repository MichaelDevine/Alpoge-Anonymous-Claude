import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208
import Proofs.CoreArithmetic.CoreArithmeticNs2200CoreArithmeticEq

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 MatrixLinearNs370

private def tower {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    {n : ℕ} {η l : ℝ}
    (T : CoreArithmeticNs106 D n η l) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : TowerConstants W n l η where
  G := T.G
  q := T.q
  f := T.f
  convex_measure_eq_zero_lem_32 E _ := T.convex_measure_eq_zero_lem_32 E
  convex_measure_le_lem_3974 := T.convex_measure_le_lem_3974
  prop_fld_906 j hj := T.convex_measure_prop_lem_922 j j le_rfl hj
  prop_fld_650 j hj E hE := by simpa using T.convex_measure_eq_of_zmod_lem_152 j hj (-1) E hE
  zmod_le_fld j hj E E' _ _ := T.zmod_le_fld j hj E E'
  convex_measure_prop_lem_922 := T.convex_measure_eq_lem_6666
  prop_fld_1926 j hj E hE := ⟨(T.convex_measure_eq_lem_2468 j hj E hE).2, CoreArithmeticNs2200.abs_eq_of_zmod_lem_2 T (by linarith [h.val_fld_5902]) hj hE⟩
  convex_measure_prop_lem_406 j hj α hα := by
    simpa only [CoreArithmeticNs2200.core_arithmetic_eq_of_zmod_lem_158 _ _ hα.1] using (T.convex_measure_prop_lem_406 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zmod_eq_lem_122 j hj α hα := by
    simpa only [CoreArithmeticNs2200.core_arithmetic_eq_of_zmod_lem_158 _ _ hα.1] using (T.convex_measure_prop_lem_406 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  core_arithmetic_le_of_zmod_lem_14 _ hj _ hα _ hE := CoreArithmeticNs2200.core_arithmetic_le_of_zmod_lem_14 T hj h hα hE
  prop_fld_360 := T.prop_fld_360
  core_arithmetic_eq_lem_5852 := T.core_arithmetic_eq_lem_5852
  prop_fld_494 := T.prop_fld_494
  convex_measure_eq_lem_4822 := T.convex_measure_eq_lem_4822
  val_le_lem_24 := T.zmod_eq_lem_384
  log_lt_fld := T.log_lt_fld
  prop_fld_890 j hj E₁ E₂ hE := (T.convex_measure_prop_lem_1822 j hj 1 le_rfl E₁ E₂ hE).2.2.2
  prop_fld_334 j hj _ _ _ _ hE hs := CoreArithmeticNs2200.CombinatoricsGraphNs282.combinatorics_graph_eq_of_zmod_lem_118 (y := ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (T.G j))
      (T.prop_fld_2078 j hj) hE hs
  core_arithmetic_prop_lem_3838 _ hj _ hr _ _ hE := CoreArithmeticNs2200.core_arithmetic_prop_lem_3838 T hj hE h.val_fld_5902 hr
  prop_fld_464 j hj ρ hρ E hE := ⟨(T.convex_measure_le_lem_3728 j hj ρ hρ).1.coreArithmeticDef_824 E hE,
      (T.convex_measure_le_lem_3728 j hj ρ hρ).2 E hE⟩
  prop_fld_1330 j hj ϱ h_lt_hyp_82 E E' hE := by
    have line : MatrixLinearNs370.mvpolyPolyDef_42 E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [MatrixLinearNs370.mvpolyPolyDef_42, Int.cast_natCast]
    exact line ▸ T.zmod_le_fld_4 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_lt_hyp_82) E E' hE
  core_arithmetic_prop_of_exp_lem_12 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := CoreArithmeticNs2200.core_arithmetic_prop_of_exp_lem_12 T hj hE hk hc h hα hα₁ s
  core_arithmetic_le_lem_6334 _ hj _ _ s _ _ hk hc hE := CoreArithmeticNs2200.core_arithmetic_le_lem_6334 T hj hE hk hc s

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def IsCoreArithmeticExistsPred474 {l : ℝ} (S : ConvexMeasureIncNs W n l η) : Prop :=
  ∃ (D : ConvexMeasureNs90 S.W) (L : WittSubspaceNs138 D η l), ∀ j, S.T.G j = (L.G j).up n

end Arithmetic2.E.CoreArithmeticNs4020
