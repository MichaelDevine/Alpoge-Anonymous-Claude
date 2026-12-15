module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs1686CoreArithmeticEqPart2
public import Proofs.MatrixLinear.MatrixLinearLatticeNsLatticeMatrixLinearLePart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650OverPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

private theorem witt_subspace_eq_lem_1864 (c s : WittSubspaceNs46 p) (v : WittSubspaceAbstractNs p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem witt_subspace_prop_lem_628 {a : ℕ} (ha : a ≠ 0) {N : CoreArithmeticNs3798 p m} (hN : N.FG) (h : N ≤ coreArithmeticDef_62 (convexMeasureDef_40 0)) :
    (X.matrixLinearDef_216 a).WittSubspacePointsNs4 (X.ζ N) := by
  have IsMvpolyPolySuppLePred16 := MatrixLinearLatticeNs.supp_eq_lem_22 (N := N) (N' := ⊥) (a := a)
    (h.trans (MatrixLinearLatticeNs.submodule_ne_lem 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at IsMvpolyPolySuppLePred16
  exact X.sum_mem_lem_1840 (.inl hN) IsMvpolyPolySuppLePred16

private theorem abs_prop_lem_34 {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (AlgClosureLoc6 p)ˣ) {y : Ω.F} (hy : X.Over {N | MatrixLinearNs2552 1 0 N} y) :
    X.Over {N | MatrixLinearNs2552 1 0 N} (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D r) • y) := by
  refine MatrixLinearNs850.Over.tensor_liouville_prop_lem_2 ?_ hy
  rw [ConvexMeasureCellNs8.convex_measure_eq_lem_6262]
  refine MatrixLinearNs850.MatrixLinearNs2312.polynomial_rings_eq_lem_74 ?_ ?_ _
  · rw [X.matrix_linear_eq_lem_11110]
    exact MatrixLinearNs850.Over.zeta (MatrixLinearLatticeNs.submodule_eq_lem_204 ha).1
  · rw [X.matrix_linear_mem_lem_578]
    exact MatrixLinearNs850.Over.zeta (MatrixLinearLatticeNs.submodule_eq_lem_204 ha).2

theorem witt_subspace_le_lem_1058 : IsWittTeichmullerPrimeExistsPred4 := by
  intro lim cancel h_step_hyp_7732 p _ m Ω κ X O a t v j y ha abs_sum_le_lem_246 hj ⟨hy, absDef_164⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have h_step_hyp_58300 : ∀ D, convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j)) =
      X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j)) := fun D =>
    CoreArithmeticNs1686.core_arithmetic_eq_lem_402 (witt_subspace_prop_lem_628 ha (submodule_eq_lem_286 _ _) (MatrixLinearLatticeNs.submodule_disjoint_le_lem_2 _ _)) D _
  have matrix_linear_eq_of_sum_lem_48 : ∀ D, convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := fun D =>
    CoreArithmeticNs1686.core_arithmetic_eq_lem_402 (witt_subspace_prop_lem_628 ha (Submodule.fg_span_singleton _) le_rfl) D _
  have IsSumEqZeroPred6 : ∀ D, (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) =
      convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := by
    intro D
    calc _ = convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) •
          ((y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) := by
          rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, h_step_hyp_58300, matrix_linear_eq_of_sum_lem_48]
      _ = _ := by rw [absDef_164, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, matrix_linear_eq_of_sum_lem_48]
  have h0 : ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) 0 = 0 := by simp [abs_sum_le_lem_246]
  obtain ⟨c, hc⟩ := O.convexMeasureDef_208 a t _ ha h0
  rw [witt_subspace_eq_lem_1864] at hc
  have artin_galois_le_lem_2912 : ∀ᶠ D in atTop, MatrixLinearExpansionNs ((convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂
      X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) (O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a)) ⊞₂
      X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [IsSumEqZeroPred6]
    refine (hD.box (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, h_eq_hyp_3386⟩ := eventually_atTop.1 artin_galois_le_lem_2912
  have matrix_linear_le_lem_666 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, MatrixLinearExpansionNs (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y)
      (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D' (wittSubspaceDef_788 D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (abs_prop_lem_34 ha D _ hy) (abs_prop_lem_34 ha D' _ hy) ?_
    refine ((h_eq_hyp_3386 D hD).trans (h_eq_hyp_3386 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 matrix_linear_le_lem_666
  refine ⟨y', ⟨h_step_hyp_7732 p m Ω κ X _ _ y' (fun D => abs_prop_lem_34 ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, artin_galois_le_lem_2912⟩
  simpa using (hD.box (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) le_rfl)).box (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) le_rfl)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
