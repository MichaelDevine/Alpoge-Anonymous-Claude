module

public import Proofs.CoreArithmetic.WittSubspaceNs702MatrixLinearNs892Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem witt_subspace_prop_of_matrix_lem_28 {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (AlgClosureLoc6 p)ˣ) {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w) : IsFrame (wittTeichmullerMatrixDef_2 l t w) := by
  let f : (A → AlgClosureLoc6 p) →ₗ[AlgClosureLoc6 p] (A → AlgClosureLoc6 p) :=
    { toFun := fun v k => if k = l then (t : AlgClosureLoc6 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have mvpolyPolyDef_862 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using mvpolyPolyDef_862
    · simpa [f, hk] using mvpolyPolyDef_862
  have polynomial_rings_eq_lem_4394 : (fun α k => (wittTeichmullerMatrixDef_2 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, wittTeichmullerMatrixDef_2, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, wittTeichmullerMatrixDef_2, hk]
  unfold IsFrame
  rw [polynomial_rings_eq_lem_4394]
  exact hw.map' f ker

private theorem witt_subspace_prop_of_prime_lem_14 {p : ℕ} [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (h : SchemesCurvesNs400) (N : ConvexMeasureCellNs8 W.M) (D : ℕ)
    (t : (AlgClosureLoc6 p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : MatrixLinearExpansionNs (convexMeasureDef_274 (N.tor p D t) • x) y c) :
    MatrixLinearExpansionNs (convexMeasureDef_274 ((ConvexMeasureCellNs8.map (W.prop_fld_1460 h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : ConvexMeasureNs826.ConvexMeasureNs748 (W.act.hom h) := W.prop_fld_1460 h
  change MatrixLinearExpansionNs (convexMeasureDef_274 ((ConvexMeasureCellNs8.map hk N).tor p D t) • artin_galois_eq_lem_1890 hk x) (artin_galois_eq_lem_1890 hk y) c
  rw [← ConvexMeasureCellNs8.convex_measure_eq_lem_3018 N hk, ← convex_measure_eq_lem_1438 hk, convex_measure_iff_lem_46 hk]
  exact hxy

theorem witt_subspace_eq_lem_676 : IsMatrixPrimeZmodEqPred := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨polynomial_rings_prop_lem_2038, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : ConvexMeasureNs826.ConvexMeasureNs748 (W.act.hom h) := W.prop_fld_1460 h
    show (ConvexMeasureCellNs8.map hk N).WittSubspacePointsNs4 (ζ (fun α => convex_measure_eq_lem_1760 h (Z α)) a)
    rw [← hζ a]
    exact ConvexMeasureNs826.convex_measure_prop_lem_716 _ (hk Unit) N.matrix_linear_eq_lem_3368 (polynomial_rings_prop_lem_2038 a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have IsSumEqZeroPred6 := witt_subspace_prop_of_prime_lem_14 W h N D (wittSubspaceDef_788 D t) hD
    rw [hξ w a hw, hξ (wittTeichmullerMatrixDef_2 l t w) a (witt_subspace_prop_of_matrix_lem_28 l t hw)] at IsSumEqZeroPred6
    exact IsSumEqZeroPred6

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
