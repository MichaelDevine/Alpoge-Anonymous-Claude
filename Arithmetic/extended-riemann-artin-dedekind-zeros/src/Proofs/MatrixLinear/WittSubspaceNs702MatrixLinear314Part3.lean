module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmetic270Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs1532

theorem matrix_linear_prop_lem_314 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (N : ConvexMeasureCellNs8 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.WittSubspacePointsNs4 (u α)) : N.WittSubspacePointsNs4 (MatrixLinearNs370.core_arithmetic_prop_lem_1546 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.WittSubspacePointsNs4 (u α)) → N.WittSubspacePointsNs4 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 0
    | cons a l ih =>
      intro hl
      exact N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem matrix_linear_prop_lem_2280 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    WittSubspaceNs908 (Finsupp.single a 1) (mvpolyPolyDef_42 (convexMeasureDef_40 c : IsSubmoduleIffPred42 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => mvpolyPolyDef_42 (convexMeasureDef_40 c : IsSubmoduleIffPred42 p m) i ⊓ suppAbsDef p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Dg : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
include ok

private theorem combinatorics_graph_eq_lem_3244 {m : ℕ} (ι : ℕ ↪ ℕ) (g : MatrixLinearNs370.convexMeasureDef_312) {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a i) = S.G (artinGaloisDef_1432 U) (m + 1) i (convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

end MatrixLinearNs1532

open MatrixLinearNs1532 in
theorem matrix_linear_le_lem_134 : MatrixLinearNs1532 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_eq_hyp_9790 a
  refine matrix_linear_prop_lem_314 _ _ _ fun k _ => matrix_linear_prop_lem_314 _ _ _ fun j _ => (coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l)).matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (artinGaloisDef_1432 U) (m + 1) ((j : ℕ) + 1) (Z k) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 _ ((R.hφ.comp (W.prop_fld_1460 h)) Unit)
      (R.X.act.convexMeasureDef_370 g (R.X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)) ((j : ℕ) + 1)))) := by
    rw [← h_eq_hyp_9790 k, ← combinatorics_graph_eq_lem_3244 S ok _ h (zmod_iff_lem_54 g _) hj, ← R.val _ (.inl (submodule_eq_lem_286 _ _)),
      R.X.zmod_eq_lem_226 g _ (.inl (submodule_eq_lem_286 _ _)), matrix_linear_eq_lem_4340]
    rfl
  rw [e]
  refine (MatrixLinearNs370.convex_measure_prop_lem_716 _ _).2 ((MatrixLinearNs370.convex_measure_prop_lem_716 _ _).2 ?_)
  exact R.X.sum_mem_lem_1840 (.inl (submodule_eq_lem_286 _ _)) (matrix_linear_prop_lem_2280 _ _ _)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
