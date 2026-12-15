module

public import Proofs.CoreArithmetic.WittSubspaceNs702ZmodEqPred34Part2
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRingsMemPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem matrix_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    sumZmodDef_2 ((1 : Matrix σ σ (WittSubspaceNs46 p)) α) = mvpolyPolyMvpolyDef_18 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 σ α) : IsSubmoduleIffPred42 p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold sumZmodDef_2 mvpolyPolyMvpolyDef_18
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, convexMeasureDef_40, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem core_arithmetic_eq_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 σ α) : IsSubmoduleIffPred42 p m) 0 = 0 := by
  simp [IsCoreArithmeticExistsPred320]

private theorem core_arithmetic_prop_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    IsPrimeIffPred22 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 σ α) : IsSubmoduleIffPred42 p m) :=
  zmod_eq_lem_702 (l := IsCoreArithmeticExistsPred320 σ α) (by simp)

private theorem combinatorics_graph_eq_lem_3244 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ} (g : SchemesCurvesNs400) {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (Function.Embedding.refl ℕ) (mvpolyPolyDef_42 a i) =
      S.G (artinGaloisDef_1432 U) (m + 1) i (convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

theorem core_arithmetic_le_lem_202 : IsZmodEqPred34 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold coreArithmeticDef_1760 WittSubspaceNs1120.polynomial_rings_mem_lem_2
  rw [MatrixLinearNs370.abs_eq_lem_178]
  refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun α _ => ?_
  rw [MatrixLinearNs370.abs_eq_lem_178]
  refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, matrix_eq_of_prime_lem_14 m, R.Λ.int _ _ (core_arithmetic_eq_zero_of_prime_lem_2 m α) (core_arithmetic_prop_of_prime_lem_4 m α) hj,
    R.val _ (.inl (submodule_eq_lem_286 _ _)), combinatorics_graph_eq_lem_3244 S ok _ (core_arithmetic_prop_of_prime_lem_4 m α) hj, hC p m E hE α]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
