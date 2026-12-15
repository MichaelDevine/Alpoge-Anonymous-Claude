import Proofs.MatrixLinear.AllDegreesFormTowerMatrixLinearEq
import Proofs.ArtinGalois.PlacedTensorLiouvilleBaseChangePart2
import Proofs.ArtinGalois.CoreArithmeticBlocksNs2CoeffEqZeroPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville

theorem matrix_eq_lem_708 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def artinGaloisDef_28 {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange M N) (ι : Type) [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem artin_galois_eq_lem_514 {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange M N) {ι : Type} [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← InfHomClass.map_inf, B.prop_fld_1656]

variable [Algebra.IsAlgebraic K K']

theorem convex_measure_prop_lem_1574 (A : ConvexMeasureNs210 K) {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange A.M N)
    {b : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ConvexMeasureNs68 N (artinGaloisDef_28 B Unit) b where
  matrixLinearDef_900 := B.prop_fld_1656 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.prop_fld_1656 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem artin_galois_prop_of_matrix_lem_30 [Fintype K] {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) = ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := CoreArithmeticBlocksNs2.coeff_eq_zero_of_mvpoly_poly_lem_50 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (CoreArithmeticBlocksNs2.card_lt_lem b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [matrix_eq_lem_708]

theorem matrix_prop_lem_4 [Fintype K] {A : ConvexMeasureNs210 ℚ} {T : Closed2} {b : ConvexMeasureNs1244 A.M T} (r : MatrixLinearNs112 A b K) :
    ∃ r' : MatrixLinearNs112 A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : A.M.Sub ι),
      ConvexMeasureNs826.matrixLinearDef_900 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        ConvexMeasureNs826.matrixLinearDef_900 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.artin_galois_nonempty_lem_12 (K' := K')
  obtain ⟨a, ha⟩ := B.convex_measure_eq_lem_5202 ⟨r.res.act, r.res.prop_fld_1460⟩
  refine ⟨{ res := (convex_measure_prop_lem_1574 r.res B fun g => ha g Unit).convexMeasureDef_26
            red := (artinGaloisDef_28 B _).comp r.red
            convex_measure_eq_lem_6836 := fun S => (B.prop_fld_1656 _ _).trans (r.convex_measure_eq_lem_6836 S)
            artin_galois_mem_lem_548 := fun x c hx => congrArg (B.app Unit) (r.artin_galois_mem_lem_548 x c hx)
            convex_measure_eq_zero_lem_36 := fun g ι _ S => (congrArg (B.app ι) (r.convex_measure_eq_zero_lem_36 g ι S)).trans (ha g ι _).symm
            matrix_linear_eq_of_finrank_lem_2 := fun S S' => (congrArg (B.app _) (r.matrix_linear_eq_of_finrank_lem_2 S S')).trans (B.matrix_linear_eq_lem_1308 _ _)
            convex_measure_le_of_matrix_lem_34 := fun t S => ?_ }, fun t S => artin_galois_prop_of_matrix_lem_30 B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.convex_measure_le_of_matrix_lem_34 t S
  have e := B.core_arithmetic_eq_lem_4674 (matrixMatrixDef_262 K t) (r.red S)
  rw [matrix_linear_eq_of_matrix_lem_1302] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((artin_galois_eq_lem_514 B _ _).trans_le rel)⟩

end Arithmetic2.AllDegreesForm
