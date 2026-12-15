module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearNs112
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem convex_measure_eq_of_matrix_lem_72 {ι κ : Type} (t : Matrix κ ι ℤ) : (matrixMatrixDef_262 K t).map (algebraMap K K') = matrixMatrixDef_262 K' t :=
  Matrix.ext fun i j => map_intCast (algebraMap K K') (t i j)

namespace ConvexMeasureNs826.BaseChange
variable {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange M N) {ι : Type} [Fintype ι]

private theorem convex_measure_eq_lem_7628 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  refine (ENNReal.toReal_eq_toReal_iff' (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)).1 ?_
  rw [ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ConvexMeasureNs826.core_arithmetic_eq_lem_10086]
  show val (B.app ι S) - val (B.app ι S ⊓ B.app ι S') = val S - val (S ⊓ S')
  rw [← InfHomClass.map_inf]
  exact congrArg₂ (· - ·) (B.prop_fld_1656 ι S) (B.prop_fld_1656 ι _)

end ConvexMeasureNs826.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem convex_measure_prop_lem_234 (A : ConvexMeasureNs210 K) {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange A.M N)
    {b : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ConvexMeasureNs68 N ⟨B.app Unit, OrderHomClass.mono _⟩ b where
  matrixLinearDef_900 := B.prop_fld_1656 Unit
  top := TopHomClass.map_top (B.app Unit)
  act := hb
  pair := fun _ _ _ _ _ _ =>
    (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.prop_fld_1656 Unit _)
  power := by
    intro m c ρ κ _ _ v x a hx
    exact B.congr (fun i => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))
      (fun t a' => A.power c t (fun j => x (a' j)) (fun j => a (a' j)) fun j => hx (a' j)) v id

theorem MatrixLinearNs112.convex_measure_nonempty_lem {A : ConvexMeasureNs210 ℚ} {T : Closed2} {b : ConvexMeasureNs1244 A.M T} (r : MatrixLinearNs112 A b K) :
    Nonempty (MatrixLinearNs112 A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := ConvexMeasureNs826.artin_galois_nonempty_lem_12 (K' := K') r.res.M
  obtain ⟨b', hb'⟩ := B.convex_measure_eq_lem_5202 ⟨r.res.act, r.res.prop_fld_1460⟩
  have h := convex_measure_prop_lem_234 r.res B (b := b') fun g S => hb' g Unit S
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (matrixMatrixDef_262 K' t) = B.app κ (X.map (matrixMatrixDef_262 K t)) := fun t X => by
    rw [B.core_arithmetic_eq_lem_4674, convex_measure_eq_of_matrix_lem_72]
  exact ⟨{ res := h.convexMeasureDef_26
           red := fun {ι} _ => ⟨fun S => B.app ι (r.red S), fun _ _ hS => OrderHomClass.mono _ (r.red.monotone hS)⟩
           convex_measure_eq_lem_6836 := fun S => (B.prop_fld_1656 _ _).trans (r.convex_measure_eq_lem_6836 S)
           artin_galois_mem_lem_548 := fun x a hx => (congrArg (B.app Unit) (r.artin_galois_mem_lem_548 x a hx)).trans (FilteredRingGrading.convex_measure_eq_lem_466
             (⟨B.app Unit, OrderHomClass.mono _⟩ : _ →o _) h.matrixLinearDef_900 h.top (r.res.F x) a).symm
           convex_measure_eq_zero_lem_36 := fun g ι _ S => (congrArg (B.app ι) (r.convex_measure_eq_zero_lem_36 g ι S)).trans (hb' g ι _).symm
           matrix_linear_eq_of_finrank_lem_2 := fun S S' => (congrArg (B.app _) (r.matrix_linear_eq_of_finrank_lem_2 S S')).trans (B.matrix_linear_eq_lem_1308 _ _)
           convex_measure_le_of_matrix_lem_34 := fun t S =>
             ⟨(e t (r.red S)).trans_le (OrderHomClass.mono _ (r.convex_measure_le_of_matrix_lem_34 t S).1),
              ((congrArg (N.rel (B.app _ (r.red (S.map (matrixMatrixDef_262 ℚ t))))) (e t (r.red S))).trans
                (B.convex_measure_eq_lem_7628 _ _)).trans_le (r.convex_measure_le_of_matrix_lem_34 t S).2⟩ }⟩

end PlacedTensorLiouville
