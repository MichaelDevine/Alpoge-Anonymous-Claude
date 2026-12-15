module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiConvexMeasureNs2180Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure CoreArithmeticNs3194 (D : ConvexMeasureNs2180 B) (Z W : Type) : Type 1 where
  MatrixLinearNs380 : Type
  AbelianHeightsNs490 : Type
  Dc : D.J → Type
  [val_fld_5286 : Fintype MatrixLinearNs380]
  [val_fld_730 : DecidableEq MatrixLinearNs380]
  [val_fld_3174 : Nonempty MatrixLinearNs380]
  [val_fld_4996 : Fintype AbelianHeightsNs490]
  [val_fld_920 : DecidableEq AbelianHeightsNs490]
  [val_fld_6684 : Nonempty AbelianHeightsNs490]
  [prop_fld_1408 : ∀ j, Fintype (Dc j)]
  [prop_fld_1002 : ∀ j, Nonempty (Dc j)]
  u : B → MatrixLinearNs380 → Z → W
  θ : B → MatrixLinearNs380 → Z → ℚ
  η : ∀ j, MatrixLinearNs380 → Dc j → AbelianHeightsNs490 → ℚ

attribute [instance] CoreArithmeticNs3194.val_fld_5286 CoreArithmeticNs3194.val_fld_730 CoreArithmeticNs3194.val_fld_3174 CoreArithmeticNs3194.val_fld_4996 CoreArithmeticNs3194.val_fld_920 CoreArithmeticNs3194.val_fld_6684 CoreArithmeticNs3194.prop_fld_1408
  CoreArithmeticNs3194.prop_fld_1002

namespace CoreArithmeticNs3194
variable {D : ConvexMeasureNs2180 B} (t : CoreArithmeticNs3194 D Z W)

def core_arithmetic_eq_lem_36 (b : B) : ℝ := Real.log (Fintype.card t.MatrixLinearNs380) * integralDef_36 (D.mvpoly_poly_val_exists_lem b) +
  Real.log (Fintype.card t.AbelianHeightsNs490) * ∑ j with D.convexMeasureDef_774 j = b, D.mvpolyPolySuppDef j

@[reducible] def CoreArithmeticStruct234 : D.A ⊕ D.J ⊕ D.J → Type := matrix_linear_mem_lem_2650 (fun _ => t.MatrixLinearNs380) (matrix_linear_mem_lem_2650 t.Dc fun _ => t.AbelianHeightsNs490)

def coreArithmeticDef_350 (T : ConvexMeasureNs1988 B Z W V X) (x : ∀ p, matrix_linear_mem_lem_2650 X t.CoreArithmeticStruct234 p) : ℚ :=
  ∑ l : B → t.MatrixLinearNs380, if ∀ a, D.val_fld_1856 a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.convexMeasureDef_774 j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.abelian_heights_le_lem (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def matrixLinearDef_886 (i : D.C) : ℝ := Real.log (Fintype.card t.MatrixLinearNs380) * D.sumDef_326 i +
  ∑ j with D.val_fld_3616 j = i, D.mvpolyPolySuppDef j * (Real.log (Fintype.card t.AbelianHeightsNs490) - Real.log (Fintype.card (t.Dc j)))

end CoreArithmeticNs3194

def ConvexMeasureNs2180.coreArithmeticDef_1124 (D : ConvexMeasureNs2180 B) (y : V → EuclideanPlaneR2) : V ⊕ D.A ⊕ D.J ⊕ D.J → EuclideanPlaneR2 :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.convexMeasureDef_372 j)) D.tensorLiouvilleDef_130))

end PlacedTensorLiouville.LiouvilleMeasureExtraction
