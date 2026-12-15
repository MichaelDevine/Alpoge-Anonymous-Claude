module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiFlatConvexMeasureEq
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiMatrixLinearStruct4Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CoreArithmeticNs3666

abbrev CombinatoricsGraphStruct42 (E : Finset ℝ) : Type := Bool ⊕ E

abbrev AbsStruct24 (ρ κ : Type) (I : Finset matrixDef_658) (j : ℕ) : Type := (κ ⊕ ρ) × ConvexMeasureNs544 I j

variable {ρ κ : Type}

def absDef_214 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ)
    (ω : CMFieldProperties I j) :
    CombinatoricsGraphStruct42 E → AbsStruct24 ρ κ I j
  | .inl false => (.inl i, ω.convexMeasureDef_462 ⊥)
  | .inl true => (.inr r, ω.convexMeasureDef_462 ⊥)
  | .inr e => (.inl i, ω.convexMeasureDef_462 (s.x i e))

def absDef_114 [Fintype ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ)
    (z : CombinatoricsGraphStruct42 E → AbsStruct24 ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : CMFieldProperties I j, if z = absDef_214 s I E j r i ω then (s.v r i : ℚ) else 0

def absDef_260 (E : Finset ℝ) (j : ℕ) (L : ℝ) : CombinatoricsGraphStruct42 E → EuclideanPlaneR2
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * absDef_16 j, 0]

def absDef_148 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) :
    CombinatoricsGraphStruct42 E → AbsStruct24 ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - integralDef_22 (s.x i) I j
  | _, _ => 0

def combinatoricsGraphDef_650 [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ)
    (I : Finset matrixDef_658) (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ *
    (φ.IsAbsExistsPred88 (absDef_114 s I E j) (absDef_148 s I E j) - L * (Real.log (Fintype.card ρ) + MatrixLinearNs596 I j))

def core_arithmetic_prop_lem_2590 : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def Local2 (I : Finset matrixDef_658) (E : Finset ℝ) (x : ConvexMeasureNs406 matrixDef_658) : Prop :=
  x.Chain2 ∧ x.ConvexMeasureNs1992 I ∧ CombinatoricsGraphNs1042 x E

structure TensorLiouvilleNs128 (CoreArithmeticNs2402 : Flat) where
  M : ConvexMeasureNs826.{0} ℚ
  mass : M.mass_2 = 1
  F : ConvexMeasureNs406 matrixDef_658 → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → ConvexMeasureNs406 matrixDef_658) (a : κ → ℝ)
    (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)), (∀ i, (x i).Chain2) → ConvexMeasureNs1526 g →
    ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (F ((x i).move g)).step (a i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (F (x i)).step (a i))
  normal : ConvexMeasureNs454 ConvexMeasureNs406.Chain2 F
  add : ∀ (I I' : Finset matrixDef_658) (x x' : ConvexMeasureNs406 matrixDef_658), x.Chain2 → x'.Chain2 → x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : ConvexMeasureNs808 ConvexMeasureNs406.Chain2 F
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ)
      (I : Finset matrixDef_658) (E : Finset ℝ),
    s.CoreArithmeticModelNs (Local2 I E) →
    Tendsto (fun p : ℕ × ℕ => combinatoricsGraphDef_650 (coreArithmeticDef_2422 CoreArithmeticNs2402.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) s I p.2 p.1) core_arithmetic_prop_lem_2590
      (𝓝 (convexMeasureDef_412 F s))

end PlacedTensorLiouville.LiouvilleMeasureExtraction
