module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart13

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

structure ConvexMeasureNs1644 where
  J : MatrixStruct66 CombinatoricsGraphNs16
  Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16
  M : ConvexMeasureNs826.{0} ℚ
  F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F
  model : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ
  rep : CoreArithmeticNs42 ConvexMeasureNs406.CombinatoricsGraphNs34 J M F
  gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (convex_measure_le_lem_1932 ConvexMeasureNs406.CombinatoricsGraphNs34 F) ι = Set.univ
  prod : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 F
  add : ∀ I I' (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16), x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : ConvexMeasureNs406 CombinatoricsGraphNs16), x.ConvexMeasureNs1992 I → F (x.lift ϱ I) = (ϱ • F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ F x
  convex_measure_eq_lem_3520 : ∀ (ϱ : ℝ≥0) I (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16), x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def ConvexMeasureNs2058.ConvexMeasureNs94 (m : ConvexMeasureNs2058 CombinatoricsGraphNs16) (J : MatrixStruct66 CombinatoricsGraphNs16) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (I : Finset CombinatoricsGraphNs16),
    s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 → s.ArtinGaloisNs2186 I →
      Tendsto (fun ϱ : ℝ => convexMeasureDef_412 m.F (s.convexMeasureDef_724 (ConvexMeasureNs406.lift ϱ I))) atTop (𝓝 (J s))

end PlacedTensorLiouville
