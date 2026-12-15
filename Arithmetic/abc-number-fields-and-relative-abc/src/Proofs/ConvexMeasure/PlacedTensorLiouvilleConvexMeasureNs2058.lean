module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleClosed2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N]

structure ConvexMeasureNs2058 (N : Type) [ConvexMeasureTypeclass N] [DecidableEq N] where
  M : ConvexMeasureNs826.{0} ℚ
  mass : M.mass_2 = 1
  F : ConvexMeasureNs406 N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → ConvexMeasureNs406 N) (a : κ → ℝ)
    (g : Equiv.Perm (ConvexMeasureStruct2 N)), (∀ i, (x i).Chain2) → ConvexMeasureNs1526 g →
    ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (F ((x i).move g)).step (a i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (F (x i)).step (a i))
  normal : ConvexMeasureNs454 ConvexMeasureNs406.Chain2 F
  add : ∀ (I I' : Finset N) (x x' : ConvexMeasureNs406 N), x.Chain2 → x'.Chain2 → x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : ConvexMeasureNs808 ConvexMeasureNs406.Chain2 F
  Δ : ℕ → MatrixStruct66 N
  convex_measure_prop_of_prime_lem : PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 F) Δ

def ArtinGaloisNs80.convexMeasureDef_792 (m : ArtinGaloisNs80) : ConvexMeasureNs2058 matrixDef_658 :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.convex_measure_prop_of_prime_lem⟩

structure CoreArithmeticNs42 (Q : ConvexMeasureNs406 N → Prop) (J : MatrixStruct66 N) (M : ConvexMeasureNs826.{0} ℚ) (F : ConvexMeasureNs406 N → M.F) : Prop where
  mass : M.mass_2 = 1
  zero : F ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ), s.CoreArithmeticModelNs Q → convexMeasureDef_412 F s = J s

def convex_measure_le_lem_1932 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} (Q : ConvexMeasureNs406 N → Prop) (F : ConvexMeasureNs406 N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def convexMeasureDef_612 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} (Q : ConvexMeasureNs406 N → Prop) (F : ConvexMeasureNs406 N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end PlacedTensorLiouville
