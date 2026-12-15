module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart22
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNonemptyPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs2216Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N]

structure ConvexMeasureNs1674 (Q : ConvexMeasureNs406 N → Prop) (f : MatrixStruct66 N) where
  T : Closed2
  U : ConvexMeasureNs406 N → T.Sub Unit
  U_zero : U ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toConvexMeasureNs1682.GeneralPosition fun p : {x // Q x} × ℝ => T.tensorPower p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ), s.CoreArithmeticModelNs Q →
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v fun i => T.tensorPower (-s.β i) (U (s.x i))) = f s

structure CoreArithmeticModelNs2 (Q : ConvexMeasureNs406 N → Prop) (J f : MatrixStruct66 N) : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134 Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ), s.CoreArithmeticModelNs Q → f s ≤ J s

variable {Q : ConvexMeasureNs406 N → Prop} {J f : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N}
theorem IsModel.sum_eq_lem_44 (h : IsModel Q J Δ) : CoreArithmeticModelNs2 Q J J :=
  ⟨h.witt_subspace_eq_of_mvpoly_poly_lem_350, fun _ _ => le_rfl⟩
theorem IsModel.convex_measure_eq_of_prime_lem_4 (h : IsModel Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : CoreArithmeticModelNs2 Q J (Δ ℓ) :=
  ⟨h.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ, h.convex_measure_prop_of_prime_lem.le ℓ hℓ⟩
def IsConvexMeasureEqPred138 (Q : ConvexMeasureNs406 N → Prop) (f : MatrixStruct66 N) : Prop :=
  ∀ (I : Finset N) (x x' : ConvexMeasureNs406 N) (ϑ : ℝ), Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' →
    f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f)
def expDef_6 (x : ConvexMeasureNs406 N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.tensorPower (Real.exp t * β) (R.U (x.tensorLiouvilleDef_6 (Real.exp t)))
def convex_measure_eq_lem_4730 (x : ConvexMeasureNs406 N) (β : ℝ) : R.T.Sub Unit := R.T.IsWittSubspaceExistsPred284 (Set.range (R.expDef_6 x β))
def primePrimeDef_28 {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v fun i => R.convex_measure_eq_lem_4730 (s.x i) (b - s.β i)

end ConvexMeasureNs1674

end PlacedTensorLiouville
