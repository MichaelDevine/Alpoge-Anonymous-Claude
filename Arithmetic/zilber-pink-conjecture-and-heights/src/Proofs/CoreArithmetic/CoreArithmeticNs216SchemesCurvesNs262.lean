import Proofs.CoreArithmetic.CoreArithmeticNs42ConvexMeasureNs1988
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLePart2
import Proofs.WittSubspace.CoreArithmeticNs1304MatrixLinearEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ]

structure SchemesCurvesNs262 (Z : σ → convexMeasureDef_52) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ) (π' : ℝ) where
  g : Fin k → SchemesCurvesNs400
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, MatrixLinearNs2764 (convexMeasureDef_90 (g v) Z) (convexMeasureDef_476 Z α γ 1 (N v)) π'
  E : MatrixLinearNs110.WittSubspaceNs624 A k
  submoduleZmodDef_2 : ∀ v, E.submoduleZmodDef_2 v = CoreArithmeticNs1622.coreArithmeticDef_22 (N v)
  convexMeasureDef_462 : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  convex_measure_eq_lem_4866 : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace SchemesCurvesNs262
variable {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : SchemesCurvesNs262 Z α γ y ρ k N H π')
def convex_measure_eq_lem_120 (s : ℤ × ℤ) : A.M.F := F.E.convex_measure_eq_lem_120 (primeDef s)
def ConvexMeasureSitesNs2 (_F : SchemesCurvesNs262 Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop := IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def witt_subspace_eq_lem_40 (_F : SchemesCurvesNs262 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end SchemesCurvesNs262
end Arithmetic2.E.CoreArithmeticNs216
