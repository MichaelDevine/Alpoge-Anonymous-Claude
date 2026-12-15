import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq
import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2.PolynomialRingsNs190
open MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

variable {B : Type} {k d : ℕ}

def ArtinGaloisStruct12 (ξ : Space2 2) : Space2 1 := fun _ => ξ 0

def mvpolyPolyAbsDef_24 (U : MatrixLinearNs626 B 1) (u : B → Plane k d) (Δ : MvPolynomial (Fin 2) ℂ) : MatrixLinearNs626 (B × ℂ × ℂ) 2 :=
  ⟨{z | z.1 ∈ U.Ω ∧ MvPolynomial.eval ![U.p z.1 0, z.2.1] Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2},
    fun z => ![U.p z.1 0, z.2.1], Δ⟩

def IsMvpolyPolySeparableNeZeroPred (U : MatrixLinearNs626 B 1) (u : B → Plane k d) (Δ : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ ξ : Space2 2, MvPolynomial.eval ξ Δ ≠ 0 →
    MvPolynomial.eval (ArtinGaloisStruct12 ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.abs_le_lem_6 (ArtinGaloisStruct12 ξ), ((u x).F (ξ 1)).Separable

theorem linear_recurrence_eq_lem_70 (v : Space2 1) (t : ℂ) : ArtinGaloisStruct12 ![v 0, t] = v :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

theorem cont_eq_lem_260 (ξ : Space2 2) : AnalyticAt ℂ ArtinGaloisStruct12 ξ :=
  AnalyticAt.pi fun _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt ξ

theorem mvpoly_poly_cont_eq_lem_2 : Continuous ArtinGaloisStruct12 := continuous_pi fun _ => continuous_apply 0

theorem mvpoly_poly_eq_lem_2110 (ξ : Space2 2) (Q : MvPolynomial (Fin 1) ℂ) :
    MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) Q) = MvPolynomial.eval (ArtinGaloisStruct12 ξ) Q :=
  MvPolynomial.eval_rename _ _ _

theorem linear_recurrence_le_lem_12 (ξ : Space2 2) : matrixNormSumDef (ArtinGaloisStruct12 ξ) ≤ matrixNormSumDef ξ := by
  rw [Hyperbolic.matrixNormSumDef, Fin.sum_univ_one]
  exact norm_le_lem_1092 ξ 0

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2.PolynomialRingsNs190
