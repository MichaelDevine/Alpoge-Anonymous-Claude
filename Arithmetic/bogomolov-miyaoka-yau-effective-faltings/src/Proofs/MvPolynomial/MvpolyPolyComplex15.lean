import Proofs.Measure.MeasureIntegralMvpoly7
import Proofs.Convex.ConvexMeasureMvpolyEq

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs672
open AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {B : Type} {k d : ℕ}

def aux_sym_363 (ξ : AuxStruct22 2) : AuxStruct22 1 := fun _ => ξ 0

def mvpolyComplexEvalDef_17 (U : aux_sym_2191 B 1) (u : B → AuxNs1909 k d) (Δ : MvPolynomial (Fin 2) ℂ) : aux_sym_2191 (B × ℂ × ℂ) 2 :=
  ⟨{z | z.1 ∈ U.Ω ∧ MvPolynomial.eval ![U.p z.1 0, z.2.1] Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2},
    fun z => ![U.p z.1 0, z.2.1], Δ⟩

def mvpolyComplexEvalDef_18 (U : aux_sym_2191 B 1) (u : B → AuxNs1909 k d) (Δ : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ ξ : AuxStruct22 2, MvPolynomial.eval ξ Δ ≠ 0 →
    MvPolynomial.eval (aux_sym_363 ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.aux_sym_124 (aux_sym_363 ξ), ((u x).F (ξ 1)).Separable

theorem eq_of_complex_lem_77 (v : AuxStruct22 1) (t : ℂ) : aux_sym_363 ![v 0, t] = v :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

theorem complex_analytic_lem_93 (ξ : AuxStruct22 2) : AnalyticAt ℂ aux_sym_363 ξ :=
  AnalyticAt.pi fun _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt ξ

theorem continuous_lem_19 : Continuous aux_sym_363 := continuous_pi fun _ => continuous_apply 0

theorem mvpoly_eval_eq_of_complex_lem_18 (ξ : AuxStruct22 2) (Q : MvPolynomial (Fin 1) ℂ) :
    MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) Q) = MvPolynomial.eval (aux_sym_363 ξ) Q :=
  MvPolynomial.eval_rename _ _ _

theorem aux_le_lem_1223 (ξ : AuxStruct22 2) : aux_sym_1914 (aux_sym_363 ξ) ≤ aux_sym_1914 ξ := by
  rw [AuxNs5459.aux_sym_1914, Fin.sum_univ_one]
  exact norm_le_of_complex_lem_167 ξ 0

end aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs672
