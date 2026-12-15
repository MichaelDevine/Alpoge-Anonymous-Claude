module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ModMeasurableDisjointIff
public import Proofs.WittSubspace.ConvexMeasureNs1770Over

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open PlacedTensorLiouville.MatrixLinearNs370

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}

namespace CoreArithmeticNs1034
variable (X : CoreArithmeticNs1034 p Ω j κ) {E : Set (ConvexMeasureSitesNs B)}

theorem measurable_eq_lem_76 (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.measurable_disjoint_iff_lem_2.2.1 E E hE hE, Set.inter_self]

theorem measurable_eq_lem_202 (hE : MeasurableSet E) : IsSubmoduleAbsExistsPred2 (X.e E) = X.C.cell E := X.measurable_disjoint_iff_lem_2.2.2.2.1 E hE

theorem measurable_eq_lem_8 (hE : MeasurableSet E) : IsSubmoduleAbsExistsPred2 (1 - X.e E) = X.C.cell Eᶜ := by
  rw [← X.measurable_disjoint_iff_lem_2.1, ← Set.union_compl_self E, X.measurable_disjoint_iff_lem_2.2.2.1 E _ hE hE.compl disjoint_compl_right,
    add_sub_cancel_left, X.measurable_eq_lem_202 hE.compl]

theorem convex_measure_prop_of_measurable_lem_70 (hE : MeasurableSet E) {φ : TensorLiouvilleTellNs Ω} (h : Stab φ (X.C.cell E)) (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  convex_measure_eq_lem_6500 (X.measurable_eq_lem_76 hE) (X.measurable_eq_lem_202 hE ▸ h) (X.measurable_eq_lem_8 hE ▸ h')

theorem measurable_eq_lem_208 (hE : MeasurableSet E) : X.e E = convexMeasureDef_516 X.C (E.indicator 1) := by
  have h_step_hyp_13836 : ∀ F : Set (ConvexMeasureSitesNs B), MeasurableSet F → IsSubmoduleAbsExistsPred2 (convexMeasureDef_516 X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [abs_ne_zero_lem_332 (.convex_measure_prop_of_measurable_lem_4 hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl : 1 - convexMeasureDef_516 X.C (E.indicator 1) = convexMeasureDef_516 X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← convex_measure_eq_lem_820 (.convex_measure_prop_of_measurable_lem_4 hE.compl) (.convex_measure_prop_of_measurable_lem_4 hE), Set.indicator_compl_add_self, convex_measure_eq_lem_1424]
  refine CoreArithmeticNs170.matrix_linear_eq_lem_4580 (X.measurable_eq_lem_76 hE) ?_ ((X.measurable_eq_lem_202 hE).trans (h_step_hyp_13836 E hE).symm) ?_
  · rw [← convex_measure_eq_lem_3192 (.convex_measure_prop_of_measurable_lem_4 hE) (.convex_measure_prop_of_measurable_lem_4 hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.measurable_eq_lem_8 hE).trans (h_step_hyp_13836 _ hE.compl).symm

theorem abs_mem_of_measurable_lem {σ : Type} {F : σ → Set (ConvexMeasureSitesNs B)} (hF : ∀ β, MeasurableSet (F β)) (l : List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.measurable_disjoint_iff_lem_2.1
  | cons β l ih =>
    have measurable_exp_eq_of_cont_lem_2 : MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.measurable_disjoint_iff_lem_2.2.1 _ _ (hF β) measurable_exp_eq_of_cont_lem_2]
    exact congrArg _ (Set.ext fun ω => by simp)

theorem convex_measure_eq_lem_1342 (β : B) : ConvexMeasureCellNs2 X.C fun ω => (ω β).1 where
  measurable_exp_eq_of_cont_lem_2 := by fun_prop
  mem := by
    rw [X.law, convexMeasureDef_662]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))

theorem convex_measure_prop_of_abs_lem {N : B → ConvexMeasureCellNs8 Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (deriv_norm_integral_le_lem_2 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).deriv_norm_integral_le_lem_2.step a) (D : ℕ) (k : B → ℤ) :
    X.e (polynomial_rings_prop_lem_952 (p := p) D k) = wittSubspaceDef_898 fun β => (N β).card_abs_prod_le_lem p D (k β) := by
  have line : ∀ i, MeasurableSet {a | convexMeasureDef_80 p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have measurable_exp_eq_of_cont_lem_2 : ∀ β, MeasurableSet {ω : ConvexMeasureSitesNs B | convexMeasureDef_80 p D (ω β).1 = k β} := fun β => (X.convex_measure_eq_lem_1342 β).measurable_exp_eq_of_cont_lem_2 (line _)
  have one : ∀ β, (N β).card_abs_prod_le_lem p D (k β) = X.e {ω | convexMeasureDef_80 p D (ω β).1 = k β} := fun β => by
    rw [← convex_measure_eq_of_abs_lem_16 (X.convex_measure_eq_lem_1342 β) (up β) (deriv_norm_integral_le_lem_2 β), ConvexMeasureCellNs8.card_abs_prod_le_lem, convex_measure_eq_lem_5126 _ (.convex_measure_prop_of_measurable_lem_4 (line _)), X.measurable_eq_lem_208 (measurable_exp_eq_of_cont_lem_2 β)]
    rfl
  simp only [one]
  rw [wittSubspaceDef_898, ← X.abs_mem_of_measurable_lem measurable_exp_eq_of_cont_lem_2]
  exact congrArg _ (Set.ext fun ω => by simp [polynomial_rings_prop_lem_952, convexMeasureDef_80])
end CoreArithmeticNs1034

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
