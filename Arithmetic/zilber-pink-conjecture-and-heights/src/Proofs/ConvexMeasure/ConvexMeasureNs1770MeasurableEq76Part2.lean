module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ModMeasurableEq146
public import Proofs.WittSubspace.ConvexMeasureNs1770OverPart2

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open PlacedTensorLiouville.MatrixLinearNs370

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}

namespace CoreArithmeticNs1034
variable (X : CoreArithmeticNs1034 p Ω j κ) {E : Set (ConvexMeasureSitesNs B)}

theorem measurable_eq_lem_76 (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.measurable_disjoint_iff_lem_2.2.1 E E hE hE, Set.inter_self]

theorem measurable_eq_lem_202 (hE : MeasurableSet E) : IsSubmoduleAbsExistsPred2 (X.e E) = X.C.cell E := X.measurable_disjoint_iff_lem_2.2.2.2.1 E hE

private theorem measurable_eq_lem_48 (hE : MeasurableSet E) : 1 - X.e E = X.e Eᶜ := by
  rw [sub_eq_iff_eq_add', ← X.measurable_disjoint_iff_lem_2.2.2.1 E Eᶜ hE hE.compl disjoint_compl_right,
    Set.union_compl_self, X.measurable_disjoint_iff_lem_2.1]

theorem measurable_eq_lem_8 (hE : MeasurableSet E) : IsSubmoduleAbsExistsPred2 (1 - X.e E) = X.C.cell Eᶜ := by
  rw [X.measurable_eq_lem_48 hE, X.measurable_eq_lem_202 hE.compl]

theorem convex_measure_prop_of_measurable_lem_70 (hE : MeasurableSet E) {φ : TensorLiouvilleTellNs Ω} (h : Stab φ (X.C.cell E))
    (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  convex_measure_eq_lem_6500 (X.measurable_eq_lem_76 hE) (by rwa [X.measurable_eq_lem_202 hE]) (by rwa [X.measurable_eq_lem_8 hE])

theorem measurable_eq_lem_208 (hE : MeasurableSet E) : X.e E = convexMeasureDef_516 X.C (E.indicator 1) := by
  have im : ∀ F, MeasurableSet F → IsSubmoduleAbsExistsPred2 (convexMeasureDef_516 X.C (F.indicator 1)) = X.C.cell F :=
    fun F hF => (abs_ne_zero_lem_332 (.convex_measure_prop_of_measurable_lem_4 hF)).trans (congrArg _ (Set.ext fun ω => by
      simp [Set.indicator_apply]))
  refine CoreArithmeticNs170.matrix_linear_eq_lem_4580 (X.measurable_eq_lem_76 hE) ?_ ((X.measurable_eq_lem_202 hE).trans (im E hE).symm) ?_
  · rw [← convex_measure_eq_lem_3192 (.convex_measure_prop_of_measurable_lem_4 hE) (.convex_measure_prop_of_measurable_lem_4 hE), ← Set.inter_indicator_one, Set.inter_self]
  · have : convexMeasureDef_516 X.C (E.indicator 1) + convexMeasureDef_516 X.C (Eᶜ.indicator 1) = 1 := by
      rw [← convex_measure_eq_lem_820 (.convex_measure_prop_of_measurable_lem_4 hE) (.convex_measure_prop_of_measurable_lem_4 hE.compl), Set.indicator_self_add_compl, convex_measure_eq_lem_1424]
    rw [sub_eq_of_eq_add' this.symm]
    exact (X.measurable_eq_lem_8 hE).trans (im _ hE.compl).symm

theorem abs_mem_of_measurable_lem {σ : Type} {F : σ → Set (ConvexMeasureSitesNs B)} (hF : ∀ β, MeasurableSet (F β))
    (l : List σ) : X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.measurable_disjoint_iff_lem_2.1
  | cons β l ih =>
    have hm : MeasurableSet {ω | ∀ γ ∈ l, ω ∈ F γ} := by
      convert MeasurableSet.biInter l.finite_toSet.countable fun γ _ => hF γ using 1
      ext; simp
    simp only [List.forall_mem_cons, Set.setOf_and, Set.setOf_mem_eq, X.measurable_disjoint_iff_lem_2.2.1 _ _ (hF β) hm,
      ih, List.map_cons, List.prod_cons]

theorem convex_measure_eq_lem_1342 (β : B) : ConvexMeasureCellNs2 X.C fun ω => (ω β).1 := by
  refine ⟨(measurable_pi_apply β).fst, ?_⟩
  rw [X.law]
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst)
    |>.comp_measurePreserving (measurePreserving_eval _ β)

theorem convex_measure_prop_of_abs_lem {N : B → ConvexMeasureCellNs8 Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (deriv_norm_integral_le_lem_2 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).deriv_norm_integral_le_lem_2.step a) (D : ℕ) (k : B → ℤ) :
    X.e (polynomial_rings_prop_lem_952 (p := p) D k) = wittSubspaceDef_898 fun β => (N β).card_abs_prod_le_lem p D (k β) := by
  have hf : Measurable (convexMeasureDef_80 p D) := (measurable_id.mul_const _).floor
  have hF : ∀ β, MeasurableSet {ω : ConvexMeasureSitesNs B | convexMeasureDef_80 p D (ω β).1 = k β} :=
    fun β => (hf.comp (measurable_pi_apply β).fst) (measurableSet_singleton _)
  have pr : ∀ β, (N β).card_abs_prod_le_lem p D (k β) = X.e {ω | convexMeasureDef_80 p D (ω β).1 = k β} := fun β => by
    rw [← convex_measure_eq_of_abs_lem_16 (X.convex_measure_eq_lem_1342 β) (up β) (deriv_norm_integral_le_lem_2 β), ConvexMeasureCellNs8.card_abs_prod_le_lem,
      convex_measure_eq_lem_5126 _ (.convex_measure_prop_of_measurable_lem_4 (measurableSet_eq_fun hf measurable_const)), X.measurable_eq_lem_208 (hF β)]
    rfl
  simp only [wittSubspaceDef_898, pr, ← X.abs_mem_of_measurable_lem hF]
  congr 1
  ext
  simp [polynomial_rings_prop_lem_952, convexMeasureDef_80]
end CoreArithmeticNs1034

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
