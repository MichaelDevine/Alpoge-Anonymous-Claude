module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphMetricMetricCombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

section WittSubspaceNs896

variable {X : Type} [MetricSpace X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X]
  {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem core_arithmetic_le_of_inj_disjoint_lem_2 {I J : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I J) {T : towerBound → Γ}
    (hT : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is T) {A : towerBound → G} (hA : MatrixLinearNs1134 A) (h_dvd_hyp_154 : DependsOn A (J : Set CombinatoricsGraphNs16))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : convexMeasureDef_312} (h_le_hyp_12106 : Renaming ς.1 (I ∪ J)) (h_step_hyp_34994 : convex_measure_eq_lem_1760 ς T = T)
    (h_step_hyp_48530 : convex_measure_eq_lem_1760 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : ConvexMeasureConeNs26 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : convexMeasureDef_312} (hg : convex_measure_eq_lem_1760 g T = T) : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨I₁, h_eq_hyp_2538, hg₁⟩ := CombinatoricsGraphMetricNs.disjoint_prop_lem_4 hT hg
  obtain ⟨e, I₂, hd, he⟩ := disjoint_exists_lem_6 I₁ (I ∪ J)
  have hI₂ : Disjoint I₂ (I ∪ I₁) := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd hx (by simp only [Finset.mem_union] at h ⊢; tauto)
  have h_disjoint_hyp : Disjoint I I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have h_disjoint_hyp_44 : Disjoint J I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have heR := he.renaming
  have h_submodule_mem_hyp_8 : e • u = u := hu e (I₁ ∪ I₂) heR.1 (Finset.disjoint_union_right.2 ⟨h_eq_hyp_2538, h_disjoint_hyp⟩)
  have key := CombinatoricsGraphMetricNs.combinatorics_graph_prop_of_inj_disjoint_lem hIJ h_disjoint_hyp h_disjoint_hyp_44 hT h_dvd_hyp_154 hι h_le_hyp_12106 h_step_hyp_48530 hu hδ (hg₁.conj h_eq_hyp_2538 he hI₂)
  have e1 : dist ((e * g * e) • u) u = dist (g • u) u := by
    rw [mul_smul, mul_smul, h_submodule_mem_hyp_8]
    have h := dist_smul e (g • u) u
    rwa [h_submodule_mem_hyp_8] at h
  rw [← e1]
  exact key

theorem core_arithmetic_prop_of_inj_disjoint_lem {I J : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I J) {T : towerBound → Γ}
    (hT : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is T) {A : towerBound → G} (hA : MatrixLinearNs1134 A) (h_dvd_hyp_154 : DependsOn A (J : Set CombinatoricsGraphNs16))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : convexMeasureDef_312} (h_le_hyp_12106 : Renaming ς.1 (I ∪ J)) (h_step_hyp_34994 : convex_measure_eq_lem_1760 ς T = T)
    (h_step_hyp_48530 : convex_measure_eq_lem_1760 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : ConvexMeasureConeNs26 I u) (h : ς • u = u) : ConvexMeasureConeNs2 T u := by
  intro g hg
  have h0 := core_arithmetic_le_of_inj_disjoint_lem_2 hIJ hT hA h_dvd_hyp_154 hι h_le_hyp_12106 h_step_hyp_34994 h_step_hyp_48530 hu (δ := 0) (by simp [h]) hg
  exact dist_le_zero.mp (by simpa using h0)

end WittSubspaceNs896

section MatrixLinearExpansionNs

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X]
  [SMulCommClass convexMeasureDef_312 ℝ≥0 X] {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem core_arithmetic_le_of_inj_disjoint_lem {I J : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I J) {T : towerBound → Γ}
    (hT : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is T) {A : towerBound → G} (hA : MatrixLinearNs1134 A) (h_dvd_hyp_154 : DependsOn A (J : Set CombinatoricsGraphNs16))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : convexMeasureDef_312} (h_le_hyp_12106 : Renaming ς.1 (I ∪ J)) (h_step_hyp_34994 : convex_measure_eq_lem_1760 ς T = T)
    (h_step_hyp_48530 : convex_measure_eq_lem_1760 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : ConvexMeasureConeNs26 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ) :
    dist u (absDef_484 T u) ≤ 4 * δ := by
  let S : Subgroup convexMeasureDef_312 :=
    { carrier := {g | convex_measure_eq_lem_1760 g T = T}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        funext ω
        exact (congrFun hb (a.1.symm ω)).trans (congrFun ha ω)
      one_mem' := by
        simp only [Set.mem_setOf_eq]
        funext ω
        rfl
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        funext ω
        have h := congrFun ha (a.1 ω)
        simp only [convex_measure_eq_lem_1760, Function.comp_apply, Equiv.symm_apply_apply] at h
        exact h.symm }
  haveI : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : convexMeasureDef_312)⟩
  obtain ⟨p, hp, hpu⟩ := CoreArithmeticNs176.convex_measure_exists_lem_512 (G := S) u (4 * δ) fun g =>
    core_arithmetic_le_of_inj_disjoint_lem_2 hIJ hT hA h_dvd_hyp_154 hι h_le_hyp_12106 h_step_hyp_34994 h_step_hyp_48530 hu hδ g.2
  have h_nat_deg_eq_hyp_32 : p ∈ {y : X | ConvexMeasureConeNs2 T y} := fun g hg => hp ⟨g, hg⟩
  have hc := closed_abs_eq_lem_2 (X := X) T
  calc dist u (absDef_484 T u) ≤ dist u p := CoreArithmeticNs176.convex_measure_le_lem_2912 (hc.1.convex_measure_eq_of_closed_lem hc.2) u h_nat_deg_eq_hyp_32
    _ = dist p u := dist_comm _ _
    _ ≤ 4 * δ := hpu

end MatrixLinearExpansionNs

end ArtinDedekindLSeries.PolynomialRingsNs52
