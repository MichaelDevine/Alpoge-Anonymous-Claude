module

public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEq

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {Γ Δ Θ : Type}

theorem core_arithmetic_eq_lem_17244 (Z : towerBound → Γ) : IsConvexMeasureEqPred184 Z Z := fun _ _ e => e
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem convex_measure_exists_lem_434 (f : Γ → Δ) (Z : towerBound → Γ) : IsConvexMeasureEqPred184 (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem core_arithmetic_eq_lem_12518 {Z : towerBound → Γ} {Y : towerBound → Δ} {Y' : towerBound → Θ} (h : Indep Z (mvpoly_poly_eq_lem_28 Y Y')) : Indep Z Y :=
  h.mono (core_arithmetic_eq_lem_17244 Z) (convex_measure_eq_lem_7102 Y Y')
theorem disjoint_exists_lem_4 {Z : towerBound → Γ} {Y : towerBound → Δ} {Y' : towerBound → Θ} (h : Indep Z (mvpoly_poly_eq_lem_28 Y Y')) : Indep Z Y' :=
  h.mono (core_arithmetic_eq_lem_17244 Z) (inj_eq_lem_156 Y Y')

theorem disjoint_exists_lem_48 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') : ∃ (g : convexMeasureDef_312) (I I' : Finset CombinatoricsGraphNs16),
    Disjoint I I' ∧ DependsOn (convex_measure_eq_lem_1760 g Z) (I : Set CombinatoricsGraphNs16) ∧ DependsOn (convex_measure_eq_lem_1760 g Z') (I' : Set CombinatoricsGraphNs16) := by
  obtain ⟨B, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  have back : ∀ {Θ : Type} {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} {V : towerBound → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (convex_measure_eq_lem_1760 B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← ConvexMeasureNs106.convex_measure_iff_lem_210 B.g.1, convex_measure_eq_lem_5010, ← ConvexMeasureNs106.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.convex_measure_eq_lem_1760 B.g⁻¹).convex_measure_exists_lem_58
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, convex_measure_iff_lem_274.2 (back hB),
    convex_measure_iff_lem_274.2 ((convex_measure_eq_lem_1586 A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem combinatorics_graph_prop_lem_972 {Z : towerBound → Γ} {Z' : towerBound → Δ} {I : Set CombinatoricsGraphNs16} (h : DependsOn Z I) (h' : IsConvexMeasureEqPred184 Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem core_arithmetic_exists_lem_398 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z' Z) (g : convexMeasureDef_312) : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g Z') (convex_measure_eq_lem_1760 g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem convex_measure_eq_lem_6604 {E E' : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' ∧ convex_measure_eq_lem_1760 g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.mvpoly_poly_eq_lem_28 h.2.1) (h_exp_le_hyp_114.1.mvpoly_poly_eq_lem_28 h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, h_exp_le_hyp_114.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem core_arithmetic_eq_lem_25186 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {E E' : towerBound → Γ}
    (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') : norm_integral_eq_of_measurable_lem (x E) = norm_integral_eq_of_measurable_lem (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 h_exp_le_hyp_114.1 fun c => by rw [hE.2, h_exp_le_hyp_114.2]
  rw [← hx g E hE, norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← dist_smul g, convex_measure_eq_zero_lem_972]

variable [AddCommGroup Γ]
theorem shift {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z) (κ : Δ → Γ) :
    MatrixLinearNs1134 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.wittSubspaceDef_454 hE fun z => Equiv.addRight (κ z)

structure WittSubspaceNs64 (A D : towerBound → Γ) (Z : towerBound → Δ) : Prop where
  val_fld_2576 : MatrixLinearNs1134 A
  val_fld_6418 : MatrixLinearNs1134 D
  indA : Indep A (mvpoly_poly_eq_lem_28 D Z)
  matrix_linear_eq_zero_of_sum_prod_lem : Indep D Z

theorem mvpoly_poly_eq_zero_lem_158 {A : towerBound → Γ} {Z : towerBound → Δ} (hA : MatrixLinearNs1134 A) (h : Indep A Z) : ∃ D, WittSubspaceNs64 A D Z := by
  obtain ⟨D, hD, ind⟩ := sum_eq_zero_of_submodule_card_lem Γ (hA.1.mvpoly_poly_eq_lem_28 h.2.1)
  exact ⟨D, hA, hD, (ind.convex_measure_eq_lem_18 h).2, disjoint_exists_lem_4 ind⟩

namespace WittSubspaceNs64
variable {A D : towerBound → Γ} {Z : towerBound → Δ} (h : WittSubspaceNs64 A D Z)
include h
omit [AddCommGroup Γ] in
theorem core_arithmetic_eq_lem_16774 : Indep D (mvpoly_poly_eq_lem_28 A Z) := (h.indA.convex_measure_eq_lem_18 h.matrix_linear_eq_zero_of_sum_prod_lem).2
omit [AddCommGroup Γ] in
theorem core_arithmetic_eq_lem_11516 : Indep A Z := disjoint_exists_lem_4 h.indA
omit [AddCommGroup Γ] in
theorem deriv_norm_eventually_lem : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A D) := convex_measure_iff_lem_102.2 ⟨h.val_fld_2576, h.val_fld_6418, core_arithmetic_eq_lem_12518 h.indA⟩
theorem left (κ : Γ × Δ → Γ) : WittSubspaceNs64 (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.val_fld_2576 h.indA κ).1, h.val_fld_6418, (shift h.val_fld_2576 h.indA κ).2, h.matrix_linear_eq_zero_of_sum_prod_lem⟩
theorem right (κ : Δ → Γ) : WittSubspaceNs64 A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.val_fld_2576, (shift h.val_fld_6418 h.matrix_linear_eq_zero_of_sum_prod_lem κ).1,
    h.indA.mono (core_arithmetic_eq_lem_17244 A) (convex_measure_exists_lem_434 (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (mvpoly_poly_eq_lem_28 D Z)),
    (shift h.val_fld_6418 h.matrix_linear_eq_zero_of_sum_prod_lem κ).2⟩
end WittSubspaceNs64

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634
