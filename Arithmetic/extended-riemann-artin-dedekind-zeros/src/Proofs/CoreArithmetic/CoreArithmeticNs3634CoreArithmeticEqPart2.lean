module

public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {Γ Δ Θ : Type}

theorem core_arithmetic_eq_lem_17244 (Z : towerBound → Γ) : IsConvexMeasureEqPred184 Z Z := fun _ _ h => h
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem convex_measure_exists_lem_434 (f : Γ → Δ) (Z : towerBound → Γ) : IsConvexMeasureEqPred184 (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
theorem core_arithmetic_eq_lem_12518 {Z : towerBound → Γ} {Y : towerBound → Δ} {Y' : towerBound → Θ} (h : Indep Z (mvpoly_poly_eq_lem_28 Y Y')) :
    Indep Z Y := h.mono (core_arithmetic_eq_lem_17244 Z) (convex_measure_eq_lem_7102 Y Y')
theorem disjoint_exists_lem_4 {Z : towerBound → Γ} {Y : towerBound → Δ} {Y' : towerBound → Θ} (h : Indep Z (mvpoly_poly_eq_lem_28 Y Y')) :
    Indep Z Y' := h.mono (core_arithmetic_eq_lem_17244 Z) (inj_eq_lem_156 Y Y')

theorem disjoint_exists_lem_48 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') :
    ∃ (g : convexMeasureDef_312) (I I' : Finset CombinatoricsGraphNs16),
    Disjoint I I' ∧ DependsOn (convex_measure_eq_lem_1760 g Z) (I : Set CombinatoricsGraphNs16) ∧ DependsOn (convex_measure_eq_lem_1760 g Z') (I' : Set CombinatoricsGraphNs16) :=
  let ⟨g, I, hI, h_lin_indep_not_hyp⟩ := CombinatoricsGraphNs454.disjoint_exists_lem_48 (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), h_lin_indep_not_hyp true, h_lin_indep_not_hyp false⟩
theorem combinatorics_graph_prop_lem_972 {Z : towerBound → Γ} {Z' : towerBound → Δ} {I : Set CombinatoricsGraphNs16} (h : DependsOn Z I)
    (h' : IsConvexMeasureEqPred184 Z' Z) : DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem core_arithmetic_exists_lem_398 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z' Z) (g : convexMeasureDef_312) :
    IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g Z') (convex_measure_eq_lem_1760 g Z) := fun _ _ e => h _ _ e

variable [Fintype Γ]

theorem convex_measure_eq_lem_6604 {E E' : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' ∧ convex_measure_eq_lem_1760 g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.mvpoly_poly_eq_lem_28 h.1 h.2.1) (Loc.mvpoly_poly_eq_lem_28 h'.1 h'.2.1)
    fun c => by simp only [mvpoly_poly_eq_lem_28, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, h_exp_le_hyp_114.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, mvpoly_poly_eq_lem_28, convex_measure_eq_lem_1760] using hg⟩

theorem core_arithmetic_eq_lem_25186 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x)
    {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') : norm_integral_eq_of_measurable_lem (x E) = norm_integral_eq_of_measurable_lem (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 h_exp_le_hyp_114.1 fun c => by rw [hE.2, h_exp_le_hyp_114.2]
  have tensor_liouville_le_of_abs_lem_4 : g • (0 : W.M.F) = 0 := by
    simpa only [CoreArithmeticNs3666.zero_smul'] using smul_comm g (0 : NNReal) (0 : W.M.F)
  rw [← hg, ← hx g E hE, norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← dist_smul g (x E) 0, tensor_liouville_le_of_abs_lem_4]

variable [AddCommGroup Γ]

theorem shift {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z) (κ : Δ → Γ) :
    MatrixLinearNs1134 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.wittSubspaceDef_454 hE fun z => Equiv.addRight (κ z)

structure WittSubspaceNs64 (A D : towerBound → Γ) (Z : towerBound → Δ) : Prop where
  val_fld_2576 : MatrixLinearNs1134 A
  val_fld_6418 : MatrixLinearNs1134 D
  indA : Indep A (mvpoly_poly_eq_lem_28 D Z)
  matrix_linear_eq_zero_of_sum_prod_lem : Indep D Z

theorem mvpoly_poly_eq_zero_lem_158 {A : towerBound → Γ} {Z : towerBound → Δ} (hA : MatrixLinearNs1134 A) (h : Indep A Z) :
    ∃ D, WittSubspaceNs64 A D Z := by
  obtain ⟨D, hD, ind⟩ := sum_eq_zero_of_submodule_card_lem Γ (Loc.mvpoly_poly_eq_lem_28 hA.1 h.2.1)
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
  have h' := shift h.val_fld_2576 h.indA κ; ⟨h'.1, h.val_fld_6418, h'.2, h.matrix_linear_eq_zero_of_sum_prod_lem⟩

theorem right (κ : Δ → Γ) : WittSubspaceNs64 A (fun ω => D ω + κ (Z ω)) Z :=
  have h' := shift h.val_fld_6418 h.matrix_linear_eq_zero_of_sum_prod_lem κ
  ⟨h.val_fld_2576, h'.1, h.indA.mono (core_arithmetic_eq_lem_17244 A) fun _ _ e => by simp_all [mvpoly_poly_eq_lem_28], h'.2⟩

end WittSubspaceNs64

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634
