module

public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs3634

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ Γ' Δ' : Type}

def ConvexMeasureNs250 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (towerBound → Γ) → W.M.F) (Z : towerBound → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, MatrixLinearNs1134 E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ

def IsConvexMeasureLePred118 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (towerBound → Γ) → W.M.F) : Prop :=
  ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ

def Le [Fintype Γ] [AddCommGroup Γ] (x y : (towerBound → Γ) → W.M.F) : Prop :=
  ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'

structure ConvexMeasureStruct116 [Fintype Γ] (x : (towerBound → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  coreArithmeticDef_824 : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (x E)

private theorem convex_measure_le_lem_3216 (x y x' y' : W.M.F) :
    tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 x y' + (tensorLiouvilleDef_126 y x' + tensorLiouvilleDef_126 y y') ≤ tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') := by
  have h1 := convex_measure_le_lem_3684 (x ⊞₂ y) x' y'
  have h2 := convex_measure_le_lem_3684 x' x y
  have h3 := convex_measure_le_lem_3684 y' x y
  rw [convex_measure_eq_lem_500 (x ⊞₂ y) x', convex_measure_eq_lem_500 (x ⊞₂ y) y'] at h1
  linarith [convex_measure_eq_lem_500 x' x, convex_measure_eq_lem_500 x' y, convex_measure_eq_lem_500 y' x, convex_measure_eq_lem_500 y' y]

private theorem disjoint_eq_lem_42 : ConvexMeasureConeNs14 (0 : W.M.F) := fun p _ => by simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm]

private theorem convex_measure_eq_of_disjoint_lem_54 {Γ : Type} {Z : towerBound → Γ} {I I' : Finset CombinatoricsGraphNs16} {g : convexMeasureDef_312}
    (IsConvexMeasureExistsPred82 : DependsOn Z ↑I) (hg : Renaming (↑g) I') (h_step_hyp_432 : Disjoint I I') : convex_measure_eq_lem_1760 g Z = Z := by
  funext ω
  refine IsConvexMeasureExistsPred82 fun i hi => ?_
  have h := hg.1 ((g : Equiv.Perm towerBound).symm ω)
  simp only [Equiv.apply_symm_apply] at h
  exact (congrFun h ⟨i, Finset.disjoint_left.mp h_step_hyp_432 hi⟩).symm

private theorem convex_measure_eq_lem_4444 {Γ : Type} (Z : towerBound → Γ) (y : W.M.F) : ConvexMeasureConeNs2 Z (absDef_484 Z y) ∧ tensorLiouvilleDef_126 y
    (absDef_484 Z y) = norm_integral_eq_of_measurable_lem (absDef_484 Z y) ^ 2 ∧ norm_integral_eq_of_measurable_lem y ^ 2 = norm_integral_eq_of_measurable_lem (absDef_484 Z y) ^ 2 + dist y (absDef_484 Z y) ^ 2 :=
  have h := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (X := W.M.F) Z).1 (closed_abs_eq_lem_2 Z).2 y
  ⟨h.1, h.2.1, CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 y⟩

private theorem convex_measure_prop_lem_1642 {Γ : Type} (Z : towerBound → Γ) : CoreArithmeticNs176.ConvexMeasureNs650 {p : W.M.F | ConvexMeasureConeNs2 Z p} :=
  ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2

private theorem core_arithmetic_prop_lem_2646 {α β : Type} {X : towerBound → α} {Y : towerBound → β} (F : β → α)
    (h : ∀ ω, X ω = F (Y ω)) : IsConvexMeasureEqPred184 X Y := fun ω ω' e => by rw [h, h, e]

private theorem convex_measure_eq_lem_2684 [W.IsDense] [Fintype Γ] {x y : (towerBound → Γ) → W.M.F}
    (hx : Eqv x) (hy : ConvexMeasureStruct116 y)
    {A D : towerBound → Γ} {Z : towerBound → Δ} (h : CoreArithmeticNs3634.WittSubspaceNs64 A D Z) {z : W.M.F} (hz : ConvexMeasureConeNs2 Z z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = x A ⊞₂ (y D ⊞₂ z) := by
  have hind := (Indep.convex_measure_eq_lem_18 h.indA h.matrix_linear_eq_zero_of_sum_prod_lem).2
  have hxA := ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hx h.val_fld_2576) (CoreArithmeticNs3634.convex_measure_eq_lem_7102 A Z)
  have h_mem_hyp_1534 := ConvexMeasureConeNs2.mono hz (CoreArithmeticNs3634.inj_eq_lem_156 A Z)
  have c := fun {u v : W.M.F} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A Z) u) (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A Z) v) =>
    (convex_measure_eq_lem_3186 hind (hy.coreArithmeticDef_824 D h.val_fld_6418) (Eqv.polynomial_rings_exists_lem hy.eqv h.val_fld_6418) hu core_arithmetic_eq_lem_15176).2
  exact ⟨by rw [c hxA h_mem_hyp_1534, convex_measure_eq_lem_5090 (y D)], by rw [convex_measure_eq_lem_5090 (x A) z, c h_mem_hyp_1534 hxA, convex_measure_eq_lem_5090 _ (x A)]⟩

private theorem convex_measure_prop_lem_1178 [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {a b : ℝ}
    {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) (hxy : IsConvexMeasureLePred118 a x y) {Z : towerBound → Δ} {f : Δ → Γ}
    {z : W.M.F} (hz : ConvexMeasureConeNs2 Z z) (hyz : ConvexMeasureNs250 b y Z f z) : ConvexMeasureNs250 (2 * a + 2 * b) x Z f z := by
  intro E hE h_step_hyp_30520
  obtain ⟨D, hD⟩ := CoreArithmeticNs3634.mvpoly_poly_eq_zero_lem_158 hE h_step_hyp_30520
  have h_mem_hyp_2138 := hyz D hD.val_fld_6418 hD.matrix_linear_eq_zero_of_sum_prod_lem
  have hm := CoreArithmeticNs3634.WittSubspaceNs64.left hD fun p => -p.1
  have hp := CoreArithmeticNs3634.WittSubspaceNs64.left hD fun p => f p.2
  dsimp only at hm hp
  have hm' := CoreArithmeticNs3634.WittSubspaceNs64.right hm f
  have hp' := CoreArithmeticNs3634.WittSubspaceNs64.right hp f
  have s1 := hxy _ D (CoreArithmeticNs3634.WittSubspaceNs64.deriv_norm_eventually_lem hm)
  have witt_subspace_eq_lem_2272 := hxy _ _ (CoreArithmeticNs3634.WittSubspaceNs64.deriv_norm_eventually_lem hm')
  simp only [add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left] at s1 witt_subspace_eq_lem_2272
  set MatrixLinearNs2500 : towerBound → Γ := fun ω => E ω + -D ω
  set WittSubspaceNs1200 : towerBound → Γ := fun ω => E ω + f (Z ω)
  set D' : towerBound → Γ := fun ω => D ω + f (Z ω)
  have reg := fun {A D''} (h : CoreArithmeticNs3634.WittSubspaceNs64 A D'' Z) => convex_measure_eq_lem_2684 hx hy h hz
  have d1 := convex_measure_eq_lem_7224 (x WittSubspaceNs1200) (y D ⊞₂ z) (x WittSubspaceNs1200) (y D' ⊞₂ z)
  have d2 := convex_measure_eq_lem_7224 (x WittSubspaceNs1200 ⊞₂ y D') z (x MatrixLinearNs2500 ⊞₂ y D') z
  have d3 := convex_measure_eq_lem_7224 (x MatrixLinearNs2500) (y D' ⊞₂ z) (x MatrixLinearNs2500) (y D ⊞₂ z)
  have core_arithmetic_le_lem_3474 := convex_measure_eq_lem_7224 (x MatrixLinearNs2500 ⊞₂ y D) z (x E ⊞₂ y D) z
  rw [← (reg hp).2, ← (reg hp').2] at d1
  rw [← (reg hp').1, ← (reg hm').1] at d2
  rw [← (reg hm').2, ← (reg hm).2] at d3
  rw [← (reg hm).1, ← (reg hD).1] at core_arithmetic_le_lem_3474
  simp only [dist_self, add_zero, zero_add] at d1 d2 d3 core_arithmetic_le_lem_3474
  have h_abs_hyp_52 := ConvexMeasureConeNs2.mono hz (CoreArithmeticNs3634.inj_eq_lem_156 E Z)
  have hxE := ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hx hE) (CoreArithmeticNs3634.convex_measure_eq_lem_7102 E Z)
  have hxF := ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hx hp.val_fld_2576)
    (CoreArithmeticNs3634.convex_measure_exists_lem_434 (fun p : Γ × Δ => p.1 + f p.2) (mvpoly_poly_eq_lem_28 E Z))
  rw [← (convex_measure_eq_lem_3186 (Indep.convex_measure_eq_lem_18 hD.indA hD.matrix_linear_eq_zero_of_sum_prod_lem).2 (hy.coreArithmeticDef_824 D hD.val_fld_6418)
    (Eqv.polynomial_rings_exists_lem hy.eqv hD.val_fld_6418) (fun g hg => by rw [convex_measure_eq_lem_3814, hxF g hg, h_abs_hyp_52 g hg])
    (fun g hg => by rw [convex_measure_eq_lem_3814, hxE g hg, h_abs_hyp_52 g hg])).1]
  linarith [dist_triangle4 (y D' ⊞₂ (x WittSubspaceNs1200 ⊞₂ z)) (y D' ⊞₂ (x MatrixLinearNs2500 ⊞₂ z)) (y D ⊞₂ (x MatrixLinearNs2500 ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_triangle (y D ⊞₂ (x WittSubspaceNs1200 ⊞₂ z)) (y D' ⊞₂ (x WittSubspaceNs1200 ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_comm (y D ⊞₂ z) (y D' ⊞₂ z), dist_comm (x MatrixLinearNs2500 ⊞₂ y D) (x E ⊞₂ y D)]

private theorem zmod_eq_lem_786 [Fintype Γ] (ϱ : NNReal) : ConvexMeasureStruct116 fun E : towerBound → Γ => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E :=
  ⟨fun g E hE => by rw [smul_comm, convex_measure_eq_zero_lem_496 g E hE], fun E hE p hp => by
    rw [convex_measure_eq_lem_1146]
    exact mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg (convex_measure_eq_lem_3042 hE.1 p hp)⟩

private theorem convex_measure_eq_lem_5358 [Fintype Γ] [AddCommGroup Γ] (ϱ : NNReal) {Z : towerBound → Δ} (κ : Δ → Γ) :
    ConvexMeasureNs250 0 (fun E : towerBound → Γ => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) Z κ (ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  intro D hD val_fld_5042
  have h_eq_hyp_9734 := CoreArithmeticNs3634.convex_measure_exists_lem_434 (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (mvpoly_poly_eq_lem_28 D Z)
  have h_eq_hyp_3864 := CoreArithmeticNs3634.convex_measure_exists_lem_434 (fun p : Γ × Δ => (p.1 - κ p.2, p.2))
    (mvpoly_poly_eq_lem_28 (fun ω => D ω + κ (Z ω)) Z)
  simp only [add_sub_cancel_right] at h_eq_hyp_9734 h_eq_hyp_3864
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← (convex_measure_eq_zero_lem_1022 (CoreArithmeticNs3634.shift hD val_fld_5042 κ).2).1,
    ← (convex_measure_eq_zero_lem_1022 val_fld_5042).1, convex_measure_eq_lem_5488 (W := W) h_eq_hyp_9734 h_eq_hyp_3864, dist_self]

variable [W.IsDense]

theorem convex_measure_le_of_disjoint_lem_10 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) (hZ' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) {x y : W.M.F}
    (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I' y) (hN : ConvexMeasureConeNs14 x) (hN₀ : ConvexMeasureConeNs14 (absDef_484 Z x)) :
    dist (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y)) (absDef_484 Z x ⊞₂ absDef_484 Z' y) ^ 2 ≤
      2 * dist x (absDef_484 Z x) * norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 Z' y)) := by
  obtain ⟨hxF, h_step_hyp_21662, hxn⟩ := convex_measure_eq_lem_4444 Z x
  obtain ⟨polynomial_rings_eq_lem_5492, h_step_hyp_17630, -⟩ := convex_measure_eq_lem_4444 Z' y
  set x₀ := absDef_484 Z x
  set y₀ := absDef_484 Z' y
  set p := absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y₀)
  have h_step_hyp_5962 : ConvexMeasureConeNs26 I x₀ := convex_measure_prop_lem_712 IsConvexMeasureExistsPred82 x
  have h_step_hyp_34600 : ConvexMeasureConeNs26 I' y₀ := convex_measure_prop_lem_712 hZ' y
  have e1 : tensorLiouvilleDef_126 x y₀ = 0 := convex_measure_eq_zero_of_disjoint_lem_2 hd hN hx h_step_hyp_34600
  have e2 : tensorLiouvilleDef_126 x₀ y₀ = 0 := convex_measure_eq_zero_of_disjoint_lem_2 hd hN₀ h_step_hyp_5962 h_step_hyp_34600
  have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 y x₀ = 0 := by rw [convex_measure_eq_lem_500]; exact convex_measure_eq_zero_of_disjoint_lem_2 hd hN₀ h_step_hyp_5962 hy
  obtain ⟨hc, polynomial_rings_eq_lem_148⟩ := closed_abs_eq_lem_2 (X := W.M.F) (mvpoly_poly_eq_lem_28 Z Z')
  have hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z Z') (x₀ ⊞₂ y₀) := hc.box _ (ConvexMeasureConeNs2.mono hxF fun _ _ h => congrArg Prod.fst h) _
    (ConvexMeasureConeNs2.mono polynomial_rings_eq_lem_5492 fun _ _ h => congrArg Prod.snd h)
  have hA : norm_integral_eq_of_measurable_lem (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y)) ≤ norm_integral_eq_of_measurable_lem p :=
    CoreArithmeticNs3634.core_arithmetic_le_of_closed_lem hc polynomial_rings_eq_lem_148 fun v core_arithmetic_eq_lem_15176 => CoreArithmeticNs3634.core_arithmetic_le_of_disjoint_lem_10 hd hZ' hN hx hy
      fun g J hg' hg matrix_eq_zero_lem_168 => core_arithmetic_eq_lem_15176 g (by
        show (fun ω => (convex_measure_eq_lem_1760 g Z ω, convex_measure_eq_lem_1760 g Z' ω)) = mvpoly_poly_eq_lem_28 Z Z'
        rw [convex_measure_eq_of_disjoint_lem_54 IsConvexMeasureExistsPred82 hg matrix_eq_zero_lem_168.symm, hg'])
  have hC : dist x x₀ - norm_integral_eq_of_measurable_lem (absDef_564 y₀) ≤ dist (x ⊞₂ y₀) p := by
    obtain ⟨h_mem_hyp_3966, h_step_hyp_41518⟩ := closed_disjoint_abs_exists_lem (X := W.M.F) I
    have h1 : dist (absDef_310 I (x ⊞₂ y₀)) (absDef_310 I p) ≤ dist (x ⊞₂ y₀) p := by
      simpa [absDef_310] using (CoreArithmeticNs176.convex_measure_exists_lem_332 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem h_mem_hyp_3966 h_step_hyp_41518)).dist_le_mul _ p
    have h_step_hyp_43114 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z Z') p := (convex_measure_le_of_closed_lem hc polynomial_rings_eq_lem_148 _).1
    rw [CoreArithmeticNs3634.core_arithmetic_eq_of_disjoint_lem_20 hd hN hx h_step_hyp_34600, convex_measure_eq_of_disjoint_lem_10 hd IsConvexMeasureExistsPred82 hZ' h_step_hyp_43114] at h1
    obtain ⟨h_eq_hyp_2230, h_step_hyp_60518⟩ := closed_abs_eq_lem_2 (X := W.M.F) Z
    have artin_galois_exists_of_submodule_matrix_lem : dist x x₀ ^ 2 + dist x₀ (absDef_484 Z p) ^ 2 ≤ dist x (absDef_484 Z p) ^ 2 :=
      (CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem h_eq_hyp_2230 h_step_hyp_60518) x).2 _ (convex_measure_eq_lem_4444 Z p).1
    have h_eq_hyp_6180 := dist_triangle x (x ⊞₂ absDef_564 y₀) (absDef_484 Z p)
    rw [CoreArithmeticNs3666.convex_measure_le_lem_3588] at h_eq_hyp_6180
    nlinarith [sq_nonneg (dist x₀ (absDef_484 Z p)), dist_nonneg (x := x) (y := x₀),
      dist_nonneg (x := x) (y := absDef_484 Z p)]
  have hB : norm_integral_eq_of_measurable_lem p ^ 2 ≤ norm_integral_eq_of_measurable_lem x₀ ^ 2 + norm_integral_eq_of_measurable_lem y₀ ^ 2 + 2 * dist x x₀ * norm_integral_eq_of_measurable_lem (absDef_564 y₀) := by
    have hw : norm_integral_eq_of_measurable_lem (x ⊞₂ y₀) ^ 2 = norm_integral_eq_of_measurable_lem p ^ 2 + dist (x ⊞₂ y₀) p ^ 2 :=
      CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem hc polynomial_rings_eq_lem_148 _
    rw [convex_measure_le_lem_3988, e1, hxn] at hw
    rcases le_total (dist x x₀) (norm_integral_eq_of_measurable_lem (absDef_564 y₀)) with h | h <;>
      nlinarith [dist_nonneg (x := x) (y := x₀), convex_measure_eq_zero_lem_728 (absDef_564 y₀),
        dist_nonneg (x := x ⊞₂ y₀) (y := p)]
  have hz : dist (x₀ ⊞₂ y₀) (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y)) ^ 2 ≤ norm_integral_eq_of_measurable_lem (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y)) ^ 2 -
      (2 * tensorLiouvilleDef_126 (x ⊞₂ y) (x₀ ⊞₂ y₀) - norm_integral_eq_of_measurable_lem (x₀ ⊞₂ y₀) ^ 2) :=
    (convex_measure_le_of_closed_lem hc polynomial_rings_eq_lem_148 (x ⊞₂ y)).2.2.2.2 _ hu
  have hip := convex_measure_le_lem_3216 x y x₀ y₀
  rw [h_step_hyp_21662, e1, matrix_linear_eq_lem_9940, h_step_hyp_17630] at hip
  have h_nat_deg_hyp_74 : norm_integral_eq_of_measurable_lem (x₀ ⊞₂ y₀) ^ 2 = norm_integral_eq_of_measurable_lem x₀ ^ 2 + norm_integral_eq_of_measurable_lem y₀ ^ 2 := by rw [convex_measure_le_lem_3988, e2]; ring
  have hA2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hA 2
  rw [dist_comm]
  nlinarith

theorem convex_measure_le_lem_634 {Z₁ : towerBound → Γ'} {Z₂ : towerBound → Δ'} (h : Indep Z₁ Z₂) {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₁) (hZ' : IsConvexMeasureEqPred184 Z' Z₂) {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z₁ x) (hy : ConvexMeasureConeNs2 Z₂ y) (hN : ConvexMeasureConeNs14 x)
    (hN₀ : ConvexMeasureConeNs14 (absDef_484 Z x)) : dist (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y)) (absDef_484 Z x ⊞₂ absDef_484 Z' y) ^ 2 ≤ 2 * dist x
    (absDef_484 Z x) * norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 Z' y)) := by
  obtain ⟨g, I, I', h_step_hyp_432, hI, hI'⟩ := CoreArithmeticNs3634.disjoint_exists_lem_48 h
  have e : ∀ {Γ : Type} (Z : towerBound → Γ) (u : W.M.F), absDef_484 (convex_measure_eq_lem_1760 g Z) (g • u) = g • absDef_484 Z u :=
    fun Z u => (convex_measure_eq_lem_4778 g Z u).symm
  have h := convex_measure_le_of_disjoint_lem_10 (Z := convex_measure_eq_lem_1760 g Z) (Z' := convex_measure_eq_lem_1760 g Z') h_step_hyp_432
    (CoreArithmeticNs3634.combinatorics_graph_prop_lem_972 hI fun _ _ h => IsConvexMeasureExistsPred82 _ _ h)
    (CoreArithmeticNs3634.combinatorics_graph_prop_lem_972 hI' fun _ _ h => hZ' _ _ h)
    ((ConvexMeasureConeNs2.smul hx g).convex_measure_prop_lem_1182 hI) ((ConvexMeasureConeNs2.smul hy g).convex_measure_prop_lem_1182 hI')
    (hN.g g) (e Z x ▸ hN₀.g g)
  rw [← convex_measure_eq_lem_3814, show mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g Z) (convex_measure_eq_lem_1760 g Z') = convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 Z Z') from rfl, e, e, e, ← convex_measure_eq_lem_3814,
    (convex_measure_eq_lem_3160 _ _).1] at h
  simpa only [_root_.dist_smul] using h

theorem convex_measure_eq_lem_5218 {Z₁ : towerBound → Γ} {Z₃ : towerBound → Θ} {Z : towerBound → Γ'} (h : Indep Z₁ Z₃)
    (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₃) {x₁ u : W.M.F}
    (n₁ : ConvexMeasureConeNs14 x₁) (f₁ : ConvexMeasureConeNs2 Z₁ x₁) (hu : ConvexMeasureConeNs2 Z₃ u) : absDef_484 (mvpoly_poly_eq_lem_28 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ absDef_484 Z u := by
  have ideal_mem_lem_130 : absDef_484 Z₁ x₁ = x₁ := CoreArithmeticNs176.convex_measure_mem_lem_500
      (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z₁).1 (closed_abs_eq_lem_2 Z₁).2) f₁
  have h := convex_measure_le_lem_634 h (fun _ _ h => h) IsConvexMeasureExistsPred82 f₁ hu n₁ (by rw [ideal_mem_lem_130]; exact n₁)
  rw [ideal_mem_lem_130, dist_self, mul_zero, zero_mul] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem convex_measure_eq_lem_982 {Z₂ : towerBound → Δ} {Z₃ : towerBound → Θ} {Z : towerBound → Γ'} (h : Indep Z₂ Z₃) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₃)
    {x₂ u : W.M.F} (n₂ : ConvexMeasureConeNs14 x₂) (f₂ : ConvexMeasureConeNs2 Z₂ x₂) (hu : ConvexMeasureConeNs2 Z₃ u) : absDef_484 Z (x₂ ⊞₂ u) = absDef_484 Z u := by
  refine convex_measure_eq_of_closed_lem_2 (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 fun v core_arithmetic_eq_lem_15176 => ?_
  have h' := (convex_measure_eq_lem_7626 h n₂ disjoint_eq_lem_42 (by rw [convex_measure_eq_lem_2852]; exact n₂) f₂ (fun g _ => convex_measure_eq_zero_lem_972 g) hu
    (ConvexMeasureConeNs2.mono core_arithmetic_eq_lem_15176 IsConvexMeasureExistsPred82)).2.1
  rwa [convex_measure_eq_lem_2438, show tensorLiouvilleDef_126 x₂ (0 : W.M.F) = 0 by simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem], zero_add] at h'

theorem convex_measure_eq_lem_1420 {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} {Z₃ : towerBound → Θ} {Z : towerBound → Γ'}
    (h₁ : Indep Z₁ (mvpoly_poly_eq_lem_28 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₃) {x₁ x₂ u : W.M.F}
    (n₁ : ConvexMeasureConeNs14 x₁) (f₁ : ConvexMeasureConeNs2 Z₁ x₁) (n₂ : ConvexMeasureConeNs14 x₂) (f₂ : ConvexMeasureConeNs2 Z₂ x₂) (hu : ConvexMeasureConeNs2 Z₃ u) : absDef_484 (mvpoly_poly_eq_lem_28 Z₁ Z)
    (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ absDef_484 Z u := by
  have hfix : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z₂ Z₃) (x₂ ⊞₂ u) :=
    (closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 Z₂ Z₃)).1.box _ (ConvexMeasureConeNs2.mono f₂ fun _ _ h => congrArg Prod.fst h) _
      (ConvexMeasureConeNs2.mono hu fun _ _ h => congrArg Prod.snd h)
  rw [convex_measure_eq_lem_5218 h₁ (fun _ _ h => IsConvexMeasureExistsPred82 _ _ (congrArg Prod.snd h)) n₁ f₁ hfix,
    convex_measure_eq_lem_982 h₂ IsConvexMeasureExistsPred82 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem val_iff_lem {x y : (towerBound → Γ) → W.M.F} : Le x y ↔ IsConvexMeasureLePred118 0 x y := by
  unfold Le IsConvexMeasureLePred118; simp only [dist_le_zero]

omit [W.IsDense] in
theorem convex_measure_iff_lem_148 {δ : ℝ} {x y : (towerBound → Γ) → W.M.F} : IsConvexMeasureLePred118 δ x y ↔ ∀ E', MatrixLinearNs1134 E' → ConvexMeasureNs250 δ x E'
    id (y E') := by
  exact ⟨fun h E' h_exp_le_hyp_114 E hE hind => h E E' (convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, hind⟩), fun h E E' h_step_hyp_336 =>
    have ⟨hE, h_exp_le_hyp_114, hind⟩ := convex_measure_iff_lem_102.1 h_step_hyp_336
    h E' h_exp_le_hyp_114 E hE hind⟩

omit [W.IsDense] in
theorem convex_measure_prop_lem_796 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {Z : towerBound → Δ} {f : Δ → Γ}
    {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : ConvexMeasureNs250 δ x Z f y := by
  intro E' h_exp_le_hyp_114 h_step_hyp_49296
  obtain ⟨g, rfl, h_lt_hyp_1028⟩ := CoreArithmeticNs3634.convex_measure_eq_lem_6604 hE h_exp_le_hyp_114 hi h_step_hyp_49296
  have core_arithmetic_eq_lem_15176 : convex_measure_eq_lem_1760 g (fun ω => E ω + f (Z ω)) = fun ω => convex_measure_eq_lem_1760 g E ω + f (Z ω) := by
    conv_rhs => rw [← h_lt_hyp_1028]
    rfl
  rwa [← core_arithmetic_eq_lem_15176, ← hx g _ (CoreArithmeticNs3634.shift hE hi f).1, ← hx g E hE, ← hy g h_lt_hyp_1028,
    ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814, _root_.dist_smul]

omit [W.IsDense] in
theorem Le.smul {x y : (towerBound → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le
    (fun E => c • x E) fun E => c • y E := by
  intro E E' hu
  show (c • x _) ⊞₂ (c • y E') = (c • x E) ⊞₂ (c • y E')
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, h E E' hu]

omit [W.IsDense] in
theorem convex_measure_eq_lem_2336 : Le (IsMvpolyPolyIdealEqZeroPred12 W : (towerBound → Γ) → W.M.F) (IsMvpolyPolyIdealEqZeroPred12 W) := by
  intro E E' hu
  obtain ⟨hE, -, h_step_hyp_45422⟩ := convex_measure_iff_lem_102.1 hu
  have hs : Indep (fun ω => E ω + E' ω) E' := (CoreArithmeticNs3634.shift hE h_step_hyp_45422 id).2
  rw [← (convex_measure_eq_zero_lem_1022 hs).1, ← (convex_measure_eq_zero_lem_1022 h_step_hyp_45422).1]
  refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;> simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
  · exact ⟨by rw [h.1, h.2], h.2⟩
  · exact ⟨add_right_cancel (b := E' ω) (by rw [h.1, h.2]), h.2⟩

set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem convex_measure_eq_lem_1964 : ConvexMeasureStruct116 (IsMvpolyPolyIdealEqZeroPred12 W : (towerBound → Γ) → W.M.F) := by
  exact ⟨convex_measure_eq_zero_lem_496, fun _ hE => convex_measure_eq_lem_3042 hE.1⟩

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.polynomial_rings_eq_zero_lem_4 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ)
    {E E' : towerBound → Γ}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hE, h_exp_le_hyp_114, h_step_hyp_45422⟩ := convex_measure_iff_lem_102.1 hE
    have hs := CoreArithmeticNs3634.shift hE h_step_hyp_45422 fun e => m • e
    rw [← ih, ← h (fun ω => E ω + m • E' ω) E' (convex_measure_iff_lem_102.2 ⟨hs.1, h_exp_le_hyp_114, hs.2⟩)]
    simp only [succ_nsmul, add_assoc]

theorem ConvexMeasureNs250.box {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) {Z : towerBound → Δ} {f : Δ → Γ}
    {y y' : W.M.F}
    (hy : ConvexMeasureConeNs2 Z y) (hy' : ConvexMeasureConeNs2 Z y') (h : ConvexMeasureNs250 δ x Z f y) : ConvexMeasureNs250 δ x Z f (y ⊞₂ y') := by
  intro E hE h_step_hyp_30520
  have hs := CoreArithmeticNs3634.shift hE h_step_hyp_30520 f
  rw [(convex_measure_eq_lem_3186 hs.2 (hx.coreArithmeticDef_824 _ hs.1) (Eqv.polynomial_rings_exists_lem hx.eqv hs.1) hy hy').2,
    (convex_measure_eq_lem_3186 h_step_hyp_30520 (hx.coreArithmeticDef_824 E hE) (Eqv.polynomial_rings_exists_lem hx.eqv hE) hy hy').2]
  exact (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE h_step_hyp_30520)

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.convex_measure_eq_lem_996 {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ h_step_hyp_29182 : ℝ≥0} (h : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) : Le x fun E => h_step_hyp_29182 • IsMvpolyPolyIdealEqZeroPred12 W E := by
  intro E E' hu
  obtain ⟨t, rfl⟩ : ∃ t, h_step_hyp_29182 = ϱ + t := ⟨h_step_hyp_29182 - ϱ, (add_tsub_cancel_of_le h_lt_hyp_82).symm⟩
  rw [← convex_measure_eq_zero_lem_602, ← convex_measure_eq_zero_lem_602]
  exact congrArg (· ⊞₂ (t • IsMvpolyPolyIdealEqZeroPred12 W E')) (h E E' hu)

theorem convex_measure_le_lem_1746 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (hf : Le x x) {E : towerBound → Γ}
    (hE : MatrixLinearNs1134 E) {u : W.M.F} (hu : ConvexMeasureNs956 u) : 0 ≤ tensorLiouvilleDef_126 (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, h_le_hyp_12454⟩ := sum_eq_zero_of_submodule_card_lem Γ (Loc.mvpoly_poly_eq_lem_28 hE.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I))
  have hs := CoreArithmeticNs3634.shift hD h_le_hyp_12454 fun p => p.1
  have hle := hf E D (convex_measure_iff_lem_102.2 ⟨hE, hD, Indep.symm (CoreArithmeticNs3634.core_arithmetic_eq_lem_12518 h_le_hyp_12454)⟩)
  rw [show (fun ω => E ω + D ω) = fun ω => D ω + E ω from funext fun ω => add_comm _ _] at hle
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := CoreArithmeticNs3666.convex_measure_le_lem_3684 u (x fun ω => D ω + E ω) (x D)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 u, CoreArithmeticNs3666.convex_measure_eq_lem_500 u, convex_measure_eq_zero_lem_192 (CoreArithmeticNs3634.disjoint_exists_lem_4 hs.2)
      (hx.coreArithmeticDef_824 _ hs.1) (Eqv.polynomial_rings_exists_lem hx.eqv hs.1) hI, convex_measure_eq_zero_lem_192
      (CoreArithmeticNs3634.disjoint_exists_lem_4 h_le_hyp_12454) (hx.coreArithmeticDef_824 D hD) (Eqv.polynomial_rings_exists_lem hx.eqv hD) hI, hle,
    CoreArithmeticNs3666.convex_measure_eq_lem_5090] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have mvpoly_poly_tot_deg_le_lem_206 := (convex_measure_eq_lem_7626 h_le_hyp_12454 (hx.coreArithmeticDef_824 D hD) disjoint_eq_lem_42
    (by rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852]; exact hx.coreArithmeticDef_824 D hD) (Eqv.polynomial_rings_exists_lem hx.eqv hD)
    (fun g _ => convex_measure_eq_zero_lem_972 g)
    (ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hx.eqv hE) (CoreArithmeticNs3634.convex_measure_eq_lem_7102 E (IsPrimeLePred116 I)))
    (ConvexMeasureConeNs2.mono hI (CoreArithmeticNs3634.inj_eq_lem_156 E (IsPrimeLePred116 I)))).2.1
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_2438, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128, zero_add, CoreArithmeticNs3666.convex_measure_eq_lem_500] at mvpoly_poly_tot_deg_le_lem_206
  linarith [CoreArithmeticNs3666.convex_measure_eq_lem_500 ((x D) ⊞₂ (x E)) u]

theorem convex_measure_prop_lem_62 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (κ : Δ → Γ) : ConvexMeasureNs250 (2 * δ) x Z κ (ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  simpa using convex_measure_prop_lem_1178 hx (zmod_eq_lem_786 ϱ) h
    (fun g hg => by rw [smul_comm, convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82 g hg]) (convex_measure_eq_lem_5358 ϱ κ)

theorem convex_measure_eq_lem_4232 {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (hi : Indep E Z) (κ : Δ → Γ) : x
    (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z = x E ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z := by
  simpa using convex_measure_prop_lem_62 hx (val_iff_lem.1 h) hi.2.1 κ E hE hi

set_option linter.unusedVariables false in
theorem SchemesCurvesNs116 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) (h : Le x y) {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    {f : Δ → Γ} {z : W.M.F} (hz : ConvexMeasureConeNs2 Z z) (h' : ConvexMeasureNs250 0 y Z f z) : ConvexMeasureNs250 0 x Z f z := by
  simpa using convex_measure_prop_lem_1178 hx hy (val_iff_lem.1 h) hz h'

theorem Le.trans {x y z : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) (hz : Eqv z) (h : Le x y)
    (h' : Le y z) : Le x z := by
  refine val_iff_lem.2 (convex_measure_iff_lem_148.2 fun E hE => ?_)
  simpa using convex_measure_prop_lem_1178 hx hy (val_iff_lem.1 h) (Eqv.polynomial_rings_exists_lem hz hE) (convex_measure_iff_lem_148.1 (val_iff_lem.1 h') E hE)

theorem TensorLiouvilleNs16 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    {E₁ E₂ : towerBound → Γ} (h₁ : MatrixLinearNs1134 E₁) (h₂ : MatrixLinearNs1134 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have : Nonempty Γ := ⟨0⟩
  have hPl : Loc (mvpoly_poly_eq_lem_28 E₁ E₂) := Loc.mvpoly_poly_eq_lem_28 h₁.1 h₂.1
  obtain ⟨A, hA, h_eq_hyp_2550⟩ := sum_eq_zero_of_submodule_card_lem Γ hPl
  have h_step_hyp_33602 := Indep.wittSubspaceDef_454 hA h_eq_hyp_2550 fun p => Equiv.subLeft p.1
  have h_le_hyp_11480 : MatrixLinearNs1134 fun ω => E₁ ω - A ω := h_step_hyp_33602.1
  have h_le_hyp_440 : MatrixLinearNs1134 fun ω => E₂ ω - A ω := (Indep.wittSubspaceDef_454 hA h_eq_hyp_2550 fun p => Equiv.subLeft p.2).1
  have core_arithmetic_exists_lem_630 : ∀ {E : towerBound → Γ}, MatrixLinearNs1134 E → Indep A E →
      dist (x E ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω - A ω) (x A ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω - A ω) ≤ δ := by
    intro E hE h_step_hyp_7626
    have h := h A (fun ω => E ω - A ω) <| MatrixLinearNs1134.comp (convex_measure_iff_lem_102.2
      ⟨hA, hE, h_step_hyp_7626⟩) (convex_measure_eq_lem_4216 ((Equiv.refl Γ).prodShear Equiv.subRight))
    rwa [show (fun ω => A ω + (E ω - A ω)) = E from funext fun ω => by abel] at h
  set c₁ := ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E₁ ω - A ω
  set c₂ := ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E₂ ω - A ω
  have h_step_hyp_41612 : dist (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₁) = dist (x E₁) (x E₂) := by
    rw [convex_measure_eq_lem_5090 (x E₁), convex_measure_eq_lem_5090 (x E₂)]
    exact (convex_measure_eq_lem_3186 h_step_hyp_33602.2 ((zmod_eq_lem_786 ϱ).coreArithmeticDef_824 _ h_le_hyp_11480)
      (fun g hg => by rw [smul_comm, convex_measure_eq_lem_6708 h_le_hyp_11480.1 g hg]) (ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hx h₁)
      (CoreArithmeticNs3634.convex_measure_eq_lem_7102 E₁ E₂)) (ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hx h₂) (CoreArithmeticNs3634.inj_eq_lem_156 E₁ E₂))).1
  have hVl : Loc fun ω => E₁ ω - E₂ ω := Loc.comp hPl fun p : Γ × Γ => p.1 - p.2
  have hbound : ∀ {Y : towerBound → Γ}, Loc Y →
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) (mvpoly_poly_eq_lem_28 Y fun ω => E₁ ω - E₂ ω) →
      H (mvpoly_poly_eq_lem_28 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) ≤ H Y + H fun ω => E₁ ω - E₂ ω :=
    fun hY hf => (log_card_sum_le_lem_82 (Loc.mvpoly_poly_eq_lem_28 hY hVl) hf).trans (convex_measure_le_lem_106 hY hVl)
  have hb₁ := hbound h_le_hyp_440.1 <| core_arithmetic_prop_lem_2646 (fun p => (p.1 + p.2, p.1)) fun ω =>
    Prod.ext (by dsimp only; abel) rfl
  have hb₂ := hbound h_le_hyp_11480.1 <| core_arithmetic_prop_lem_2646 (fun p => (p.1, p.1 - p.2)) fun ω =>
    Prod.ext rfl (by dsimp only; abel)
  have hc : dist c₁ c₂ ≤ ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := by
    rw [tensor_liouville_eq_lem_858]
    refine mul_le_mul_of_nonneg_left ?_ ϱ.coe_nonneg
    linarith [convex_measure_le_lem_2762 (W := W) h_le_hyp_11480.1 h_le_hyp_440.1, Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₁),
      Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₂)]
  linarith [dist_triangle4 (x E₁ ⊞₂ c₁) (x A ⊞₂ c₁) (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_triangle (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₂) (x E₂ ⊞₂ c₁), dist_comm (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_comm c₂ c₁, convex_measure_eq_lem_7224 (x A) c₁ (x A) c₂, convex_measure_eq_lem_7224 (x E₂) c₂ (x E₂) c₁, dist_self (x A),
    dist_self (x E₂), core_arithmetic_exists_lem_630 h₁ (CoreArithmeticNs3634.core_arithmetic_eq_lem_12518 h_eq_hyp_2550),
    core_arithmetic_exists_lem_630 h₂ (CoreArithmeticNs3634.disjoint_exists_lem_4 h_eq_hyp_2550)]

theorem convex_measure_le_lem_2224 {δ : ℝ} {q : (towerBound → Γ) → W.M.F} (hq : ConvexMeasureStruct116 q) {ϱ : ℝ≥0}
    (h : Le q fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) {f : Δ → Γ} (hf : MatrixLinearNs1134 (f ∘ Z))
    {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (h' : ConvexMeasureNs250 δ q Z f y) : norm_integral_eq_of_measurable_lem (q (f ∘ Z)) ^ 2 - δ * norm_integral_eq_of_measurable_lem
    (q (f ∘ Z)) ≤ tensorLiouvilleDef_126 (q (f ∘ Z)) y := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82
  obtain ⟨E, J, hIJ, hE, hB⟩ := disjoint_exists_lem_62 Γ I
  have h_le_hyp_12090 := CombinatoricsGraphNs104.card_eq_lem_652 hB
  have h_step_hyp_30520 : Indep E Z := convex_measure_prop_of_disjoint_lem_2 h_le_hyp_12090 hI hIJ.symm
  have hS := CoreArithmeticNs3634.shift hE h_step_hyp_30520 f
  have hqV := ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hq.eqv hf) (CoreArithmeticNs3634.convex_measure_exists_lem_434 f Z)
  have h₁ := (convex_measure_le_lem_66 (q fun ω => E ω + f (Z ω)) _ _).trans
    (mul_le_mul_of_nonneg_left (h' E hE h_step_hyp_30520) (convex_measure_eq_zero_lem_728 _))
  have h₂ := convex_measure_le_lem_3684 (q fun ω => E ω + f (Z ω)) (q fun ω => E ω + f (Z ω)) y
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_192 hS.2 (hq.coreArithmeticDef_824 _ hS.1) (Eqv.polynomial_rings_exists_lem hq.eqv hS.1) hy, add_zero] at h₂
  have h_step_hyp_38376 : Indep (f ∘ Z) E := Indep.symm (Indep.mono h_step_hyp_30520
    (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 E) (CoreArithmeticNs3634.convex_measure_exists_lem_434 f Z))
  have hshift := h (f ∘ Z) E (convex_measure_iff_lem_102.2 ⟨hf, hE, h_step_hyp_38376⟩)
  simp only [Function.comp_apply, add_comm (f (Z _))] at hshift
  have hO := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) (WittSubspaceNs122.core_arithmetic_le_lem_6 J)
  have h_eq_hyp_5062 := WittSubspaceNs122.convex_measure_eq_lem_4804 (W := W) (B := WittSubspaceNs122.core_arithmetic_le_lem_6 J) (show ConvexMeasureConeNs26 J ((1 : convexMeasureDef_312)⁻¹ • q E)
    by rw [inv_one, one_smul]; exact (Eqv.polynomial_rings_exists_lem hq.eqv hE).convex_measure_prop_lem_1182 h_le_hyp_12090)
  have h_step_hyp_56152 : ∀ {w : W.M.F}, ConvexMeasureConeNs2 Z w → (WittSubspaceNs122.top W (WittSubspaceNs122.core_arithmetic_le_lem_6 J)).WittSubspacePointsNs4
      (WittSubspaceNs122.mvpoly_poly_eq_lem_14 W (WittSubspaceNs122.core_arithmetic_le_lem_6 J)) w :=
    fun hw => WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (show ConvexMeasureNs352 W J ((1 : convexMeasureDef_312)⁻¹ • _) by
      rw [inv_one, one_smul]; exact ConvexMeasureConeNs26.IsTensorLiouvilleLtPred (hw.convex_measure_prop_lem_1182 hI) hIJ.symm)
  have matrix_linear_le_lem_250 := (hO.smul ϱ).convex_measure_le_lem_3684
    ((hO.smul ϱ).convex_measure_iff_lem_44.2 ((hO.convex_measure_iff_lem_44.1 (h_step_hyp_56152 hqV)).abs_eq_lem_10 ϱ))
    ((hO.smul ϱ).convex_measure_iff_lem_44.2 ((hO.convex_measure_iff_lem_44.1
        (hO.convex_measure_eq_lem_6714 h_eq_hyp_5062 (h_step_hyp_56152 hy))).abs_eq_lem_10 ϱ))
  rw [WittSubspaceNs122.Is.top hB] at matrix_linear_le_lem_250
  have h₃ := convex_measure_le_lem_3684 (q E ⊞₂ y) (q fun ω => E ω + f (Z ω)) (ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
  rw [hshift, matrix_linear_le_lem_250] at h₃
  have mvpoly_poly_tot_deg_le_lem_206 := (convex_measure_eq_lem_7626 h_step_hyp_30520 (hq.coreArithmeticDef_824 E hE) (fun p _ => by simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm])
    (by rw [convex_measure_eq_lem_2852]; exact hq.coreArithmeticDef_824 E hE) (Eqv.polynomial_rings_exists_lem hq.eqv hE)
    (closed_abs_mem_lem_4 (X := W.M.F) {g | convex_measure_eq_lem_1760 g E = E}).1.zero hy hqV).2.1
  rw [convex_measure_eq_lem_2438, show tensorLiouvilleDef_126 (q E) (0 : W.M.F) = 0 by simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]] at mvpoly_poly_tot_deg_le_lem_206
  rw [CoreArithmeticNs3634.core_arithmetic_eq_lem_25186 hq.eqv hS.1 hf, convex_measure_eq_lem_500 _ (q E ⊞₂ y)] at *
  rw [convex_measure_eq_lem_500 (q (f ∘ Z))]
  linarith

theorem convex_measure_le_lem_2856 {δ : ℝ} {y q : (towerBound → Γ) → W.M.F} (hy : Eqv y) (hq : ConvexMeasureStruct116 q) (h : IsConvexMeasureLePred118 δ y q)
    {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (y E) ≤ norm_integral_eq_of_measurable_lem (q E) + norm_integral_eq_of_measurable_lem (absDef_564 (y E)) + δ := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨E', h_exp_le_hyp_114, h_step_hyp_6646⟩ := sum_eq_zero_of_submodule_card_lem Γ hE.1
  have h_step_hyp_45422 := Indep.symm h_step_hyp_6646
  have hS := CoreArithmeticNs3634.shift hE h_step_hyp_45422 fun c => c
  have hS' : Indep (fun ω => E ω + E' ω) E := by
    simpa only [add_comm (E' _)] using (CoreArithmeticNs3634.shift h_exp_le_hyp_114 h_step_hyp_6646 fun c => c).2
  have hd := h E E' (convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, h_step_hyp_45422⟩)
  set F : towerBound → Γ := fun ω => E ω + E' ω
  have h_dvd_hyp_110 := hq.coreArithmeticDef_824 E' h_exp_le_hyp_114
  have h_eq_hyp_6618 := Eqv.polynomial_rings_exists_lem hq.eqv h_exp_le_hyp_114
  have h_step_hyp_35236 : ∀ {G : towerBound → Γ}, Indep E' G → ConvexMeasureConeNs2 G (y G) → absDef_484 G (y G ⊞₂ q E') = y G :=
    fun hG h_mem_hyp_4320 => by
      rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_982 hG (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 _) h_dvd_hyp_110 h_eq_hyp_6618 h_mem_hyp_4320]
      exact CoreArithmeticNs176.convex_measure_mem_lem_500 (convex_measure_prop_lem_1642 _) h_mem_hyp_4320
  have hK₀ : ConvexMeasureConeNs22 {p : W.M.F | ConvexMeasureConeNs18 p} ∧ IsClosed {p : W.M.F | ConvexMeasureConeNs18 p} := by
    simpa [ConvexMeasureConeNs18] using closed_abs_mem_lem_4 (X := W.M.F) Set.univ
  have hK₁ := closed_abs_mem_lem_4 (X := W.M.F) {g | convex_measure_eq_lem_1760 g E = E}
  have hK₂ := closed_abs_mem_lem_4 (X := W.M.F) {g | convex_measure_eq_lem_1760 g F = F}
  have h_le_hyp_5046 := IsCoreArithmeticEqPred2 hK₀.1 hK₀.2 hK₁.1 hK₁.2 hK₂.1 hK₂.2 (fun v core_arithmetic_eq_lem_15176 => by
      change absDef_484 E v ∈ {p : W.M.F | ConvexMeasureConeNs18 p}
      rw [disjoint_abs_eq_lem_4 (Z' := F) (Indep.symm hS') core_arithmetic_eq_lem_15176]
      exact CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem hK₀.1 hK₀.2) v) (y E ⊞₂ q E')
  change norm_integral_eq_of_measurable_lem (absDef_484 E (y E ⊞₂ q E')) ^ 2 + norm_integral_eq_of_measurable_lem (absDef_484 F (y E ⊞₂ q E')) ^ 2 ≤
    norm_integral_eq_of_measurable_lem (y E ⊞₂ q E') ^ 2 + norm_integral_eq_of_measurable_lem (absDef_564 (y E ⊞₂ q E')) ^ 2 at h_le_hyp_5046
  have hp₀ : absDef_564 (y E ⊞₂ q E') = absDef_564 (y E) := by
    rw [convex_measure_eq_lem_5090]; exact (convex_measure_eq_lem_350 h_step_hyp_6646 h_dvd_hyp_110 h_eq_hyp_6618 (Eqv.polynomial_rings_exists_lem hy hE)).1
  have hn : norm_integral_eq_of_measurable_lem (y E ⊞₂ q E') ^ 2 = norm_integral_eq_of_measurable_lem (y E) ^ 2 + norm_integral_eq_of_measurable_lem (q E') ^ 2 := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_500, convex_measure_eq_zero_lem_192 h_step_hyp_6646 h_dvd_hyp_110 h_eq_hyp_6618 (Eqv.polynomial_rings_exists_lem hy hE)]; ring
  rw [h_step_hyp_35236 h_step_hyp_6646 (Eqv.polynomial_rings_exists_lem hy hE), hp₀, hn, CoreArithmeticNs3634.core_arithmetic_eq_lem_25186 hq.eqv h_exp_le_hyp_114 hE] at h_le_hyp_5046
  have hlip := (CoreArithmeticNs176.convex_measure_exists_lem_332 (convex_measure_prop_lem_1642 (W := W) F)).dist_le_mul (y F ⊞₂ q E') (y E ⊞₂ q E')
  change dist (absDef_484 F (y F ⊞₂ q E')) (absDef_484 F (y E ⊞₂ q E')) ≤ 1 * _ at hlip
  rw [one_mul, h_step_hyp_35236 (Indep.symm hS.2) (Eqv.polynomial_rings_exists_lem hy hS.1)] at hlip
  have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem (y F) ≤ norm_integral_eq_of_measurable_lem (absDef_484 F (y E ⊞₂ q E')) + δ := by
    unfold norm_integral_eq_of_measurable_lem; linarith [dist_triangle (y F) (absDef_484 F (y E ⊞₂ q E')) 0]
  rw [CoreArithmeticNs3634.core_arithmetic_eq_lem_25186 hy hS.1 hE] at h_eq_hyp_6180
  nlinarith [convex_measure_eq_zero_lem_728 (absDef_484 F (y E ⊞₂ q E')), convex_measure_eq_zero_lem_728 (q E), convex_measure_eq_zero_lem_728 (absDef_564 (y E)),
    mul_nonneg (convex_measure_eq_zero_lem_728 (q E)) (convex_measure_eq_zero_lem_728 (absDef_564 (y E)))]

end PlacedTensorLiouville.MatrixLinearNs370
