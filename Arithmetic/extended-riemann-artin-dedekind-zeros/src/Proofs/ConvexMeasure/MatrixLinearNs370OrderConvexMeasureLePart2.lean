module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs506
variable {Γ Δ Θ Λ : Type}
theorem convex_measure_le_lem_968 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (Z : towerBound → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → dist (g • x) x ≤ δ) :
    dist x (absDef_484 Z x) ≤ δ := by
  let S := artin_galois_exists_of_submodule_lem (Setoid.ker Z)
  have : IsIsometricSMul S W.M.F := ⟨fun s => isometry_smul W.M.F s.1⟩
  obtain ⟨p, hp, hd⟩ := convex_measure_exists_lem_512 (G := S) x δ fun g => h g.1 (convex_measure_iff_lem_130.2 g.2)
  have cc := (closed_abs_eq_lem_2 (X := W.M.F) Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2
  exact (convex_measure_le_lem_2912 cc x fun g hg => hp ⟨g, convex_measure_iff_lem_130.1 hg⟩).trans (dist_comm x p ▸ hd)

namespace ConvexMeasureNs1908
theorem convex_measure_eq_lem_7710 {g : convexMeasureDef_312} {Z : towerBound → Γ} {V : towerBound → Δ} (h : convex_measure_eq_lem_1760 g Z = Z) (hV : IsConvexMeasureEqPred184 V Z) :
    convex_measure_eq_lem_1760 g V = V := funext fun ω => hV _ _ (congrFun h ω)
theorem convex_measure_eq_lem_6624 (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ Z) = Z :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_930 g Z
theorem convex_measure_exists_lem_26 (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z := by
  simpa only [inv_inv] using convex_measure_eq_lem_6624 g⁻¹ Z
theorem convex_measure_eq_lem_5758 [Fintype Γ] [AddCommGroup Γ] {E f : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E)
    (h : Indep E Z) (hf : IsConvexMeasureEqPred184 f Z) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = (fun ω => E ω + f ω) ∧ convex_measure_eq_lem_1760 g Z = Z := by
  obtain ⟨κ, hκ⟩ := tot_deg_exists_of_mvpoly_poly_lem_2 hf
  obtain ⟨g, hg, keep⟩ := combinatorics_graph_eq_lem_4516 hE h fun z => Equiv.addRight (κ z)
  exact ⟨g, hg.trans (funext fun ω => by simp [hκ]), keep⟩
theorem convex_measure_eq_lem_5316 [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : towerBound → Γ} {Z : towerBound → Δ}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (h : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) (h₁ : IsConvexMeasureEqPred184 f₁ Z) (h₂ : IsConvexMeasureEqPred184 f₂ Z) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ convex_measure_eq_lem_1760 g E₂ = (fun ω => E₂ ω + f₂ ω) ∧
      convex_measure_eq_lem_1760 g Z = Z := by
  obtain ⟨g, hg, keep⟩ := convex_measure_eq_lem_5758 hE h (core_arithmetic_eq_lem_21136 h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω), keep⟩
theorem convex_measure_eq_lem_6604 [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' := conj' h.1 h'.1 (core_arithmetic_eq_lem_17486 h h')
theorem convex_measure_eq_lem_792 [Fintype Γ] [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := convex_measure_iff_lem_102.1 h
  simpa only [add_comm] using (shift u' i.symm (core_arithmetic_eq_lem_17244 E)).1
theorem convex_measure_ne_lem_56 {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Θ} (hAB : Indep A B)
    (h : Indep (mvpoly_poly_eq_lem_28 A B) Z) : Indep A (mvpoly_poly_eq_lem_28 B Z) :=
  (h.symm.convex_measure_eq_lem_18 hAB).2.mono (core_arithmetic_eq_lem_17244 A) (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 Z B) (convex_measure_eq_lem_7102 Z B))

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}
theorem convex_measure_eq_lem_2526 [Fintype Γ] {x : (towerBound → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem convex_measure_eq_lem_178 {Z : towerBound → Γ} {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z (x ⊞₂ y) :=
  (closed_abs_eq_lem_2 Z).1.box _ hx _ hy
theorem convex_measure_eq_lem_7566 {Z : towerBound → Γ} {x : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • x) :=
  (closed_abs_eq_lem_2 Z).1.smul c _ hx
theorem convex_measure_le_lem_1530 (Z : towerBound → Γ) (u : W.M.F) : ConvexMeasureConeNs2 Z (absDef_484 Z u) :=
  abelian_heights_mem_of_submodule_lem_2 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) u
theorem convex_measure_le_lem_992 (Z : towerBound → Γ) (u u' : W.M.F) : dist (absDef_484 Z u) (absDef_484 Z u') ≤ dist u u' := by
  have := (convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 (X := W.M.F) Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2)).dist_le_mul u u'
  rwa [NNReal.coe_one, one_mul] at this
theorem convex_measure_le_lem_900 (u u' : W.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ norm_integral_eq_of_measurable_lem (absDef_564 u') + dist u u' := by
  have IsSumZmodLePred8 := (convex_measure_exists_lem_332 ((closed_abs_eq_lem (X := W.M.F)).1.convex_measure_eq_of_closed_lem closed_abs_eq_lem.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at IsSumZmodLePred8
  have det_eq_lem_342 := dist_triangle (absDef_564 u) (absDef_564 u') 0
  change norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ dist (absDef_564 u) (absDef_564 u') + norm_integral_eq_of_measurable_lem (absDef_564 u') at det_eq_lem_342
  change dist (absDef_564 u) (absDef_564 u') ≤ _ at IsSumZmodLePred8
  linarith
theorem convex_measure_le_lem_2110 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using convex_measure_eq_lem_7224 x y x' y
theorem core_arithmetic_ne_zero_lem_660 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using convex_measure_eq_lem_7224 x y x y'
theorem convex_measure_le_lem_1508 (x y : W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have := convex_measure_eq_lem_7224 x y 0 0
  rwa [convex_measure_eq_lem_2852] at this
theorem convex_measure_le_lem_1268 {g : convexMeasureDef_312} {Z : towerBound → Γ} (h : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g Z) Z) (h' : IsConvexMeasureEqPred184 Z (convex_measure_eq_lem_1760 g Z))
    (u : W.M.F) : dist (g • absDef_484 Z u) (absDef_484 Z u) ≤ dist (g • u) u := by
  rw [convex_measure_eq_lem_4778, convex_measure_eq_lem_4194 h h']; exact convex_measure_le_lem_992 Z _ _
theorem convex_measure_eq_lem_3882 {Z : towerBound → Γ} {V : towerBound → Δ} {E : towerBound → Θ} (h : Indep V Z) (hE : IsConvexMeasureEqPred184 E Z)
    {u : W.M.F} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V E) u) : absDef_484 Z u = absDef_484 E u := polynomialRingsDef_124 (convex_measure_prop_lem_1092 h hE) hE hu

section Order
variable [Fintype Γ]
theorem convex_measure_eq_lem_3600 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : towerBound → Γ}
    (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') : dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 hE h_exp_le_hyp_114
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem convex_measure_prop_lem_398 {δ : ℝ} {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : towerBound → Γ}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
    (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : IsConvexMeasureLePred118 δ x y := by
  intro F F' hF
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_6604 hE hF
  obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 hE
  have e₁ : F = convex_measure_eq_lem_1760 g E := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  have e₂ : F' = convex_measure_eq_lem_1760 g E' := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  subst e₁ e₂
  rwa [show (fun ω => convex_measure_eq_lem_1760 g E ω + convex_measure_eq_lem_1760 g E' ω) = convex_measure_eq_lem_1760 g fun ω => E ω + E' ω from rfl,
    ← hx g _ (convex_measure_eq_lem_792 hE), ← hx g E u, ← hy g E' u', ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814, _root_.dist_smul]
theorem convex_measure_prop_lem_1116 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {Z : towerBound → Δ} {f : Δ → Γ}
    {y : W.M.F} (h : ConvexMeasureNs250 δ x Z f y) (g : convexMeasureDef_312) : ConvexMeasureNs250 δ x (convex_measure_eq_lem_1760 g Z) f (g • y) := by
  intro E hE hi
  have u := hE.convex_measure_eq_lem_1760 g⁻¹
  have i := hi.convex_measure_eq_lem_1760 g⁻¹
  rw [convex_measure_exists_lem_26] at i
  have e : convex_measure_eq_lem_1760 g (fun ω => convex_measure_eq_lem_1760 g⁻¹ E ω + f (Z ω)) = fun ω => E ω + f (convex_measure_eq_lem_1760 g Z ω) :=
    funext fun ω => congrArg (· + f (convex_measure_eq_lem_1760 g Z ω)) (congrFun (convex_measure_eq_lem_6624 g E) ω)
  have := h _ u i
  have s := (shift u i fun _ _ e => congrArg f e).1
  rwa [← _root_.dist_smul g, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, hx g _ u,
    hx g (fun ω => convex_measure_eq_lem_1760 g⁻¹ E ω + f (Z ω)) s, e, convex_measure_eq_lem_6624] at this
variable [W.IsDense]
theorem log_card_le_lem_302 {δ τ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E')
    (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤
      2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have coreArithmeticDef_620 := log_card_ne_lem_2 ((hE.1.mvpoly_poly_eq_lem_28 h_exp_le_hyp_114.1).comp fun p : Γ × Γ => p.1 - p.2) 0
  have statement_type_bridge : (card_abs_prod_le_lem fun ω => ((fun p : Γ × Γ => p.1 - p.2) ∘ mvpoly_poly_eq_lem_28 E E') ω ≠ 0) =
      card_abs_prod_le_lem fun ω => E ω ≠ E' ω := convex_measure_eq_zero_lem_322 fun ω => sub_ne_zero
  rw [statement_type_bridge] at coreArithmeticDef_620
  have p0 := CombinatoricsGraphNs104.convex_measure_le_lem_3616 fun ω => E ω ≠ E' ω
  have mono := Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by linarith⟩
    ⟨p0.trans hτ, by linarith⟩ hτ
  have log := Real.log_natCast_nonneg (Fintype.card Γ)
  have bound : √(H fun ω => E ω - E' ω) ≤
      √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
    Real.sqrt_le_sqrt (coreArithmeticDef_620.trans (by nlinarith))
  have := TensorLiouvilleNs16 hx h hE h_exp_le_hyp_114
  nlinarith [ϱ.2]
theorem log_card_le_lem_262 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (h : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) {E : towerBound → Γ}
    (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := convex_measure_le_lem_2856 hx.eqv (convex_measure_eq_lem_1964 (W := W)) (val_iff_lem.1 h) hE
  rw [(convex_measure_iff_lem_368 (x E)).1 (hx.coreArithmeticDef_824 E hE), convex_measure_iff_lem_362, add_zero, add_zero] at this
  rwa [← hE.H, ← convex_measure_eq_lem_5852 (W := W) hE.1, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
end Order
def ConvexMeasureOrderNs2 (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ
variable [W.IsDense]
theorem ConvexMeasureOrderNs2.sum_ne_zero_of_abs_lem [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : ConvexMeasureOrderNs2 Γ τ κ)
    {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  linarith [log_card_le_lem_302 hx h hE h_exp_le_hyp_114 hτ hF.1, mul_le_mul_of_nonneg_left hF.2 ϱ.coe_nonneg]
theorem ConvexMeasureOrderNs2.convex_measure_le_lem_3234 [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : ConvexMeasureOrderNs2 Γ τ κ)
    {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.sum_ne_zero_of_abs_lem hx (val_iff_lem.1 h) hE h_exp_le_hyp_114 hτ

theorem convex_measure_eq_lem_6716 {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Θ} (hAB : Indep A B)
    (h : Indep (mvpoly_poly_eq_lem_28 A B) Z) {a b c d : W.M.F} (sum_le_lem_288 : ConvexMeasureConeNs14 a) (fa : ConvexMeasureConeNs2 A a) (nb : ConvexMeasureConeNs14 b)
    (fb : ConvexMeasureConeNs2 B b) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ConvexMeasureConeNs2 Z c) (fd : ConvexMeasureConeNs2 Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iA := convex_measure_ne_lem_56 hAB h
  have gb := fb.mono (convex_measure_eq_lem_7102 B Z)
  have gc := linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono (inj_eq_lem_156 B Z)
  have tac_step_4 := fd.mono (inj_eq_lem_156 B Z)
  rw [← (convex_measure_eq_lem_3186 iA sum_le_lem_288 fa gb (convex_measure_eq_lem_178 gc tac_step_4)).2, convex_measure_eq_lem_5090 (b ⊞₂ d),
    ← (convex_measure_eq_lem_3186 iA sum_le_lem_288 fa gc (convex_measure_eq_lem_178 gb tac_step_4)).2, convex_measure_eq_lem_5090 c d,
    (convex_measure_eq_lem_3186 (convex_measure_eq_lem_6492 h (inj_eq_lem_156 A B)) nb fb fd linear_recurrence_eq_zero_of_submodule_matrix_lem_4).2, convex_measure_eq_lem_5090 _ c]
theorem convex_measure_eq_lem_4904 {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Θ} {C : towerBound → Λ}
    (hAB : Indep A B) (h : Indep (mvpoly_poly_eq_lem_28 A B) Z) (hC : IsConvexMeasureEqPred184 C Z) {a b u : W.M.F} (sum_le_lem_288 : ConvexMeasureConeNs14 a)
    (fa : ConvexMeasureConeNs2 A a) (nb : ConvexMeasureConeNs14 b) (fb : ConvexMeasureConeNs2 B b) (hu : ConvexMeasureConeNs2 Z u) :
    absDef_484 (mvpoly_poly_eq_lem_28 A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ absDef_484 C u := by
  have iA := convex_measure_ne_lem_56 hAB h
  rw [← (convex_measure_eq_lem_3186 iA sum_le_lem_288 fa (fb.mono (convex_measure_eq_lem_7102 B Z)) (hu.mono (inj_eq_lem_156 B Z))).2]
  exact convex_measure_eq_lem_1420 iA (convex_measure_eq_lem_6492 h (inj_eq_lem_156 A B)) hC sum_le_lem_288 fa nb fb hu
end ConvexMeasureNs1908
end PlacedTensorLiouville.MatrixLinearNs370
