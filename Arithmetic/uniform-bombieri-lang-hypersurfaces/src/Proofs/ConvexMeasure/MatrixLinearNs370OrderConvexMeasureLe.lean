module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart2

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
  have : IsIsometricSMul (artin_galois_exists_of_submodule_lem (Setoid.ker Z)) W.M.F := ⟨fun g => isometry_smul W.M.F g.1⟩
  obtain ⟨y, hy, hd⟩ := convex_measure_exists_lem_512 (G := artin_galois_exists_of_submodule_lem (Setoid.ker Z)) x δ fun g => h g.1 (convex_measure_iff_lem_130.2 g.2)
  have fix : ConvexMeasureConeNs2 Z y := fun g hg => hy ⟨g, convex_measure_iff_lem_130.1 hg⟩
  exact (convex_measure_le_lem_2912 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) x fix).trans (dist_comm x y ▸ hd)

namespace ConvexMeasureNs1908
theorem convex_measure_eq_lem_7710 {g : convexMeasureDef_312} {Z : towerBound → Γ} {V : towerBound → Δ} (h : convex_measure_eq_lem_1760 g Z = Z) (hV : IsConvexMeasureEqPred184 V Z) : convex_measure_eq_lem_1760 g V = V :=
  funext fun ω => hV _ _ (congrFun h ω)
theorem convex_measure_eq_lem_6624 (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem convex_measure_exists_lem_26 (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z := convex_measure_eq_lem_6624 g⁻¹ Z
theorem convex_measure_eq_lem_5758 [Fintype Γ] [AddCommGroup Γ] {E f : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z)
    (hf : IsConvexMeasureEqPred184 f Z) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = (fun ω => E ω + f ω) ∧ convex_measure_eq_lem_1760 g Z = Z := by
  obtain ⟨κ, hκ⟩ := tot_deg_exists_of_mvpoly_poly_lem_2 hf
  simpa only [Equiv.coe_addRight, ← hκ] using combinatorics_graph_eq_lem_4516 hE h fun z => Equiv.addRight (κ z)
theorem convex_measure_eq_lem_5316 [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (h : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) (h₁ : IsConvexMeasureEqPred184 f₁ Z) (h₂ : IsConvexMeasureEqPred184 f₂ Z) : ∃ g : convexMeasureDef_312,
      convex_measure_eq_lem_1760 g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ convex_measure_eq_lem_1760 g E₂ = (fun ω => E₂ ω + f₂ ω) ∧ convex_measure_eq_lem_1760 g Z = Z := by
  obtain ⟨g, hg, IsConvexMeasureExistsPred82⟩ := convex_measure_eq_lem_5758 hE h (core_arithmetic_eq_lem_21136 h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω), IsConvexMeasureExistsPred82⟩
theorem convex_measure_eq_lem_6604 [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' :=
  conj' h.1 h'.1 (core_arithmetic_eq_lem_17486 h h')
theorem convex_measure_eq_lem_792 [Fintype Γ] [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 fun ω => E ω + E' ω :=
  (shift (convex_measure_iff_lem_102.1 h).1 (convex_measure_iff_lem_102.1 h).2.2 (core_arithmetic_eq_lem_17244 _)).1
theorem convex_measure_ne_lem_56 {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Θ} (hAB : Indep A B) (h : Indep (mvpoly_poly_eq_lem_28 A B) Z) :
    Indep A (mvpoly_poly_eq_lem_28 B Z) :=
  convex_measure_eq_lem_5114 (h.symm.convex_measure_eq_lem_18 hAB).2 (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}
theorem convex_measure_eq_lem_2526 [Fintype Γ] {x : (towerBound → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem convex_measure_eq_lem_178 {Z : towerBound → Γ} {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z (x ⊞₂ y) :=
  (closed_abs_eq_lem_2 Z).1.box _ hx _ hy
theorem convex_measure_eq_lem_7566 {Z : towerBound → Γ} {x : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • x) := (closed_abs_eq_lem_2 Z).1.smul c _ hx
theorem convex_measure_le_lem_1530 (Z : towerBound → Γ) (u : W.M.F) : ConvexMeasureConeNs2 Z (absDef_484 Z u) := abelian_heights_mem_of_submodule_lem_2 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) u
theorem convex_measure_le_lem_992 (Z : towerBound → Γ) (u u' : W.M.F) : dist (absDef_484 Z u) (absDef_484 Z u') ≤ dist u u' := by
  simpa [absDef_484] using (convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2)).dist_le_mul u u'
theorem convex_measure_le_lem_900 (u u' : W.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ norm_integral_eq_of_measurable_lem (absDef_564 u') + dist u u' := by
  have IsSumZmodLePred8 : dist (absDef_564 u) (absDef_564 u') ≤ dist u u' := by
    simpa [absDef_564] using (convex_measure_exists_lem_332 (closed_abs_eq_lem.1.convex_measure_eq_of_closed_lem closed_abs_eq_lem.2)).dist_le_mul u u'
  rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem]
  linarith [dist_triangle (absDef_564 u) (absDef_564 u') 0]
theorem convex_measure_le_lem_2110 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using convex_measure_eq_lem_7224 x y x' y
theorem core_arithmetic_ne_zero_lem_660 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using convex_measure_eq_lem_7224 x y x y'
theorem convex_measure_le_lem_1508 (x y : W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by simpa [norm_integral_eq_of_measurable_lem] using convex_measure_eq_lem_7224 x y 0 0
theorem convex_measure_le_lem_1268 {g : convexMeasureDef_312} {Z : towerBound → Γ} (h : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g Z) Z) (h' : IsConvexMeasureEqPred184 Z (convex_measure_eq_lem_1760 g Z)) (u : W.M.F) :
    dist (g • absDef_484 Z u) (absDef_484 Z u) ≤ dist (g • u) u := by
  rw [convex_measure_eq_lem_4778, convex_measure_eq_lem_4194 h h']
  exact convex_measure_le_lem_992 Z _ _
theorem convex_measure_eq_lem_3882 {Z : towerBound → Γ} {V : towerBound → Δ} {E : towerBound → Θ} (h : Indep V Z) (hE : IsConvexMeasureEqPred184 E Z) {u : W.M.F}
    (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V E) u) : absDef_484 Z u = absDef_484 E u := polynomialRingsDef_124 (convex_measure_prop_lem_1092 h hE) hE hu

section Order
variable [Fintype Γ]
theorem convex_measure_eq_lem_3600 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 hE h_exp_le_hyp_114
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem convex_measure_prop_lem_398 {δ : ℝ} {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : towerBound → Γ}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : IsConvexMeasureLePred118 δ x y := by
  intro E₁ E₁' h_step_hyp_23638
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_6604 hE h_step_hyp_23638
  obtain rfl : convex_measure_eq_lem_1760 g E = E₁ := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : convex_measure_eq_lem_1760 g E' = E₁' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 hE
  have sum : g • x (fun ω => E ω + E' ω) = x fun ω => convex_measure_eq_lem_1760 g E ω + convex_measure_eq_lem_1760 g E' ω := hx g _ (convex_measure_eq_lem_792 hE)
  rwa [← sum, ← hx g E u, ← hy g E' u', ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814, _root_.dist_smul]
theorem convex_measure_prop_lem_1116 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {Z : towerBound → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : ConvexMeasureNs250 δ x Z f y) (g : convexMeasureDef_312) : ConvexMeasureNs250 δ x (convex_measure_eq_lem_1760 g Z) f (g • y) := by
  intro E hE hi
  have h_exp_le_hyp_114 := hE.convex_measure_eq_lem_1760 g⁻¹
  have hi' : Indep (convex_measure_eq_lem_1760 g⁻¹ E) Z := convex_measure_exists_lem_26 g Z ▸ hi.convex_measure_eq_lem_1760 g⁻¹
  have sum : g • x (fun ω => convex_measure_eq_lem_1760 g⁻¹ E ω + f (Z ω)) = x fun ω => convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ E) ω + f (convex_measure_eq_lem_1760 g Z ω) :=
    hx g _ (shift (f := f ∘ Z) h_exp_le_hyp_114 hi' fun _ _ e => congrArg f e).1
  have := h _ h_exp_le_hyp_114 hi'
  rwa [← _root_.dist_smul g, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, sum, hx g _ h_exp_le_hyp_114, convex_measure_eq_lem_6624] at this

variable [W.IsDense]
theorem log_card_le_lem_302 {δ τ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E')
    (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have loc : Loc fun ω => E ω - E' ω := (hE.1.mvpoly_poly_eq_lem_28 h_exp_le_hyp_114.1).convex_measure_eq_lem_7476 (by tac_step_22)
  have coreArithmeticDef_620 := log_card_ne_lem_2 loc 0
  simp only [sub_ne_zero] at coreArithmeticDef_620
  have h0 := convex_measure_le_lem_3616 fun ω => E ω ≠ E' ω
  have mono : Real.binEntropy (card_abs_prod_le_lem fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  refine (TensorLiouvilleNs16 hx h hE h_exp_le_hyp_114).trans ?_
  have := Real.log_natCast_nonneg (Fintype.card Γ)
  gcongr
  refine coreArithmeticDef_620.trans ?_
  gcongr
theorem log_card_le_lem_262 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (h : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := convex_measure_le_lem_2856 hx.eqv convex_measure_eq_lem_1964 (val_iff_lem.1 h) hE
  rw [(convex_measure_iff_lem_368 _).1 (hx.coreArithmeticDef_824 E hE), convex_measure_iff_lem_362, add_zero, add_zero] at this
  rwa [← hE.H, ← convex_measure_eq_lem_5852 (W := W) hE.1, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
end Order

def ConvexMeasureOrderNs2 (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ

variable [W.IsDense]
theorem ConvexMeasureOrderNs2.sum_ne_zero_of_abs_lem [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : ConvexMeasureOrderNs2 Γ τ κ) {x : (towerBound → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E')
    (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  refine (log_card_le_lem_302 hx h hE h_exp_le_hyp_114 hτ hF.1).trans ?_
  rw [mul_comm 4, mul_assoc]
  gcongr
  exact hF.2
theorem ConvexMeasureOrderNs2.convex_measure_le_lem_3234 [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : ConvexMeasureOrderNs2 Γ τ κ) {x : (towerBound → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E')
    (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.sum_ne_zero_of_abs_lem hx (val_iff_lem.1 h) hE h_exp_le_hyp_114 hτ

theorem convex_measure_eq_lem_6716 {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Θ} (hAB : Indep A B) (h : Indep (mvpoly_poly_eq_lem_28 A B) Z)
    {a b c d : W.M.F} (sum_le_lem_288 : ConvexMeasureConeNs14 a) (fa : ConvexMeasureConeNs2 A a) (nb : ConvexMeasureConeNs14 b) (fb : ConvexMeasureConeNs2 B b) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ConvexMeasureConeNs2 Z c) (fd : ConvexMeasureConeNs2 Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have abs_mem_lem_250 : Indep B (mvpoly_poly_eq_lem_28 A Z) := convex_measure_ne_lem_56 hAB.symm (convex_measure_eq_lem_6492 h (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _)))
  have coreArithmeticDef_1330 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A Z) a := fa.mono (convex_measure_eq_lem_7102 _ _)
  have up : ∀ {u : W.M.F}, ConvexMeasureConeNs2 Z u → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A Z) u := fun hu => hu.mono (inj_eq_lem_156 _ _)
  calc (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = b ⊞₂ (a ⊞₂ (c ⊞₂ d)) := by
        rw [convex_measure_eq_lem_5090 a b, (convex_measure_eq_lem_3186 abs_mem_lem_250 nb fb coreArithmeticDef_1330 (up (convex_measure_eq_lem_178 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fd))).2]
    _ = b ⊞₂ (d ⊞₂ (a ⊞₂ c)) := by
        rw [(convex_measure_eq_lem_3186 (convex_measure_eq_lem_6492 h (convex_measure_eq_lem_7102 _ _)) sum_le_lem_288 fa linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fd).2, convex_measure_eq_lem_5090 _ d]
    _ = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := (convex_measure_eq_lem_3186 abs_mem_lem_250 nb fb (up fd) (convex_measure_eq_lem_178 coreArithmeticDef_1330 (up linear_recurrence_eq_zero_of_submodule_matrix_lem_4))).2
theorem convex_measure_eq_lem_4904 {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Θ} {C : towerBound → Λ} (hAB : Indep A B) (h : Indep (mvpoly_poly_eq_lem_28 A B) Z)
    (hC : IsConvexMeasureEqPred184 C Z) {a b u : W.M.F} (sum_le_lem_288 : ConvexMeasureConeNs14 a) (fa : ConvexMeasureConeNs2 A a) (nb : ConvexMeasureConeNs14 b) (fb : ConvexMeasureConeNs2 B b) (hu : ConvexMeasureConeNs2 Z u) :
    absDef_484 (mvpoly_poly_eq_lem_28 A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ absDef_484 C u := by
  have iA := convex_measure_ne_lem_56 hAB h
  rw [← (convex_measure_eq_lem_3186 iA sum_le_lem_288 fa (fb.mono (convex_measure_eq_lem_7102 _ _)) (hu.mono (inj_eq_lem_156 _ _))).2]
  exact convex_measure_eq_lem_1420 iA (convex_measure_eq_lem_6492 h (inj_eq_lem_156 _ _)) hC sum_le_lem_288 fa nb fb hu

end ConvexMeasureNs1908
end PlacedTensorLiouville.MatrixLinearNs370
