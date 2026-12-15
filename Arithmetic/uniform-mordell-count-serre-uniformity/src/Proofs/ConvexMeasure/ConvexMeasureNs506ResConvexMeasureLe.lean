module

public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLe
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ : Type}

theorem convex_measure_le_lem_2110 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using convex_measure_eq_lem_7224 x y x y'
theorem core_arithmetic_ne_zero_lem_660 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using convex_measure_eq_lem_7224 x y x' y
theorem convex_measure_le_lem_1508 (x y : W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by simpa [norm_integral_eq_of_measurable_lem] using convex_measure_eq_lem_7224 x y 0 0
theorem convex_measure_prop_lem_1642 (Z : towerBound → Γ) : CoreArithmeticNs176.ConvexMeasureNs650 {y : W.M.F | ConvexMeasureConeNs2 Z y} := (closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2
theorem convex_measure_le_lem_992 (Z : towerBound → Γ) (u u' : W.M.F) : dist (absDef_484 Z u) (absDef_484 Z u') ≤ dist u u' := by
  simpa [absDef_484] using (CoreArithmeticNs176.convex_measure_exists_lem_332 (convex_measure_prop_lem_1642 Z)).dist_le_mul u u'
theorem convex_measure_le_lem_1530 (Z : towerBound → Γ) (u : W.M.F) : ConvexMeasureConeNs2 Z (absDef_484 Z u) := CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 (convex_measure_prop_lem_1642 Z) u
theorem convex_measure_le_lem_3762 {Z : towerBound → Γ} {u : W.M.F} (h : ConvexMeasureConeNs2 Z u) : absDef_484 Z u = u := CoreArithmeticNs176.convex_measure_mem_lem_500 (convex_measure_prop_lem_1642 Z) h
theorem convex_measure_le_lem_2102 (Z : towerBound → Γ) (u : W.M.F) : dist u (absDef_484 Z u) ≤ norm_integral_eq_of_measurable_lem u :=
  CoreArithmeticNs176.convex_measure_le_lem_2912 (convex_measure_prop_lem_1642 Z) u (closed_abs_eq_lem_2 Z).1.zero
theorem convex_measure_le_lem_900 (u u' : W.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ norm_integral_eq_of_measurable_lem (absDef_564 u') + dist u u' := by
  have IsSumZmodLePred8 : dist (absDef_564 u) (absDef_564 u') ≤ dist u u' := by
    simpa [absDef_564] using (CoreArithmeticNs176.convex_measure_exists_lem_332 (closed_abs_eq_lem.1.convex_measure_eq_of_closed_lem closed_abs_eq_lem.2)).dist_le_mul u u'
  have := dist_triangle (absDef_564 u) (absDef_564 u') 0
  unfold norm_integral_eq_of_measurable_lem
  linarith
theorem convex_measure_eq_lem_178 {Z : towerBound → Γ} {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z (x ⊞₂ y) :=
  (closed_abs_eq_lem_2 Z).1.box x hx y hy
theorem convex_measure_eq_lem_7566 {Z : towerBound → Γ} {x : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • x) := (closed_abs_eq_lem_2 Z).1.smul c x hx
theorem convex_measure_prop_lem_1136 [Fintype Γ] {x : (towerBound → Γ) → W.M.F} (h : Eqv x) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 E Z) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • x E) := convex_measure_eq_lem_7566 ((h.polynomial_rings_exists_lem hE).mono IsConvexMeasureExistsPred82) c
theorem convex_measure_eq_lem_2526 [Fintype Γ] {x : (towerBound → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem convex_measure_eq_lem_6786 [Fintype Γ] [AddCommGroup Γ] {x : (towerBound → Γ) → W.M.F} (h : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) :
    IsConvexMeasureLePred118 0 x fun E => (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E := by simpa only [one_smul] using val_iff_lem.1 h

theorem convex_measure_eq_lem_1676 {A : towerBound → Γ} {B : towerBound → Δ} {E : towerBound → Θ} (h : Indep B A) (hE : IsConvexMeasureEqPred184 E A) {u : W.M.F}
    (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B E) u) : absDef_484 A u = absDef_484 E u := polynomialRingsDef_124 (convex_measure_prop_lem_1092 h hE) hE hu

def ackermannBound (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem sqrt_le_lem_72 (s : Sc) : 0 ≤ ackermannBound s := Real.sqrt_nonneg _
theorem convex_measure_le_lem_1908 {s : Sc} (matrix_eq_zero_lem_168 : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  calc s.J⁻¹ ^ 3 ≤ (2 : ℝ)⁻¹ ^ 3 := by gcongr
    _ ≤ 1 / 2 := by norm_num
theorem convex_measure_le_of_log_ncard_lem {s : Sc} (matrix_eq_zero_lem_168 : 2 ≤ s.J) {Z Z' : towerBound → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : card_abs_prod_le_lem (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ≤ 2 * ackermannBound s := by
  have det_eq_lem_278 := convex_measure_le_lem_1908 matrix_eq_zero_lem_168
  have coreArithmeticDef_620 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → √(Real.binEntropy τ + τ * Real.log N) ≤ ackermannBound s := fun τ h0 hτ => by
    refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul hτ hl (Real.log_natCast_nonneg N) (h0.trans hτ)))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  have swap : H (mvpoly_poly_eq_lem_28 Z Z') ≤ H (mvpoly_poly_eq_lem_28 Z' Z) := log_card_sum_le_lem_82 (h'.mvpoly_poly_eq_lem_28 h) (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))
  have e₁ := (Real.sqrt_le_sqrt (log_ne_of_ncard_lem h h' hN)).trans (coreArithmeticDef_620 _ (convex_measure_le_lem_3616 _) hpr)
  have e₂ := (Real.sqrt_le_sqrt ((sub_le_sub_right swap _).trans (log_ne_of_ncard_lem h' h hN'))).trans
    (coreArithmeticDef_620 _ (convex_measure_le_lem_3616 _) (abs_ne_lem_74 Z Z' ▸ hpr))
  linarith [convex_measure_le_lem_2762 (W := W) h h']

section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s : Sc}
  (matrix_eq_zero_lem_168 : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
  (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
include matrix_eq_zero_lem_168 hl hx h
theorem sum_ne_zero_of_abs_lem {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') (hpr : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * ackermannBound s := by
  refine (log_card_le_lem_190 hx h hE h_exp_le_hyp_114 hpr (convex_measure_le_lem_1908 matrix_eq_zero_lem_168)).trans ?_
  have : 0 < s.J := by linarith
  unfold ackermannBound
  gcongr
theorem convex_measure_le_lem_4018 {E f : towerBound → Γ} {V : towerBound → Δ} (hE : MatrixLinearNs1134 E) (hV : Loc V) (hf : IsConvexMeasureEqPred184 f V) {τ : ℝ}
    (hpr : card_abs_prod_le_lem (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (absDef_484 V (x E)) ≤ 2 * δ + 4 * ϱ * ackermannBound s := by
  refine convex_measure_le_lem_968 V (x E) fun g hg => ?_
  have IsSumEqZeroPred6 : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω ≠ f ω) ≤ τ := by
    have loc : Loc fun ω => E ω ≠ f ω := (hE.1.mvpoly_poly_eq_lem_28 (hV.convex_measure_eq_lem_7476 hf)).comp fun a => a.1 ≠ a.2
    refine le_trans (le_of_eq ?_) ((convex_measure_eq_lem_3330 g loc).trans_le hpr)
    exact convex_measure_eq_zero_lem_322 fun ω => by rw [hf ω (g.1.symm ω) (congrFun hg ω).symm]; rfl
  rw [hx g E hE]
  refine sum_ne_zero_of_abs_lem matrix_eq_zero_lem_168 hl hx h (hE.convex_measure_eq_lem_1760 g) hE ((convex_measure_le_lem_1206 IsSumEqZeroPred6 hpr fun ω h₁ h₂ => ?_).trans hτ)
  exact not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
end Res

variable [W.IsDense]
theorem convex_measure_eq_lem_6716 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : ConvexMeasureConeNs14 a) (ha : ConvexMeasureConeNs2 Z a)
    (hy : ConvexMeasureConeNs2 Z' y) (hb : ConvexMeasureConeNs2 Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  rw [convex_measure_eq_lem_5090 y b, (convex_measure_eq_lem_3186 h hN ha hb hy).2, convex_measure_eq_lem_5090]
theorem convex_measure_le_lem_3888 {Γ' : Type} {Z₁ : towerBound → Γ'} {Z₂ : towerBound → Θ} (h : Indep Z₁ Z₂) {Z : towerBound → Γ} {E : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₁)
    (hE : IsConvexMeasureEqPred184 E Z₂) {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z₁ x) (hy : ConvexMeasureConeNs2 Z₂ y) (hN : ConvexMeasureConeNs14 x) (hN₀ : ConvexMeasureConeNs14 (absDef_484 Z x)) {D ν : ℝ}
    (hD : norm_integral_eq_of_measurable_lem x ≤ D) (hν : norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 E y)) ≤ ν) :
    dist (absDef_484 (mvpoly_poly_eq_lem_28 Z E) (x ⊞₂ y)) (absDef_484 Z x ⊞₂ absDef_484 E y) ≤ √(2 * D * ν) := by
  refine Real.le_sqrt_of_sq_le ((convex_measure_le_lem_634 h IsConvexMeasureExistsPred82 hE hx hy hN hN₀).trans ?_)
  have := (convex_measure_le_lem_2102 Z x).trans hD
  have := (convex_measure_eq_zero_lem_728 x).trans hD
  have := convex_measure_eq_zero_lem_728 (absDef_564 (absDef_484 E y))
  gcongr

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
