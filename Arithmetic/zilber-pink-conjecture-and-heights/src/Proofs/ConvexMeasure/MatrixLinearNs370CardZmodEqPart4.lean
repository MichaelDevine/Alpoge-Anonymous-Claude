module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs1212

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

theorem card_zmod_eq_lem_24 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_eq.2 ⟨.refl (Option (ZMod p))⟩).trans (by rw [Fintype.card_option, ZMod.card])

theorem convex_measure_exists_of_zmod_lem_2 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  by_cases h : s = OnePoint.infty
  · exact ⟨(0 : ZMod p), (1 : ZMod p), by simp [h], by simp [h], by simp⟩
  by_cases h' : s = (0 : ZMod p)
  · exact ⟨OnePoint.infty, (1 : ZMod p), h, by simp [h'], by simp⟩
  exact ⟨OnePoint.infty, (0 : ZMod p), h, h', by simp⟩

theorem ConvexMeasureNs1594.convex_measure_eq_lem_4356 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) (x y : M.F) :
    dist (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = dist x y := (convex_measure_eq_lem_5174 _ _).dist_eq x y

namespace ConvexMeasureNs34
variable {X Y : ConvexMeasureNs34 a}
theorem convex_measure_eq_lem_6890 (X : ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) (s) :
    a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (absZmodDef_34 s)) ⊞₂ X.H (IsAbsZmodEqPred2 g (absZmodDef_42 s))) := by
  rw [IsAbsZmodEqPred2, ← X.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 s), ← X.prop_fld_2368 g _ (matrix_linear_eq_of_zmod_lem_28 s)]
  simp only [convex_measure_eq_lem_6218, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_zero_lem_1064, convex_measure_eq_lem_1150]

theorem convex_measure_eq_of_zmod_lem_142 (s s' : OnePoint (ZMod p)) :
    ∃ g : MatrixLinearNs2728 p, ∀ X : ConvexMeasureNs34 a, a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s) = X.convex_measure_eq_lem_6218 s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := convex_measure_exists_of_zmod_lem_2 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := convex_measure_exists_of_zmod_lem_2 s'
  obtain ⟨g, -, π, hs, -, -, -, -, hg⟩ := MatrixLinearNs2728.zmod_ne_zero_of_matrix_lem h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, core_arithmetic_eq_lem_15176⟩, r', hr', hf⟩ := hg s
  exact ⟨g, fun X => by rw [convex_measure_eq_lem_6890, convex_measure_eq_lem_6218, core_arithmetic_eq_lem_15176, hf, X.convex_measure_eq_lem_2454 r _ hr, X.convex_measure_ne_zero_lem_106 r' _ hr', hs]⟩

theorem convex_measure_eq_lem_4040 (X Y : ConvexMeasureNs34 a) (s s') :
    dist (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) = dist (X.convex_measure_eq_lem_6218 s') (Y.convex_measure_eq_lem_6218 s') := by
  obtain ⟨g, hg⟩ := convex_measure_eq_of_zmod_lem_142 (a := a) s s'
  rw [← hg X, ← hg Y, ConvexMeasureNs1594.convex_measure_eq_lem_4356]

theorem convex_measure_eq_lem_1862 (X : ConvexMeasureNs34 a) (s) : norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 := by
  classical simpa [convex_measure_eq_zero_lem_266, convex_measure_eq_lem_828] using (matrix_linear_eq_lem_12230 X).matrix_linear_eq_lem_4708 s s

theorem convex_measure_eq_lem_2204 (X : ConvexMeasureNs34 a) (s s') : norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) = norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s') := by
  rw [← pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero, convex_measure_eq_lem_1862, convex_measure_eq_lem_1862]

theorem ConvexMeasureNs92.convex_measure_eq_zero_lem_296 (h : ConvexMeasureNs92 X Y) (s) : tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) = convex_measure_eq_lem_828 X Y / 2 := by
  classical simpa using h.matrix_linear_eq_lem_4708 s s

theorem ConvexMeasureNs92.convex_measure_eq_zero_lem_98 (h : ConvexMeasureNs92 X Y) (h0 : convex_measure_eq_lem_828 X Y = 0) (s t) :
    tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) = 0 := by classical simp [h.matrix_linear_eq_lem_4708 s t, h0]

theorem convex_measure_eq_zero_lem_660 (X : ConvexMeasureNs34 a) : norm_integral_eq_of_measurable_lem X.V ^ 2 = 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  rw [V, convex_measure_le_lem_3988, X.prop_fld_870, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1)]; ring

theorem convex_measure_eq_zero_lem_288 (X : ConvexMeasureNs34 a) (s) : tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := convex_measure_le_lem_3988 (X.convex_measure_eq_lem_6218 s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.matrix_linear_eq_lem_5148 s).1, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_of_zmod_lem_20 s), convex_measure_eq_lem_1862, convex_measure_eq_lem_6884, mul_pow, convex_measure_eq_zero_lem_660] at h
  push_cast at h; linarith

theorem convex_measure_le_lem_928 (X Y : ConvexMeasureNs34 a) (s) :
    dist (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h1 : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← ConvexMeasureNs1594.convex_measure_eq_lem_4356 a (primeDef_232 p 0 1) (X.f 0), X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), Y.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0)]
    simp [primeDef_232]
  have h := convex_measure_eq_lem_7224 (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [convex_measure_eq_lem_4040 X Y s OnePoint.infty]
  show dist ((1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0)) ((1 / 2 : ℝ≥0) • (Y.f 1 ⊞₂ Y.h 0)) ≤ _
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]; push_cast; linarith

theorem convex_measure_eq_lem_592 (ι : ℕ ↪ ℕ) :
    ∃ g : MatrixLinearNs2728 p, ∀ (X : ConvexMeasureNs34 a) s, (X.tensor_liouville_le_lem_2 ι).convex_measure_eq_lem_6218 s = a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s) := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![e p (ι 0), e p (ι 1)] ![IsZmodEventuallyPred p (ι 0), IsZmodEventuallyPred p (ι 1)]
    (fun i => by fin_cases i <;> exact convex_measure_eq_lem_5268 _)
    fun i j => by fin_cases i <;> fin_cases j <;> simp
  simp [Fin.forall_fin_two] at hg
  refine ⟨g, fun X s => ?_⟩
  have core_arithmetic_eq_lem_15176 : g.1 (absZmodDef_34 s) = zmodDef_72 ι (absZmodDef_34 s) := by
    cases s using OnePoint.rec <;> simp [absZmodDef_34, hg]
  have hf : IsAbsZmodEqPred2 g (absZmodDef_42 s) = matrixLinearDef_1534 ι (absZmodDef_42 s) := by
    cases s using OnePoint.rec with
    | infty => exact hg.1.2.trans (matrix_linear_eq_lem_5900 ι 0).symm
    | coe c =>
      change c • IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) - IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) =
        c • matrixLinearDef_1534 ι (IsZmodEventuallyPred p 0) - matrixLinearDef_1534 ι (IsZmodEventuallyPred p 1)
      simp [hg]
  rw [convex_measure_eq_lem_6890, core_arithmetic_eq_lem_15176, hf]; rfl

end ConvexMeasureNs34

end PlacedTensorLiouville.MatrixLinearNs370
