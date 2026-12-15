module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1212

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

theorem card_zmod_eq_lem_24 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem convex_measure_exists_of_zmod_lem_2 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, card_zmod_eq_lem_24]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem ConvexMeasureNs1594.convex_measure_eq_lem_4356 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) (x y : M.F) :
    dist (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = dist x y := (convex_measure_eq_lem_5174 _ _).dist_eq x y

namespace ConvexMeasureNs34
variable {X Y : ConvexMeasureNs34 a}
theorem convex_measure_eq_lem_6890 (X : ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) (s) :
    a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (absZmodDef_34 s)) ⊞₂ X.H (IsAbsZmodEqPred2 g (absZmodDef_42 s))) := by
  rw [← X.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 s), ← X.prop_fld_2368 g _ (matrix_linear_eq_of_zmod_lem_28 s), convex_measure_eq_lem_6218, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_zero_lem_1064, convex_measure_eq_lem_1150]
  rfl
theorem convex_measure_eq_of_zmod_lem_142 (s s' : OnePoint (ZMod p)) :
    ∃ g : MatrixLinearNs2728 p, ∀ X : ConvexMeasureNs34 a, a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s) = X.convex_measure_eq_lem_6218 s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := convex_measure_exists_of_zmod_lem_2 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := convex_measure_exists_of_zmod_lem_2 s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := MatrixLinearNs2728.zmod_ne_zero_of_matrix_lem h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [convex_measure_eq_lem_6890, e, e', X.convex_measure_eq_lem_2454 r _ hr, X.convex_measure_ne_zero_lem_106 r' _ hr', hs, convex_measure_eq_lem_6218]⟩
theorem convex_measure_eq_lem_4040 (X Y : ConvexMeasureNs34 a) (s s') : dist (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) = dist (X.convex_measure_eq_lem_6218 s') (Y.convex_measure_eq_lem_6218 s') := by
  obtain ⟨g, h⟩ := convex_measure_eq_of_zmod_lem_142 (a := a) s s'
  rw [← h, ← h, ConvexMeasureNs1594.convex_measure_eq_lem_4356]
theorem convex_measure_eq_lem_1862 (X : ConvexMeasureNs34 a) (s) : norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 := by
  classical
  rw [← convex_measure_eq_zero_lem_266, X.matrix_linear_eq_lem_12230.matrix_linear_eq_lem_4708, ite_eq_left rfl, convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266]
theorem convex_measure_eq_lem_2204 (X : ConvexMeasureNs34 a) (s s') : norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) = norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s') :=
  (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [convex_measure_eq_lem_1862, convex_measure_eq_lem_1862])
theorem ConvexMeasureNs92.convex_measure_eq_zero_lem_296 (h : ConvexMeasureNs92 X Y) (s) : tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) = convex_measure_eq_lem_828 X Y / 2 := by
  classical
  rw [h.matrix_linear_eq_lem_4708, ite_eq_left rfl]
theorem ConvexMeasureNs92.convex_measure_eq_zero_lem_98 (h : ConvexMeasureNs92 X Y) (h0 : convex_measure_eq_lem_828 X Y = 0) (s t) : tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) = 0 := by
  classical
  rw [h.matrix_linear_eq_lem_4708, h0]
  simp
theorem convex_measure_eq_zero_lem_660 (X : ConvexMeasureNs34 a) : norm_integral_eq_of_measurable_lem X.V ^ 2 = 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  rw [V, convex_measure_le_lem_3988, X.prop_fld_870, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1)]
  ring
theorem convex_measure_eq_zero_lem_288 (X : ConvexMeasureNs34 a) (s) : tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := convex_measure_le_lem_3988 (X.convex_measure_eq_lem_6218 s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.matrix_linear_eq_lem_5148 s).1, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_of_zmod_lem_20 s), convex_measure_eq_lem_1862, convex_measure_eq_lem_6884, mul_pow, convex_measure_eq_zero_lem_660] at h
  push_cast at h
  linarith
theorem convex_measure_le_lem_928 (X Y : ConvexMeasureNs34 a) (s) :
    dist (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (primeDef_232 p 0 1).1 (e p 0) = e p 1 := by simp [primeDef_232]
    rw [f, f, ← e, ← X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), ← Y.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs1594.convex_measure_eq_lem_4356]
  have h₂ := convex_measure_eq_lem_7224 (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [convex_measure_eq_lem_4040 X Y s OnePoint.infty, convex_measure_eq_lem_6218, convex_measure_eq_lem_6218, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem convex_measure_eq_lem_592 (ι : ℕ ↪ ℕ) : ∃ g : MatrixLinearNs2728 p, ∀ (X : ConvexMeasureNs34 a) s, (X.tensor_liouville_le_lem_2 ι).convex_measure_eq_lem_6218 s = a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s) := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 (p := p) (n := 2) (fun i => e p (ι i)) (fun i => IsZmodEventuallyPred p (ι i))
    (fun i => convex_measure_eq_lem_5268 _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have core_arithmetic_eq_lem_15176 : ∀ s, g.1 (absZmodDef_34 s) = zmodDef_72 ι (absZmodDef_34 s) := by
    rintro (_ | s)
    · exact h₁.1.trans (matrix_linear_eq_lem_4856 ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = zmodDef_72 ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, matrix_linear_eq_lem_4856, matrix_linear_eq_lem_4856]
  have hφ : ∀ s, IsAbsZmodEqPred2 g (absZmodDef_42 s) = matrixLinearDef_1534 ι (absZmodDef_42 s) := by
    rintro (_ | s)
    · exact h₀.2.trans (matrix_linear_eq_lem_5900 ι 0).symm
    · change IsAbsZmodEqPred2 g (s • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1) = matrixLinearDef_1534 ι (s • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1)
      rw [← matrix_linear_eq_lem_5900] at h₀ h₁
      rw [IsAbsZmodEqPred2, matrixLinearDef_1534, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [convex_measure_eq_lem_6890, core_arithmetic_eq_lem_15176, hφ]; rfl⟩
end ConvexMeasureNs34

end PlacedTensorLiouville.MatrixLinearNs370
