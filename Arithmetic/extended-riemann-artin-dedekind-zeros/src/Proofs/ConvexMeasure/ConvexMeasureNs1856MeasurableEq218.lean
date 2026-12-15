module
public import Proofs.ConvexMeasure.ConvexMeasureNs1856ZmodZmod142
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1856
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {r n : ℕ}

omit [W.IsDense] in
private theorem measurable_eq_lem_218 {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ) := by
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (convex_measure_subset_lem_40 (p := p)).1.1
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨hγ.1.indicator h_step_hyp_47430, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [W.IsDense] in
private theorem core_arithmetic_mem_lem_430 {𝒦 : Set W.M.F} (h : CoreArithmeticNs488 𝒦) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := by
  unfold core_arithmetic_prop_lem_1546
  have hl : ∀ i ∈ s.toList, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))

private theorem convex_measure_mem_of_zmod_lem_16 {Γ σ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {X : towerBound → Γ}
    (hX : MatrixLinearNs1134 X) (T : Γ ≃ (σ → ZMod p)) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ γ α, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (fun ω => T (X ω) α) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 X x := by
  have hU : MatrixLinearNs1134 fun ω => T (X ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX T
  obtain ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, h_step_hyp_50300, hfix, -⟩ := D.flat (E := fun α ω => T (X ω) α) hU
  refine ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, fun γ α hγ => h_step_hyp_50300 γ α hγ, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  intro ω ω' h
  funext α
  show T (X ω) α = T (X ω') α
  rw [h]

private theorem artin_galois_eq_lem_3512 {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : sumDef_528 (-s) (sumDef_528 s y) = y := by
  unfold sumDef_528
  rw [Matrix.mulVec_mulVec, matrix_eq_lem_2174, neg_add_cancel, matrix_ne_lem_16, Matrix.one_mulVec]

private theorem artin_galois_eq_lem_3550 {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : sumDef_528 s (sumDef_528 (-s) y) = y := by
  simpa using artin_galois_eq_lem_3512 (-s) y

private def zmodZmodDef_234 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun y := sumDef_528 s y
  invFun y := sumDef_528 (-s) y
  left_inv y := artin_galois_eq_lem_3512 s y
  right_inv y := artin_galois_eq_lem_3550 s y

private def zmodZmodDef_168 (r n : ℕ) (s : ZMod p) :
    (Fin (r + 1) × Fin n → ZMod p) ≃ (Fin (r + 1) × Fin n → ZMod p) where
  toFun x a := sumDef_528 s (fun α => x (α, a.2)) a.1
  invFun x a := sumDef_528 (-s) (fun α => x (α, a.2)) a.1
  left_inv x := by
    funext a
    exact congrFun (artin_galois_eq_lem_3512 s fun α => x (α, a.2)) a.1
  right_inv x := by
    funext a
    exact congrFun (artin_galois_eq_lem_3550 s fun α => x (α, a.2)) a.1

theorem convex_measure_lt_of_zmod_lem_26 {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (w : Node2) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧
      (∀ γ : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (γ i)) → ∀ j < n, absZmodZmodDef D γ (zmodZmodDef_142 Z j) w ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 Z x := by
  have hG : MatrixLinearNs1134 fun ω (a : Fin (r + 1) × Fin n) => zmodZmodDef_58 p a.2 (Z ω a.1) :=
    PlacedTensorLiouville.MatrixLinearNs370.combinatorics_graph_lt_lem_636 (E := fun α ω => Z ω α) IsConvexMeasureExistsPred82
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun ω (a : Fin (r + 1) × Fin n) => zmodZmodDef_58 p a.2 (Z ω a.1)) Z := by
    intro ω ω' h
    funext a
    show zmodZmodDef_58 p a.2 (Z ω a.1) = zmodZmodDef_58 p a.2 (Z ω' a.1)
    rw [h]
  cases w with
  | none =>
    obtain ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, h_step_hyp_50300, hfix⟩ := convex_measure_mem_of_zmod_lem_16 (D := D) hG (Equiv.refl _)
    refine ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono h_eq_hyp_9734⟩⟩
    exact core_arithmetic_mem_lem_430 matrix_linear_exists_of_mvpoly_poly_lem_80 _ _ fun i _ => h_step_hyp_50300 _ (i, ⟨j, hj⟩) (measurable_eq_lem_218 (hγ _))
  | some u =>
    obtain ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, h_step_hyp_50300, hfix⟩ := convex_measure_mem_of_zmod_lem_16 (D := D) hG (zmodZmodDef_168 r n (u : ZMod p))
    refine ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono h_eq_hyp_9734⟩⟩
    exact core_arithmetic_mem_lem_430 matrix_linear_exists_of_mvpoly_poly_lem_80 _ _ fun i _ => h_step_hyp_50300 _ (i, ⟨j, hj⟩) (measurable_eq_lem_218 (hγ _))

theorem convex_measure_prop_of_zmod_lem_2 {e : towerBound → Fin (r + 1) → ZMod p} (he : MatrixLinearNs1134 e) {γ : Fin (r + 1) → ℝ → ℝ≥0}
    (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (w : Node2) : ConvexMeasureConeNs14 (absZmodZmodDef D γ e w) ∧ ConvexMeasureConeNs2 e (absZmodZmodDef D γ e w) := by
  cases w with
  | none =>
    obtain ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, h_step_hyp_50300, hfix⟩ := convex_measure_mem_of_zmod_lem_16 (D := D) he (Equiv.refl _)
    exact hfix _ (core_arithmetic_mem_lem_430 matrix_linear_exists_of_mvpoly_poly_lem_80 _ _ fun i _ => h_step_hyp_50300 _ i (measurable_eq_lem_218 (hγ _)))
  | some u =>
    obtain ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, h_step_hyp_50300, hfix⟩ := convex_measure_mem_of_zmod_lem_16 (D := D) he (zmodZmodDef_234 r (u : ZMod p))
    exact hfix _ (core_arithmetic_mem_lem_430 matrix_linear_exists_of_mvpoly_poly_lem_80 _ _ fun i _ => h_step_hyp_50300 _ i (measurable_eq_lem_218 (hγ _)))

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1856
