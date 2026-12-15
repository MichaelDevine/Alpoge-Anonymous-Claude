module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem zmod_le_of_abs_lem {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {Δ : Type} {Z : towerBound → Δ}
    (hXZ : Indep X Z) (inf_place_fld_8 : Δ → ℤ) {b : ℝ} (hκ : ∀ c, |(inf_place_fld_8 c : ℝ)| ≤ b) (m : ℕ) [NeZero m] :
    ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ Indep E Z ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) ≤ (m : ℝ) / q ∧
      card_abs_prod_le_lem (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod m) ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ω) ≤ (m : ℝ) / q + b / q := by
  obtain ⟨E₀, h_step_hyp_40588⟩ := prime_exists_lem_16 (m := m) hX
  obtain ⟨E, h_step_hyp_57612, h_lt_hyp_2190, h_step_hyp_29080⟩ := ConvexMeasureNs506.convex_measure_ne_lem_66 (V := matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X)) hXZ
    (fun ω ω' h => by simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, h]) h_step_hyp_40588.deriv_norm_eventually_lem
  have h_step_hyp_30520 : Indep E Z := ConvexMeasureNs72.convex_measure_eq_lem_6492 (Y := E) h_lt_hyp_2190 (fun ω ω' h => congrArg Prod.fst h)
  have hE : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) ≤ (m : ℝ) / q := le_trans h_step_hyp_29080 h_step_hyp_40588.2
  refine ⟨E, h_step_hyp_57612, h_step_hyp_30520, hE, ?_⟩
  have hw := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_ne_lem_50 hX (ConvexMeasureNs72.convex_measure_eq_lem_5114 (Y := inf_place_fld_8 ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h]))
    (fun ω => hκ (Z ω))
  refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω)
    (C := fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) ω ≠ core_arithmetic_iff_lem_206 X ω + (inf_place_fld_8 ∘ Z) ω) ?_) (add_le_add hE hw)
  intro ω hB hC hA
  apply hA
  push_neg at hB hC
  simp only [matrixLinearDef_666] at hB ⊢
  rw [hB, hC, Int.cast_add, Function.comp_apply]

theorem zmod_ne_lem_20 {q q' : ℕ} [NeZero q] [NeZero q'] {X : towerBound → ZMod q} {Y' : towerBound → ZMod q'}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y')) (m : ℕ) [NeZero m] :
    ∃ E h_zmod_hyp_14 : towerBound → ZMod m, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E h_zmod_hyp_14) ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) ≤ (m : ℝ) / q ∧
      card_abs_prod_le_lem (fun ω => h_zmod_hyp_14 ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y') ω) ≤ (m : ℝ) / q' ∧
      card_abs_prod_le_lem (fun ω => E ω + h_zmod_hyp_14 ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ω) ≤ (m : ℝ) / q + (m : ℝ) / q' + (q' : ℝ) / q := by
  obtain ⟨hX, hY, h_step_hyp_136⟩ := convex_measure_iff_lem_102.1 hXY
  obtain ⟨F₀, hF₀⟩ := prime_exists_lem_16 (m := m) hY
  obtain ⟨h_zmod_hyp_14, h_step_hyp_34078, h_step_hyp_18450, h_step_hyp_23446⟩ := ConvexMeasureNs506.convex_measure_ne_lem_66 (V := matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y')) h_step_hyp_136.symm
    (fun ω ω' h => by simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, h]) hF₀.deriv_norm_eventually_lem
  obtain ⟨E₀, h_step_hyp_40588⟩ := prime_exists_lem_16 (m := m) hX
  obtain ⟨E, h_step_hyp_57612, h_lt_hyp_2190, h_step_hyp_29080⟩ := ConvexMeasureNs506.convex_measure_ne_lem_66 (V := matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X)) h_step_hyp_18450.symm
    (fun ω ω' h => by simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, h]) h_step_hyp_40588.deriv_norm_eventually_lem
  have hind : Indep E h_zmod_hyp_14 :=
    ConvexMeasureNs72.convex_measure_eq_lem_5114 (Y := h_zmod_hyp_14) (ConvexMeasureNs72.convex_measure_eq_lem_6492 (Y := E) h_lt_hyp_2190 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) ≤ (m : ℝ) / q := le_trans h_step_hyp_29080 h_step_hyp_40588.2
  have h_step_hyp_43178 : card_abs_prod_le_lem (fun ω => h_zmod_hyp_14 ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y') ω) ≤ (m : ℝ) / q' := le_trans h_step_hyp_23446 hF₀.2
  refine ⟨E, h_zmod_hyp_14, convex_measure_iff_lem_102.2 ⟨h_step_hyp_57612, h_step_hyp_34078, hind⟩, hE, h_step_hyp_43178, ?_⟩
  have hw := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_ne_lem_50 hX (ConvexMeasureNs72.convex_measure_eq_lem_5114 (Y := core_arithmetic_iff_lem_206 Y') h_step_hyp_136 (fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, h]))
    (fun ω => by rw [abs_of_nonneg (ConvexMeasureNs506.zmod_le_lem_82 Y' ω)]; exact ConvexMeasureNs506.abs_zmod_le_lem_10 Y' ω)
  have h2 : card_abs_prod_le_lem (fun ω => h_zmod_hyp_14 ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y') ω ∨ core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) ω ≠ core_arithmetic_iff_lem_206 X ω + core_arithmetic_iff_lem_206 Y' ω) ≤
      (m : ℝ) / q' + (q' : ℝ) / q :=
    le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (fun ω h1 h2 h => h.elim h1 h2)) (add_le_add h_step_hyp_43178 hw)
  refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω)
    (C := fun ω => h_zmod_hyp_14 ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y') ω ∨ core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) ω ≠ core_arithmetic_iff_lem_206 X ω + core_arithmetic_iff_lem_206 Y' ω) ?_) ?_
  · intro ω hB hC hA
    apply hA
    push_neg at hB hC
    simp only [matrixLinearDef_666] at hB hC ⊢
    rw [hB, hC.1, hC.2, Int.cast_add]
  · linarith

end AnalyticZeroFree
