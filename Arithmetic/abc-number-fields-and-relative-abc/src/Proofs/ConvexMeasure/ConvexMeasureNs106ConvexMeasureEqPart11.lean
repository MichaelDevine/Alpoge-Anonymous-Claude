import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart16

open MeasureTheory
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

theorem convex_measure_eq_lem_3618 : LogZmodStruct := by
  intro σ _ _ q _ Z E E' p p' hE h_exp_le_hyp_114 hpp α
  have h1 : MatrixLinearNs370.Loc (E α) := MatrixLinearNs370.Loc.comp hE.1.1 (fun v => v α)
  have h2 : MatrixLinearNs370.Loc (E' α) := MatrixLinearNs370.Loc.comp h_exp_le_hyp_114.1.1 (fun v => v α)
  have hloc : MatrixLinearNs370.Loc (fun ω => E α ω - E' α ω) := (h1.mvpoly_poly_eq_lem_28 h2).comp (fun x => x.1 - x.2)
  have coreArithmeticDef_620 := MatrixLinearNs370.log_card_ne_lem_2 hloc 0
  rw [ZMod.card] at coreArithmeticDef_620
  set r := MatrixLinearNs370.card_abs_prod_le_lem (fun ω => E α ω - E' α ω ≠ 0) with h_step_hyp_7974
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ MatrixLinearNs370.CoreArithmeticInjNs2.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ MatrixLinearNs370.card_abs_prod_le_lem (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          MatrixLinearNs370.card_abs_prod_le_lem (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 h_exp_le_hyp_114.2
  have h_step_hyp_27254 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr diff_on_diff_exists_lem_8
  linarith

end Arithmetic2.E.ConvexMeasureNs106
