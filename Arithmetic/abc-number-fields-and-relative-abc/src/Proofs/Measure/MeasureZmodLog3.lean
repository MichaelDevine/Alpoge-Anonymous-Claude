import Proofs.Measure.MeasureZmodExp4
import Proofs.Measure.MeasureLogFinsetEq

open MeasureTheory
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

theorem aux_lem_16148 : zmodLogDef := by
  intro σ _ _ q _ Z E E' p p' hE h_step_42058 hpp α
  have h1 : aux_sym_1256.Loc (E α) := aux_sym_1256.Loc.comp hE.1.1 (fun v => v α)
  have h2 : aux_sym_1256.Loc (E' α) := aux_sym_1256.Loc.comp h_step_42058.1.1 (fun v => v α)
  have hloc : aux_sym_1256.Loc (fun ω => E α ω - E' α ω) := (h1.aux_sym_352 h2).comp (fun x => x.1 - x.2)
  have aux_sym_2300 := aux_sym_1256.log_card_le_lem_33 hloc 0
  rw [ZMod.card] at aux_sym_2300
  set r := aux_sym_1256.aux_sym_297 (fun ω => E α ω - E' α ω ≠ 0) with h_step_7004
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ aux_sym_1256.aux_sym_7730.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ aux_sym_1256.aux_sym_297 (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          aux_sym_1256.aux_sym_297 (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 h_step_42058.2
  have h_step_24100 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have aux_sym_5417 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr aux_sym_5417
  linarith

end aux_sym_5167.E.aux_sym_384
