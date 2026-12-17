import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem aux_le_lem_9706 (n : ℕ) :
    ∀ (f g : ℕ → ℤ) (m₀ : ℕ), (∀ k, m₀ ≤ k → f k = g k) →
      ∀ k, m₀ ≤ k → (fwdDiff 1)^[n] f k = (fwdDiff 1)^[n] g k := by
  induction n with
  | zero => intro f g m₀ h k hk; exact h k hk
  | succ n ih =>
    intro f g m₀ h k hk
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih _ _ m₀ (fun j hj => ?_) k hk
    simp only [fwdDiff]
    rw [h j hj, h (j + 1) (by omega)]

theorem aux_lem_21859 : auxDef_7802 := by
  intro l sc n
  induction n with
  | zero =>
    intro X _ U B _ _
    simp only [aux_sym_51, Filter.eventually_pure]
    intro m _
    rw [(l.line 0).2.2.2.1 X U]
    rfl
  | succ n ih =>
    intro X _ U B hU hB
    have aux_sym_8119 : ∀ᵐ a : AuxStruct22 (n + 1 + 1), (U.slice a).Δ ≠ 0 := (l.slice _ X U hU).1
    have aux_sym_9897 : ∀ᵐ a : AuxStruct22 (n + 1 + 1), ∀ m : ℕ, 1 ≤ m →
        dim (U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
          dim (U.aux_decl_76 (B + (m : ℝ) • U.α)) +
            dim ((U.slice a).aux_decl_76 (B + (m : ℝ) • (U.slice a).α)) := by
      rw [ae_all_iff]
      intro m
      by_cases hm : 1 ≤ m
      · filter_upwards [sc (n + 1) X U B m hU hB hm] with a ha _ using ha
      · exact Filter.Eventually.of_forall fun a h => absurd h hm
    rw [aux_sym_51, Filter.eventually_bind]
    filter_upwards [aux_sym_8119, aux_sym_9897] with a ha hc
    obtain ⟨aux_sym_2720, -, -, -, h_step_31574, -, -⟩ := (l.slice _ X U hU).2 a ha
    rw [Filter.eventually_map]
    filter_upwards [ih X (U.slice a) B aux_sym_2720 (h_step_31574 B hB)] with L hL
    intro m hm
    rw [← (l.line n).2.2.2.2.1 X U a L, ← hL m hm, Function.iterate_succ_apply]
    refine aux_le_lem_9706 n _ _ 1 (fun k hk => ?_) m hm
    simp only [fwdDiff]
    rw [hc k hk]
    push_cast
    ring

end aux_sym_5167.aux_sym_7962.AuxNs20
