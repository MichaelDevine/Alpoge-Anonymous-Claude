module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe247

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6675
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_10919 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs421 m r E.top →
      E.AuxNs2627 m a E.top ∧ E.AuxNs2627 m a (E.auxDef_6353 E.υ) := by
  obtain ⟨c, hc⟩ := AuxNs6805.aux_lem_21933 (L := L)
  refine ⟨c, fun E hE m r a hm h_step_38147 hmn ha hr hS => ?_⟩
  have hadm := hc E hE m r E.top hm h_step_38147 hmn hr hS
  refine ⟨⟨hm, hmn, h_step_38147, ha, hadm⟩, ⟨hm, hmn, h_step_38147, ha, ?_⟩⟩
  obtain ⟨hS1, hS2, -⟩ := hS
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have h_step_11329 : E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : E.P ^ E.υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := by
      have h2 : E.P ^ E.υ ≤ E.P ^ r * E.Υ ^ 2 := by
        show E.P ^ E.υ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2
        calc E.P ^ E.υ ≤ (E.P ^ E.υ) ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      exact h2.trans hS2
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have h_step_20564 : E.auxDef_6353 E.υ * E.Υ = E.top := by
    show E.P ^ (⌈E.Z ^ 5⌉₊ - E.υ) * E.P ^ E.υ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add, Nat.sub_add_cancel h_step_11329]
  have htop : (E.auxDef_6353 E.υ : ℝ) * E.Υ = E.top := by exact_mod_cast h_step_20564
  have h_step_42166 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have h_step_11548 : 1 ≤ E.sc.lo := by
    obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.aux_sym_7415
    have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
    have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
    have h_step_45884 : 1 ≤ E.g.β * E.sc.T := by nlinarith
    exact le_trans (one_le_pow₀ h_step_45884) hlo
  have h_step_55298 : E.sc.lo ≤ E.Υ := by
    have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have h := E.fld_1571
      show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
      push_cast
      exact h
    nlinarith
  have aux_sym_1538 : (1 : ℝ) ≤ E.auxDef_6353 E.υ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (E.auxDef_6353 E.υ))
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    · have h1 : E.sc.Y ^ m * E.Υ * E.Υ ≤ E.auxDef_6353 E.υ * E.Υ := by
        rw [htop]
        nlinarith
      have h2 : E.sc.Y ^ m * E.Υ ≤ E.auxDef_6353 E.υ := le_of_mul_le_mul_right h1 (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left h_step_55298 hnn) h2
  · have hle : (E.auxDef_6353 E.υ : ℝ) ≤ E.top := by
      rw [← htop]
      nlinarith
    have aux_sym_5417 : Real.log (E.auxDef_6353 E.υ) ≤ Real.log E.top := Real.log_le_log (by linarith) hle
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left aux_sym_5417 aux_sym_6653) hadm.2

end aux_sym_10207.AuxNs3964.AuxNs6675

end
