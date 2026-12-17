module
public import Proofs.NumberField.NumberFieldPlaceMvpoly32

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103
open aux_sym_4157 NumberField Real Module

theorem aux_lem_16791 : auxDef_10512 := by
  rintro ⟨P, f, hf, hP⟩
  have hN : ∀ {F : Type} [Field F] [NumberField F] (x : F), 0 ≤ finrankIdealLogDef_6 x := fun x => by
    unfold finrankIdealLogDef_6
    exact div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hL : ∀ (F : Type) [Field F] [NumberField F], 0 ≤ log |(discr F : ℝ)| := fun F _ _ =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have key : ∀ {ε : ℝ}, 0 < ε → ∀ h R : ℝ, (1 - ε / (1 + ε)) * h ≤ R → h ≤ (1 + ε) * R := by
    intro ε hε h R hR
    have hpos : 0 < 1 + ε := by linarith
    rw [show 1 - ε / (1 + ε) = (1 + ε)⁻¹ by field_simp <;> ring] at hR
    calc h = (1 + ε) * ((1 + ε)⁻¹ * h) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ (1 + ε) * R := mul_le_mul_of_nonneg_left hR hpos.le
  refine ⟨?_, ?_⟩
  · intro weak ε hε d
    have hpos : 0 < 1 + ε := by linarith
    obtain ⟨U, C, hU⟩ := weak P 1 0 2 f hf d (ε / (1 + ε)) (div_pos hε hpos)
    obtain ⟨B, hB⟩ := hP U
    refine ⟨max B 0 + (1 + ε) * |C|, ?_⟩
    intro F _ _ hd x h0 h1
    have hx := hN x
    have hD := hL F
    have t0 : 0 ≤ max B 0 * (1 + log |(discr F : ℝ)|) := mul_nonneg (le_max_right _ _) (by linarith)
    have t1 : B ≤ max B 0 * (1 + log |(discr F : ℝ)|) :=
      (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right _ _) (by linarith))
    have t2 : 0 ≤ (1 + ε) * |C| * (1 + log |(discr F : ℝ)|) :=
      mul_nonneg (mul_nonneg hpos.le (abs_nonneg _)) (by linarith)
    have aux_sym_9222 : 0 ≤ (1 + ε) * finrankIdealLogDef_6 x := mul_nonneg hpos.le hx
    have aux_sym_8421 : (1 + ε) * (C * (1 + log |(discr F : ℝ)|)) ≤ (1 + ε) * (|C| * (1 + log |(discr F : ℝ)|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)) hpos.le
    rcases hB d _ _ hU F hd x h0 h1 with h | h
    · nlinarith
    · have h2 := key hε _ _ h
      nlinarith
  · intro aux_sym_8652 ε hε d
    have hpos : 0 < 1 + ε := by linarith
    obtain ⟨U, C, hU⟩ := aux_sym_8652 P 1 0 2 f hf d (ε / (1 + ε)) (div_pos hε hpos)
    obtain ⟨B, hB⟩ := hP U
    refine ⟨max B 0 + (1 + ε) * |C|, ?_⟩
    intro F _ _ hd x h0 h1
    have hx := hN x
    have h_step_30822 : 0 ≤ log |(discr F : ℝ)| / d := div_nonneg (hL F) (Nat.cast_nonneg _)
    have t1 : B ≤ max B 0 := le_max_left B 0
    have t0 : 0 ≤ max B 0 := le_max_right B 0
    have t2 : 0 ≤ (1 + ε) * |C| := mul_nonneg hpos.le (abs_nonneg _)
    have aux_sym_9222 : 0 ≤ (1 + ε) * (finrankIdealLogDef_6 x + log |(discr F : ℝ)| / d) := mul_nonneg hpos.le (add_nonneg hx h_step_30822)
    have aux_sym_8421 : (1 + ε) * C ≤ (1 + ε) * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hpos.le
    rcases hB d _ _ hU F hd x h0 h1 with h | h
    · linarith
    · simp only [Nat.cast_one, one_mul] at h
      have h2 := key hε _ _ h
      nlinarith

end aux_sym_5167.V.AuxNs6103
