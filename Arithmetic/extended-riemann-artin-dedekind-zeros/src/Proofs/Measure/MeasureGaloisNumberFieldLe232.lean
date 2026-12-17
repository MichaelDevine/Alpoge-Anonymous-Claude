module

public import Proofs.Measure.MeasureGaloisNumberField143

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs81

theorem log_card_le_lem_93 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (aux_sym_4611 : ι → ℕ) [∀ i, NeZero (aux_sym_4611 i)],
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, aux_sym_4611 i * E.Υ ≤ E.top) →
      Real.log (Fintype.card (∀ i, aux_sym_8728 E.w.D (aux_sym_4611 i))) ≤ E.sc.T ^ 2 := by
  intro κ
  refine ⟨κ + 7, fun E hE => ?_⟩
  intro ι _ _ aux_sym_4611 _ hι hqX
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) aux_sym_5944
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
  have hP0 : (0 : ℝ) < E.P := by linarith
  have aux_sym_2439 : ∀ i, (0 : ℝ) < aux_sym_4611 i := fun i => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (aux_sym_4611 i)))
  have hcard : (Fintype.card (∀ i, aux_sym_8728 E.w.D (aux_sym_4611 i)) : ℝ) = ∏ i, (aux_sym_4611 i : ℝ) ^ Fintype.card E.w.D := by
    simp [Fintype.card_pi, Fintype.card_fun, ZMod.card, aux_sym_8728]
  have h_step_7959 : ∀ i, Real.log (aux_sym_4611 i) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    intro i
    have h1 : aux_sym_4611 i ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) (hqX i)
    calc Real.log (aux_sym_4611 i) ≤ Real.log (E.top : ℕ) := Real.log_le_log (aux_sym_2439 i) (by exact_mod_cast h1)
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
        rw [AuxNs3964.top]
        push_cast
        rw [Real.log_pow]
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have h1 := Real.log_le_log (pow_pos hP0 _) E.pow_le
    rw [Real.log_pow] at h1
    exact h1.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hK : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)
    have h2 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ aux_sym_1266
    linarith
  have h_step_660 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h7 : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 :=
    calc 2 * E.Z ^ 5 * E.Z = 2 * E.Z ^ 6 := by ring
      _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
      _ = E.Z ^ 7 := by ring
  rw [hcard, Real.log_prod (fun i _ => (pow_pos (aux_sym_2439 i) _).ne')]
  simp_rw [Real.log_pow]
  calc _ ≤ ∑ _i : ι, 2 * E.Z ^ 5 * E.Z := Finset.sum_le_sum fun i _ =>
        calc (Fintype.card E.w.D : ℝ) * Real.log (aux_sym_4611 i)
            ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) :=
              mul_le_mul_of_nonneg_left (h_step_7959 i) (Nat.cast_nonneg _)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
          _ ≤ (2 * E.Z ^ 5) * E.Z :=
              mul_le_mul hK hdP (mul_nonneg (Nat.cast_nonneg _) h_step_660) (by positivity)
    _ = (Fintype.card ι : ℝ) * (2 * E.Z ^ 5 * E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * (2 * E.Z ^ 5 * E.Z) := mul_le_mul_of_nonneg_right hι (by positivity)
    _ ≤ E.Z ^ κ * E.Z ^ 7 := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = E.Z ^ (κ + 7) := by rw [pow_add]
    _ ≤ E.sc.T := hE.2.1
    _ ≤ E.sc.T ^ 2 := by nlinarith

end MeasureGaloisNs81

end aux_sym_10207.AuxNs3964

end
