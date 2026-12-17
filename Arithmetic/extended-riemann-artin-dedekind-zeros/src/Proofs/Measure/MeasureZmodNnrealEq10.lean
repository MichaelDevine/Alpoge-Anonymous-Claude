module
public import Proofs.Measure.MeasureZmodNnreal25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ) {N Q : σ → ℕ}

theorem aux_eq_lem_4523 (u : ℤ) (b : Box Q) (z : Box N) (α : σ) (hα : ¬ e.auxDef_12998 α) :
    zmodDef_64 e u b z α = b α := by
  unfold zmodDef_64
  rw [aux_sym_6449.aux_eq_lem_869 e u _ α hα, aux_sym_6449.aux_eq_lem_869 e u _ α hα]
  simp only [zmodDef_292, add_sub_cancel_right]

theorem zmod_eq_lem_167 [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ) (b : Box Q) (z : Box N) (π : Pl)
    (hu : |u| * (N (e.lo π) : ℤ) ≤ N (e.up π)) (h_step_3798 : N (e.lo π) ≤ Q (e.lo π)) :
    zmodDef_64 e u b z (e.up π) = b (e.up π) + ((u * ((b (e.lo π)).val : ℤ) : ℤ) : ZMod (Q (e.up π))) +
      (((if auxDef_12370 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
      (((if auxDef_11651 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) := by
  have h_step_18458 : (0 : ℤ) ≤ (z (e.lo π)).val := Nat.cast_nonneg _
  have h_step_8231 : ((z (e.lo π)).val : ℤ) < N (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h_step_6735 : (0 : ℤ) ≤ (z (e.up π)).val := Nat.cast_nonneg _
  have hzu : ((z (e.up π)).val : ℤ) < N (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h_step_7190 : (0 : ℤ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hC : ((zmodDef_292 b z (e.lo π)).val : ℤ) = (b (e.lo π)).val + (z (e.lo π)).val -
      (if auxDef_11651 e b z π then (Q (e.lo π) : ℤ) else 0) := by
    have h_step_3771 : (z (e.lo π)).val < Q (e.lo π) := lt_of_lt_of_le (ZMod.val_lt _) h_step_3798
    have hbl : (b (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
    have aux_sym_6589 : (zmodDef_292 b z (e.lo π)).val = ((b (e.lo π)).val + (z (e.lo π)).val) % Q (e.lo π) := by
      simp only [zmodDef_292]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_step_3771]
    rw [aux_sym_6589]
    unfold auxDef_11651
    by_cases h : Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val - Q (e.lo π) < Q (e.lo π) := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h2, if_pos (decide_eq_true h)]
      omega
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val < Q (e.lo π) := by omega
      rw [Nat.mod_eq_of_lt h2, if_neg (fun h' => h (of_decide_eq_true h'))]
      omega
  have habs : |u * ((z (e.lo π)).val : ℤ)| < N (e.up π) := by
    rw [abs_mul, abs_of_nonneg h_step_18458]
    rcases eq_or_ne u 0 with h0 | h0
    · subst h0; simpa using h_step_7190
    · have h1 : 1 ≤ |u| := Int.one_le_abs h0
      nlinarith [mul_nonneg (abs_nonneg u) (by linarith : (0 : ℤ) ≤ N (e.lo π) - 1 - (z (e.lo π)).val)]
  obtain ⟨aux_sym_2961, aux_sym_7560⟩ := abs_lt.mp habs
  have hW : ((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℤ) =
      (z (e.up π)).val + u * (z (e.lo π)).val - (if auxDef_12370 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) := by
    have hcast : z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) =
        ((((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) := by
      simp
    rw [hcast]
    unfold auxDef_12370
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) := ⟨_, rfl⟩
    rw [← hs]
    rcases lt_or_ge s 0 with hneg | hnn
    · have hu0 : u < 0 := by
        by_contra hc
        push_neg at hc
        have := mul_nonneg hc h_step_18458
        linarith
      rw [if_pos (decide_eq_true (Or.inl hneg)), Int.sign_eq_neg_one_of_neg hu0]
      rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s + N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
        ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
      ring
    · rcases lt_or_ge s (N (e.up π)) with hlt | aux_sym_1561
      · rw [if_neg (fun h' => by
          rcases of_decide_eq_true h' with h'' | h''
          · linarith
          · linarith), ZMod.val_intCast, Int.emod_eq_of_lt hnn hlt, sub_zero]
      · have hu0 : 0 < u := by
          by_contra hc
          push_neg at hc
          have := mul_nonpos_of_nonpos_of_nonneg hc h_step_18458
          linarith
        rw [if_pos (decide_eq_true (Or.inr aux_sym_1561)), Int.sign_eq_one_of_pos hu0]
        rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s - N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
          ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
        ring
  have hW' : (((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℕ) :
      ZMod (Q (e.up π))) = ((((z (e.up π)).val + u * (z (e.lo π)).val -
        (if auxDef_12370 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ)) : ZMod (Q (e.up π))) := by
    rw [← hW, Int.cast_natCast]
  unfold zmodDef_64
  rw [aux_sym_6449.zmod_eq_lem_116 e u _ π, aux_sym_6449.zmod_eq_lem_116 e u _ π, hC, hW']
  simp only [zmodDef_292]
  by_cases hcb : auxDef_11651 e b z π = true <;> by_cases hwb : auxDef_12370 e u z π = true <;>
    simp only [hcb, hwb, if_true, if_false, ↓reduceIte] <;> push_cast <;> ring

end aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460
