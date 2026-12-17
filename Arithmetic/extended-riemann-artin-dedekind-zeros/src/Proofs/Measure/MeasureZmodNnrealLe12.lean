module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureZmodFinset4
public import Proofs.Measure.MeasureZmodDistLe32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureZmodNs40

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem zmod_le_lem_34 {Q Q₂ : ℕ} [NeZero Q₂] {B₂ : aux_sym_1797 → ZMod Q₂} (hB : AuxNs2909 B₂) {V : aux_sym_1797 → ℕ}
    (hV : ∀ o, V o < Q) :
    aux_sym_297 (fun o => (((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) ≤ (Q : ℝ) / Q₂ := by
  classical
  have himp : ∀ o, ((((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) →
      Q₂ ≤ (B₂ o).val + Q := by
    intro o h
    by_contra hlt
    push_neg at hlt
    have h_step_48582 : V o < Q₂ := by have := hV o; omega
    have aux_sym_6589 : ((V o : ℕ) : ZMod Q₂).val = V o := ZMod.val_natCast_of_lt h_step_48582
    have hsum : (B₂ o).val + ((V o : ℕ) : ZMod Q₂).val < Q₂ := by rw [aux_sym_6589]; have := hV o; omega
    apply h
    rw [ZMod.val_add_of_lt hsum, aux_sym_6589]
    push_cast
    ring
  refine le_trans (aux_sym_9833.aux_le_lem_6681 himp) ?_
  have hc := aux_sym_9833.AuxNs1826.card_le_of_finset_lem_41 hB (fun b : ZMod Q₂ => Q₂ ≤ b.val + Q) Q (by
    intro _
    calc (Finset.univ.filter fun b : ZMod Q₂ => Q₂ ≤ b.val + Q).card
        ≤ (Finset.Ico (Q₂ - Q) Q₂).card := by
          refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_) (fun b _ b' _ h => ZMod.val_injective Q₂ h)
          have hb' := (Finset.mem_filter.1 hb).2
          have hlt := ZMod.val_lt b
          simp only [Finset.coe_Ico, Set.mem_Ico]
          omega
      _ = Q₂ - (Q₂ - Q) := Nat.card_Ico _ _
      _ ≤ Q := by omega)
  rwa [ZMod.card] at hc

end aux_sym_10207.AuxNs204.MeasureZmodNs40
