module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 Real

private theorem aux_lem_24144 {A B : ℤ} {X : ℝ} (h_step_23599 : aux_sym_1463 A B)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : aux_sym_2112 A B ≠ 0)
    (hN : (aux_sym_9248 A B : ℝ) ≤ X) (h_step_32201 : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    auxDef_10215 X (X ^ 2) A B := by
  refine ⟨h_step_23599, hA, hB, hD, hN, ?_⟩
  have h : ((|A| ^ 3 : ℤ) : ℝ) = ((A.natAbs ^ 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs]; rfl
  calc X ^ 2 ≤ ((A.natAbs ^ 3 : ℕ) : ℝ) := h ▸ h_step_32201.le
    _ ≤ aux_sym_3874 A B := by exact_mod_cast le_max_left _ _

theorem aux_lem_14117 : auxDef_10431 := by
  intro h_step_18444 C hC n X hX S hS
  have h_step_54353 : 0 < X := zero_lt_one.trans_le hX
  have h_step_37854 : ∀ q ∈ S, q.1 ≠ 0 := fun q hq h => by
    have := (hS q hq).2.2.2
    rw [h] at this
    norm_num at this
    nlinarith
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have h_step_48362 := h_step_18444 n X hX (S.filter fun q => q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq).1, Or.inr hB, (hS q hq).2.1, (hS q hq).2.2.1⟩
  have h_step_38570 := hC n X (X ^ 2) hX (one_le_pow₀ hX) (S.filter fun q => ¬q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact aux_lem_24144 (hS q hq).1 (h_step_37854 q hq) hB (hS q hq).2.1 (hS q hq).2.2.1
      (hS q hq).2.2.2
  have aux_sym_5406 : X ^ ((1 : ℝ) / 2 + ε) ≤ X ^ ((2 : ℝ) / 3 + ε) :=
    rpow_le_rpow_of_exponent_le hX (by norm_num)
  have h_step_51216 : C n * X ^ (1 + ε) * (X ^ 2) ^ (-(1 : ℝ) / 6) = C n * X ^ ((2 : ℝ) / 3 + ε) := by
    rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul h_step_54353.le, ← rpow_add h_step_54353]
    congr 2
    push_cast
    ring
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun q : ℤ × ℤ => q.2 = 0]
  push_cast
  calc _ ≤ (auxDef_1678 n : ℝ) * X ^ ((1 : ℝ) / 2 + ε) + C n * X ^ ((2 : ℝ) / 3 + ε) :=
        add_le_add h_step_48362 (h_step_51216 ▸ h_step_38570)
    _ ≤ _ := by
      rw [add_mul]
      gcongr

end AuxNs3019.AuxNs531
