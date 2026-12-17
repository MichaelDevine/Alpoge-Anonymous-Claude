module

public import Proofs.Finset.FinsetCardProdLe

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs57
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

theorem card_le_lem_287 : ∃ l, 1 ≤ l ∧ ∀ [Val] {aux_sym_2504 : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : AuxNs6451} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    aux_sym_207 aux_sym_2504 T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ aux_sym_8606 : (zmodDef T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → aux_sym_8606 S) ∧
      Box aux_sym_2504 h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : zmodDef T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          aux_sym_294 (aux_sym_8606 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * prodDef_5 y := by
  obtain ⟨l₀, aux_sym_4525⟩ := card_le_lem_93
  refine ⟨l₀ + 1, by omega, fun {_ aux_sym_2504 T h i W W' N j k τ τ' w p} Q J _ _ hQ aux_sym_5952 hN hW h_step_54597 hj hT hτ hk hτ' hc pb => ?_⟩
  have hl : l₀ ≤ l₀ + 1 := by omega
  have aux_sym_7933 : 0 < l₀ + 1 := by omega
  generalize l₀ + 1 = l at *
  obtain ⟨Q', J', _, _, aux_sym_8606, a1, a2, a3, aux_sym_6438⟩ := aux_sym_4525 T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (aux_sym_5952.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW h_step_54597 hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have aux_sym_10069 : l₀ * 8 ^ j * W * (64 * N) ≤ l * 8 ^ j * 64 * (W * N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8 ^ j * 64 * (W * N)) hl) |>.trans_eq (by ring)
  refine ⟨aux_sym_8606, a3, Box.use (aux_sym_6438.mono (Nat.mul_le_mul aux_sym_10069 (by simp; omega)) le_rfl
    (Nat.mul_le_mul aux_sym_10069 (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64 * l * (j + 1) * (2 ^ j * card Q') := by ring
      _ ≤ 64 * l * (j + 1) * (l * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)

end
end aux_sym_4249.AuxNs385.AuxNs57
