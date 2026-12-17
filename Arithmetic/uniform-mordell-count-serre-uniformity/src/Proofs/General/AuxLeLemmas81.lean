module
public import Proofs.NumberField.NumberFieldPlaceDerivation3
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs4116

private theorem aux_le_lem_1157 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : G b ≤ aux_sym_9406 G b := by
  simpa [aux_sym_9406] using hG.aux_sym_4452 0 (4 * b + 8) b

private theorem aux_mono_lem_155 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : Monotone (aux_sym_9406 G) := by
  intro b b' hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  calc aux_sym_1727^[4 * b + 8] G b ≤ aux_sym_1727^[4 * b + 8] G (b + k) := (hG.aux_sym_9103 _).1 hb
    _ ≤ aux_sym_1727^[4 * b + 8 + 4 * k] G (b + k) := hG.aux_sym_4452 _ _ _
    _ = aux_sym_9406 G (b + k) := by rw [aux_sym_9406, show 4 * b + 8 + 4 * k = 4 * (b + k) + 8 by ring]

private theorem aux_lem_31929 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : aux_sym_8606 (aux_sym_9406 G) :=
  ⟨aux_mono_lem_155 hG, fun b => (hG.2 b).trans (aux_le_lem_1157 hG b)⟩

private theorem aux_le_lem_5071 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {s b : ℕ} (aux_sym_8090 : s ≤ b) :
    (aux_sym_1727^[4 * s + 4] G)^[3] b ≤ aux_sym_9406 G b := by
  have hH := hG.aux_sym_9103 (4 * s + 4)
  calc (aux_sym_1727^[4 * s + 4] G)^[3] b ≤ aux_sym_1727 (aux_sym_1727^[4 * s + 4] G) b :=
        hH.aux_le_lem_5661 (le_trans (by omega) (hH.aux_le_lem_9459 99 b))
    _ = aux_sym_1727^[4 * s + 5] G b := by rw [← Function.iterate_succ_apply' aux_sym_1727]
    _ ≤ aux_sym_1727^[4 * s + 5 + (4 * (b - s) + 3)] G b := hG.aux_sym_4452 _ _ _
    _ = aux_sym_9406 G b := by rw [aux_sym_9406, show 4 * s + 5 + (4 * (b - s) + 3) = 4 * b + 8 by omega]

end AuxNs4116

open AuxNs4116 in
theorem aux_lem_21639 : AuxNs4116 := by
  intro h_step_30786 G hG
  refine ⟨aux_lem_31929 hG, aux_le_lem_1157 hG, fun h_step_41498 G' hG' => ?_⟩
  intro X E Φ g J _ h_step_21980 h_step_48224
  have hs : X.s ≤ g := by have := h_step_21980.1.card_le; omega
  refine h_step_41498 X.s X E Φ g J le_rfl ?_ h_step_48224
  refine h_step_30786 (aux_sym_1727^[4 * X.s + 4] G) G' X g g 0 J (hG.aux_sym_9103 _) le_rfl (by simp) (fun b hb => ?_) h_step_21980
  exact (aux_le_lem_5071 hG (hs.trans hb)).trans (hG' b)

end aux_sym_5167.V.AuxNs1934
