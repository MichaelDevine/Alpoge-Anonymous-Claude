module
public import Proofs.Finset.NnrealFinsetCardEq4
public import Proofs.General.ExpLogSqrtLe23

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531.AuxNs3152

open aux_sym_10207.AuxNs200

theorem card_eq_lem_157 (Φ : Type) [Fintype Φ] (n : ℕ) :
    (Fintype.card (aux_sym_4585 Φ (1 / 20) n) : ℝ) = Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (aux_sym_637 (1 / 20) n + 1)) : ℝ) = _
  rw [Fintype.card_prod (Φ × Fin (n + 1)), Fintype.card_fin]; push_cast; rw [aux_eq_lem_12079]

theorem card_le_lem_388 (Φ : Type) [Fintype Φ] [Nonempty Φ] (n h₀ : ℕ) (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (1 : ℝ) ≤ Fintype.card (auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1)) ∧
    (Fintype.card (auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) ≤
      Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) * 2 ^ h₀ ∧
    (Fintype.card (Φ × Fin (n + 1)) : ℝ) * (1200 * n + 1) * 2 ^ h₀ ≤
      640000 * Fintype.card (auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1)) := by
  haveI := aux_nonempty_lem_7 (r := n) hh
  haveI : Nonempty (auxDef_13603 Φ (1 / 20) n h₀) := inferInstanceAs (Nonempty (Φ × _))
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hΦ : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have e1 : Fintype.card (auxDef_13603 Φ (1 / 20) n h₀) = Fintype.card Φ * Fintype.card (auxDef_12306 (1 / 20) n h₀) :=
    Fintype.card_prod Φ (auxDef_12306 (1 / 20) n h₀)
  have eL : (Fintype.card (auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) =
      Fintype.card Φ * Fintype.card (auxDef_12306 (1 / 20) n h₀) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, e1]; push_cast; ring
  have aux_sym_8077 : (Fintype.card (Φ × Fin (n + 1)) : ℝ) = Fintype.card Φ * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  refine ⟨by exact_mod_cast Fintype.card_pos, ?_, ?_⟩
  · have h1 := card_le_lem_116 Φ (1 / 20) n h₀
    rw [e1] at h1
    have h2 : (Fintype.card Φ * Fintype.card (auxDef_12306 (1 / 20) n h₀) : ℝ) ≤
        Fintype.card Φ * ((aux_sym_637 (1 / 20) n + 1) * 2 ^ h₀) := by exact_mod_cast h1
    rw [aux_eq_lem_12079] at h2
    rw [eL, aux_sym_8077]
    linarith only [mul_le_mul_of_nonneg_right h2 (by linarith only [aux_sym_1930] : (0 : ℝ) ≤ n + 1)]
  · have h1 := card_le_lem_207 (r := n) hh
    push_cast at h1; rw [aux_eq_lem_12079] at h1
    rw [eL, aux_sym_8077]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hΦ (by linarith only [aux_sym_1930] : (0 : ℝ) ≤ n + 1))]

end aux_sym_10207.AuxNs200.AuxNs5531.AuxNs3152
