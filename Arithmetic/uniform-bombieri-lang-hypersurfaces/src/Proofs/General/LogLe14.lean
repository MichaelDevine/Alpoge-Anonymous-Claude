module
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace aux_sym_5167.AuxNs416.AuxNs2419
open aux_sym_5167.V.aux_sym_7037

variable {G G' : ℕ → ℕ}

private theorem aux_le_lem_9907 (h : aux_sym_8606 G) (g d : ℕ) : 2 * d * g.factorial ≤ G^[2] (g + d) := by
  have h₁ : d + d ≤ G^[1] (g + d) := h.aux_sym_266 (i := 0) (by change d ≤ g + d; omega) (by change d ≤ g + d; omega)
  exact h.aux_sym_351 (i := 1) (by omega) (h.aux_le_lem_55 (i := 0) (by change g ≤ g + d; omega))

private theorem log_le_lem_175 (a d g n : ℕ) (hn : a + 2 * d * g.factorial ≤ n) :
    (a : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ n := by
  have aux_sym_5417 : Real.log (g.factorial : ℝ) ≤ g.factorial := Real.log_le_self (by positivity)
  have hn' : ((a + 2 * d * g.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 hd]

theorem log_le_lem_365 (hL : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + d) ∧ G (g + 1) ≤ G^[2] (g + d) ∧ d ≤ G^[2] (g + d) ∧
      G^[7] (g + 1) ≤ G' (g + d) ∧ G (G^[2] (g + d)) ≤ G' (g + d) ∧
      (G (G^[2] (g + d)) : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + d) := h.1 (by omega)
  have hgd := h.aux_sym_582 1 (g + d)
  have h₂ := h.aux_sym_582 2 (g + d)
  have h₃ : G (G^[2] (g + d)) ≤ G^[3] (g + d) := h.aux_le_lem_6 le_rfl
  refine ⟨h.aux_sym_32 hG (by omega), h.up hG (by norm_num), by omega,
    hL.le (h.aux_sym_3857 le_rfl (by omega)) (by norm_num), hL.le h₃ (by norm_num), ?_⟩
  refine log_le_lem_175 _ _ _ _ (hL.le (i := 4) (h.aux_sym_266 (h.up h₃ le_rfl) ?_) (by norm_num))
  exact h.up (aux_le_lem_9907 h g d) (by norm_num)

theorem log_le_lem_101 (hL : Lift G G') (g d : ℕ) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + 1) ∧ G (g + 1) ≤ G^[2] (g + 1) ∧ G^[7] (g + 1) ≤ G' g ∧
      G (G^[2] (g + 1)) ≤ G' g ∧
      2 * d * Real.log (g.factorial : ℝ) + G (G^[2] (g + 1) + d) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + 1) := le_rfl
  have h₁ := h.aux_sym_582 1 (g + 1)
  have hg : g + 1 ≤ G^[1] g := h.aux_sym_117 g
  have h₂ : G^[2] (g + 1) ≤ G^[3] g := h.aux_le_lem_9759 2 hg
  have h₂' : G^[2] (g + 1) ≤ G^[3] (g + d) := h₂.trans (h.aux_sym_3857 le_rfl (by omega))
  have hd : d ≤ G^[3] (g + d) := by have := h.aux_sym_582 3 (g + d); omega
  have h₅ : G (G^[2] (g + 1) + d) ≤ G^[5] (g + d) := h.aux_le_lem_6 (h.aux_sym_266 h₂' hd)
  refine ⟨h.aux_sym_32 hG h₁, h.up hG (by norm_num), hL.le (h.aux_le_lem_9759 7 hg) (by norm_num),
    hL.le (h.aux_le_lem_6 h₂) (by norm_num), ?_⟩
  rw [add_comm]
  refine log_le_lem_175 _ _ _ _ (hL.le (i := 6) (h.aux_sym_266 h₅ ?_) (by norm_num))
  exact h.up (aux_le_lem_9907 h g d) (by norm_num)

end aux_sym_5167.AuxNs416.AuxNs2419
