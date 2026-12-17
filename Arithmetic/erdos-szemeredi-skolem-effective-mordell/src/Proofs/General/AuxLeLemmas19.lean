module
public import Proofs.MvPolynomial.MvpolyMatrixDet82
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace aux_sym_5167.AuxNs2876
open aux_sym_5167.V.aux_sym_7037

variable {G : ℕ → ℕ}

theorem aux_le_lem_10096 (h : aux_sym_8606 G) (b : ℕ) : 10 * (b + 1) ^ 3 ≤ G^[4] b := by
  have h₁ : b + 1 ≤ G^[2] b := h.up (i := 1) (by simpa using h.aux_sym_117 b) (by norm_num)
  have h₂ : 3 ≤ G^[2] b := le_trans (by norm_num) (h.aux_le_lem_4309 b)
  have h₃ : 10 ≤ G^[3] b := h.up (le_trans (by norm_num) (h.aux_le_lem_4309 b)) (by norm_num)
  exact h.aux_sym_351 h₃ (h.aux_sym_32 h₁ h₂)

theorem aux_le_lem_6971 (h : aux_sym_8606 G) (n g : ℕ) : auxDef_8252 n g ≤ G^[5 * n] g := by
  induction n generalizing g with
  | zero => simp [auxDef_8252]
  | succ n ih =>
    have hs : auxDef_8252 n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3 ≤ G^[5 * n + 1] (10 * (g + 1) ^ 3) :=
      h.aux_sym_266 (ih _) (h.aux_sym_582 _ _)
    exact h.up (hs.trans (h.aux_le_lem_9759 (5 * n + 1) (aux_le_lem_10096 h g))) (by omega)

theorem aux_sym_3698 : auxDef_8477 := by
  intro G G' aux_sym_5952 n g hn
  have h := aux_sym_5952.1
  have h₅ : 5 * g ≤ G^[99] g :=
    h.up (h.aux_sym_351 (i := 2) (le_trans (by norm_num) (h.aux_le_lem_4309 g)) (h.aux_sym_582 2 g)) (by norm_num)
  calc auxDef_8252 n g ≤ G^[5 * n] g := aux_le_lem_6971 h n g
    _ ≤ G^[5 * g] g := h.aux_sym_3857 (by omega) le_rfl
    _ ≤ aux_sym_1727 G g := h.aux_le_lem_5661 h₅
    _ ≤ G' g := by simpa using aux_sym_5952.2 g

end aux_sym_5167.AuxNs2876
