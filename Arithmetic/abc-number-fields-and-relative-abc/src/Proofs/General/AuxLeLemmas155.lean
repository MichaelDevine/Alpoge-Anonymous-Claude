import Proofs.General.AuxLeLemmas159

section

namespace aux_sym_5167.V.aux_sym_7037
variable {G G' : ℕ → ℕ}

namespace aux_sym_8606

theorem aux_sym_351 (h : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy])
      (h.aux_le_lem_7996 (i := i) (b := b) (y := 2) le_rfl (by omega))

end aux_sym_8606

end aux_sym_5167.V.aux_sym_7037
