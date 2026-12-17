module

public import Proofs.Polynomial.PolyMatrixFinset15

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def auxDef_10973 (κ : ℝ) (b aux_sym_7579 : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊(x / κ + aux_sym_7579 + θ) / b⌋

theorem aux_lem_11778 {κ : ℝ} (hκ : 0 < κ) (b aux_sym_7579 : ℕ) (θ : ℝ) : aux_sym_6440.AuxNs1460 (auxDef_10973 κ b aux_sym_7579 θ) := by
  refine ⟨fun x y hxy => ?_, ⟨1 / κ + aux_sym_7579 + |θ| + b, fun x => ?_⟩⟩
  · unfold auxDef_10973
    gcongr
  · unfold auxDef_10973
    set y : ℝ := x / κ + aux_sym_7579 + θ with hy
    have key : |(b : ℝ) * ⌊y / b⌋| ≤ |y| + b := by
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · simp [h0]
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
        have h1 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
          have := Int.floor_le (y / b)
          calc (b : ℝ) * ⌊y / b⌋ ≤ b * (y / b) := by gcongr
            _ = y := by field_simp
        have h2 : y - b < (b : ℝ) * ⌊y / b⌋ := by
          have := Int.lt_floor_add_one (y / b)
          calc y - b = b * (y / b - 1) := by field_simp
            _ < b * ⌊y / b⌋ := by gcongr; linarith
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have hyb : |y| ≤ |x| / κ + aux_sym_7579 + |θ| := by
      have h3 : |x / κ| = |x| / κ := by rw [abs_div, abs_of_pos hκ]
      calc |y| ≤ |x / κ + aux_sym_7579| + |θ| := abs_add_le _ _
        _ ≤ |x / κ| + |(aux_sym_7579 : ℝ)| + |θ| := by gcongr; exact abs_add_le _ _
        _ = |x| / κ + aux_sym_7579 + |θ| := by rw [h3, abs_of_nonneg (by positivity : (0 : ℝ) ≤ aux_sym_7579)]
    have h4 : 0 ≤ ((aux_sym_7579 : ℝ) + |θ| + b) * |x| := by positivity
    have h5 : |x| / κ = 1 / κ * |x| := by ring
    have aux_sym_10106 : 0 ≤ 1 / κ := by positivity
    nlinarith [abs_nonneg x]

def aux_sym_6817 (c : AuxStruct209 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b aux_sym_7579 : ℕ) (θ : ℝ)
    (q : ℕ) : aux_sym_6440 (M.Sub (Fin q)) :=
  aux_sym_6440.comp (auxDef_10973 κ b aux_sym_7579 θ) (aux_lem_11778 hκ b aux_sym_7579 θ) (c.aux_sym_3864 g hg q)

def aux_sym_158 (c : AuxStruct209 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b aux_sym_7579 : ℕ) (θ : ℝ)
    (q : ℕ) : aux_sym_6440 (M.Sub (Fin q)) :=
  auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_6817 c g hg hκ b aux_sym_7579 θ q

end aux_sym_10207.aux_sym_4778.AuxNs359
