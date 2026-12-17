module

public import Proofs.Polynomial.PolyMatrixDet54

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs942

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def auxDef_11551 (κ : ℝ) (b aux_sym_7579 : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b⌋

theorem aux_le_lem_4826 (κ : ℝ) (b aux_sym_7579 : ℕ) (θ x : ℝ) : 0 ≤ auxDef_11551 κ b aux_sym_7579 θ x := by
  unfold auxDef_11551
  have aux_sym_6589 : 0 ≤ min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) := le_min (le_max_right _ _) (by positivity)
  have hf : (0 : ℤ) ≤ ⌊min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b⌋ :=
    Int.floor_nonneg.2 (div_nonneg aux_sym_6589 (Nat.cast_nonneg _))
  have hf' : (0 : ℝ) ≤ (⌊min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b⌋ : ℝ) := by exact_mod_cast hf
  exact mul_nonneg (Nat.cast_nonneg _) hf'

theorem aux_le_lem_3454 (κ : ℝ) (b aux_sym_7579 : ℕ) (θ x : ℝ) : auxDef_11551 κ b aux_sym_7579 θ x ≤ 2 * (aux_sym_7579 : ℝ) := by
  unfold auxDef_11551
  have hv1 : min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) ≤ 2 * (aux_sym_7579 : ℝ) := min_le_right _ _
  rcases Nat.eq_zero_or_pos b with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
    have hfl := Int.floor_le (min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b)
    calc (b : ℝ) * ⌊min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b⌋
        ≤ b * (min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b) := by gcongr
      _ = min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) := by field_simp
      _ ≤ 2 * (aux_sym_7579 : ℝ) := hv1

theorem aux_lem_20368 {κ : ℝ} (hκ : 0 < κ) (b aux_sym_7579 : ℕ) (θ : ℝ) : aux_sym_6440.AuxNs1460 (auxDef_11551 κ b aux_sym_7579 θ) := by
  refine ⟨fun x y hxy => ?_, ⟨2 * (aux_sym_7579 : ℝ), fun x => ?_⟩⟩
  · have h1 : x / κ + aux_sym_7579 + θ ≤ y / κ + aux_sym_7579 + θ := by gcongr
    have h2 : min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) ≤ min (max (y / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) :=
      min_le_min_right _ (max_le_max_right _ h1)
    have h3 : min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b ≤
        min (max (y / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg           _)
    have h4 := Int.floor_mono h3
    have h5 : (⌊min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b⌋ : ℝ) ≤
        (⌊min (max (y / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b⌋ : ℝ) := by exact_mod_cast h4
    unfold auxDef_11551
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg        _)
  · rw [abs_of_nonneg (aux_le_lem_4826 κ b aux_sym_7579 θ x)]
    have aux_sym_10106 := aux_le_lem_3454 κ b aux_sym_7579 θ x
    have h7 : (0 : ℝ) ≤ 2 * (aux_sym_7579 : ℝ) * |x| := by positivity
    nlinarith

def aux_sym_2991 (c : AuxStruct209 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b aux_sym_7579 : ℕ) (θ : ℝ)
    (q : ℕ) : aux_sym_6440 (M.Sub (Fin q)) :=
  aux_sym_6440.comp (auxDef_11551 κ b aux_sym_7579 θ) (aux_lem_20368 hκ b aux_sym_7579 θ) (c.aux_sym_3864 g hg q)

def matrixDetDef_5 (c : AuxStruct209 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b aux_sym_7579 : ℕ) (θ : ℝ)
    (q : ℕ) : aux_sym_6440 (M.Sub (Fin q)) :=
  auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_2991 c g hg hκ b aux_sym_7579 θ q

end aux_sym_10207.aux_sym_4778.AuxNs942
