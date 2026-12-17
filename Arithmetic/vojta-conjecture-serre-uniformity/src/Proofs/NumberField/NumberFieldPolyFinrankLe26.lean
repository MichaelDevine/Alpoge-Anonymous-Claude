import Proofs.NumberField.NumberFieldPolyFinrankLe25
import Proofs.NumberField.NumberFieldPlaceMvpolyLe24

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module Height Polynomial aux_sym_5167.D

variable {F : Type} [Field F] [NumberField F]

theorem log_le_lem_54 (x y : F) : aux_sym_4157.ht (x + y) ≤ aux_sym_4157.ht x + aux_sym_4157.ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have aux_sym_8248 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_add_le x y
  rw [aux_sym_8248] at h
  unfold aux_sym_4157.ht
  rw [div_le_iff₀ hd]
  have e : (logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F + Real.log 2) * finrank ℚ F =
      logHeight₁ x + logHeight₁ y + finrank ℚ F * Real.log 2 := by
    field_simp
  rw [e]
  linarith

theorem log_le_lem_589 (n : ℕ) : aux_sym_4157.ht (n : F) ≤ Real.log (1 + n) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have aux_sym_8248 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have e : (n : F) = ∑ _k ∈ Finset.range n, (1 : F) := by simp
  have h := logHeight₁_sum_le (Finset.range n) (fun _ => (1 : F))
  simp only [logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range, aux_sym_8248] at h
  have aux_sym_5417 : Real.log n ≤ Real.log (1 + n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by linarith)
  unfold aux_sym_4157.ht
  rw [e, div_le_iff₀ hd]
  nlinarith

theorem log_le_lem_711 (u : F) (n : ℕ) :
    aux_sym_4157.ht (u + n) ≤ aux_sym_4157.ht u + Real.log 2 + Real.log (1 + n) := by
  linarith [log_le_lem_54 u (n : F), log_le_lem_589 (F := F) n]

theorem log_le_lem_116 (u : F) (n : ℕ) :
    aux_sym_4157.ht (u - n) ≤ aux_sym_4157.ht u + Real.log 2 + Real.log (1 + n) := by
  have h1 := (aux_sym_5167.F.aux_sym_9712 F (u - n)).2.2.2.2
  have h2 := log_le_lem_711 (-u) n
  have h3 := (aux_sym_5167.F.aux_sym_9712 F u).2.2.2.2
  rw [show -(u - n) = -u + n by ring] at h1
  linarith

theorem log_le_lem_605 {d D j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d + D) :
    Real.log (1 + j) ≤ 1 + Real.log d + D := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (j : ℝ) ≤ d + D := by exact_mod_cast hj
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (1 : ℝ) + j ≤ (2 * d) * (1 + D) := by nlinarith
  have h2 : Real.log (1 + j) ≤ Real.log 2 + Real.log d + Real.log (1 + D) := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (by positivity) h1
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h4 : Real.log (1 + D) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + D by linarith)
    linarith
  linarith

theorem finrank_log_le_lem_21 : 1 + Real.log (finrank ℚ F) ≤ aux_sym_7889 F := by
  have h0 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
  have h1 := aux_le_lem_9731 F
  unfold aux_sym_7889
  nlinarith

end aux_sym_5167.aux_sym_10058
