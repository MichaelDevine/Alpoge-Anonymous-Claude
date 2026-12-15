import Proofs.AbelianHeights.AllDegreesFormFinrankLe206
import Proofs.WittSubspace.ConvexMeasureNs2232IntegralLogHeightFinrank

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module Height Polynomial Arithmetic2.D

variable {F : Type} [Field F] [NumberField F]

theorem finrank_log_le_lem_2 (x y : F) : AbcStatement.ht (x + y) ≤ AbcStatement.ht x + AbcStatement.ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have absDef_436 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_add_le x y
  rw [absDef_436] at h
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd]
  have e : (logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F + Real.log 2) * finrank ℚ F =
      logHeight₁ x + logHeight₁ y + finrank ℚ F * Real.log 2 := by
    field_simp
  rw [e]
  linarith

theorem finrank_log_le_lem_36 (n : ℕ) : AbcStatement.ht (n : F) ≤ Real.log (1 + n) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have absDef_436 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have e : (n : F) = ∑ _k ∈ Finset.range n, (1 : F) := by simp
  have h := logHeight₁_sum_le (Finset.range n) (fun _ => (1 : F))
  simp only [logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range, absDef_436] at h
  have diff_on_diff_exists_lem_8 : Real.log n ≤ Real.log (1 + n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by linarith)
  unfold AbcStatement.ht
  rw [e, div_le_iff₀ hd]
  nlinarith

theorem log_le_lem_1326 (u : F) (n : ℕ) :
    AbcStatement.ht (u + n) ≤ AbcStatement.ht u + Real.log 2 + Real.log (1 + n) := by
  linarith [finrank_log_le_lem_2 u (n : F), finrank_log_le_lem_36 (F := F) n]

theorem log_le_lem_230 (u : F) (n : ℕ) :
    AbcStatement.ht (u - n) ≤ AbcStatement.ht u + Real.log 2 + Real.log (1 + n) := by
  have h1 := (Arithmetic2.F.finrank_lt_lem_104 F (u - n)).2.2.2.2
  have h2 := log_le_lem_1326 (-u) n
  have h3 := (Arithmetic2.F.finrank_lt_lem_104 F u).2.2.2.2
  rw [show -(u - n) = -u + n by ring] at h1
  linarith

theorem log_le_lem_1120 {d D j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d + D) :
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

theorem finrank_log_le_lem_42 : 1 + Real.log (finrank ℚ F) ≤ finrankLogDef_14 F := by
  have h0 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
  have h1 := log_le_lem_1510 F
  unfold finrankLogDef_14
  nlinarith

end Arithmetic2.AllDegreesForm
