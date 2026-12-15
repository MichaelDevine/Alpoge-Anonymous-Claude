module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open NumberField Height Module AbcStatement

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_lt_lem_70 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma finrank_eq_zero_lem_10 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma log_height_le_lem_88 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_lt_lem_70.le

private lemma mvpoly_poly_sum_ne_zero_lem_2 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma log_le_lem_156 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_lt_lem_70 (F := F)
  have h := logHeight₁_add_le x y
  rw [finrank_eq_zero_lem_10] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma log_le_lem_1130 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma log_height_eq_lem_14 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma log_height_le_lem_20 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma log_abs_le_lem_140 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, mvpoly_poly_sum_ne_zero_lem_2, le_refl]
  | succ n ih =>
    push_cast
    have h := log_le_lem_156 (n : F) 1
    rw [log_height_log_eq_zero_lem_2] at h
    linarith

private lemma log_abs_le_lem_132 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact log_abs_le_lem_140 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, log_height_le_lem_20]
    exact log_abs_le_lem_140 _

private lemma log_le_lem_158 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := log_height_le_lem_132 (r.num : F) (r.den : F)⁻¹
  rw [log_height_eq_lem_14] at h1
  have h2 := log_abs_le_lem_132 (F := F) r.num
  have h3 := log_abs_le_lem_140 (F := F) r.den
  linarith

end Height

theorem finrank_lt_lem_104 : IsLogLePred30 := by
  refine ⟨fun F _ _ => ⟨mvpoly_poly_sum_ne_zero_lem_2, log_height_log_eq_zero_lem_2, fun x y => ⟨log_height_le_lem_88 x, ?_, log_height_le_lem_132 x y, log_height_le_lem_20 x, log_height_eq_lem_14 x⟩⟩,
    fun q => ⟨(q.num.natAbs + q.den) * Real.log 2, fun F _ _ => log_le_lem_158 q⟩⟩
  have h := log_le_lem_156 x y
  have h2 := log_le_lem_1130
  linarith

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
