module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
open NumberField Height Module aux_sym_4157

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_lt_lem_8 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma finrank_eq_lem_62 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma aux_sym_6339 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_lt_lem_8.le

private lemma aux_sym_2091 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma aux_sym_7452 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma aux_le_lem_992 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_lt_lem_8 (F := F)
  have h := logHeight₁_add_le x y
  rw [finrank_eq_lem_62] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma log_le_lem_612 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma aux_sym_1665 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma aux_lem_21960 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, aux_sym_2091, le_refl]
  | succ n ih =>
    push_cast
    have h := aux_le_lem_992 (n : F) 1
    rw [aux_sym_7452] at h
    linarith

private lemma log_lem_44 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact aux_lem_21960 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, aux_sym_1665]
    exact aux_lem_21960 _

private lemma aux_lem_3285 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := aux_sym_8418 (r.num : F) (r.den : F)⁻¹
  rw [aux_lem_7544] at h1
  have h2 := log_lem_44 (F := F) r.num
  have h3 := aux_lem_21960 (F := F) r.den
  linarith

end Height

theorem aux_sym_9712 : aux_decl_646 := by
  refine ⟨fun F _ _ => ⟨aux_sym_2091, aux_sym_7452, fun x y => ⟨aux_sym_6339 x, ?_, aux_sym_8418 x y, aux_sym_1665 x, aux_lem_7544 x⟩⟩,
    fun q => ⟨(q.num.natAbs + q.den) * Real.log 2, fun F _ _ => aux_lem_3285 q⟩⟩
  have h := aux_le_lem_992 x y
  have h2 := log_le_lem_612
  linarith

end aux_sym_5167.V.aux_sym_6479.AuxNs370
