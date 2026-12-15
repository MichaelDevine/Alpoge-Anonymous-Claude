import Proofs.WittSubspace.FLogNorm

noncomputable section
namespace Arithmetic2.F
open NumberField Module

section
variable {F : Type} [Field F] [NumberField F]

private theorem witt_subspace_eq_zero_lem_162 : AbcStatement.ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

private theorem witt_subspace_eq_zero_lem_126 : AbcStatement.ht (1 : F) = 0 := by
  simp [AbcStatement.ht]

private theorem log_height_ne_zero_lem : AbcStatement.ht (-1 : F) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private theorem witt_subspace_ne_zero_lem_10 (X : F) (h : 5 ≤ AbcStatement.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [witt_subspace_eq_zero_lem_162] at h; norm_num at h
  · rw [witt_subspace_eq_zero_lem_126] at h; norm_num at h
  · rw [log_height_ne_zero_lem] at h; norm_num at h

private theorem witt_subspace_eq_lem_1196 (φ : F →+* ℂ) (X : F) : φ (IsSuppAbsLePred X) = wittSubspaceDef_320 (φ X) := by
  simp only [IsSuppAbsLePred, wittSubspaceDef_320, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]

private theorem inf_place_finrank_card_le_lem_8 (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (IsSuppAbsLePred^[k] X) = wittSubspaceDef_320^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', witt_subspace_eq_lem_1196, ih]

private theorem inf_place_finrank_card_le_lem_10 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h

private theorem inf_place_finrank_norm_le_lem (x : F) (hC : IsNormLePred24) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖wittSubspaceDef_320^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  choose g hg using fun i : Fin (finrank ℚ F + 1) => coeff_ne_zero_of_val_lem (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have core_arithmetic_eq_lem_15176 : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne core_arithmetic_eq_lem_15176 with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := inf_place_finrank_card_le_lem_10 (F := F)
  omega

end

private theorem exp_le_lem_166 (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have matrix_linear_eq_lem_9940 : (16 : ℝ) ≤ Real.exp 3 := by
    have h_eq_hyp_3496 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr

section
variable {F : Type} [Field F] [NumberField F]

private theorem witt_subspace_le_lem_1006 (hH : WittSubspaceStruct222) (hN : WittSubspaceStruct242) (x : F) (hx : 5 ≤ AbcStatement.ht x) (k : ℕ) :
    5 ≤ AbcStatement.ht (IsSuppAbsLePred^[k] x) ∧ AbcStatement.ht x ≤ AbcStatement.ht (IsSuppAbsLePred^[k] x) ∧
    AbcStatement.ht (IsSuppAbsLePred^[k] x) + 5 ≤ 2 ^ k * (AbcStatement.ht x + 5) ∧
    AbcStatement.ht x - AbcStatement.logarithmicRadical x - 7 * k ≤ AbcStatement.ht (IsSuppAbsLePred^[k] x) - AbcStatement.logarithmicRadical (IsSuppAbsLePred^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, mvpoly_poly_ideal_exists_lem_42, h_step_hyp_50860⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := witt_subspace_ne_zero_lem_10 _ h5
    have h_lt_hyp_1960 := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [h_lt_hyp_1960.1], by linarith [h_lt_hyp_1960.1], ?_, by linarith [h_lt_hyp_1960.1, hN']⟩
    rw [pow_succ]
    linarith [h_lt_hyp_1960.2]

end

theorem witt_subspace_eq_lem_808 : IsWittSubspaceEqPred1540 := by
  unfold IsWittSubspaceEqPred1540 Bounded2
  intro hH hN hC F _ _ x δ prop_fld_1244 hδ1 h_integral_hyp_2 hx
  obtain ⟨k, hk, hw⟩ := inf_place_finrank_norm_le_lem x hC
  obtain ⟨h5, hle, mvpoly_poly_ideal_exists_lem_42, h_step_hyp_50860⟩ := witt_subspace_le_lem_1006 hH hN x hx k
  obtain ⟨h0, h1, -⟩ := witt_subspace_ne_zero_lem_10 _ h5
  refine ⟨IsSuppAbsLePred^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (IsSuppAbsLePred^[k] x), inf_place_finrank_card_le_lem_8]
    exact (hw w).trans (exp_le_lem_166 _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ AbcStatement.ht x + 5 := by linarith
    have h_le_hyp_2840 : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : AbcStatement.ht (IsSuppAbsLePred^[k] x) ≤ 2 ^ finrank ℚ F * (AbcStatement.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_2840 hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht (IsSuppAbsLePred^[k] x) ≤ δ * (AbcStatement.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht (IsSuppAbsLePred^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (AbcStatement.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (AbcStatement.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * AbcStatement.ht x := mul_nonneg prop_fld_1244 (by linarith)
    nlinarith

end Arithmetic2.F
