import Proofs.NumberField.NumberFieldPlaceFinrank22

noncomputable section
namespace aux_sym_5167.F
open NumberField Module

section
variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_zero_lem_1257 : aux_sym_4157.ht (0 : F) = 0 := by
  simp [aux_sym_4157.ht]

private theorem aux_eq_zero_lem_996 : aux_sym_4157.ht (1 : F) = 0 := by
  simp [aux_sym_4157.ht]

private theorem aux_eq_zero_lem_485 : aux_sym_4157.ht (-1 : F) = 0 := by
  simp [aux_sym_4157.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private theorem aux_ne_zero_lem_55 (X : F) (h : 5 ≤ aux_sym_4157.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [aux_eq_zero_lem_1257] at h; norm_num at h
  · rw [aux_eq_zero_lem_996] at h; norm_num at h
  · rw [aux_eq_zero_lem_485] at h; norm_num at h

private theorem eq_of_ring_hom_complex_lem_37 (φ : F →+* ℂ) (X : F) : φ (aux_sym_18 X) = auxDef_3873 (φ X) := by
  simp only [aux_sym_18, auxDef_3873, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]

private theorem eq_of_ring_hom_complex_lem_97 (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (aux_sym_18^[k] X) = auxDef_3873^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eq_of_ring_hom_complex_lem_37, ih]

private theorem card_le_lem_412 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h

private theorem place_finrank_le_lem_17 (x : F) (hC : complexNormDef_17) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖auxDef_3873^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  choose g hg using fun i : Fin (finrank ℚ F + 1) => aux_sym_8036 (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have aux_sym_6589 : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne aux_sym_6589 with h | h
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
  have h2 := card_le_lem_412 (F := F)
  omega

end

private theorem exp_le_lem_84 (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have aux_sym_7858 : (16 : ℝ) ≤ Real.exp 3 := by
    have h_step_19903 : (2.7 : ℝ) ≤ Real.exp 1 := by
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

private theorem aux_le_lem_7937 (hH : numberFieldDef_148) (hN : numberFieldDef_157) (x : F) (hx : 5 ≤ aux_sym_4157.ht x) (k : ℕ) :
    5 ≤ aux_sym_4157.ht (aux_sym_18^[k] x) ∧ aux_sym_4157.ht x ≤ aux_sym_4157.ht (aux_sym_18^[k] x) ∧
    aux_sym_4157.ht (aux_sym_18^[k] x) + 5 ≤ 2 ^ k * (aux_sym_4157.ht x + 5) ∧
    aux_sym_4157.ht x - aux_sym_4157.finrankIdealLogDef_6 x - 7 * k ≤ aux_sym_4157.ht (aux_sym_18^[k] x) - aux_sym_4157.finrankIdealLogDef_6 (aux_sym_18^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, aux_sym_10764, h_step_45035⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := aux_ne_zero_lem_55 _ h5
    have h_step_47210 := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [h_step_47210.1], by linarith [h_step_47210.1], ?_, by linarith [h_step_47210.1, hN']⟩
    rw [pow_succ]
    linarith [h_step_47210.2]

end

theorem aux_lem_7663 : auxDef_13717 := by
  unfold auxDef_13717 aux_sym_388
  intro hH hN hC F _ _ x δ aux_sym_6035 hδ1 h_step_3470 hx
  obtain ⟨k, hk, hw⟩ := place_finrank_le_lem_17 x hC
  obtain ⟨h5, hle, aux_sym_10764, h_step_45035⟩ := aux_le_lem_7937 hH hN x hx k
  obtain ⟨h0, h1, -⟩ := aux_ne_zero_lem_55 _ h5
  refine ⟨aux_sym_18^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (aux_sym_18^[k] x), eq_of_ring_hom_complex_lem_97]
    exact (hw w).trans (exp_le_lem_84 _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ aux_sym_4157.ht x + 5 := by linarith
    have h_step_10441 : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : aux_sym_4157.ht (aux_sym_18^[k] x) ≤ 2 ^ finrank ℚ F * (aux_sym_4157.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right h_step_10441 hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * aux_sym_4157.ht (aux_sym_18^[k] x) ≤ δ * (aux_sym_4157.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * aux_sym_4157.ht (aux_sym_18^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (aux_sym_4157.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (aux_sym_4157.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * aux_sym_4157.ht x := mul_nonneg aux_sym_6035 (by linarith)
    nlinarith

end aux_sym_5167.F
