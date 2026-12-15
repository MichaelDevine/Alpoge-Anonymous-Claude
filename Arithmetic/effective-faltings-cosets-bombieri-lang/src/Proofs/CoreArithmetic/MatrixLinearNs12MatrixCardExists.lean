module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
public import Proofs.MatrixLinear.MatrixLinearNs22DetLeMatrix

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Matrix Module Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearNs22

private theorem matrix_card_exists_lem_4 (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]
    [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F)
    (hvol : 0 < combinatorics_graph_le_lem_16 w A) :
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ matrixLinearDef_886 w ((Fintype.card κ : ℝ) + 1)) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ combinatorics_graph_le_lem_16 w A * (w P.det * w R.det) := by
  classical
  let h_matrix_hyp_72 : Matrix ι κ F := Matrix.of fun α a => A α (.inl a)
  let h_matrix_hyp_62 : Matrix ι μ F := Matrix.of fun α b => A α (.inr b)
  have hX : Matrix.of A = fromCols h_matrix_hyp_72 h_matrix_hyp_62 := by ext α (a | b) <;> rfl
  obtain ⟨g, hg⟩ := det_ne_zero_of_matrix_lem_14 w (Matrix.of A) hvol
  have hA : ∀ x, Matrix.of A *ᵥ x = 0 → x = 0 := fun x hx =>
    eq_zero_of_mulVec_eq_zero hg (by ext i; exact congrFun hx (g i))
  have hκ : ∀ y, h_matrix_hyp_72 *ᵥ y = 0 → y = 0 := fun y hy => by
    have h0 := hA (Sum.elim y 0) (by rw [hX, fromCols_mulVec_sumElim, hy, mulVec_zero, add_zero])
    funext a
    exact congrFun h0 (.inl a)
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 h_matrix_hyp_72 hκ
  have : Nonempty (κ → ι) := ⟨linear_recurrence_eq_lem_96⟩
  obtain ⟨f1, hf1⟩ := Finite.exists_max fun f : κ → ι => w (h_matrix_hyp_72.submatrix f id).det
  have hM1 : (h_matrix_hyp_72.submatrix f1 id).det ≠ 0 := w.pos_iff.mp ((w.pos core_arithmetic_eq_zero_lem_46).trans_le (hf1 linear_recurrence_eq_lem_96))
  set P := (h_matrix_hyp_72.submatrix f1 id)⁻¹ with h_step_hyp_50862
  have hP : ∀ α a, w ((h_matrix_hyp_72 * P) α a) ≤ 1 := matrix_linear_le_of_matrix_det_lem_40 w h_matrix_hyp_72 f1 hf1 hM1
  have hI1 : (h_matrix_hyp_72 * P).submatrix f1 id = 1 := by
    rw [matrix_linear_eq_of_matrix_lem_180, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM1)]
  set C := h_matrix_hyp_62.submatrix f1 id with h_step_hyp_33144
  set B := h_matrix_hyp_62 - h_matrix_hyp_72 * P * C with h_step_hyp_21066
  have hB : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have h0 := hA (Sum.elim (-((P * C) *ᵥ x)) x) (by
      rw [hX, fromCols_mulVec_sumElim, mulVec_neg, mulVec_mulVec, neg_add_eq_sub, ← Matrix.mul_assoc,
        ← sub_mulVec]
      exact hx)
    funext b
    exact congrFun h0 (.inr b)
  have hB1 : B.submatrix f1 id = 0 := by
    have hsplit : B.submatrix f1 id = C - (h_matrix_hyp_72 * P).submatrix f1 id * C := by
      ext i j
      rfl
    rw [hsplit, hI1, Matrix.one_mul, sub_self]
  obtain ⟨h_log_le_hyp_206, hf2'⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 B hB
  have : Nonempty (μ → ι) := ⟨h_log_le_hyp_206⟩
  obtain ⟨f2, hf2⟩ := Finite.exists_max fun f : μ → ι => w (B.submatrix f id).det
  have hM2 : (B.submatrix f2 id).det ≠ 0 := w.pos_iff.mp ((w.pos hf2').trans_le (hf2 h_log_le_hyp_206))
  set R := (B.submatrix f2 id)⁻¹ with h_eq_hyp_7114
  have hR : ∀ α b, w ((B * R) α b) ≤ 1 := matrix_linear_le_of_matrix_det_lem_40 w B f2 hf2 hM2
  have hI2 : (B * R).submatrix f2 id = 1 := by
    rw [matrix_linear_eq_of_matrix_lem_180, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM2)]
  have val_fld_588 : (B * R).submatrix f1 id = 0 := by rw [matrix_linear_eq_of_matrix_lem_180, hB1, Matrix.zero_mul]
  have hU : Matrix.of A * fromBlocks P (-(P * C * R)) 0 R = fromCols (h_matrix_hyp_72 * P) (B * R) := by
    rw [hX, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, h_step_hyp_21066, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc (h_matrix_hyp_72 * P) C R, Matrix.mul_assoc h_matrix_hyp_72 P (C * R), Matrix.mul_assoc P C R]
    abel_nf
  let c : Matrix μ ι F := matrixDef_776 F f2 - (h_matrix_hyp_72 * P).submatrix f2 id * matrixDef_776 F f1
  refine ⟨P, -(P * C * R), R, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro α a
    rw [hU]
    rcases a with a | b
    · exact hP α a
    · exact hR α b
  · intro b α
    have prop_fld_1984 : ∀ (ν : Type) (f : ν → ι) i, w (matrixDef_776 F f i α) ≤ 1 := fun ν f i => by
      simp only [matrixDef_776, Matrix.of_apply]
      split_ifs <;> simp
    have ht : ∀ a, w ((h_matrix_hyp_72 * P) (f2 b) a * matrixDef_776 F f1 a α) ≤ 1 := fun a => by
      rw [map_mul]
      exact (mul_le_mul (hP _ _) (prop_fld_1984 _ _ _) (w.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hc : c b α = matrixDef_776 F f2 b α - ∑ a, (h_matrix_hyp_72 * P) (f2 b) a * matrixDef_776 F f1 a α := by
      simp only [c, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hc, sub_eq_add_neg]
    unfold matrixLinearDef_886
    split_ifs with hna
    · refine (hna _ _).trans (max_le (prop_fld_1984 _ _ _) ?_)
      rw [w.map_neg]
      rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (hna.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun a _ => ht a)
    · refine (w.add_le _ _).trans ?_
      rw [w.map_neg]
      have hs : w (∑ a, (h_matrix_hyp_72 * P) (f2 b) a * matrixDef_776 F f1 a α) ≤ Fintype.card κ :=
        (w.sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ht a).trans (by simp))
      linarith [prop_fld_1984 _ f2 b]
  · rw [hU, Matrix.sub_mul, Matrix.mul_assoc, matrix_linear_eq_of_matrix_lem_768, matrix_linear_eq_of_matrix_lem_768, matrix_linear_eq_of_matrix_lem_1046,
      matrix_linear_eq_of_matrix_lem_1046, hI1, val_fld_588, hI2, mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext b (a | a) <;> simp
  · have core_arithmetic_eq_lem_15176 := det_le_of_matrix_lem_12 w h_matrix_hyp_72 f1
    have hpos := w.pos hM1
    rw [h_step_hyp_50862, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, ← div_eq_mul_inv, one_le_div hpos]
    exact core_arithmetic_eq_lem_15176
  · have h_step_hyp_9594 : (Matrix.of A).submatrix (Sum.elim f1 f2) id * fromBlocks P (-(P * C * R)) 0 R =
        fromBlocks 1 0 ((h_matrix_hyp_72 * P).submatrix f2 id) 1 := by
      rw [← matrix_linear_eq_of_matrix_lem_180, hU, ← hI1, ← val_fld_588, ← hI2]
      ext (i | i) (j | j) <;> rfl
    have diff_det_eq_of_matrix_lem_6 := congrArg (fun M => w M.det) h_step_hyp_9594
    simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, map_mul, map_one]
      at diff_det_eq_of_matrix_lem_6
    have core_arithmetic_eq_lem_15176 : w ((Matrix.of A).submatrix (Sum.elim f1 f2) id).det ≤ combinatorics_graph_le_lem_16 w A :=
      det_le_of_matrix_lem_12 w (Matrix.of A) _
    rw [← diff_det_eq_of_matrix_lem_6]
    exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (mul_nonneg (w.nonneg _) (w.nonneg _))

private theorem core_arithmetic_le_lem_1970 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {N N' : ℝ} (h : N ≤ N') :
    matrixLinearDef_886 w N ≤ matrixLinearDef_886 w N' := by
  unfold matrixLinearDef_886
  split_ifs
  · exact le_rfl
  · exact h

private theorem core_arithmetic_le_lem_1212 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : b + 1 ≤ G' b := by
  have hG : ∀ x, x + 2 ≤ G x := fun x => (Nat.le_self_pow (by omega) (x + 2)).trans (hL.1.2 x)
  have core_arithmetic_le_of_exp_norm_lem : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hG (G^[n] b)
      omega
  have h_step_hyp_53004 : G^[99] b = G (G^[98] b) := Function.iterate_succ_apply' G 98 b
  have := hG (G^[98] b)
  have := core_arithmetic_le_of_exp_norm_lem 98
  have := hL.2 b
  omega

theorem core_arithmetic_eq_lem_1474 : IsMatrixLinearEqPred1090 := by
  intro G G' hL ι κ μ _ _ _ _ _ F _ w A hvol
  obtain ⟨P, Q, R, c, h1, h2, h3, h4, h5⟩ := matrix_card_exists_lem_4 ι κ μ F w A hvol
  refine ⟨P, Q, R, c, h1, fun b α => (h2 b α).trans (core_arithmetic_le_lem_1970 w ?_), h3, h4, h5⟩
  have := core_arithmetic_le_lem_1212 hL (Fintype.card ι + Fintype.card κ + Fintype.card μ)
  have hk : Fintype.card κ + 1 ≤ G' (Fintype.card ι + Fintype.card κ + Fintype.card μ) := by omega
  exact_mod_cast hk

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
