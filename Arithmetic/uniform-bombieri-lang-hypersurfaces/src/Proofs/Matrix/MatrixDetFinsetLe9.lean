module
public import Proofs.Derivation.DerivationMatrixDet3
public import Proofs.Matrix.MatrixDetFinrankLe6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open Matrix Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.aux_sym_66.MatrixDetNs

private theorem matrix_det_le_lem_26 (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]
    [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F)
    (hvol : 0 < aux_sym_219 w A) :
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ aux_decl_754 w ((Fintype.card κ : ℝ) + 1)) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ aux_sym_219 w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ aux_sym_219 w A * (w P.det * w R.det) := by
  classical
  let h_step_52308 : Matrix ι κ F := Matrix.of fun α a => A α (.inl a)
  let h_step_44804 : Matrix ι μ F := Matrix.of fun α b => A α (.inr b)
  have hX : Matrix.of A = fromCols h_step_52308 h_step_44804 := by ext α (a | b) <;> rfl
  obtain ⟨g, hg⟩ := det_ne_zero_of_matrix_lem_10 w (Matrix.of A) hvol
  have hA : ∀ x, Matrix.of A *ᵥ x = 0 → x = 0 := fun x hx =>
    eq_zero_of_mulVec_eq_zero hg (by ext i; exact congrFun hx (g i))
  have hκ : ∀ y, h_step_52308 *ᵥ y = 0 → y = 0 := fun y hy => by
    have h0 := hA (Sum.elim y 0) (by rw [hX, fromCols_mulVec_sumElim, hy, mulVec_zero, add_zero])
    funext a
    exact congrFun h0 (.inl a)
  obtain ⟨aux_sym_1305, aux_sym_706⟩ := det_ne_zero_of_matrix_lem_3 h_step_52308 hκ
  have : Nonempty (κ → ι) := ⟨aux_sym_1305⟩
  obtain ⟨f1, hf1⟩ := Finite.exists_max fun f : κ → ι => w (h_step_52308.submatrix f id).det
  have hM1 : (h_step_52308.submatrix f1 id).det ≠ 0 := w.pos_iff.mp ((w.pos aux_sym_706).trans_le (hf1 aux_sym_1305))
  set P := (h_step_52308.submatrix f1 id)⁻¹ with h_step_45036
  have hP : ∀ α a, w ((h_step_52308 * P) α a) ≤ 1 := le_of_matrix_det_lem_30 w h_step_52308 f1 hf1 hM1
  have hI1 : (h_step_52308 * P).submatrix f1 id = 1 := by
    rw [eq_of_matrix_lem_129, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM1)]
  set C := h_step_44804.submatrix f1 id with h_step_29206
  set B := h_step_44804 - h_step_52308 * P * C with h_step_18648
  have hB : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have h0 := hA (Sum.elim (-((P * C) *ᵥ x)) x) (by
      rw [hX, fromCols_mulVec_sumElim, mulVec_neg, mulVec_mulVec, neg_add_eq_sub, ← Matrix.mul_assoc,
        ← sub_mulVec]
      exact hx)
    funext b
    exact congrFun h0 (.inr b)
  have hB1 : B.submatrix f1 id = 0 := by
    have hsplit : B.submatrix f1 id = C - (h_step_52308 * P).submatrix f1 id * C := by
      ext i j
      rfl
    rw [hsplit, hI1, Matrix.one_mul, sub_self]
  obtain ⟨h_step_10618, hf2'⟩ := det_ne_zero_of_matrix_lem_3 B hB
  have : Nonempty (μ → ι) := ⟨h_step_10618⟩
  obtain ⟨f2, hf2⟩ := Finite.exists_max fun f : μ → ι => w (B.submatrix f id).det
  have hM2 : (B.submatrix f2 id).det ≠ 0 := w.pos_iff.mp ((w.pos hf2').trans_le (hf2 h_step_10618))
  set R := (B.submatrix f2 id)⁻¹ with h_step_40938
  have hR : ∀ α b, w ((B * R) α b) ≤ 1 := le_of_matrix_det_lem_30 w B f2 hf2 hM2
  have hI2 : (B * R).submatrix f2 id = 1 := by
    rw [eq_of_matrix_lem_129, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM2)]
  have aux_sym_1266 : (B * R).submatrix f1 id = 0 := by rw [eq_of_matrix_lem_129, hB1, Matrix.zero_mul]
  have hU : Matrix.of A * fromBlocks P (-(P * C * R)) 0 R = fromCols (h_step_52308 * P) (B * R) := by
    rw [hX, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, h_step_18648, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc (h_step_52308 * P) C R, Matrix.mul_assoc h_step_52308 P (C * R), Matrix.mul_assoc P C R]
    abel_nf
  let c : Matrix μ ι F := matrixDef_293 F f2 - (h_step_52308 * P).submatrix f2 id * matrixDef_293 F f1
  refine ⟨P, -(P * C * R), R, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro α a
    rw [hU]
    rcases a with a | b
    · exact hP α a
    · exact hR α b
  · intro b α
    have aux_sym_9291 : ∀ (ν : Type) (f : ν → ι) i, w (matrixDef_293 F f i α) ≤ 1 := fun ν f i => by
      simp only [matrixDef_293, Matrix.of_apply]
      split_ifs <;> simp
    have ht : ∀ a, w ((h_step_52308 * P) (f2 b) a * matrixDef_293 F f1 a α) ≤ 1 := fun a => by
      rw [map_mul]
      exact (mul_le_mul (hP _ _) (aux_sym_9291 _ _ _) (w.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hc : c b α = matrixDef_293 F f2 b α - ∑ a, (h_step_52308 * P) (f2 b) a * matrixDef_293 F f1 a α := by
      simp only [c, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hc, sub_eq_add_neg]
    unfold aux_decl_754
    split_ifs with hna
    · refine (hna _ _).trans (max_le (aux_sym_9291 _ _ _) ?_)
      rw [w.map_neg]
      rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (hna.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun a _ => ht a)
    · refine (w.add_le _ _).trans ?_
      rw [w.map_neg]
      have hs : w (∑ a, (h_step_52308 * P) (f2 b) a * matrixDef_293 F f1 a α) ≤ Fintype.card κ :=
        (w.sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ht a).trans (by simp))
      linarith [aux_sym_9291 _ f2 b]
  · rw [hU, Matrix.sub_mul, Matrix.mul_assoc, eq_of_matrix_lem_497, eq_of_matrix_lem_497, eq_of_matrix_lem_682,
      eq_of_matrix_lem_682, hI1, aux_sym_1266, hI2, mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext b (a | a) <;> simp
  · have aux_sym_6589 := det_le_of_matrix_lem_6 w h_step_52308 f1
    have hpos := w.pos hM1
    rw [h_step_45036, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, ← div_eq_mul_inv, one_le_div hpos]
    exact aux_sym_6589
  · have h_step_8435 : (Matrix.of A).submatrix (Sum.elim f1 f2) id * fromBlocks P (-(P * C * R)) 0 R =
        fromBlocks 1 0 ((h_step_52308 * P).submatrix f2 id) 1 := by
      rw [← eq_of_matrix_lem_129, hU, ← hI1, ← aux_sym_1266, ← hI2]
      ext (i | i) (j | j) <;> rfl
    have aux_sym_6395 := congrArg (fun M => w M.det) h_step_8435
    simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, map_mul, map_one]
      at aux_sym_6395
    have aux_sym_6589 : w ((Matrix.of A).submatrix (Sum.elim f1 f2) id).det ≤ aux_sym_219 w A :=
      det_le_of_matrix_lem_6 w (Matrix.of A) _
    rw [← aux_sym_6395]
    exact mul_le_mul_of_nonneg_right aux_sym_6589 (mul_nonneg (w.nonneg _) (w.nonneg _))

private theorem aux_le_lem_2941 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {N N' : ℝ} (h : N ≤ N') :
    aux_decl_754 w N ≤ aux_decl_754 w N' := by
  unfold aux_decl_754
  split_ifs
  · exact le_rfl
  · exact h

private theorem aux_le_lem_1751 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : b + 1 ≤ G' b := by
  have hG : ∀ x, x + 2 ≤ G x := fun x => (Nat.le_self_pow (by omega) (x + 2)).trans (hL.1.2 x)
  have aux_sym_6565 : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hG (G^[n] b)
      omega
  have h_step_46925 : G^[99] b = G (G^[98] b) := Function.iterate_succ_apply' G 98 b
  have := hG (G^[98] b)
  have := aux_sym_6565 98
  have := hL.2 b
  omega

theorem aux_lem_2073 : auxDef_7874 := by
  intro G G' hL ι κ μ _ _ _ _ _ F _ w A hvol
  obtain ⟨P, Q, R, c, h1, h2, h3, h4, h5⟩ := matrix_det_le_lem_26 ι κ μ F w A hvol
  refine ⟨P, Q, R, c, h1, fun b α => (h2 b α).trans (aux_le_lem_2941 w ?_), h3, h4, h5⟩
  have := aux_le_lem_1751 hL (Fintype.card ι + Fintype.card κ + Fintype.card μ)
  have hk : Fintype.card κ + 1 ≤ G' (Fintype.card ι + Fintype.card κ + Fintype.card μ) := by omega
  exact_mod_cast hk

end aux_sym_5167.V.AuxNs1934.aux_sym_66
