module
public import Proofs.Derivation.DerivationMatrixDet9

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs377

section h_step_46796
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem aux_le_lem_6386 {N : ℝ} (hN : 0 ≤ N) : 0 ≤ aux_decl_754 w N := by
  unfold aux_decl_754; split_ifs <;> linarith

theorem aux_le_lem_2941 {N N' : ℝ} (h : N ≤ N') : aux_decl_754 w N ≤ aux_decl_754 w N' := by
  unfold aux_decl_754; split_ifs <;> linarith

theorem aux_eq_lem_3356 (N N' : ℝ) : aux_decl_754 w N * aux_decl_754 w N' = aux_decl_754 w (N * N') := by
  unfold aux_decl_754; split_ifs <;> simp

theorem aux_eq_lem_4213 (N : ℝ) (n : ℕ) : aux_decl_754 w N ^ n = aux_decl_754 w (N ^ n) := by
  unfold aux_decl_754; split_ifs <;> simp

theorem card_sum_le_of_finset_lem_12 {α : Type} (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ s, w (f x) ≤ M) : w (∑ x ∈ s, f x) ≤ aux_decl_754 w s.card * M := by
  unfold aux_decl_754
  split_ifs with h
  · rw [one_mul]
    exact Finset.sum_induction f (fun y => w y ≤ M) (fun a b ha hb => (h a b).trans (max_le ha hb))
      (by simpa using hM) hf
  · calc w (∑ x ∈ s, f x) ≤ ∑ x ∈ s, w (f x) := AbsoluteValue.sum_le w s f
      _ ≤ ∑ _x ∈ s, M := Finset.sum_le_sum hf
      _ = s.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem det_le_of_matrix_lem {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n F) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ a b, w (B a b) ≤ M) : w B.det ≤ aux_decl_754 w (Fintype.card n).factorial * M ^ Fintype.card n := by
  rw [Matrix.det_apply]
  have := card_sum_le_of_finset_lem_12 w Finset.univ (fun σ : Equiv.Perm n => Equiv.Perm.sign σ • ∏ i, B (σ i) i)
    (pow_nonneg hM (Fintype.card n)) fun σ _ => by
      have hs : w (Equiv.Perm.sign σ • ∏ i, B (σ i) i) = ∏ i, w (B (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
      rw [hs, ← Finset.card_univ (α := n), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
  rwa [Finset.card_univ, Fintype.card_perm] at this

theorem aux_le_lem_9766 {ι κ : Type} [Fintype κ] [DecidableEq κ] (A : ι → κ → F) : 0 ≤ aux_sym_219 w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem det_card_le_of_matrix_lem_6 {ι n : Type} [Fintype n] [DecidableEq n] (A : ι → n → F) (U : Matrix n n F)
    (h : ∀ α a, w ((Matrix.of A * U) α a) ≤ 1) : aux_sym_219 w A * w U.det ≤ aux_decl_754 w (Fintype.card n).factorial := by
  unfold aux_sym_219
  rw [Real.iSup_mul_of_nonneg (w.nonneg _)]
  refine Real.iSup_le (fun f => ?_) (aux_le_lem_6386 w (Nat.cast_nonneg _))
  rw [← map_mul, ← Matrix.det_mul]
  have := det_le_of_matrix_lem w ((Matrix.of fun b a => A (f b) a) * U) zero_le_one fun b a => by
    simpa [Matrix.mul_apply] using h (f b) a
  simpa using this

end h_step_46796

theorem matrix_det_eq_zero_lem_5 (pivot : matrixDetDef_7) (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ]
    [Fintype τ] [DecidableEq κ] [DecidableEq μ] : ∃ N : ℝ, 0 ≤ N ∧ ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ)
      (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ), 0 < aux_sym_219 w A → 0 ≤ C → (∀ b t, w (c b t) ≤ C) →
      (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * aux_sym_219 w (fun α => A α ∘ .inl) ≤
        aux_decl_754 w N * C ^ Fintype.card μ * aux_sym_219 w A := by
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  refine ⟨(Fintype.card κ).factorial * ((Fintype.card μ).factorial * (Fintype.card τ : ℝ) ^ Fintype.card μ),
    by positivity, fun F _ w A c l C hA hC hc h_step_12634 => ?_⟩
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := hN₀ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have aux_sym_7773 : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, h_step_12634]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x = (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have h_step_2030 : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, aux_sym_7773]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have h_step_16971 : ∀ b a, (Θ * R) b a = ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
    intro b a
    have e := congrFun (congrFun h_step_2030 b) (.inr a)
    rw [Matrix.mul_apply] at e
    simp only [hLU, Matrix.of_apply, Matrix.fromCols_apply_inr] at e
    exact e.symm
  have h_step_1308 : ∀ b a, w ((Θ * R) b a) ≤ aux_decl_754 w (Fintype.card τ) * C := by
    intro b a
    rw [h_step_16971]
    have := card_sum_le_of_finset_lem_12 w Finset.univ
      (fun t => c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a)) hC fun t _ => by
        rw [map_mul]; simpa using mul_le_mul (hc b t) (hU (l t) (.inr a)) (w.nonneg _) hC
    rwa [Finset.card_univ] at this
  have h1 : w Θ.det * w R.det ≤
      aux_decl_754 w (Fintype.card μ).factorial * (aux_decl_754 w (Fintype.card τ) * C) ^ Fintype.card μ := by
    rw [← map_mul, ← Matrix.det_mul]
    exact det_le_of_matrix_lem w _ (mul_nonneg (aux_le_lem_6386 w (Nat.cast_nonneg _)) hC) h_step_1308
  have h2 : aux_sym_219 w (fun α => A α ∘ .inl) * w P.det ≤ aux_decl_754 w (Fintype.card κ).factorial :=
    det_card_le_of_matrix_lem_6 w _ P fun α a => by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := aux_le_lem_9766 w A
  have hV1 := aux_le_lem_9766 w (fun α => A α ∘ .inl)
  have hS1 : 0 ≤ aux_decl_754 w (Fintype.card μ).factorial * (aux_decl_754 w (Fintype.card τ) * C) ^ Fintype.card μ :=
    mul_nonneg (aux_le_lem_6386 w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (aux_le_lem_6386 w (Nat.cast_nonneg _)) hC) _)
  have hconst : aux_decl_754 w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ =
      aux_decl_754 w (Fintype.card μ).factorial * (aux_decl_754 w (Fintype.card τ) * C) ^ Fintype.card μ *
        aux_decl_754 w (Fintype.card κ).factorial := by
    rw [← aux_eq_lem_3356, ← aux_eq_lem_3356, ← aux_eq_lem_4213, mul_pow]; ring
  rw [hconst]
  calc w Θ.det * aux_sym_219 w (fun α => A α ∘ .inl)
      ≤ w Θ.det * aux_sym_219 w (fun α => A α ∘ .inl) * (aux_sym_219 w A * (w P.det * w R.det)) :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) hV1) hPR
    _ = (w Θ.det * w R.det) * (aux_sym_219 w (fun α => A α ∘ .inl) * w P.det) * aux_sym_219 w A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (mul_nonneg hV1 (w.nonneg _)) hS1) hV

theorem aux_decl_690 (pivot : matrixDetDef_7) : matrixDetSumDef_2 := by
  intro ι κ μ τ _ _ _ _ _ _
  obtain ⟨N, -, hN⟩ := matrix_det_eq_zero_lem_5 pivot ι κ μ τ
  refine ⟨N, fun F _ w A c l hA hc h_step_12634 => ?_⟩
  simpa using hN F w A c l 1 hA zero_le_one hc h_step_12634

theorem aux_lem_20560 (pivot : matrixDetDef_7) : matrixDetSumDef_5 := by
  intro ι κ μ τ _ _ _ _ _ _
  classical
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  refine ⟨(Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial * (Fintype.card τ : ℝ) ^ Fintype.card μ),
    fun F _ w A c l r hA hc h_step_3470 => ?_⟩
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := hN₀ F w A hA
  set G : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hG
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  set L' : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (r t) x with hL'
  set U : Matrix (κ ⊕ μ) (κ ⊕ μ) F := Matrix.fromBlocks P Q 0 R with h_step_6651
  have hentry : ∀ (X Y : Matrix τ (κ ⊕ μ) F) x y,
      (X.transpose * Matrix.diagonal c * Y) x y = ∑ t, c t * X t x * Y t y := by
    intro X Y x y
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 G := by
    ext (a | a) (b | b) <;> simp [hentry, h_step_3470, hG, hL, hL']
  have hG' : (L * U).transpose * Matrix.diagonal c * (L' * U) = Matrix.fromBlocks 0 0 0 (R.transpose * G * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, h_step_6651, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have h_step_48960 : ∀ a b, (R.transpose * G * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hG' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have h_step_1308 : ∀ a b, w ((R.transpose * G * R) a b) ≤ aux_decl_754 w (Fintype.card τ) * 1 := by
    intro a b
    rw [h_step_48960]
    have := card_sum_le_of_finset_lem_12 w Finset.univ
      (fun t => c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b)) zero_le_one
      fun t _ => by
        rw [map_mul, map_mul]
        simpa using mul_le_mul (mul_le_mul (hc t) (hU (l t) (.inr a)) (w.nonneg _) zero_le_one)
          (hU (r t) (.inr b)) (w.nonneg _) (by norm_num)
    rwa [Finset.card_univ] at this
  have hS1 : 0 ≤ aux_decl_754 w (Fintype.card μ).factorial * (aux_decl_754 w (Fintype.card τ) * 1) ^ Fintype.card μ :=
    mul_nonneg (aux_le_lem_6386 w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (aux_le_lem_6386 w (Nat.cast_nonneg _)) zero_le_one) _)
  have h1 : w G.det * w R.det ^ 2 ≤
      aux_decl_754 w (Fintype.card μ).factorial * (aux_decl_754 w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := det_le_of_matrix_lem w _ (mul_nonneg (aux_le_lem_6386 w (Nat.cast_nonneg _)) zero_le_one) h_step_1308
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w G.det * w R.det ^ 2 = w R.det * w G.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : aux_sym_219 w (fun α => A α ∘ .inl) * w P.det ≤ aux_decl_754 w (Fintype.card κ).factorial :=
    det_card_le_of_matrix_lem_6 w _ P fun α a => by
      simpa [h_step_6651, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := aux_le_lem_9766 w A
  have hV1 := aux_le_lem_9766 w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ aux_sym_219 w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : aux_decl_754 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      aux_decl_754 w (Fintype.card μ).factorial * (aux_decl_754 w (Fintype.card τ) * 1) ^ Fintype.card μ *
        aux_decl_754 w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← aux_eq_lem_3356, ← aux_eq_lem_3356, ← aux_eq_lem_4213, ← aux_eq_lem_4213]; ring
  rw [hconst]
  calc w G.det * aux_sym_219 w (fun α => A α ∘ .inl) ^ 2
      ≤ w G.det * aux_sym_219 w (fun α => A α ∘ .inl) ^ 2 * (aux_sym_219 w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w G.det * w R.det ^ 2) * (aux_sym_219 w (fun α => A α ∘ .inl) * w P.det) ^ 2 * aux_sym_219 w A ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

theorem aux_lem_8903 (pivot : matrixDetDef_7) : sumDef_106 := by
  intro ι ι' κ κ' μ _ _ _ _ _ _ _ _
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  obtain ⟨N₁, -, h_step_39156⟩ := matrix_det_eq_zero_lem_5 pivot ι' κ' μ ι
  refine ⟨N₁ * max N₀ 0 ^ Fintype.card μ * (Fintype.card (κ ⊕ μ)).factorial,
    fun F _ w A A' j m hA hA' hl hr => ?_⟩
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := hN₀ F w A hA
  set h_step_39002 : Matrix μ κ F := Matrix.of fun b a => ∑ α, c b α * A α (.inl a) with h_step_53904
  set h_step_30376 : Matrix μ μ F := Matrix.of fun b a => ∑ α, c b α * A α (.inr a) with hTμ
  have hT : c * Matrix.of A = Matrix.fromCols h_step_39002 h_step_30376 := by
    ext b (a | a) <;> simp [h_step_53904, hTμ, Matrix.mul_apply]
  have hTU : Matrix.fromCols h_step_39002 h_step_30376 * Matrix.fromBlocks P Q 0 R = Matrix.fromCols 0 1 := by
    rw [← hT, Matrix.mul_assoc, hcU]
  have h_step_13802 : h_step_39002 * P = 0 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inl a)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have h_step_18576 : P.det ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hP
    linarith
  have aux_sym_4786 : h_step_39002 = 0 :=
    calc h_step_39002 = h_step_39002 * P * P⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h_step_18576), Matrix.mul_one]
      _ = 0 := by rw [h_step_13802, Matrix.zero_mul]
  have hTR : h_step_30376 * R = 1 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inr a)
    rw [aux_sym_4786] at e
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have aux_sym_6395 : w h_step_30376.det * w R.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, hTR, Matrix.det_one, map_one]
  have h_step_12634 : ∀ b a', ∑ α, c b α * A' (j α) (.inl a') = 0 := by
    intro b a'
    simp only [hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ∑ α, c b α * A α (.inl a) = 0 := by
      have := congrFun (congrFun aux_sym_4786 b) a
      simpa [h_step_53904] using this
    calc ∑ α, c b α * (A α (.inl a) * m a a') = (∑ α, c b α * A α (.inl a)) * m a a' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
  have hC : 0 ≤ aux_decl_754 w (max N₀ 0) := aux_le_lem_6386 w (le_max_right _ _)
  have hc' : ∀ b α, w (c b α) ≤ aux_decl_754 w (max N₀ 0) := fun b α => (hc b α).trans (aux_le_lem_2941 w (le_max_left _ _))
  have hf := h_step_39156 F w A' c j (aux_decl_754 w (max N₀ 0)) hA' hC hc' h_step_12634
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = h_step_30376 := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := det_card_le_of_matrix_lem_6 w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := aux_le_lem_9766 w A
  have hV1 := aux_le_lem_9766 w (fun α => A α ∘ .inl)
  have hV1' := aux_le_lem_9766 w (fun α => A' α ∘ .inl)
  have aux_sym_6639 : 0 ≤ aux_decl_754 w (Fintype.card (κ ⊕ μ)).factorial := aux_le_lem_6386 w (Nat.cast_nonneg _)
  have h_step_41774 : aux_sym_219 w A * w R.det ≤ aux_decl_754 w (Fintype.card (κ ⊕ μ)).factorial * aux_sym_219 w (fun α => A α ∘ .inl) :=
    calc aux_sym_219 w A * w R.det ≤ aux_sym_219 w A * w R.det * (aux_sym_219 w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = aux_sym_219 w A * (w P.det * w R.det) * aux_sym_219 w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  calc aux_sym_219 w A * aux_sym_219 w (fun α => A' α ∘ .inl)
      = aux_sym_219 w A * aux_sym_219 w (fun α => A' α ∘ .inl) * (w h_step_30376.det * w R.det) := by rw [aux_sym_6395, mul_one]
    _ = (aux_sym_219 w A * w R.det) * (w h_step_30376.det * aux_sym_219 w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (aux_decl_754 w (Fintype.card (κ ⊕ μ)).factorial * aux_sym_219 w (fun α => A α ∘ .inl)) *
          (aux_decl_754 w N₁ * aux_decl_754 w (max N₀ 0) ^ Fintype.card μ * aux_sym_219 w A') :=
        mul_le_mul h_step_41774 hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg aux_sym_6639 hV1)
    _ = _ := by rw [← aux_eq_lem_3356, ← aux_eq_lem_3356, ← aux_eq_lem_4213]; ring

end aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs377

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66

theorem aux_sym_9178 : AuxNs3951 := fun pivot =>
  ⟨AuxNs377.aux_decl_690 pivot, AuxNs377.aux_lem_20560 pivot, AuxNs377.aux_lem_8903 pivot⟩

end aux_sym_5167.V.aux_sym_6479.aux_sym_66
