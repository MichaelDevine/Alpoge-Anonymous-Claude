import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetRingHomEq4
set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.R
open Matrix aux_sym_9078
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

theorem trace_card_le_of_matrix_lem {e : Matrix κ κ ℝ} (h : e * e = e) : ∃ k : ℕ, k ≤ Fintype.card κ ∧ e.trace = k := by
  have : LinearMap.IsProj (LinearMap.range (toLin' e)) (toLin' e) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨y, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  exact ⟨_, (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ), by
    rw [← this.trace, trace_toLin'_eq]⟩
theorem aux_lem_6436 {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosDef) {S : Set (Fin n → ℝ)} {R : ℝ} (h1 : ∀ z ∈ S, z ⬝ᵥ Q *ᵥ z = R)
    (h2 : ∀ z ∈ S, ∀ w ∈ S, (z - w) ⬝ᵥ Q *ᵥ (z - w) < 4 → z = w) : S.Finite := by
  obtain ⟨c, hc, H⟩ := AuxNs6879.sum_le_of_matrix_lem_34 h
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (|R / c| + 1)).elim_nhds_subcover
    (fun x => {w | (w - x) ⬝ᵥ Q *ᵥ (w - x) < 1}) fun x _ =>
      (isOpen_lt (by unfold dotProduct mulVec dotProduct; fun_prop) continuous_const).mem_nhds (by simp)
  refine (t.finite_toSet.biUnion (t := fun x => S ∩ {w | (w - x) ⬝ᵥ Q *ᵥ (w - x) < 1}) fun x _ =>
    Set.Subsingleton.finite fun a p b q => h2 a p.1 b q.1 ?_).subset fun z hz => ?_
  · have e := (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (H (a - x + (b - x)))
    have p2 : (a - x) ⬝ᵥ Q *ᵥ (a - x) < 1 := p.2
    have aux_sym_1492 : (b - x) ⬝ᵥ Q *ᵥ (b - x) < 1 := q.2
    rw [← sub_sub_sub_cancel_right a b x]
    generalize a - x = u at *
    generalize b - x = v at *
    simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at e ⊢
    linarith
  · obtain ⟨x, a, b⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (x := z)
      (by positivity)).2 fun i => by
        have := (le_div_iff₀' hc).2 ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => z i ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hc.le).trans ((H z).trans_eq (h1 z hz)))
        rw [Real.norm_eq_abs]
        nlinarith [le_abs_self (R / c), sq_abs (z i), sq_nonneg (|z i| - 1), abs_nonneg (z i)])))
    exact Set.mem_iUnion₂.2 ⟨x, a, hz, b⟩
omit [DecidableEq κ] in
theorem eq_of_matrix_lem_87 (A B : Matrix κ κ ℤ) : matrixDef_73 (A * B) = matrixDef_73 A * matrixDef_73 B := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem aux_sym_6198 (aux_sym_4813 : aux_sym_7618) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ)
    (A P P' : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → aux_sym_7418 c ((matrixDef_73 P)ᵀ * Q * matrixDef_73 P) χ → Q.det ≠ 0 →
      (matrixDef_73 A)ᵀ * Q = Q * matrixDef_73 A → 0 < ν → (matrixDef_73 A * matrixDef_73 A).trace ≤ ν → ∀ i j, |((P' * A * P) i j : ℝ)| ≤ C * ν := by
  refine (aux_sym_4813 κ c hc).imp fun C H Q A P P' χ ν e w d s h0 t => ?_
  have e1 : matrixDef_73 P * matrixDef_73 P' = 1 := by rw [← eq_of_matrix_lem_87, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, matrixDef_73 P * (matrixDef_73 P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have aux_sym_7858 : ∀ X, (matrixDef_73 P')ᵀ * ((matrixDef_73 P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((matrixDef_73 P)ᵀ * Q * matrixDef_73 P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (matrixDef_73 (P' * A * P))ᵀ * ((matrixDef_73 P)ᵀ * Q * matrixDef_73 P) = (matrixDef_73 P)ᵀ * Q * matrixDef_73 P * matrixDef_73 (P' * A * P) := by
    simp only [eq_of_matrix_lem_87, transpose_mul, mul_assoc, e2, aux_sym_7858]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (matrixDef_73 (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [eq_of_matrix_lem_87, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
theorem aux_lem_14144 (red : auxDef_12687) (aux_sym_1247 : AuxNs459) (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), aux_sym_7418 c ((matrixDef_73 P.1)ᵀ * Q * matrixDef_73 P.1) χ := by
  refine (red n).imp fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := AuxNs6879.sum_le_of_matrix_lem_34 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have aux_sym_5665 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ aux_sym_5808 n :=
    ⟨((show (t • Q).IsSymm from aux_sym_5665.1).map _).smul _, im.symm ▸ aux_sym_5665⟩
  obtain ⟨γ, ⟨aux_sym_4960, aux_sym_9633⟩, r1, r2, aux_sym_1252, -⟩ := H _ hτ
  have x := (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((aux_sym_47 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := aux_sym_9633.1
  generalize aux_sym_47 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show AuxNs6879.aux_sym_1372 (fromBlocks A B C D) = fromBlocks (matrixDef_73 A) (matrixDef_73 B) (matrixDef_73 C) (matrixDef_73 D) from fromBlocks_map _ _ _ _ _,
    aux_sym_822, aux_sym_822, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at aux_sym_1252
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_step_16412 := aux_sym_9633.det_pos.ne'.isUnit
  have s1 : matrixDef_73 B * (matrixDef_73 C)ᵀ + -(matrixDef_73 A * (matrixDef_73 D)ᵀ) = -1 := by
    have := congrArg AuxNs6879.aux_sym_1372 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : matrixDef_73 D * (matrixDef_73 C)ᵀ + -(matrixDef_73 C * (matrixDef_73 D)ᵀ) = 0 := by
    have := congrArg AuxNs6879.aux_sym_1372 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : matrixDef_73 D * (t • Q)⁻¹ * (matrixDef_73 D)ᵀ + matrixDef_73 C * (t • Q) * (matrixDef_73 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (matrixDef_73 D)ᵀ - x.2.2.2 * (matrixDef_73 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ matrixDef_73 C i j ^ 2 := by
      simpa [matrixDef_73] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => matrixDef_73 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (matrixDef_73 C i))
    have a3 : 0 ≤ (matrixDef_73 D * (t • Q)⁻¹ * (matrixDef_73 D)ᵀ) i i := (aux_sym_5665.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have aux_sym_6438 : (matrixDef_73 C * (t • Q) * (matrixDef_73 C)ᵀ) i i = t * (matrixDef_73 C i ⬝ᵥ Q *ᵥ matrixDef_73 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have aux_sym_6135 := congrFun (congrFun S i) i
    have aux_sym_1912 := aux_sym_1252 (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_step_16412, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at aux_sym_1912
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans aux_sym_1912
    rw [Matrix.add_apply, aux_sym_6438] at aux_sym_6135
    have aux_sym_10581 : t * l ≤ Y⁻¹ i i := by nlinarith
    have aux_sym_6807 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_10581 (mul_nonneg (sq_nonneg c) (this.le.trans aux_sym_10581))]
  have z : matrixDef_73 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have aux_sym_7635 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have aux_sym_4725 : matrixDef_73 D * (matrixDef_73 A)ᵀ = 1 := (eq_of_matrix_lem_87 D Aᵀ).symm.trans (aux_sym_7635 ▸ map_one AuxNs6879.aux_sym_1372)
  have y : matrixDef_73 A * Q * (matrixDef_73 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (matrixDef_73 A) h_step_16412]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ aux_sym_5665.det_pos.ne'.isUnit, mul_assoc, aux_sym_4725, mul_one]
  have aux_sym_1530 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 aux_sym_7635, aux_sym_7635⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos aux_sym_1530 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos aux_sym_1530, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) aux_sym_1530.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (aux_sym_1252 m) aux_sym_1530.le

end aux_sym_6671.R
