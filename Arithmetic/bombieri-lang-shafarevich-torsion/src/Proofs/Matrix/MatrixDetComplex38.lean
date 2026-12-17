module
public import Proofs.NumberField.NumberFieldMatrixDet20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

variable {g : ℕ}

def matrixComplexDef_162 (X : Matrix (Fin g) (Fin g) ℂ) (q : auxDef_8359 g) : ℂ :=
  if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2

def matrixComplexDef_37 (Q : Matrix (Fin g) (Fin g) ℂ) : Matrix (auxDef_8359 g) (auxDef_8359 g) ℂ :=
  Matrix.of fun q p => matrixComplexDef_162 (Qᵀ * matrixComplexDef_129 p * Q) q

theorem eq_of_matrix_complex_lem_263 (Q : Matrix (Fin g) (Fin g) ℂ) (q p : auxDef_8359 g) :
    matrixComplexDef_37 Q q p = matrixComplexDef_162 (Qᵀ * matrixComplexDef_129 p * Q) q :=
  rfl

private lemma aux_eq_lem_7637 (p : auxDef_8359 g) (a b : Fin g) :
    matrixComplexDef_129 p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [matrixComplexDef_129, Matrix.single_apply]

theorem sum_eq_of_matrix_complex_lem_10 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ q, matrixComplexDef_162 X q • matrixComplexDef_129 q = X := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, aux_eq_lem_7637]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : auxDef_8359 g)]
    · by_cases h : a = b
      · subst h; simp [matrixComplexDef_162]; ring
      · simp [matrixComplexDef_162, h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : auxDef_8359 g)]
    · simp [matrixComplexDef_162, hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma sum_eq_of_matrix_complex_lem_24 {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (Y : ι → Matrix (Fin g) (Fin g) ℂ) (q : auxDef_8359 g) :
    matrixComplexDef_162 (∑ r, c r • Y r) q = ∑ r, c r * matrixComplexDef_162 (Y r) q := by
  unfold matrixComplexDef_162
  split_ifs <;> simp [Matrix.sum_apply, Finset.sum_div, mul_div_assoc]

private lemma aux_eq_lem_1921 (p q : auxDef_8359 g) :
    matrixComplexDef_162 (matrixComplexDef_129 p) q = if q = p then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [matrixComplexDef_162, aux_eq_lem_7637, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h_step_13589 : c = d
  · subst h_step_13589
    by_cases h : a = c ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h2 : ¬ (c = a ∧ c = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      have h3 : ¬ (b = c ∧ a = c) := fun h' => h ⟨h'.2, h'.1⟩
      simp [h, h2, h3]
  · simp only [h_step_13589, ↓reduceIte]
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h; simp [h_step_13589]
    · have h3 : ¬ (b = c ∧ a = d) := by
        rintro ⟨rfl, rfl⟩
        exact h_step_13589 (le_antisymm hcd hab)
      have h4 : ¬ (c = a ∧ d = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp [h, h3, h4]

theorem aux_lem_32004 (p : auxDef_8359 g) : (matrixComplexDef_129 p).IsSymm := by
  simp [Matrix.IsSymm, matrixComplexDef_129, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma eq_of_matrix_complex_lem_39 (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_37 (Q₁ * Q₂) = matrixComplexDef_37 Q₂ * matrixComplexDef_37 Q₁ := by
  ext q p
  have hs : (Q₁ᵀ * matrixComplexDef_129 p * Q₁).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, (aux_lem_32004 p).eq, Matrix.mul_assoc]
  have key : (Q₁ * Q₂)ᵀ * matrixComplexDef_129 p * (Q₁ * Q₂) =
      ∑ r, matrixComplexDef_162 (Q₁ᵀ * matrixComplexDef_129 p * Q₁) r • (Q₂ᵀ * matrixComplexDef_129 r * Q₂) := by
    conv_lhs => rw [Matrix.transpose_mul, show Q₂ᵀ * Q₁ᵀ * matrixComplexDef_129 p * (Q₁ * Q₂) =
      Q₂ᵀ * (Q₁ᵀ * matrixComplexDef_129 p * Q₁) * Q₂ by simp [Matrix.mul_assoc]]
    conv_lhs => rw [← sum_eq_of_matrix_complex_lem_10 hs]
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  simp only [matrixComplexDef_37, Matrix.of_apply, Matrix.mul_apply]
  rw [key, sum_eq_of_matrix_complex_lem_24]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma matrix_complex_eq_lem_27 : matrixComplexDef_37 (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext q p
  simp [matrixComplexDef_37, aux_eq_lem_1921, Matrix.one_apply]

private lemma det_eq_of_matrix_complex_lem_9 (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixComplexDef_37 (Q₁ * Q₂)).det = (matrixComplexDef_37 Q₁).det * (matrixComplexDef_37 Q₂).det := by
  rw [eq_of_matrix_complex_lem_39, Matrix.det_mul, mul_comm]

private lemma eq_of_matrix_complex_lem_170 (c : ℂ) (Y : Matrix (Fin g) (Fin g) ℂ) (q : auxDef_8359 g) :
    matrixComplexDef_162 (c • Y) q = c * matrixComplexDef_162 Y q := by
  unfold matrixComplexDef_162
  split_ifs <;> simp [mul_div_assoc]

private lemma eq_of_complex_lem_457 (d : Fin g → ℂ) :
    matrixComplexDef_37 (diagonal d) = diagonal fun q : auxDef_8359 g => d q.1.1 * d q.1.2 := by
  have h : ∀ p : auxDef_8359 g, (diagonal d)ᵀ * matrixComplexDef_129 p * diagonal d =
      (d p.1.1 * d p.1.2) • matrixComplexDef_129 p := by
    intro p
    ext a b
    simp only [diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      aux_eq_lem_7637]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h2; ring
    · ring
  ext q p
  simp only [matrixComplexDef_37, Matrix.of_apply, h, eq_of_matrix_complex_lem_170, aux_eq_lem_1921,
    diagonal_apply]
  split_ifs with hqp
  · subst hqp; ring
  · ring

private lemma prod_eq_of_complex_lem_6 (d : Fin g → ℂ) :
    ∏ q : auxDef_8359 g, d q.1.1 * d q.1.2 = (∏ j, d j) ^ (g + 1) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin g × Fin g => p.1 ≤ p.2)
    (fun p => by simp) (fun p : Fin g × Fin g => d p.1 * d p.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  have hsplit : ∀ j k : Fin g, (if j ≤ k then d j * d k else 1) =
      (if j ≤ k then d j else 1) * (if j ≤ k then d k else 1) := by
    intro j k; split_ifs <;> simp
  simp only [hsplit, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun j k => if j ≤ k then d k else 1)]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h1 : ∀ j : Fin g, (Finset.univ.filter fun k : Fin g => j ≤ k).card = g - j := by
    intro j; rw [Finset.filter_le_eq_Ici]; exact Fin.card_Ici j
  have h2 : ∀ k : Fin g, (Finset.univ.filter fun j : Fin g => j ≤ k).card = k + 1 := by
    intro k; rw [Finset.filter_ge_eq_Iic]; exact Fin.card_Iic k
  simp only [h1, h2, ← Finset.prod_mul_distrib, ← pow_add, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have := j.isLt
  omega

private lemma det_eq_of_complex_lem (d : Fin g → ℂ) :
    (matrixComplexDef_37 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
  rw [eq_of_complex_lem_457, det_diagonal, det_diagonal, prod_eq_of_complex_lem_6]

private lemma det_eq_of_complex_lem_8 {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (matrixComplexDef_37 (transvection i j c)).det = 1 := by
  set φ : ℂ → ℂ := fun c => (matrixComplexDef_37 (transvection i j c)).det with hφ
  have hconj : ∀ c : ℂ, c ≠ 0 → φ c = φ 1 := by
    intro c hc
    have hcomm : transvection i j c * diagonal (Function.update 1 i c) =
        diagonal (Function.update 1 i c) * transvection i j 1 := by
      ext a b
      simp only [transvection, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.single_apply,
        Matrix.one_apply, Function.update_apply, Pi.one_apply]
      split_ifs <;> subst_vars <;> simp_all
    have hD : (matrixComplexDef_37 (diagonal (Function.update 1 i c))).det ≠ 0 := by
      rw [det_eq_of_complex_lem, det_diagonal]
      refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
      by_cases ha : a = i <;> simp [ha, hc]
    have := congrArg (fun M => (matrixComplexDef_37 M).det) hcomm
    simp only [det_eq_of_matrix_complex_lem_9] at this
    exact mul_right_cancel₀ hD (this.trans (mul_comm _ _))
  have h0 : φ 0 = 1 := by simp [hφ, transvection_zero, matrix_complex_eq_lem_27]
  have aux_sym_1264 : ∀ a b : ℂ, φ (a + b) = φ a * φ b := by
    intro a b
    simp only [hφ, ← transvection_mul_transvection_same i j hij, det_eq_of_matrix_complex_lem_9]
  have aux_sym_8036 : φ 1 ≠ 0 := by
    intro h
    have := aux_sym_1264 1 (-1)
    rw [add_neg_cancel, h0, h, zero_mul] at this
    exact one_ne_zero this
  have h1 : φ 1 = 1 := by
    have h2 := aux_sym_1264 1 1
    rw [hconj (1 + 1) (by norm_num)] at h2
    have : φ 1 * (φ 1 - 1) = 0 := by rw [mul_sub, ← h2]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h aux_sym_8036
    · exact sub_eq_zero.1 h
  by_cases hc : c = 0
  · rw [hc]; exact h0
  · exact (hconj c hc).trans h1

private lemma det_prod_eq_of_complex_lem_2 (L : List (TransvectionStruct (Fin g) ℂ)) :
    (matrixComplexDef_37 (L.map TransvectionStruct.toMatrix).prod).det = 1 := by
  induction L with
  | nil => simp [matrix_complex_eq_lem_27]
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, det_eq_of_matrix_complex_lem_9, ih, mul_one]
    exact det_eq_of_complex_lem_8 t.hij t.c

theorem det_eq_of_matrix_complex_lem_13 (Q : Matrix (Fin g) (Fin g) ℂ) : (matrixComplexDef_37 Q).det = Q.det ^ (g + 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec Q
  rw [det_eq_of_matrix_complex_lem_9, det_eq_of_matrix_complex_lem_9, det_prod_eq_of_complex_lem_2,
    det_prod_eq_of_complex_lem_2, Matrix.det_mul, Matrix.det_mul,
    TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    det_eq_of_complex_lem]
  ring

theorem card_eq_lem_173 : Fintype.card (auxDef_8359 g) = g * (g + 1) / 2 := by
  have h := Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2})
  rw [← h, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

end aux_sym_5167.aux_sym_6953
