module
public import Proofs.AbelianHeights.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

variable {g : ℕ}

def matrixSumMatrixDef_24 (X : Matrix (Fin g) (Fin g) ℂ) (q : matrixDef_580 g) : ℂ :=
  if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2

def matrixMatrixDef_82 (Q : Matrix (Fin g) (Fin g) ℂ) : Matrix (matrixDef_580 g) (matrixDef_580 g) ℂ :=
  Matrix.of fun q p => matrixSumMatrixDef_24 (Qᵀ * matrixDef_632 p * Q) q

theorem matrix_linear_eq_of_matrix_lem_1260 (Q : Matrix (Fin g) (Fin g) ℂ) (q p : matrixDef_580 g) :
    matrixMatrixDef_82 Q q p = matrixSumMatrixDef_24 (Qᵀ * matrixDef_632 p * Q) q :=
  rfl

private lemma matrix_linear_eq_lem_6528 (p : matrixDef_580 g) (a b : Fin g) :
    matrixDef_632 p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [matrixDef_632, Matrix.single_apply]

theorem polynomial_rings_eq_of_matrix_sum_lem {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ q, matrixSumMatrixDef_24 X q • matrixDef_632 q = X := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, matrix_linear_eq_lem_6528]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : matrixDef_580 g)]
    · by_cases h : a = b
      · subst h; simp [matrixSumMatrixDef_24]; ring
      · simp [matrixSumMatrixDef_24, h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : matrixDef_580 g)]
    · simp [matrixSumMatrixDef_24, hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma sum_eq_of_matrix_lem_208 {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (Y : ι → Matrix (Fin g) (Fin g) ℂ) (q : matrixDef_580 g) :
    matrixSumMatrixDef_24 (∑ r, c r • Y r) q = ∑ r, c r * matrixSumMatrixDef_24 (Y r) q := by
  unfold matrixSumMatrixDef_24
  split_ifs <;> simp [Matrix.sum_apply, Finset.sum_div, mul_div_assoc]

private lemma matrix_linear_eq_lem_1538 (p q : matrixDef_580 g) :
    matrixSumMatrixDef_24 (matrixDef_632 p) q = if q = p then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [matrixSumMatrixDef_24, matrix_linear_eq_lem_6528, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h_le_hyp_3746 : c = d
  · subst h_le_hyp_3746
    by_cases h : a = c ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h2 : ¬ (c = a ∧ c = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      have h3 : ¬ (b = c ∧ a = c) := fun h' => h ⟨h'.2, h'.1⟩
      simp [h, h2, h3]
  · simp only [h_le_hyp_3746, ↓reduceIte]
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h; simp [h_le_hyp_3746]
    · have h3 : ¬ (b = c ∧ a = d) := by
        rintro ⟨rfl, rfl⟩
        exact h_le_hyp_3746 (le_antisymm hcd hab)
      have h4 : ¬ (c = a ∧ d = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp [h, h3, h4]

theorem matrix_eq_lem_2902 (p : matrixDef_580 g) : (matrixDef_632 p).IsSymm := by
  simp [Matrix.IsSymm, matrixDef_632, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma matrix_linear_eq_of_matrix_lem_224 (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_82 (Q₁ * Q₂) = matrixMatrixDef_82 Q₂ * matrixMatrixDef_82 Q₁ := by
  ext q p
  have hs : (Q₁ᵀ * matrixDef_632 p * Q₁).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, (matrix_eq_lem_2902 p).eq, Matrix.mul_assoc]
  have key : (Q₁ * Q₂)ᵀ * matrixDef_632 p * (Q₁ * Q₂) =
      ∑ r, matrixSumMatrixDef_24 (Q₁ᵀ * matrixDef_632 p * Q₁) r • (Q₂ᵀ * matrixDef_632 r * Q₂) := by
    conv_lhs => rw [Matrix.transpose_mul, show Q₂ᵀ * Q₁ᵀ * matrixDef_632 p * (Q₁ * Q₂) =
      Q₂ᵀ * (Q₁ᵀ * matrixDef_632 p * Q₁) * Q₂ by simp [Matrix.mul_assoc]]
    conv_lhs => rw [← polynomial_rings_eq_of_matrix_sum_lem hs]
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  simp only [matrixMatrixDef_82, Matrix.of_apply, Matrix.mul_apply]
  rw [key, sum_eq_of_matrix_lem_208]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma matrix_det_eq_lem_148 : matrixMatrixDef_82 (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext q p
  simp [matrixMatrixDef_82, matrix_linear_eq_lem_1538, Matrix.one_apply]

private lemma det_eq_of_matrix_lem_110 (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixMatrixDef_82 (Q₁ * Q₂)).det = (matrixMatrixDef_82 Q₁).det * (matrixMatrixDef_82 Q₂).det := by
  rw [matrix_linear_eq_of_matrix_lem_224, Matrix.det_mul, mul_comm]

private lemma matrix_linear_eq_of_matrix_lem_772 (c : ℂ) (Y : Matrix (Fin g) (Fin g) ℂ) (q : matrixDef_580 g) :
    matrixSumMatrixDef_24 (c • Y) q = c * matrixSumMatrixDef_24 Y q := by
  unfold matrixSumMatrixDef_24
  split_ifs <;> simp [mul_div_assoc]

private lemma matrix_linear_eq_lem_6020 (d : Fin g → ℂ) :
    matrixMatrixDef_82 (diagonal d) = diagonal fun q : matrixDef_580 g => d q.1.1 * d q.1.2 := by
  have h : ∀ p : matrixDef_580 g, (diagonal d)ᵀ * matrixDef_632 p * diagonal d =
      (d p.1.1 * d p.1.2) • matrixDef_632 p := by
    intro p
    ext a b
    simp only [diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      matrix_linear_eq_lem_6528]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h2; ring
    · ring
  ext q p
  simp only [matrixMatrixDef_82, Matrix.of_apply, h, matrix_linear_eq_of_matrix_lem_772, matrix_linear_eq_lem_1538,
    diagonal_apply]
  split_ifs with hqp
  · subst hqp; ring
  · ring

private lemma prod_eq_lem_80 (d : Fin g → ℂ) :
    ∏ q : matrixDef_580 g, d q.1.1 * d q.1.2 = (∏ j, d j) ^ (g + 1) := by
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

private lemma det_eq_lem_16 (d : Fin g → ℂ) :
    (matrixMatrixDef_82 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
  rw [matrix_linear_eq_lem_6020, det_diagonal, det_diagonal, prod_eq_lem_80]

private lemma det_eq_lem_184 {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (matrixMatrixDef_82 (transvection i j c)).det = 1 := by
  set φ : ℂ → ℂ := fun c => (matrixMatrixDef_82 (transvection i j c)).det with hφ
  have hconj : ∀ c : ℂ, c ≠ 0 → φ c = φ 1 := by
    intro c hc
    have hcomm : transvection i j c * diagonal (Function.update 1 i c) =
        diagonal (Function.update 1 i c) * transvection i j 1 := by
      ext a b
      simp only [transvection, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.single_apply,
        Matrix.one_apply, Function.update_apply, Pi.one_apply]
      split_ifs <;> subst_vars <;> simp_all
    have hD : (matrixMatrixDef_82 (diagonal (Function.update 1 i c))).det ≠ 0 := by
      rw [det_eq_lem_16, det_diagonal]
      refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
      by_cases ha : a = i <;> simp [ha, hc]
    have := congrArg (fun M => (matrixMatrixDef_82 M).det) hcomm
    simp only [det_eq_of_matrix_lem_110] at this
    exact mul_right_cancel₀ hD (this.trans (mul_comm _ _))
  have h0 : φ 0 = 1 := by simp [hφ, transvection_zero, matrix_det_eq_lem_148]
  have matrix_linear_le_lem_250 : ∀ a b : ℂ, φ (a + b) = φ a * φ b := by
    intro a b
    simp only [hφ, ← transvection_mul_transvection_same i j hij, det_eq_of_matrix_lem_110]
  have coeff_ne_zero_of_val_lem : φ 1 ≠ 0 := by
    intro h
    have := matrix_linear_le_lem_250 1 (-1)
    rw [add_neg_cancel, h0, h, zero_mul] at this
    exact one_ne_zero this
  have h1 : φ 1 = 1 := by
    have h2 := matrix_linear_le_lem_250 1 1
    rw [hconj (1 + 1) (by norm_num)] at h2
    have : φ 1 * (φ 1 - 1) = 0 := by rw [mul_sub, ← h2]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h coeff_ne_zero_of_val_lem
    · exact sub_eq_zero.1 h
  by_cases hc : c = 0
  · rw [hc]; exact h0
  · exact (hconj c hc).trans h1

private lemma matrix_det_eq_lem_180 (L : List (TransvectionStruct (Fin g) ℂ)) :
    (matrixMatrixDef_82 (L.map TransvectionStruct.toMatrix).prod).det = 1 := by
  induction L with
  | nil => simp [matrix_det_eq_lem_148]
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, det_eq_of_matrix_lem_110, ih, mul_one]
    exact det_eq_lem_184 t.hij t.c

theorem det_eq_of_matrix_lem_158 (Q : Matrix (Fin g) (Fin g) ℂ) : (matrixMatrixDef_82 Q).det = Q.det ^ (g + 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec Q
  rw [det_eq_of_matrix_lem_110, det_eq_of_matrix_lem_110, matrix_det_eq_lem_180,
    matrix_det_eq_lem_180, Matrix.det_mul, Matrix.det_mul,
    TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    det_eq_lem_16]
  ring

theorem card_eq_lem_556 : Fintype.card (matrixDef_580 g) = g * (g + 1) / 2 := by
  have h := Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2})
  rw [← h, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

end Arithmetic2.AbelianHeights
