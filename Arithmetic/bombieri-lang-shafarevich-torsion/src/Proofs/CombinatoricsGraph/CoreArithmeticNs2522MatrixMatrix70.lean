import Proofs.CoreArithmetic.CoreArithmeticUnitPart40

namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights Matrix

variable {g : ℕ}

noncomputable def matrixMatrixDef_70 (Z : Matrix (Fin g) (Fin g) ℂ) (p : matrixDef_580 g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def matrixMatrixDef_130 (A : Matrix (Fin g) (Fin g) ℂ) : Matrix (matrixDef_580 g) (matrixDef_580 g) ℂ :=
  of fun q p => matrixMatrixDef_70 (A * matrixDef_632 p * Aᵀ) q

theorem matrix_eq_lem_2384 (p : matrixDef_580 g) : (matrixDef_632 p).IsSymm := by
  simp [matrixDef_632, Matrix.IsSymm, add_comm]

theorem combinatorics_graph_eq_lem_416 (p q : matrixDef_580 g) :
    matrixMatrixDef_70 (matrixDef_632 p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [matrixMatrixDef_70, matrixDef_632, Matrix.add_apply, single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

theorem sum_eq_of_matrix_lem_46 {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, matrixMatrixDef_70 Z p • matrixDef_632 p = Z := by
  have key : ∀ q : matrixDef_580 g, (∑ p, matrixMatrixDef_70 Z p • matrixDef_632 p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, matrixMatrixDef_70 Z p * matrixMatrixDef_70 (matrixDef_632 p) q = matrixMatrixDef_70 Z q
      simp [combinatorics_graph_eq_lem_416]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => congrArg (matrixMatrixDef_70 Z p * ·) ((matrix_eq_lem_2384 p).apply j i)

theorem sum_eq_of_matrix_lem_198 (A : Matrix (Fin g) (Fin g) ℂ) (p : matrixDef_580 g) :
    ∑ q, matrixMatrixDef_130 A q p • matrixDef_632 q = A * matrixDef_632 p * Aᵀ :=
  sum_eq_of_matrix_lem_46 (by simp [Matrix.IsSymm, (matrix_eq_lem_2384 p).eq, Matrix.mul_assoc])

theorem combinatorics_graph_eq_of_matrix_lem_110 (A B : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_130 (A * B) = matrixMatrixDef_130 A * matrixMatrixDef_130 B := by
  ext q p
  have : A * B * matrixDef_632 p * (A * B)ᵀ = A * (B * matrixDef_632 p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [matrixMatrixDef_130, of_apply, this, ← sum_eq_of_matrix_lem_198, Matrix.mul_sum, Matrix.sum_mul, matrixMatrixDef_70,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

theorem combinatorics_graph_eq_lem_6104 (d : Fin g → ℂ) :
    matrixMatrixDef_130 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : matrixMatrixDef_130 (diagonal d) q p = d q.1.1 * d q.1.2 * matrixMatrixDef_70 (matrixDef_632 p) q := by
    simp only [matrixMatrixDef_130, of_apply, matrixMatrixDef_70, diagonal_transpose, mul_diagonal, diagonal_mul]
    ring
  simp [this, combinatorics_graph_eq_lem_416, diagonal_apply, eq_comm]

theorem prod_eq_lem_80 (d : Fin g → ℂ) : ∏ p : matrixDef_580 g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) : ∏ p : matrixDef_580 g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) : ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem det_eq_of_matrix_lem_224 (A : Matrix (Fin g) (Fin g) ℂ) : (matrixMatrixDef_130 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (matrixMatrixDef_130 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [combinatorics_graph_eq_lem_6104, det_diagonal, det_diagonal, prod_eq_lem_80]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (matrixMatrixDef_130 (A * B)).det = (matrixMatrixDef_130 A).det * (matrixMatrixDef_130 B).det := by
    rw [combinatorics_graph_eq_of_matrix_lem_110, det_mul]
  refine diagonal_transvection_induction (fun A => (matrixMatrixDef_130 A).det = A.det ^ (g + 1)) A (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply, single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one, hd] at h₁
  have h₂ : (matrixMatrixDef_130 (transvection i j c)).det ≠ 0 := left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (matrixMatrixDef_130 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (matrixMatrixDef_130 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_eq_lem_556 (g : ℕ) : Fintype.card (matrixDef_580 g) = g * (g + 1) / 2 := by
  have h := prod_eq_lem_80 (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (matrixDef_580 g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

theorem combinatorics_graph_eq_lem_616 (u : Fin g → ℂ) (p : matrixDef_580 g) :
    u ⬝ᵥ matrixDef_632 p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [matrixDef_632, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem combinatorics_graph_prop_of_matrix_det_lem_4 (A : Matrix (Fin g) (Fin g) ℂ) : ∃ B : Matrix (matrixDef_580 g) (matrixDef_580 g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : matrixDef_580 g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : matrixDef_580 g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, det_eq_of_matrix_lem_224 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← combinatorics_graph_eq_lem_616, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    ← sum_eq_of_matrix_lem_198, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, combinatorics_graph_eq_lem_616, smul_eq_mul]
  ring

end CoreArithmeticNs2522
