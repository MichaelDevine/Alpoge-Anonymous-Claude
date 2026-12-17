module

public import Proofs.Matrix.MatrixSubmoduleLinearMap52

@[expose] public section

open Matrix
noncomputable section
namespace aux_sym_4249.AuxNs4180

structure AuxNs6349 (R T : Type) [CommRing R] [Preorder T] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (ι → T) → Matrix κ ι R → ℝ
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (a : ι → T), N a (0 : Matrix κ ι R) = 0
  row : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → T) (s : Matrix μ κ R)
    (t : Matrix κ ι R),
    N a (s * t) ≤ N a t
  col : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (b : κ → T) (a : ι → T) (s : Matrix μ κ R)
    (t : Matrix κ ι R), auxDef_3397 b a t → N a (s * t) ≤ N b s
  diag : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : ι → T) (a' : ι' → T)
    (t : Matrix κ ι R) (t' : Matrix κ' ι' R),
    N (Sum.elim a a') (fromBlocks t 0 0 t') ≤ N a t + N a' t'
  aux_sym_9805 : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : ι → T) (a' : ι' → T)
    (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    N a t + N a' t' ≤ N (Sum.elim a a') (fromBlocks t w 0 t')

namespace AuxNs6349
variable {R T : Type} [CommRing R] [Preorder T] (r : AuxNs6349 R T) {ι κ ν ν' μ μ' : Type}
  [Fintype ι] [Fintype κ]
  [Fintype ν] [Fintype ν'] [Fintype μ] [Fintype μ']

theorem le_of_matrix_lem_113 (a : ν → T) {t : Matrix κ ν R} {t' : Matrix μ ν R} (s : Matrix μ κ R)
    (h : s * t = t') :
    r.N a t' ≤ r.N a t :=
  h ▸ r.row a s t

private theorem eq_of_matrix_lem_842 (a : ν → T) {t : Matrix κ ν R} {t' : Matrix μ ν R} (s : Matrix μ κ R)
    (s' : Matrix κ μ R) (h : s * t = t') (h' : s' * t' = t) : r.N a t' = r.N a t :=
  le_antisymm (r.le_of_matrix_lem_113 a s h) (r.le_of_matrix_lem_113 a s' h')

theorem matrix_eq_lem_3 (a : ν → T) (p : Matrix ι ν R) :
    r.N a (fromRows (0 : Matrix μ ν R) p) = r.N a p := by
  classical
  exact r.eq_of_matrix_lem_842 a (fromRows (0 : Matrix μ ι R) 1) (fromCols (0 : Matrix ι μ R) 1)
    (by simp [fromRows_mul]) (by simp [fromCols_mul_fromRows])

theorem eq_of_matrix_lem_248 (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    r.N a (fromRows (fromRows k (t * p)) p) = r.N a (fromRows k p) := by
  classical
  exact r.eq_of_matrix_lem_842 a
    (fromRows (fromRows (fromCols (1 : Matrix μ μ R) 0) (fromCols 0 t))
      (fromCols 0 (1 : Matrix ι ι R)))
    (fromRows (fromCols (fromCols (1 : Matrix μ μ R) 0) 0) (fromCols 0 (1 : Matrix ι ι R)))
    (by simp only [fromRows_mul, fromCols_mul_fromRows]; simp)
    (by simp only [fromRows_mul, fromCols_mul_fromRows]; simp)

theorem aux_sym_3775 {a : ν → T} {a' : ν' → T} {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {p : Matrix ι ν R}
    {p' : Matrix ι ν' R} {θ : Matrix ν' ν R} (hθ : auxDef_3397 a' a θ) {l : Matrix μ' μ R}
    {l' : Matrix ι μ R}
    (hk : k' * θ = l * k) (hp : p' * θ = p + l' * k) :
    r.N a (fromRows k p) - r.N a k ≤ r.N a' (fromRows k' p') - r.N a' k' := by
  classical
  have hC : auxDef_3397 (Sum.elim a a') (Sum.elim a a') (fromBlocks (1 : Matrix ν ν R) 0 θ 1) := by
    rintro (i | i) (j | j) h <;> simp [one_apply] at h
    exacts [h.1 ▸ le_rfl, hθ i j h, h.1 ▸ le_rfl]
  have hE : (fromBlocks (1 : Matrix μ μ R) 0 (fromRows (-l) (-l')) 1 :
      Matrix (μ ⊕ (μ' ⊕ ι)) (μ ⊕ (μ' ⊕ ι)) R) *
      (fromBlocks k 0 0 (fromRows k' p') * fromBlocks (1 : Matrix ν ν R) 0 θ 1) =
      fromBlocks k 0 (fromRows 0 p) (fromRows k' p') := by
    simp only [fromBlocks_multiply]
    ext (i | i | i) (j | j) <;> simp [fromRows_mul, hk, hp]
  have hF : (1 : Matrix (μ ⊕ (μ' ⊕ ι)) (μ ⊕ (μ' ⊕ ι)) R).submatrix
      (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (Sum.inr ∘ Sum.inl)) id *
      fromBlocks k 0 (fromRows 0 p) (fromRows k' p') =
      fromBlocks (fromRows k p) (fromRows 0 p') 0 k' := by
    ext ((i | i) | i) (j | j) <;> simp [mul_apply, one_apply, Fintype.sum_sum_type]
  linarith [r.diag a a' k (fromRows k' p'),
    r.col _ _ (fromBlocks k 0 0 (fromRows k' p')) _ hC, r.le_of_matrix_lem_113 (Sum.elim a a') _ hE,
    r.le_of_matrix_lem_113 (Sum.elim a a') _ hF, r.aux_sym_9805 a a' (fromRows k p) k' (fromRows 0 p')]

end AuxNs6349
end aux_sym_4249.AuxNs4180
