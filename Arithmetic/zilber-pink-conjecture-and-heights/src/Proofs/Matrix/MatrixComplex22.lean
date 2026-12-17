import Proofs.Matrix.MatrixComplexEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.LT.AuxNs4376
open Matrix Complex aux_sym_9078

variable {g₁ r₁ g r : ℕ}

def auxDef_3613 (g₁ r₁ g r : ℕ) : aux_sym_6975 (g₁ + r₁) ⊕ aux_sym_6975 (g + r) ≃ aux_sym_6975 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((aux_sym_6586 g₁ r₁ g r).sumCongr (aux_sym_6586 g₁ r₁ g r))

theorem aux_eq_lem_5060 {R : Type} [Zero R] (A : AuxNs196 (g₁ + r₁) R) (B : AuxNs196 (g + r) R) :
    aux_sym_5776 A B = reindex (auxDef_3613 g₁ r₁ g r) (auxDef_3613 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

@[simp] theorem aux_eq_lem_15377 (a : Fin (g₁ + r₁)) :
    auxDef_3613 g₁ r₁ g r (.inl (.inl a)) = .inl (aux_sym_6586 g₁ r₁ g r (.inl a)) := by
  simp [auxDef_3613, Equiv.sumSumSumComm]
@[simp] theorem aux_eq_lem_7780 (a : Fin (g₁ + r₁)) :
    auxDef_3613 g₁ r₁ g r (.inl (.inr a)) = .inr (aux_sym_6586 g₁ r₁ g r (.inl a)) := by
  simp [auxDef_3613, Equiv.sumSumSumComm]
@[simp] theorem aux_eq_lem_12647 (b : Fin (g + r)) :
    auxDef_3613 g₁ r₁ g r (.inr (.inl b)) = .inl (aux_sym_6586 g₁ r₁ g r (.inr b)) := by
  simp [auxDef_3613, Equiv.sumSumSumComm]
@[simp] theorem aux_eq_lem_4119 (b : Fin (g + r)) :
    auxDef_3613 g₁ r₁ g r (.inr (.inr b)) = .inr (aux_sym_6586 g₁ r₁ g r (.inr b)) := by
  simp [auxDef_3613, Equiv.sumSumSumComm]

theorem aux_lem_15882 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) :
    fromRows (aux_sym_2836 s T) (1 : aux_sym_3628 ((g₁ + g) + (r₁ + r))) =
      reindex (auxDef_3613 g₁ r₁ g r) (aux_sym_6586 g₁ r₁ g r)
        (fromBlocks (fromRows s (1 : aux_sym_3628 (g₁ + r₁))) 0 0 (fromRows T (1 : aux_sym_3628 (g + r)))) := by
  ext p c
  obtain ⟨q, rfl⟩ := (auxDef_3613 g₁ r₁ g r).surjective p
  obtain ⟨d, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective c
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases q with (a | a) | (b | b) <;> rcases d with d | d <;>
    simp [aux_eq_lem_1319, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply]

theorem of_complex_lem_353 {A : AuxNs196 (g₁ + r₁) ℂ} {B : AuxNs196 (g + r) ℂ} {s : aux_sym_3628 (g₁ + r₁)} {T : aux_sym_3628 (g + r)}
    (hA : A * fromRows s (1 : aux_sym_3628 (g₁ + r₁)) = I • fromRows s (1 : aux_sym_3628 (g₁ + r₁)))
    (hB : B * fromRows T (1 : aux_sym_3628 (g + r)) = I • fromRows T (1 : aux_sym_3628 (g + r))) :
    aux_sym_5776 A B * fromRows (aux_sym_2836 s T) (1 : aux_sym_3628 ((g₁ + g) + (r₁ + r))) =
      I • fromRows (aux_sym_2836 s T) (1 : aux_sym_3628 ((g₁ + g) + (r₁ + r))) := by
  rw [aux_lem_15882, aux_eq_lem_5060, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hA, hB]
  have hfb : (fromBlocks (I • fromRows s (1 : aux_sym_3628 (g₁ + r₁))) 0 0 (I • fromRows T (1 : aux_sym_3628 (g + r))) :
      Matrix (aux_sym_6975 (g₁ + r₁) ⊕ aux_sym_6975 (g + r)) (Fin (g₁ + r₁) ⊕ Fin (g + r)) ℂ) =
      I • fromBlocks (fromRows s (1 : aux_sym_3628 (g₁ + r₁))) 0 0 (fromRows T (1 : aux_sym_3628 (g + r))) := by
    simp only [fromBlocks_smul, smul_zero]
  rw [hfb]
  rfl

theorem eq_of_complex_lem_892 {A : AuxNs196 (g₁ + r₁) ℂ} {B : AuxNs196 (g + r) ℂ} {μ : ℂ} {w : aux_sym_6975 (g₁ + r₁) ⊕ aux_sym_6975 (g + r) → ℂ}
    (h : fromBlocks A 0 0 B *ᵥ w = μ • w) :
    aux_sym_5776 A B *ᵥ (w ∘ (auxDef_3613 g₁ r₁ g r).symm) = μ • (w ∘ (auxDef_3613 g₁ r₁ g r).symm) := by
  rw [aux_eq_lem_5060, reindex_apply, submatrix_mulVec_equiv]
  have hw : (w ∘ ⇑(auxDef_3613 g₁ r₁ g r).symm) ∘ ⇑(auxDef_3613 g₁ r₁ g r).symm.symm = w := by
    funext x; simp
  rw [hw, h]
  rfl

theorem complex_eq_of_matrix_lem_20 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim u (0 : n → ℂ) = Sum.elim (A *ᵥ u) (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem complex_eq_of_matrix_lem_96 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : n → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → ℂ) u = Sum.elim (0 : m → ℂ) (B *ᵥ u) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem complex_eq_lem_162 {m n : Type} (μ : ℂ) (u : m → ℂ) : Sum.elim (μ • u) (0 : n → ℂ) = μ • Sum.elim u (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp
theorem complex_eq_lem_760 {m n : Type} (μ : ℂ) (u : n → ℂ) : Sum.elim (0 : m → ℂ) (μ • u) = μ • Sum.elim (0 : m → ℂ) u := by
  ext x; rcases x with x | x <;> simp

theorem aux_lem_6763 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) (d : Fin (g₁ + r₁) ⊕ Fin (g + r)) :
    (star fun a => fromRows (aux_sym_2836 s T) (1 : aux_sym_3628 ((g₁ + g) + (r₁ + r))) a (aux_sym_6586 g₁ r₁ g r d)) =
      (star fun k => fromBlocks (fromRows s (1 : aux_sym_3628 (g₁ + r₁))) 0 0 (fromRows T (1 : aux_sym_3628 (g + r))) k d) ∘
        (auxDef_3613 g₁ r₁ g r).symm := by
  funext a
  simp [aux_lem_15882, reindex_apply]

theorem complex_eq_of_matrix_lem_64 {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : a) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inl d)) = Sum.elim (star fun k => X k d) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp
theorem complex_eq_of_matrix_lem_35 {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : b) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inr d)) = Sum.elim (0 : m → ℂ) (star fun k => Y k d) := by
  funext k; rcases k with k | k <;> simp

theorem complex_eq_lem_351 {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (k : α) :
    (Pi.single (e k) (1 : ℂ) : β → ℂ) = (Pi.single k (1 : ℂ) : α → ℂ) ∘ e.symm := by
  funext x; simp [Pi.single_apply, Equiv.symm_apply_eq]
theorem complex_eq_lem_43 {m n : Type} [DecidableEq m] [DecidableEq n] (x : m) :
    (Pi.single (Sum.inl x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (Pi.single x (1 : ℂ)) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]
theorem complex_eq_lem_668 {m n : Type} [DecidableEq m] [DecidableEq n] (x : n) :
    (Pi.single (Sum.inr x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (0 : m → ℂ) (Pi.single x (1 : ℂ)) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]

theorem of_complex_lem_335 {s : aux_sym_3628 (g₁ + r₁)} {T : aux_sym_3628 (g + r)} {A : AuxNs196 (g₁ + r₁) ℂ} {B : AuxNs196 (g + r) ℂ}
    (hA : complexDef_382 s A) (hB : complexDef_382 T B) : complexDef_382 (aux_sym_2836 s T) (aux_sym_5776 A B) := by
  refine ⟨of_complex_lem_353 hA.1 hB.1, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left aux_sym_7635 =>
      rw [← aux_eq_lem_6045 (r := r), aux_lem_6763, complex_eq_of_matrix_lem_64]
      exact eq_of_complex_lem_892 (by rw [complex_eq_of_matrix_lem_20, hA.2.1 aux_sym_7635, complex_eq_lem_162])
    | right aux_sym_4725 =>
      rw [← aux_eq_lem_16402 (r₁ := r₁), aux_lem_6763, complex_eq_of_matrix_lem_35]
      exact eq_of_complex_lem_892 (by rw [complex_eq_of_matrix_lem_96, hB.2.1 aux_sym_4725, complex_eq_lem_760])
  · intro j
    induction j using Fin.addCases with
    | left aux_sym_7167 =>
      have h3 := hA.2.2 aux_sym_7167
      simp only [low] at h3 ⊢
      rw [← aux_eq_lem_12046 (g := g), ← aux_eq_lem_15377 (g := g) (r := r), complex_eq_lem_351, complex_eq_lem_43]
      exact eq_of_complex_lem_892 (by rw [complex_eq_of_matrix_lem_20, h3, complex_eq_lem_162])
    | right aux_sym_4350 =>
      have h3 := hB.2.2 aux_sym_4350
      simp only [low] at h3 ⊢
      rw [← aux_eq_lem_8353 (g₁ := g₁), ← aux_eq_lem_12647 (g₁ := g₁) (r₁ := r₁), complex_eq_lem_351, complex_eq_lem_668]
      exact eq_of_complex_lem_892 (by rw [complex_eq_of_matrix_lem_96, h3, complex_eq_lem_760])

theorem aux_eq_lem_12623 (h4 : auxDef_11251) {s : aux_sym_3628 (g₁ + r₁)} {T : aux_sym_3628 (g + r)} (hs : s ∈ aux_sym_10858 g₁ r₁) (hT : T ∈ aux_sym_10858 g r)
    (hX : aux_sym_2836 s T ∈ aux_sym_10858 (g₁ + g) (r₁ + r)) : aux_sym_8744 (aux_sym_2836 s T) = aux_sym_5776 (aux_sym_8744 s) (aux_sym_8744 T) := by
  have hA : complexDef_382 s (aux_sym_8744 s) := ((h4 g₁ r₁ s hs).2.1 _).2 rfl
  have hB : complexDef_382 T (aux_sym_8744 T) := ((h4 g r T hT).2.1 _).2 rfl
  exact (((h4 (g₁ + g) (r₁ + r) (aux_sym_2836 s T) hX).2.1 _).1 (of_complex_lem_335 hA hB)).symm

end aux_sym_2832.LT.AuxNs4376
