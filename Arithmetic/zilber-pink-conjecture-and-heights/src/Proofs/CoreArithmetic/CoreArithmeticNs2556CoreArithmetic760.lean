import Proofs.CoreArithmetic.CoreArithmeticNs2556CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.CoreArithmeticNs2556
open Matrix Complex MatrixLinearNs2372

variable {g₁ r₁ g r : ℕ}

def coreArithmeticDef_760 (g₁ r₁ g r : ℕ) : artinGaloisDef_1040 (g₁ + r₁) ⊕ artinGaloisDef_1040 (g + r) ≃ artinGaloisDef_1040 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((convex_measure_eq_lem_4402 g₁ r₁ g r).sumCongr (convex_measure_eq_lem_4402 g₁ r₁ g r))

theorem core_arithmetic_eq_lem_7826 {R : Type} [Zero R] (A : AbelianHeightsNs14 (g₁ + r₁) R) (B : AbelianHeightsNs14 (g + r) R) :
    matrixLinearDef_806 A B = reindex (coreArithmeticDef_760 g₁ r₁ g r) (coreArithmeticDef_760 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

@[simp] theorem core_arithmetic_eq_lem_23856 (a : Fin (g₁ + r₁)) :
    coreArithmeticDef_760 g₁ r₁ g r (.inl (.inl a)) = .inl (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl a)) := by
  simp [coreArithmeticDef_760, Equiv.sumSumSumComm]
@[simp] theorem core_arithmetic_eq_lem_12100 (a : Fin (g₁ + r₁)) :
    coreArithmeticDef_760 g₁ r₁ g r (.inl (.inr a)) = .inr (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl a)) := by
  simp [coreArithmeticDef_760, Equiv.sumSumSumComm]
@[simp] theorem core_arithmetic_eq_lem_19606 (b : Fin (g + r)) :
    coreArithmeticDef_760 g₁ r₁ g r (.inr (.inl b)) = .inl (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr b)) := by
  simp [coreArithmeticDef_760, Equiv.sumSumSumComm]
@[simp] theorem core_arithmetic_eq_lem_6270 (b : Fin (g + r)) :
    coreArithmeticDef_760 g₁ r₁ g r (.inr (.inr b)) = .inr (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr b)) := by
  simp [coreArithmeticDef_760, Equiv.sumSumSumComm]

theorem core_arithmetic_eq_lem_12250 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) :
    fromRows (zmodDef_96 s T) (1 : ArtinGaloisNs1088 ((g₁ + g) + (r₁ + r))) =
      reindex (coreArithmeticDef_760 g₁ r₁ g r) (convex_measure_eq_lem_4402 g₁ r₁ g r)
        (fromBlocks (fromRows s (1 : ArtinGaloisNs1088 (g₁ + r₁))) 0 0 (fromRows T (1 : ArtinGaloisNs1088 (g + r)))) := by
  ext p c
  obtain ⟨q, rfl⟩ := (coreArithmeticDef_760 g₁ r₁ g r).surjective p
  obtain ⟨d, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective c
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases q with (a | a) | (b | b) <;> rcases d with d | d <;>
    simp [core_arithmetic_eq_lem_1844, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply]

theorem core_arithmetic_eq_lem_10156 {A : AbelianHeightsNs14 (g₁ + r₁) ℂ} {B : AbelianHeightsNs14 (g + r) ℂ} {s : ArtinGaloisNs1088 (g₁ + r₁)} {T : ArtinGaloisNs1088 (g + r)}
    (hA : A * fromRows s (1 : ArtinGaloisNs1088 (g₁ + r₁)) = I • fromRows s (1 : ArtinGaloisNs1088 (g₁ + r₁)))
    (hB : B * fromRows T (1 : ArtinGaloisNs1088 (g + r)) = I • fromRows T (1 : ArtinGaloisNs1088 (g + r))) :
    matrixLinearDef_806 A B * fromRows (zmodDef_96 s T) (1 : ArtinGaloisNs1088 ((g₁ + g) + (r₁ + r))) =
      I • fromRows (zmodDef_96 s T) (1 : ArtinGaloisNs1088 ((g₁ + g) + (r₁ + r))) := by
  rw [core_arithmetic_eq_lem_12250, core_arithmetic_eq_lem_7826, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hA, hB]
  have hfb : (fromBlocks (I • fromRows s (1 : ArtinGaloisNs1088 (g₁ + r₁))) 0 0 (I • fromRows T (1 : ArtinGaloisNs1088 (g + r))) :
      Matrix (artinGaloisDef_1040 (g₁ + r₁) ⊕ artinGaloisDef_1040 (g + r)) (Fin (g₁ + r₁) ⊕ Fin (g + r)) ℂ) =
      I • fromBlocks (fromRows s (1 : ArtinGaloisNs1088 (g₁ + r₁))) 0 0 (fromRows T (1 : ArtinGaloisNs1088 (g + r))) := by
    simp only [fromBlocks_smul, smul_zero]
  rw [hfb]
  rfl

theorem core_arithmetic_eq_lem_20494 {A : AbelianHeightsNs14 (g₁ + r₁) ℂ} {B : AbelianHeightsNs14 (g + r) ℂ} {μ : ℂ} {w : artinGaloisDef_1040 (g₁ + r₁) ⊕ artinGaloisDef_1040 (g + r) → ℂ}
    (h : fromBlocks A 0 0 B *ᵥ w = μ • w) :
    matrixLinearDef_806 A B *ᵥ (w ∘ (coreArithmeticDef_760 g₁ r₁ g r).symm) = μ • (w ∘ (coreArithmeticDef_760 g₁ r₁ g r).symm) := by
  rw [core_arithmetic_eq_lem_7826, reindex_apply, submatrix_mulVec_equiv]
  have hw : (w ∘ ⇑(coreArithmeticDef_760 g₁ r₁ g r).symm) ∘ ⇑(coreArithmeticDef_760 g₁ r₁ g r).symm.symm = w := by
    funext x; simp
  rw [hw, h]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_160 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim u (0 : n → ℂ) = Sum.elim (A *ᵥ u) (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem core_arithmetic_eq_of_matrix_lem_856 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : n → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → ℂ) u = Sum.elim (0 : m → ℂ) (B *ᵥ u) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem abs_lt_lem_122 {m n : Type} (μ : ℂ) (u : m → ℂ) : Sum.elim (μ • u) (0 : n → ℂ) = μ • Sum.elim u (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp
theorem abs_lt_lem_562 {m n : Type} (μ : ℂ) (u : n → ℂ) : Sum.elim (0 : m → ℂ) (μ • u) = μ • Sum.elim (0 : m → ℂ) u := by
  ext x; rcases x with x | x <;> simp

theorem core_arithmetic_eq_lem_5200 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) (d : Fin (g₁ + r₁) ⊕ Fin (g + r)) :
    (star fun a => fromRows (zmodDef_96 s T) (1 : ArtinGaloisNs1088 ((g₁ + g) + (r₁ + r))) a (convex_measure_eq_lem_4402 g₁ r₁ g r d)) =
      (star fun k => fromBlocks (fromRows s (1 : ArtinGaloisNs1088 (g₁ + r₁))) 0 0 (fromRows T (1 : ArtinGaloisNs1088 (g + r))) k d) ∘
        (coreArithmeticDef_760 g₁ r₁ g r).symm := by
  funext a
  simp [core_arithmetic_eq_lem_12250, reindex_apply]

theorem core_arithmetic_eq_of_matrix_lem_618 {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : a) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inl d)) = Sum.elim (star fun k => X k d) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp
theorem core_arithmetic_eq_of_matrix_lem_254 {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : b) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inr d)) = Sum.elim (0 : m → ℂ) (star fun k => Y k d) := by
  funext k; rcases k with k | k <;> simp

theorem core_arithmetic_eq_lem_12080 {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (k : α) :
    (Pi.single (e k) (1 : ℂ) : β → ℂ) = (Pi.single k (1 : ℂ) : α → ℂ) ∘ e.symm := by
  funext x; simp [Pi.single_apply, Equiv.symm_apply_eq]
theorem core_arithmetic_eq_lem_1204 {m n : Type} [DecidableEq m] [DecidableEq n] (x : m) :
    (Pi.single (Sum.inl x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (Pi.single x (1 : ℂ)) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]
theorem core_arithmetic_eq_lem_22372 {m n : Type} [DecidableEq m] [DecidableEq n] (x : n) :
    (Pi.single (Sum.inr x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (0 : m → ℂ) (Pi.single x (1 : ℂ)) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]

theorem core_arithmetic_prop_lem_1496 {s : ArtinGaloisNs1088 (g₁ + r₁)} {T : ArtinGaloisNs1088 (g + r)} {A : AbelianHeightsNs14 (g₁ + r₁) ℂ} {B : AbelianHeightsNs14 (g + r) ℂ}
    (hA : IsMatrixLinearEqPred1162 s A) (hB : IsMatrixLinearEqPred1162 T B) : IsMatrixLinearEqPred1162 (zmodDef_96 s T) (matrixLinearDef_806 A B) := by
  refine ⟨core_arithmetic_eq_lem_10156 hA.1 hB.1, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left core_arithmetic_le_lem_4728 =>
      rw [← core_arithmetic_eq_lem_9416 (r := r), core_arithmetic_eq_lem_5200, core_arithmetic_eq_of_matrix_lem_618]
      exact core_arithmetic_eq_lem_20494 (by rw [core_arithmetic_eq_of_matrix_lem_160, hA.2.1 core_arithmetic_le_lem_4728, abs_lt_lem_122])
    | right core_arithmetic_le_lem_2850 =>
      rw [← core_arithmetic_eq_lem_25412 (r₁ := r₁), core_arithmetic_eq_lem_5200, core_arithmetic_eq_of_matrix_lem_254]
      exact core_arithmetic_eq_lem_20494 (by rw [core_arithmetic_eq_of_matrix_lem_856, hB.2.1 core_arithmetic_le_lem_2850, abs_lt_lem_562])
  · intro j
    induction j using Fin.addCases with
    | left mvpolyPolyDef_950 =>
      have h3 := hA.2.2 mvpolyPolyDef_950
      simp only [low] at h3 ⊢
      rw [← core_arithmetic_eq_lem_18648 (g := g), ← core_arithmetic_eq_lem_23856 (g := g) (r := r), core_arithmetic_eq_lem_12080, core_arithmetic_eq_lem_1204]
      exact core_arithmetic_eq_lem_20494 (by rw [core_arithmetic_eq_of_matrix_lem_160, h3, abs_lt_lem_122])
    | right core_arithmetic_eq_lem_9840 =>
      have h3 := hB.2.2 core_arithmetic_eq_lem_9840
      simp only [low] at h3 ⊢
      rw [← core_arithmetic_eq_lem_12984 (g₁ := g₁), ← core_arithmetic_eq_lem_19606 (g₁ := g₁) (r₁ := r₁), core_arithmetic_eq_lem_12080, core_arithmetic_eq_lem_22372]
      exact core_arithmetic_eq_lem_20494 (by rw [core_arithmetic_eq_of_matrix_lem_856, h3, abs_lt_lem_562])

theorem core_arithmetic_eq_lem_19562 (h4 : IsDetIffPred6) {s : ArtinGaloisNs1088 (g₁ + r₁)} {T : ArtinGaloisNs1088 (g + r)} (hs : s ∈ absDef_574 g₁ r₁) (hT : T ∈ absDef_574 g r)
    (hX : zmodDef_96 s T ∈ absDef_574 (g₁ + g) (r₁ + r)) : matrixLinearDef_1292 (zmodDef_96 s T) = matrixLinearDef_806 (matrixLinearDef_1292 s) (matrixLinearDef_1292 T) := by
  have hA : IsMatrixLinearEqPred1162 s (matrixLinearDef_1292 s) := ((h4 g₁ r₁ s hs).2.1 _).2 rfl
  have hB : IsMatrixLinearEqPred1162 T (matrixLinearDef_1292 T) := ((h4 g r T hT).2.1 _).2 rfl
  exact (((h4 (g₁ + g) (r₁ + r) (zmodDef_96 s T) hX).2.1 _).1 (core_arithmetic_prop_lem_1496 hA hB)).symm

end OptimalSubvarieties.LT.CoreArithmeticNs2556
