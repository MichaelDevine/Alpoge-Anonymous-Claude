import Proofs.NumberField.NumberFieldMatrixLinearMapEq10
import Proofs.Matrix.MatrixDetSubmoduleEq49
import Proofs.Matrix.MatrixComplexNorm33
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926 Ext)
open aux_sym_2832.aux_sym_6390 (aux_sym_4484 aux_sym_10749 matrixLinearMapDef_14 aux_sym_1352 aux_decl_329 AuxNs2290 aux_sym_4033)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem aux_lem_28491 : auxDef_13684 := fun g₀ g₁ τ₀ h₀ τ₁ h₁ y => by
  rw [B.complex_eq_lem_632, B.complex_eq_lem_632, B.complex_eq_lem_632, AuxNs6879.auxDef_12410, AuxNs6879.auxDef_12410, AuxNs6879.auxDef_12410,
    tsum_mul_tsum_of_summable_norm (AuxNs6879.norm_of_complex_lem_19 h₀ _) (AuxNs6879.norm_of_complex_lem_19 h₁ _), ← (Fin.appendEquiv g₀ g₁).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [AuxNs6879.term, AuxNs6879.term, AuxNs6879.term, ← B.aux_lem_32162]
  congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_add, AuxNs6879.aux_eq_lem_4516]
  ring

section aux_sym_1749
variable {R : Type} [CommRing R] {a b c d e f : ℕ}
def aux_sym_1749 (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) : Matrix (Fin (a + b)) (Fin (c + d)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
variable (A A' : Matrix (Fin a) (Fin c) R) (B B' : Matrix (Fin b) (Fin d) R)
theorem eq_of_matrix_lem_806 {X Y : Matrix (Fin (a + b)) (Fin (c + d)) R}
    (h : ∀ x y, X (finSumFinEquiv x) (finSumFinEquiv y) = Y (finSumFinEquiv x) (finSumFinEquiv y)) : X = Y :=
  Matrix.ext (finSumFinEquiv.surjective.forall.2 fun x => finSumFinEquiv.surjective.forall.2 (h x))
theorem eq_of_matrix_lem_326 (C : Matrix (Fin c) (Fin e) R) (D : Matrix (Fin d) (Fin f) R) : aux_sym_1749 A B * aux_sym_1749 C D = aux_sym_1749 (A * C) (B * D) := by
  simp [aux_sym_1749, fromBlocks_multiply]
theorem aux_eq_lem_9458 : aux_sym_1749 A B + aux_sym_1749 A' B' = aux_sym_1749 (A + A') (B + B') := eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749])
theorem aux_eq_lem_14077 : aux_sym_1749 A B - aux_sym_1749 A' B' = aux_sym_1749 (A - A') (B - B') := eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749])
theorem aux_eq_lem_299 : -aux_sym_1749 A B = aux_sym_1749 (-A) (-B) := eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749])
theorem aux_eq_lem_1779 (t : R) : t • aux_sym_1749 A B = aux_sym_1749 (t • A) (t • B) := eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749])
theorem aux_eq_lem_3785 : (aux_sym_1749 A B)ᵀ = aux_sym_1749 Aᵀ Bᵀ := eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749])
theorem aux_eq_lem_15745 {S : Type} [CommRing S] {φ : R → S} (h : φ 0 = 0) : (aux_sym_1749 A B).map φ = aux_sym_1749 (A.map φ) (B.map φ) :=
  eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749, h])
theorem eq_of_matrix_det_lem_18 {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin b) (Fin b) R} (h : IsUnit A.det) (h' : IsUnit B.det) :
    (aux_sym_1749 A B)⁻¹ = aux_sym_1749 A⁻¹ B⁻¹ := inv_eq_right_inv (by rw [eq_of_matrix_lem_326, mul_nonsing_inv _ h, mul_nonsing_inv _ h']; simp [aux_sym_1749])
theorem of_matrix_lem_23 (A₁ A₂ A₃ A₄ : Matrix (Fin a) (Fin a) R) (B₁ B₂ B₃ B₄ : Matrix (Fin b) (Fin b) R) :
    fromBlocks (aux_sym_1749 A₁ B₁) (aux_sym_1749 A₂ B₂) (aux_sym_1749 A₃ B₃) (aux_sym_1749 A₄ B₄) =
      up (Fin.castAdd b) (fromBlocks A₁ A₂ A₃ A₄) + up (Fin.natAdd a) (fromBlocks B₁ B₂ B₃ B₄) := by
  refine Eq.trans ?_ (aux_eq_lem_15872 finSumFinEquiv _ _)
  ext (i | i) (j | j) <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [aux_sym_1749]
theorem split {n : Type} (X : Matrix (aux_sym_6975 (a + b)) n R) : X = aux_decl_62 R (Fin.castAdd b : Fin a → _) * ((aux_decl_62 R (Fin.castAdd b : Fin a → _))ᵀ * X) +
    aux_decl_62 R (Fin.natAdd a : Fin b → _) * ((aux_decl_62 R (Fin.natAdd a : Fin b → _))ᵀ * X) := by
  conv_lhs => rw [← Matrix.one_mul X, ← aux_eq_lem_5795 a b]
  simp only [up, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
theorem matrix_eq_lem_130 {m : Type} (X : Matrix m (Fin (r + r)) R) (x j) :
    (X * (aux_sym_92 r).map (Int.cast : ℤ → R) : Matrix m (Fin r) R) x j = X x (Fin.castAdd r j) + X x (Fin.natAdd r j) := by
  simp [aux_sym_92, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, -Fin.natAdd_eq_addNat]
theorem aux_decl_458 (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := fun e => by
  have := congrArg Fin.val e; have := x.2; simp at *; omega
theorem aux_lem_185 {n : Type} (X : Matrix (aux_sym_6975 a) n R) (Y : Matrix (aux_sym_6975 b) n R) :
    (aux_decl_62 R (Fin.castAdd b : Fin a → _))ᵀ * (aux_decl_62 R (Fin.castAdd b : Fin a → _) * X + aux_decl_62 R (Fin.natAdd a : Fin b → _) * Y) = X ∧
      (aux_decl_62 R (Fin.natAdd a : Fin b → _))ᵀ * (aux_decl_62 R (Fin.castAdd b : Fin a → _) * X + aux_decl_62 R (Fin.natAdd a : Fin b → _) * Y) = Y := by
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, aux_eq_lem_5963 (Fin.castAdd_injective a b), aux_eq_lem_5963 (Fin.natAdd_injective b a),
    aux_eq_zero_lem_962 aux_decl_458, aux_eq_zero_lem_962 fun x y => (aux_decl_458 y x).symm]
  simp
theorem of_matrix_lem_258 {n : Type} (C : AuxNs196 a R) (D : AuxNs196 b R) (X : Matrix (aux_sym_6975 a) n R) (Y : Matrix (aux_sym_6975 b) n R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (aux_decl_62 R (Fin.castAdd b : Fin a → _) * X + aux_decl_62 R (Fin.natAdd a : Fin b → _) * Y) =
      aux_decl_62 R (Fin.castAdd b : Fin a → _) * (C * X) + aux_decl_62 R (Fin.natAdd a : Fin b → _) * (D * Y) := by
  rw [Matrix.add_mul, up, up, Matrix.mul_assoc, Matrix.mul_assoc _ _ (_ + _), (aux_lem_185 X Y).1, (aux_lem_185 X Y).2, Matrix.mul_assoc,
    Matrix.mul_assoc]
theorem of_matrix_lem_79 {m n : Type} (X' : Matrix (aux_sym_6975 a) m R) (Y' : Matrix (aux_sym_6975 b) m R) (X : Matrix (aux_sym_6975 a) n R) (Y : Matrix (aux_sym_6975 b) n R) :
    (aux_decl_62 R (Fin.castAdd b : Fin a → _) * X' + aux_decl_62 R (Fin.natAdd a : Fin b → _) * Y')ᵀ * J (Fin (a + b)) R *
      (aux_decl_62 R (Fin.castAdd b : Fin a → _) * X + aux_decl_62 R (Fin.natAdd a : Fin b → _) * Y) =
      X'ᵀ * J (Fin a) R * X + Y'ᵀ * J (Fin b) R * Y := by
  rw [transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc, aux_eq_lem_11360, Matrix.mul_assoc, aux_eq_lem_11360,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc, (aux_lem_185 X Y).1, (aux_lem_185 X Y).2]
def aux_sym_1504 (a : ℕ) (C : AuxNs196 b R) : AuxNs196 (a + b) R := up (Fin.castAdd b) 1 + up (Fin.natAdd a) C
theorem aux_lem_25796 (C C' : AuxNs196 a R) (D D' : AuxNs196 b R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (up (Fin.castAdd b) C' + up (Fin.natAdd a) D') =
      up (Fin.castAdd b) (C * C') + up (Fin.natAdd a) (D * D') := by
  simp only [mul_add, add_mul, aux_sym_4102 (Fin.castAdd_injective a b), aux_sym_4102 (Fin.natAdd_injective b a), aux_eq_zero_lem_547 aux_decl_458,
    aux_eq_zero_lem_547 fun x y => (aux_decl_458 y x).symm, add_zero, zero_add]
theorem aux_mem_lem_1083 {C : AuxNs196 b R} (h : C ∈ symplecticGroup (Fin b) R) : aux_sym_1504 a C ∈ symplecticGroup (Fin (a + b)) R := by
  have aux_sym_5952 : J (Fin (a + b)) R = up (Fin.castAdd b) (J _ R) + up (Fin.natAdd a) (J _ R) := by
    rw [← mul_one (J (Fin (a + b)) R), ← aux_eq_lem_5795 a b, mul_add, aux_eq_lem_14785 (aux_eq_lem_4331 _), aux_eq_lem_14785 (aux_eq_lem_4331 _), mul_one, mul_one]
  rw [SymplecticGroup.mem_iff, aux_sym_5952, aux_sym_1504, transpose_add, aux_lem_2742, aux_lem_2742, aux_lem_25796, aux_lem_25796, SymplecticGroup.mem_iff.1 h]
  simp
end aux_sym_1749

theorem aux_lem_19878 {R : Type} [Field R] (p q : aux_sym_2832.aux_sym_8656 g₀ r R) (p' q' : aux_sym_2832.aux_sym_8656 g₁ r R) :
    aux_sym_6869 (aux_decl_62 R (Fin.castAdd g₁ : Fin g₀ → _) * p + aux_decl_62 R (Fin.natAdd g₀ : Fin g₁ → _) * p') (aux_decl_62 R (Fin.castAdd g₁ : Fin g₀ → _) * q + aux_decl_62 R (Fin.natAdd g₀ : Fin g₁ → _) * q') =
      aux_sym_6869 p q + aux_sym_6869 p' q' := by unfold aux_sym_6869; rw [of_matrix_lem_79, of_matrix_lem_79]; abel
theorem aux_eq_lem_14566 {τ₀ : aux_sym_3628 g₀} {τ₁ : aux_sym_3628 g₁} (h₀ : τ₀ ∈ aux_sym_5808 g₀) (h₁ : τ₁ ∈ aux_sym_5808 g₁) :
    aux_sym_822 (aux_sym_1749 τ₀ τ₁) = up (Fin.castAdd g₁) (aux_sym_822 τ₀) + up (Fin.natAdd g₀) (aux_sym_822 τ₁) := by
  simp only [aux_sym_822, aux_eq_lem_15745 _ _ zero_re, aux_eq_lem_15745 _ _ zero_im, eq_of_matrix_det_lem_18 h₀.2.det_pos.ne'.isUnit h₁.2.det_pos.ne'.isUnit, eq_of_matrix_lem_326,
    aux_eq_lem_9458, aux_eq_lem_299, of_matrix_lem_23]
theorem aux_eq_lem_2875 (T₀ : aux_sym_3628 (g₀ + r)) (T₁ : aux_sym_3628 (g₁ + r)) : aux_sym_358 (aux_sym_2836 T₀ T₁) = aux_sym_1749 (aux_sym_358 T₀) (aux_sym_358 T₁) :=
  eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749, aux_sym_358, aux_sym_2836, aux_sym_6586])
theorem aux_lem_20248 {T₀ : aux_sym_3628 (g₀ + r)} {T₁ : aux_sym_3628 (g₁ + r)} (h₀ : T₀ ∈ aux_sym_10858 g₀ r) (h₁ : T₁ ∈ aux_sym_10858 g₁ r) : aux_sym_4711 T₀ T₁ =
    aux_sym_283 (aux_sym_1749 (aux_sym_358 T₀) (aux_sym_358 T₁)) (aux_decl_62 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * aux_sym_4028 T₀ + aux_decl_62 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * aux_sym_4028 T₁) (aux_sym_9323 T₀ + aux_sym_9323 T₁) := by
  have e2 : aux_sym_5578 (aux_sym_2836 T₀ T₁) = aux_sym_1749 (aux_sym_5578 T₀) (aux_sym_5578 T₁) := eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749, aux_sym_5578, aux_sym_2836, aux_sym_6586, -Fin.natAdd_eq_addNat])
  have aux_sym_7858 : (aux_sym_2836 T₀ T₁).submatrix (Fin.natAdd _) (Fin.natAdd _) = aux_sym_1749 (T₀.submatrix (Fin.natAdd _) (Fin.natAdd _))
      (T₁.submatrix (Fin.natAdd _) (Fin.natAdd _)) := eq_of_matrix_lem_806 (by rintro (x | x) (y | y) <;> simp [aux_sym_1749, aux_sym_2836, aux_sym_6586, -Fin.natAdd_eq_addNat])
  have u₀ : IsUnit ((aux_sym_358 T₀).map im).det := h₀.2.2.det_pos.ne'.isUnit
  have u₁ : IsUnit ((aux_sym_358 T₁).map im).det := h₁.2.2.det_pos.ne'.isUnit
  have aux_sym_755 : aux_sym_4028 (aux_sym_2836 T₀ T₁) = fromRows (aux_sym_1749 (aux_sym_4028 T₀).toRows₁ (aux_sym_4028 T₁).toRows₁) (aux_sym_1749 (aux_sym_4028 T₀).toRows₂ (aux_sym_4028 T₁).toRows₂) := by
    simp only [aux_sym_4028, aux_eq_lem_2875, e2, aux_eq_lem_15745 _ _ zero_re, aux_eq_lem_15745 _ _ zero_im, eq_of_matrix_det_lem_18 u₀ u₁, eq_of_matrix_lem_326, aux_eq_lem_14077, aux_eq_lem_299,
      toRows₁_fromRows, toRows₂_fromRows]
  have aux_sym_6595 : aux_sym_9323 (aux_sym_2836 T₀ T₁) = aux_sym_1749 (aux_sym_9323 T₀) (aux_sym_9323 T₁) := by
    simp only [aux_sym_9323, e2, aux_sym_7858, aux_sym_755, toRows₂_fromRows, aux_sym_267, aux_eq_lem_15745 _ _ ofReal_zero, aux_eq_lem_3785, eq_of_matrix_lem_326, aux_eq_lem_9458, aux_eq_lem_1779]
  rw [aux_sym_4711, pull, aux_eq_lem_2875, aux_sym_755, aux_sym_6595, show aux_sym_267 (aux_sym_4062 ((aux_sym_92 r).map Int.cast)) = (aux_sym_92 r).map Int.cast by ext; simp [aux_sym_267, aux_sym_4062],
    show aux_sym_4062 ((aux_sym_92 r).map Int.cast) = (aux_sym_92 r).map Int.cast by ext; simp [aux_sym_4062]]
  congr 1
  · refine (split _).trans ?_
    rw [eq_of_matrix_lem_60, eq_of_matrix_lem_60]
    congr 2 <;> ext (x | x) j <;> simp [matrix_eq_lem_130, aux_sym_1749, -Fin.natAdd_eq_addNat]
  · ext i j
    rw [← transpose_transpose (aux_sym_1749 _ _), ← transpose_mul, matrix_eq_lem_130, transpose_apply, transpose_apply, matrix_eq_lem_130, matrix_eq_lem_130]
    simp [aux_sym_1749, -Fin.natAdd_eq_addNat]

theorem iff_of_matrix_lem_14 {m n : Type} [Fintype m] [Fintype n] {D : ℕ} {α : Matrix m n ℚ} :
    aux_sym_10647 D α ↔ 0 < D ∧ ∃ X, D ≤ X ∧ aux_sym_4484 X ((D : ℚ) • α) :=
  and_congr_right fun _ => ⟨fun ⟨A, h⟩ => ⟨D + Finset.univ.sup fun p : m × n => (A p.1 p.2).natAbs, Nat.le_add_right _ _, A,
    fun i j => by
      have : (A i j).natAbs ≤ _ := Finset.le_sup (f := fun p : m × n => (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))
      rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans (Nat.le_add_left _ _), h⟩, fun ⟨_, _, A, _, h⟩ => ⟨A, h⟩⟩
theorem iff_of_matrix_lem_11 {D X : ℕ} (h : D ≤ X) {a : AuxNs196 g ℚ} {v : aux_sym_2832.aux_sym_8656 g r ℚ} {v' : Matrix (Fin r) (aux_sym_6975 g) ℚ} {S : AuxNs4330 r ℚ} :
    aux_sym_4484 X ((D : ℚ) • aux_sym_7739 a v v' S 1 1) ↔
      aux_sym_4484 X ((D : ℚ) • a) ∧ aux_sym_4484 X ((D : ℚ) • v) ∧ aux_sym_4484 X ((D : ℚ) • v') ∧ aux_sym_4484 X ((D : ℚ) • S) := by
  have h1 := aux_sym_6390.iff_of_matrix_lem_27.1 (((aux_sym_6390.matrix_lem_126 (n := Fin r)).smul D).mono ((mul_one D).trans_le h))
  simp only [aux_sym_6390.iff_of_matrix_lem_27, (aux_sym_7858 g r).surjective.forall, Matrix.smul_apply, aux_sym_6390.aux_eq_lem_305] at h1 ⊢
  refine ⟨fun H => ⟨fun i j => H (.inl i) (.inl j), fun i j => H (.inl i) (.inr (.inr j)),
    fun i j => H (.inr (.inl i)) (.inl j), fun i j => H (.inr (.inl i)) (.inr (.inr j))⟩, fun ⟨a1, a2, a3, aux_sym_6438⟩ => ?_⟩
  have z : ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = (D : ℚ) • (0 : ℚ) := ⟨0, by simp, by simp⟩
  rintro (i | i | i) (j | j | j)
  exacts [a1 i j, z, a2 i j, a3 i j, h1 i j, aux_sym_6438 i j, z, z, h1 i j]

end aux_sym_2832.aux_sym_6662
