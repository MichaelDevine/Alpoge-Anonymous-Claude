module

public import Proofs.Matrix.MatrixSubmoduleLinearMap7
public import Proofs.Measure.MeasureMatrixFilter9

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
namespace AuxNs4840
variable {A : aux_sym_279} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev aux_sym_586 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem eq_of_matrix_lem_714 (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_586 n t)) x (k, j) = aux_sym_47 A.M.W (aux_sym_9362 ℚ t) (fun i => x (i, j)) k := by
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem eq_of_matrix_lem_889 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 (aux_sym_586 n t) (aux_sym_5050 n S) = aux_sym_5050 n (aux_sym_4418 t S) :=
  aux_eq_lem_3783 fun x => by
    simp only [aux_sym_206, aux_sym_46]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (eq_of_matrix_lem_714 n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [eq_of_matrix_lem_714]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem matrix_injective_lem_27 (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (aux_sym_586 n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem log_le_of_matrix_lem_3 (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : aux_sym_586 n t p q ≠ 0) : Real.log |(aux_sym_586 n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem eq_of_matrix_lem_518 (n : ℕ) (t : Matrix κ ι ℤ) : matrixLogFinsetDef (aux_sym_586 n t) = n * matrixLogFinsetDef t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => aux_sym_586 n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold matrixLogFinsetDef
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem eq_of_matrix_lem_486 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.auxDef_10820 t' (aux_decl_290 e S) = A.auxDef_10820 t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, auxDef_10820, eq_of_matrix_lem_39]

theorem matrix_eq_lem_153 (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.auxDef_10820 (Matrix.fromBlocks t 0 0 t') (aux_decl_764 S S') = A.auxDef_10820 t S + A.auxDef_10820 t' S' := by
  simp only [auxDef_10820, matrix_eq_lem_135, mul_add, ENNReal.tsum_add]

theorem eq_of_matrix_lem_460 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.auxDef_10820 (aux_sym_586 n t) (aux_sym_5050 n S) = n * A.auxDef_10820 t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_586 0 t) (aux_sym_5050 0 S) = 0 :=
      eq_zero_of_matrix_lem_19 ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [auxDef_10820, h]
  | succ n ih =>
    have h := eq_of_matrix_lem_486 (auxDef_5891 ι n) (auxDef_5891 κ n) (t := Matrix.fromBlocks t 0 0 (aux_sym_586 n t))
      (t' := aux_sym_586 (n + 1) t) ?_ (aux_decl_764 S (aux_sym_5050 n S))
    · rw [aux_eq_lem_16362 fun _ => S, matrix_eq_lem_153, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [auxDef_5891, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem aux_lem_20549 (n : ℕ) {S : A.M.Sub ι} (h : A.AuxNs457 S) : A.AuxNs457 (aux_sym_5050 n S) := aux_lem_31152 fun _ => h

theorem AuxNs199.aux_lem_14596 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : AuxNs199 S S') {α s : ℝ} (hs : A.AuxNs4499 S α s) :
    A.AuxNs4499 S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.aux_decl_290 e

theorem of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.AuxNs457 S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.AuxNs4499 (aux_sym_5050 n (aux_sym_4418 g S)) (α - r) s) :
    A.AuxNs4499 (aux_sym_5050 n S) α (s + n * A.aux_sym_358 g S - n * matrixLogFinsetDef g) := by
  rw [← eq_of_matrix_lem_889] at h
  have := AuxNs4499.aux_decl_172 (α := α) (matrix_injective_lem_27 n hg) (fun p q hpq => (log_le_of_matrix_lem_3 n hr p q hpq).trans (by simp)) h
  rwa [eq_of_matrix_lem_460, eq_of_matrix_lem_518, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← aux_eq_lem_10292 (ne_of_matrix_lem_4 g hS)] at this

def auxDef_12255 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  aux_decl_290 (Equiv.sumProdDistrib ι κ (Fin n)) (aux_sym_5050 n S)

theorem aux_lem_2640 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : AuxNs199 (aux_sym_5050 n S) (auxDef_12255 n S) := ⟨_, rfl⟩

theorem aux_lem_15780 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs457 S) : A.AuxNs457 (auxDef_12255 n S) :=
  of_matrix_lem_316 _ (aux_lem_20549 n h)

theorem aux_iff_lem_1542 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (auxDef_12255 n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [auxDef_12255, aux_iff_lem_1709, aux_sym_46]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem aux_eq_lem_8322 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (auxDef_12255 n S) = aux_sym_5050 n (flat S) :=
  aux_eq_lem_3783 fun x => by simp only [aux_iff_lem_1693, aux_iff_lem_1542, aux_sym_46]

theorem aux_eq_lem_8847 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : aux_sym_8652 (auxDef_12255 n S) = aux_sym_5050 n (aux_sym_8652 S) :=
  aux_eq_lem_3783 fun x => by
    simp only [aux_iff_lem_293, aux_iff_lem_1542, aux_sym_46]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem aux_eq_lem_11836 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs457 S) :
    A.aux_sym_358 (aux_sym_2340 _ _) (auxDef_12255 n S) = n * A.aux_sym_358 (aux_sym_2340 ι κ) S := by
  rw [aux_eq_lem_10292 (ne_of_matrix_lem_4 _ (aux_lem_15780 n h)), aux_eq_lem_10292 (ne_of_matrix_lem_4 _ h), auxDef_12255,
    eq_of_matrix_lem_486 _ (.refl _) (t := aux_sym_586 n (aux_sym_2340 ι κ)), eq_of_matrix_lem_460, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [aux_sym_2340, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [aux_sym_2340, Matrix.blockDiagonal_apply]

end AuxNs4840
end aux_sym_279
end aux_sym_4249
