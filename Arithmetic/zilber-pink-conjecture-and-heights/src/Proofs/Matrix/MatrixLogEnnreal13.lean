module

public import Proofs.Matrix.MatrixLinearMapLocalization
public import Proofs.Measure.MeasureMatrixFilter20

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
namespace AuxNs4840
variable {A : aux_sym_279} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev aux_sym_586 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ :=
  Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem eq_of_matrix_lem_714 (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_586 n t)) x (k, j) = aux_sym_47 A.M.W (aux_sym_9362 ℚ t) (fun i => x (i, j)) k := by
  simp [aux_sym_4249.aux_sym_9294, aux_sym_586, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

theorem eq_of_matrix_lem_889 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux_sym_4418 (aux_sym_586 n t) (aux_sym_5050 n S) = aux_sym_5050 n (aux_sym_4418 t S) := by
  refine AuxStruct26.Sub.ext fun y => ?_
  simp only [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_sym_46]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (eq_of_matrix_lem_714 ..).symm⟩
  · intro h
    choose x hx hy using h
    exact ⟨fun p => x p.2 p.1, hx, funext fun p => (eq_of_matrix_lem_714 ..).trans (congrFun (hy p.2) p.1)⟩

omit [Fintype κ] in
theorem matrix_injective_lem_27 (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (aux_sym_586 n t).mulVec := by
  intro v w h
  funext ⟨i, j⟩
  exact congrFun (ht (funext fun k => by
    simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      using congrFun h (k, j))) i

omit [Fintype ι] [Fintype κ] in
theorem log_le_of_matrix_lem_3 (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ}
    (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q) (h : aux_sym_586 n t p q ≠ 0) :
    Real.log |(aux_sym_586 n t p q : ℝ)| ≤ r := by
  simp only [aux_sym_586, Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem eq_of_matrix_lem_518 (n : ℕ) (t : Matrix κ ι ℤ) : matrixLogFinsetDef (aux_sym_586 n t) = n * matrixLogFinsetDef t := by
  rw [matrixLogFinsetDef, matrixLogFinsetDef, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.card_filter, Fintype.sum_prod_type, aux_sym_586, Matrix.blockDiagonal_apply, ite_and]

theorem eq_of_matrix_lem_486 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.auxDef_10820 t' (aux_decl_290 e S) = A.auxDef_10820 t S := by
  obtain rfl : t' = t.submatrix f.symm e.symm := by
    ext k i
    simpa using h (f.symm k) (e.symm i)
  simp [aux_sym_279.auxDef_10820, aux_sym_279.eq_of_matrix_lem_39]

theorem matrix_eq_lem_153 (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.auxDef_10820 (Matrix.fromBlocks t 0 0 t') (aux_decl_764 S S') = A.auxDef_10820 t S + A.auxDef_10820 t' S' := by
  simp [aux_sym_279.auxDef_10820, aux_sym_279.matrix_eq_lem_135, mul_add, ENNReal.tsum_add]

theorem eq_of_matrix_lem_460 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.auxDef_10820 (aux_sym_586 n t) (aux_sym_5050 n S) = n * A.auxDef_10820 t S := by
  induction n with
  | zero =>
    classical
    have h0 : (0 : Matrix (ι × Fin 0) (κ × Fin 0) ℤ) * aux_sym_586 0 t = 1 := Subsingleton.elim _ _
    simp [aux_sym_279.auxDef_10820, aux_sym_279.eq_zero_of_matrix_lem_19 _ h0]
  | succ n ih =>
    let E := fun μ : Type => (⟨Sum.elim (·, 0) fun p => (p.1, p.2.succ),
      fun p => p.2.cases (.inl p.1) fun j => .inr (p.1, j), by rintro (_ | _) <;> rfl,
      fun ⟨_, j⟩ => j.cases rfl fun _ => rfl⟩ : μ ⊕ μ × Fin n ≃ μ × Fin (n + 1))
    have hE : aux_decl_290 (E ι) (aux_decl_764 S (aux_sym_5050 n S)) = aux_sym_5050 (n + 1) S := AuxStruct26.Sub.ext fun x => by
      simp only [AuxNs4840.aux_iff_lem_1709, AuxStruct26.Sub.aux_iff_lem_1132, AuxNs4840.aux_sym_46, Fin.forall_fin_succ]
      rfl
    rw [← hE, eq_of_matrix_lem_486 (E ι) (E κ) (t := Matrix.fromBlocks t 0 0 (aux_sym_586 n t)) ?_, matrix_eq_lem_153, ih]
    · push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [E, aux_sym_586, Matrix.blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

theorem aux_lem_20549 (n : ℕ) {S : A.M.Sub ι} (h : A.AuxNs457 S) : A.AuxNs457 (aux_sym_5050 n S) :=
  aux_sym_279.aux_lem_31152 fun _ => h

theorem AuxNs199.aux_lem_14596 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : AuxNs199 S S') {α s : ℝ}
    (hs : A.AuxNs4499 S α s) : A.AuxNs4499 S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.aux_decl_290 e

theorem of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    (hS : A.AuxNs457 S) {r : ℝ} (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.AuxNs4499 (aux_sym_5050 n (aux_sym_4418 g S)) (α - r) s) :
    A.AuxNs4499 (aux_sym_5050 n S) α (s + n * A.aux_sym_358 g S - n * matrixLogFinsetDef g) := by
  rw [← eq_of_matrix_lem_889] at h
  have := AuxNs4499.aux_decl_172 (α := α) (matrix_injective_lem_27 n hg) (by simpa using log_le_of_matrix_lem_3 n hr) h
  rwa [eq_of_matrix_lem_460, eq_of_matrix_lem_518, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← aux_sym_279.aux_eq_lem_10292 (aux_sym_279.ne_of_matrix_lem_4 g hS)] at this

def auxDef_12255 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  aux_decl_290 (Equiv.sumProdDistrib ι κ (Fin n)) (aux_sym_5050 n S)

theorem aux_lem_2640 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : AuxNs199 (aux_sym_5050 n S) (auxDef_12255 n S) :=
  ⟨_, rfl⟩

theorem aux_lem_15780 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs457 S) : A.AuxNs457 (auxDef_12255 n S) :=
  aux_sym_279.of_matrix_lem_316 _ (aux_lem_20549 n h)

theorem aux_iff_lem_1542 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W)
    (z : κ × Fin n → A.M.W) : Sum.elim x z ∈ (auxDef_12255 n S).1 ↔
      ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  simp only [auxDef_12255, AuxNs4840.aux_iff_lem_1709, AuxNs4840.aux_sym_46]
  congr! 2
  ext (_ | _) <;> rfl

theorem aux_eq_lem_8322 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (auxDef_12255 n S) = aux_sym_5050 n (flat S) :=
  AuxStruct26.Sub.ext fun x => by
    simp only [AuxNs4840.aux_iff_lem_1693, aux_iff_lem_1542, AuxNs4840.aux_sym_46]

theorem aux_eq_lem_8847 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) :
    aux_sym_8652 (auxDef_12255 n S) = aux_sym_5050 n (aux_sym_8652 S) :=
  AuxStruct26.Sub.ext fun x => by
    rw [AuxNs4840.aux_sym_206]
    simp only [auxDef_12255, AuxNs4840.aux_iff_lem_1709, AuxNs4840.aux_sym_46]
    simp only [AuxNs4840.aux_sym_206, AuxNs4840.aux_eq_lem_11123]
    refine ⟨fun ⟨y, hy, hx⟩ j => ⟨_, hy j, hx ▸ rfl⟩, fun h => ?_⟩
    choose w hw hx using h
    exact ⟨Sum.elim (fun p => w p.2 (.inl p.1)) fun p => w p.2 (.inr p.1),
      fun j => by convert hw j using 1; ext (_ | _) <;> rfl, funext fun p => congrFun (hx p.2) p.1⟩

theorem aux_eq_lem_11836 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs457 S) :
    A.aux_sym_358 (aux_sym_2340 _ _) (auxDef_12255 n S) = n * A.aux_sym_358 (aux_sym_2340 ι κ) S := by
  rw [aux_sym_279.aux_eq_lem_10292 (aux_sym_279.ne_of_matrix_lem_4 _ (aux_lem_15780 n h)), auxDef_12255,
    eq_of_matrix_lem_486 (Equiv.sumProdDistrib _ _ _) (.refl _) (t := aux_sym_586 n (aux_sym_2340 ι κ)) ?_, eq_of_matrix_lem_460]
  · simp [aux_sym_279.aux_eq_lem_10292 (aux_sym_279.ne_of_matrix_lem_4 _ h)]
  rintro ⟨a, j⟩ ⟨b | b, j'⟩ <;> simp only [aux_sym_2340, aux_sym_586, Matrix.blockDiagonal_apply] <;>
    split_ifs <;> simp_all [Equiv.sumProdDistrib]

end AuxNs4840
end aux_sym_279
end aux_sym_4249
