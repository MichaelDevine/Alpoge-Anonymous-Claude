module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.CombinatoricsGraphNs286
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private def IsMatrixLePred36 (x : R) (m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if (i : ℕ) ≤ l then ((Nat.multichoose (min m ((i : ℕ) + 1)) ((l : ℕ) - i) : ℕ) : R) *
    x ^ ((l : ℕ) - i) else 0

private def IsMatrixLePred40 (x : R) (m j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if j ≤ (i : ℕ) then IsMatrixLePred36 r x (m + 1) i l else IsMatrixLePred36 r x m i l

private lemma matrix_abs_le_lem_30 (x : R) : IsMatrixLePred36 r x 0 = 1 := by
  ext i l
  simp only [IsMatrixLePred36, Matrix.one_apply, Nat.zero_min]
  by_cases artin_galois_eq_lem_4524 : (i : ℕ) ≤ l
  · rw [if_pos artin_galois_eq_lem_4524]
    rcases Nat.eq_or_lt_of_le artin_galois_eq_lem_4524 with h | h
    · have : i = l := Fin.ext h
      subst this
      simp
    · obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - i = k + 1 := ⟨(l : ℕ) - i - 1, by omega⟩
      have coeff_ne_zero_of_val_lem : i ≠ l := fun h' => by subst h'; omega
      rw [hk, Nat.multichoose_zero_succ, if_neg coeff_ne_zero_of_val_lem]
      simp
  · rw [if_neg artin_galois_eq_lem_4524]
    have coeff_ne_zero_of_val_lem : i ≠ l := fun h' => by subst h'; omega
    rw [if_neg coeff_ne_zero_of_val_lem]

private lemma combinatorics_graph_eq_lem_2990 (x : R) : IsMatrixLePred36 r x (r + 1) = matrixDef_820 r x := by
  ext i l
  simp only [IsMatrixLePred36, matrixDef_820]
  have hi : min (r + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := Nat.min_eq_right (by have := i.isLt; omega)
  rw [hi]
  by_cases artin_galois_eq_lem_4524 : (i : ℕ) ≤ l
  · rw [if_pos artin_galois_eq_lem_4524, Nat.multichoose_eq]
    have h1 : (i : ℕ) + 1 + ((l : ℕ) - i) - 1 = l := by omega
    rw [h1, Nat.choose_symm artin_galois_eq_lem_4524]
  · rw [if_neg artin_galois_eq_lem_4524, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma combinatorics_graph_eq_lem_4642 (x : R) (m : ℕ) : IsMatrixLePred40 r x m r = IsMatrixLePred36 r x m := by
  ext i l
  simp only [IsMatrixLePred40]
  split_ifs with h
  · have hi : (i : ℕ) = r := by have := i.isLt; omega
    simp only [IsMatrixLePred36]
    by_cases artin_galois_eq_lem_4524 : (i : ℕ) ≤ l
    · have hl : (l : ℕ) - i = 0 := by have := l.isLt; omega
      simp [artin_galois_eq_lem_4524, hl]
    · simp [artin_galois_eq_lem_4524]
  · rfl

private lemma combinatorics_graph_eq_lem_150 (x : R) (m : ℕ) : IsMatrixLePred40 r x m m = IsMatrixLePred36 r x (m + 1) := by
  ext i l
  simp only [IsMatrixLePred40]
  split_ifs with h
  · rfl
  · simp only [IsMatrixLePred36]
    have h1 : min m ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    have h2 : min (m + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    rw [h1, h2]

private lemma combinatorics_graph_eq_lem_1020 (x : R) (m : ℕ) (j : Fin r) (h_le_hyp_3750 : m ≤ (j : ℕ)) :
    IsMatrixLePred40 r x m j = transvection j.castSucc j.succ x * IsMatrixLePred40 r x m ((j : ℕ) + 1) := by
  ext i l
  by_cases hij : i = j.castSucc
  · subst hij
    rw [Matrix.transvection_mul_apply_same]
    simp only [IsMatrixLePred40, Fin.val_castSucc, Fin.val_succ, le_refl, ↓reduceIte,
      show ¬ ((j : ℕ) + 1 ≤ j) from by omega, ↓reduceIte]
    simp only [IsMatrixLePred36, Fin.val_castSucc, Fin.val_succ]
    have e1 : min m ((j : ℕ) + 1) = m := by omega
    have e2 : min (m + 1) ((j : ℕ) + 1) = m + 1 := by omega
    have matrix_linear_eq_lem_9940 : min (m + 1) ((j : ℕ) + 1 + 1) = m + 1 := by omega
    rw [e1, e2, matrix_linear_eq_lem_9940]
    by_cases hjl : (j : ℕ) ≤ l
    · rcases Nat.eq_or_lt_of_le hjl with h | h
      · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
        simp [← h]
      · have hn : (j : ℕ) + 1 ≤ l := by omega
        obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - j = k + 1 := ⟨(l : ℕ) - j - 1, by omega⟩
        have hk' : (l : ℕ) - ((j : ℕ) + 1) = k := by omega
        rw [if_pos hjl, if_pos hjl, if_pos hn, hk, hk', Nat.multichoose_succ_succ]
        push_cast
        ring
    · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
      simp [hjl, hn]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hij]
    simp only [IsMatrixLePred40]
    have : ((j : ℕ) ≤ i) ↔ ((j : ℕ) + 1 ≤ i) := by
      constructor
      · intro h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact absurd (Fin.ext (by simp [h'])) hij
        · omega
      · intro h; omega
    by_cases h : (j : ℕ) + 1 ≤ i
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem combinatorics_graph_prop_of_matrix_lem_28 (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (matrix_linear_mem_of_ideal_lem_42 : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (matrixDef_820 r x) := by
  have h_le_hyp_14032 : ∀ m, m ≤ r → Q (IsMatrixLePred36 r x m) → Q (IsMatrixLePred36 r x (m + 1)) := by
    intro m h_le_hyp_10594 hm
    have key : ∀ d, m + d ≤ r → Q (IsMatrixLePred40 r x m (r - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa [combinatorics_graph_eq_lem_4642] using hm
      | succ d ih =>
        intro hd
        have hlt : r - (d + 1) < r := by omega
        have core_arithmetic_exists_lem_630 := combinatorics_graph_eq_lem_1020 r x m ⟨r - (d + 1), hlt⟩ (by simp; omega)
        have e : r - (d + 1) + 1 = r - d := by omega
        simp only at core_arithmetic_exists_lem_630
        rw [e] at core_arithmetic_exists_lem_630
        rw [core_arithmetic_exists_lem_630]
        exact matrix_linear_mem_of_ideal_lem_42 _ _ x (ih (by omega))
    have := key (r - m) (by omega)
    rwa [show r - (r - m) = m by omega, combinatorics_graph_eq_lem_150] at this
  have core_arithmetic_eq_lem_7230 : ∀ m, m ≤ r + 1 → Q (IsMatrixLePred36 r x m) := by
    intro m
    induction m with
    | zero => intro _; rw [matrix_abs_le_lem_30]; exact h1
    | succ m ih => intro hm; exact h_le_hyp_14032 m (by omega) (ih (by omega))
  rw [← combinatorics_graph_eq_lem_2990]
  exact core_arithmetic_eq_lem_7230 (r + 1) le_rfl

end ArtinDedekindLSeries.ConvexMeasureNs188.CombinatoricsGraphNs286
