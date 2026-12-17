module
public import Proofs.Measure.MeasureMatrixZmod11

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MatrixNs
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private def matrixDef_331 (x : R) (m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if (i : ℕ) ≤ l then ((Nat.multichoose (min m ((i : ℕ) + 1)) ((l : ℕ) - i) : ℕ) : R) *
    x ^ ((l : ℕ) - i) else 0

private def matrixDef_348 (x : R) (m j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if j ≤ (i : ℕ) then matrixDef_331 r x (m + 1) i l else matrixDef_331 r x m i l

private lemma aux_sym_9471 (x : R) : matrixDef_331 r x 0 = 1 := by
  ext i l
  simp only [matrixDef_331, Matrix.one_apply, Nat.zero_min]
  by_cases aux_sym_5033 : (i : ℕ) ≤ l
  · rw [if_pos aux_sym_5033]
    rcases Nat.eq_or_lt_of_le aux_sym_5033 with h | h
    · have : i = l := Fin.ext h
      subst this
      simp
    · obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - i = k + 1 := ⟨(l : ℕ) - i - 1, by omega⟩
      have aux_sym_8036 : i ≠ l := fun h' => by subst h'; omega
      rw [hk, Nat.multichoose_zero_succ, if_neg aux_sym_8036]
      simp
  · rw [if_neg aux_sym_5033]
    have aux_sym_8036 : i ≠ l := fun h' => by subst h'; omega
    rw [if_neg aux_sym_8036]

private lemma aux_eq_lem_8082 (x : R) : matrixDef_331 r x (r + 1) = matrixDef_314 r x := by
  ext i l
  simp only [matrixDef_331, matrixDef_314]
  have hi : min (r + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := Nat.min_eq_right (by have := i.isLt; omega)
  rw [hi]
  by_cases aux_sym_5033 : (i : ℕ) ≤ l
  · rw [if_pos aux_sym_5033, Nat.multichoose_eq]
    have h1 : (i : ℕ) + 1 + ((l : ℕ) - i) - 1 = l := by omega
    rw [h1, Nat.choose_symm aux_sym_5033]
  · rw [if_neg aux_sym_5033, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma aux_sym_8193 (x : R) (m : ℕ) : matrixDef_348 r x m r = matrixDef_331 r x m := by
  ext i l
  simp only [matrixDef_348]
  split_ifs with h
  · have hi : (i : ℕ) = r := by have := i.isLt; omega
    simp only [matrixDef_331]
    by_cases aux_sym_5033 : (i : ℕ) ≤ l
    · have hl : (l : ℕ) - i = 0 := by have := l.isLt; omega
      simp [aux_sym_5033, hl]
    · simp [aux_sym_5033]
  · rfl

private lemma aux_eq_lem_535 (x : R) (m : ℕ) : matrixDef_348 r x m m = matrixDef_331 r x (m + 1) := by
  ext i l
  simp only [matrixDef_348]
  split_ifs with h
  · rfl
  · simp only [matrixDef_331]
    have h1 : min m ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    have h2 : min (m + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    rw [h1, h2]

private lemma aux_eq_lem_3161 (x : R) (m : ℕ) (j : Fin r) (h_step_13601 : m ≤ (j : ℕ)) :
    matrixDef_348 r x m j = transvection j.castSucc j.succ x * matrixDef_348 r x m ((j : ℕ) + 1) := by
  ext i l
  by_cases hij : i = j.castSucc
  · subst hij
    rw [Matrix.transvection_mul_apply_same]
    simp only [matrixDef_348, Fin.val_castSucc, Fin.val_succ, le_refl, ↓reduceIte,
      show ¬ ((j : ℕ) + 1 ≤ j) from by omega, ↓reduceIte]
    simp only [matrixDef_331, Fin.val_castSucc, Fin.val_succ]
    have e1 : min m ((j : ℕ) + 1) = m := by omega
    have e2 : min (m + 1) ((j : ℕ) + 1) = m + 1 := by omega
    have aux_sym_7858 : min (m + 1) ((j : ℕ) + 1 + 1) = m + 1 := by omega
    rw [e1, e2, aux_sym_7858]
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
    simp only [matrixDef_348]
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

theorem of_matrix_lem_340 (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (aux_sym_4717 : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (matrixDef_314 r x) := by
  have h_step_50733 : ∀ m, m ≤ r → Q (matrixDef_331 r x m) → Q (matrixDef_331 r x (m + 1)) := by
    intro m h_step_37784 hm
    have key : ∀ d, m + d ≤ r → Q (matrixDef_348 r x m (r - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa [aux_sym_8193] using hm
      | succ d ih =>
        intro hd
        have hlt : r - (d + 1) < r := by omega
        have aux_sym_5024 := aux_eq_lem_3161 r x m ⟨r - (d + 1), hlt⟩ (by simp; omega)
        have e : r - (d + 1) + 1 = r - d := by omega
        simp only at aux_sym_5024
        rw [e] at aux_sym_5024
        rw [aux_sym_5024]
        exact aux_sym_4717 _ _ x (ih (by omega))
    have := key (r - m) (by omega)
    rwa [show r - (r - m) = m by omega, aux_eq_lem_535] at this
  have aux_sym_3246 : ∀ m, m ≤ r + 1 → Q (matrixDef_331 r x m) := by
    intro m
    induction m with
    | zero => intro _; rw [aux_sym_9471]; exact h1
    | succ m ih => intro hm; exact h_step_50733 m (by omega) (ih (by omega))
  rw [← aux_eq_lem_8082]
  exact aux_sym_3246 (r + 1) le_rfl

end aux_sym_10207.AuxNs829.MatrixNs
