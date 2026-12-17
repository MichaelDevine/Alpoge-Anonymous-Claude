module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Matrix.MatrixMod27
public import Proofs.Polynomial.PolyMatrixDetEq27

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private theorem finset_sum_mem_lem_70 (s v : R) (a b n : ℕ) (hb : b < n) :
    ∑ k ∈ Finset.range n, ((k.choose a : ℕ) : R) * s ^ (k - a) * (((b.choose k : ℕ) : R) * v ^ (b - k)) =
      ((b.choose a : ℕ) : R) * (s + v) ^ (b - a) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Nat.choose_eq_zero_of_lt hab, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k a with hk | hk
    · rw [Nat.choose_eq_zero_of_lt hk]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : b < k)]
      simp
  · have h_step_12338 : ∀ k ∈ Finset.range n,
        ((k.choose a : ℕ) : R) * s ^ (k - a) * (((b.choose k : ℕ) : R) * v ^ (b - k)) =
          if a ≤ k then ((b.choose a : ℕ) : R) *
            ((((b - a).choose (k - a) : ℕ) : R) * s ^ (k - a) * v ^ ((b - a) - (k - a))) else 0 := by
      intro k _
      split_ifs with hk
      · rcases le_or_gt k b with aux_sym_8713 | aux_sym_8713
        · have hc := Nat.choose_mul (n := b) hk
          have hc' : ((k.choose a : ℕ) : R) * ((b.choose k : ℕ) : R) =
              ((b.choose a : ℕ) : R) * (((b - a).choose (k - a) : ℕ) : R) := by
            have e := congrArg (Nat.cast : ℕ → R) hc
            push_cast at e
            linear_combination e
          have aux_sym_6589 : b - k = (b - a) - (k - a) := by omega
          rw [aux_sym_6589]
          linear_combination (s ^ (k - a) * v ^ ((b - a) - (k - a))) * hc'
        · rw [Nat.choose_eq_zero_of_lt aux_sym_8713, Nat.choose_eq_zero_of_lt (by omega : b - a < k - a)]
          simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < a)]
        simp
    rw [Finset.sum_congr rfl h_step_12338, ← Finset.sum_range_add_sum_Ico _ (by omega : a ≤ n)]
    rw [Finset.sum_eq_zero (fun k hk => if_neg (by simp at hk; omega)), zero_add,
      Finset.sum_Ico_eq_sum_range]
    have h_step_55321 : ∀ m ∈ Finset.range (n - a),
        (if a ≤ a + m then ((b.choose a : ℕ) : R) *
          ((((b - a).choose (a + m - a) : ℕ) : R) * s ^ (a + m - a) * v ^ ((b - a) - (a + m - a))) else 0) =
          ((b.choose a : ℕ) : R) * ((((b - a).choose m : ℕ) : R) * s ^ m * v ^ ((b - a) - m)) := by
      intro m _
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl h_step_55321, ← Finset.mul_sum, add_pow]
    congr 1
    symm
    calc ∑ m ∈ Finset.range (b - a + 1), s ^ m * v ^ (b - a - m) * (((b - a).choose m : ℕ) : R)
        = ∑ m ∈ Finset.range (b - a + 1), (((b - a).choose m : ℕ) : R) * s ^ m * v ^ ((b - a) - m) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          apply Finset.sum_subset
          · intro m hm
            simp only [Finset.mem_range] at hm ⊢
            omega
          · intro m _ hm
            simp only [Finset.mem_range, not_lt] at hm
            rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp

theorem aux_eq_lem_11843 (s v : R) : matrixDef_314 r s * matrixDef_314 r v = matrixDef_314 r (s + v) := by
  ext i l
  rw [Matrix.mul_apply]
  simp only [matrixDef_314]
  rw [Fin.sum_univ_eq_sum_range (fun k => (((k.choose (i : ℕ)) : ℕ) : R) * s ^ (k - (i : ℕ)) *
    ((((l : ℕ).choose k : ℕ) : R) * v ^ ((l : ℕ) - k))) (r + 1)]
  exact finset_sum_mem_lem_70 s v i l (r + 1) l.isLt

theorem aux_eq_lem_9915 : matrixDef_314 r (0 : R) = 1 := by
  ext i l
  simp only [matrixDef_314, Matrix.one_apply]
  rcases lt_trichotomy (l : ℕ) i with h | h | h
  · rw [Nat.choose_eq_zero_of_lt h, if_neg (by intro e; subst e; omega)]
    simp
  · have e : i = l := Fin.ext h.symm
    subst e
    simp
  · rw [if_neg (by intro e; subst e; omega), zero_pow (Nat.sub_ne_zero_of_lt h)]
    simp

theorem aux_eq_lem_12580 (s : R) : (matrixDef_314 r s).BlockTriangular id ∧ ∀ i, matrixDef_314 r s i i = 1 := by
  constructor
  · intro i j hij
    simp only [matrixDef_314]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]
    simp
  · intro i
    simp [matrixDef_314]

theorem det_eq_lem_36 (s : R) : (matrixDef_314 r s).det = 1 := by
  obtain ⟨h1, h2⟩ := aux_eq_lem_12580 r s
  rw [Matrix.det_of_upperTriangular h1]
  simp [h2]

theorem of_matrix_lem_291 (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (aux_sym_4717 : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (matrixDef_314 r x) :=
  MatrixNs.of_matrix_lem_340 r Q h1 aux_sym_4717 x

theorem aux_lem_27165 (s : R) :
    matrixDef_314 r 1 * diagonal (fun l : Fin (r + 1) => s ^ (l : ℕ)) =
      diagonal (fun i : Fin (r + 1) => s ^ (i : ℕ)) * matrixDef_314 r s := by
  ext i l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [matrixDef_314, one_pow, mul_one]
  rcases le_or_gt (i : ℕ) l with h | h
  · rw [show s ^ (l : ℕ) = s ^ (i : ℕ) * s ^ ((l : ℕ) - i) by rw [← pow_add, Nat.add_sub_cancel' h]]
    ring
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

theorem matrix_det_eq_lem_5 (u v : R) (huv : IsUnit (u - v)) :
    ∃ C T₁ T₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R, IsUnit C.det ∧
      matrixDef_314 r v = T₁ * C ∧ (matrixDef_314 r u).submatrix Fin.rev id = T₂ * C ∧
      T₁.BlockTriangular OrderDual.toDual ∧ (∀ i, IsUnit (T₁ i i)) ∧
      T₂.BlockTriangular id ∧ ∀ i, IsUnit (T₂ i i) :=
  PolyMatrixNs34.matrix_det_eq_lem_112 r u v huv

theorem matrix_eq_lem_206 (v : R) :
    ∃ T₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R, (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = T₂ * matrixDef_314 r v ∧
      T₂.BlockTriangular id ∧ ∀ i, IsUnit (T₂ i i) := by
  refine ⟨matrixDef_314 r (-v), ?_, (aux_eq_lem_12580 r (-v)).1, fun i => ?_⟩
  · rw [aux_eq_lem_11843, neg_add_cancel, aux_eq_lem_9915]
  · rw [(aux_eq_lem_12580 r (-v)).2 i]
    exact isUnit_one

theorem sum_lem_137 (s : R) (Z : Fin (r + 1) → R) (i : Fin (r + 1)) :
    aux_sym_8814 s Z i = ∑ l : Fin (r + 1), ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i) * Z l := by
  simp only [aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314]

end aux_sym_10207.AuxNs829
