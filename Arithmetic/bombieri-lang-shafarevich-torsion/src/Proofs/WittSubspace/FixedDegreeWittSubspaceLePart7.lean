import Proofs.WittSubspace.FixedDegreeDefsFinPlace6

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix
open scoped Classical

namespace WittSubspaceNs638

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem witt_subspace_le_of_matrix_lem_4 {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem witt_subspace_prop_of_matrix_lem_22 {U V : Matrix (Fin n) (Fin n) F} (hU : IsMatrixDetFinPlaceLePred w U)
    (hV : IsMatrixDetFinPlaceLePred w V) : IsMatrixDetFinPlaceLePred w (U * V) :=
  ⟨witt_subspace_le_of_matrix_lem_4 w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem matrix_prop_lem_62 (σ : Equiv.Perm (Fin n)) :
    IsMatrixDetFinPlaceLePred w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrixDef_476 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def IsMatrixEqZeroPred2 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem witt_subspace_prop_lem_1036 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    IsMatrixDetFinPlaceLePred w (matrixDef_476 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrixDef_476, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [matrixDef_476]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrixDef_476, hij'.ne, hj]

theorem witt_subspace_prop_lem_60 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    IsMatrixDetFinPlaceLePred w (IsMatrixEqZeroPred2 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [IsMatrixEqZeroPred2, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [IsMatrixEqZeroPred2]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [IsMatrixEqZeroPred2, hij'.ne', hi]

theorem matrix_le_lem_188 : IsMatrixDetFinPlaceLePred w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem witt_subspace_le_lem_1072 {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem matrix_eq_lem_2116 (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    matrixDef_476 (fun i => -(C i 0 / C 0 0)) * C * IsMatrixEqZeroPred2 (fun k => -(C 0 k / C 0 0)) =
      matrixMatrixDef_38 (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixDef_476, IsMatrixEqZeroPred2, matrixMatrixDef_38,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end WittSubspaceNs638

open WittSubspaceNs638 in
theorem witt_subspace_eq_lem_1156 : WittSubspaceNs638 := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, matrix_le_lem_188 w, matrix_le_lem_188 w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [matrixMatrixDef_38, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with h_step_hyp_33144
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [h_step_hyp_33144, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have val_fld_5594 : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have h_step_hyp_22746 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, val_fld_5594]; exact hmax (σ i, τ k)
  have h_mem_hyp_2558 : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := val_fld_5594 ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (h_step_hyp_22746 i k) (apply_nonneg w _)
  refine ⟨matrixDef_476 (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * IsMatrixEqZeroPred2 (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    witt_subspace_prop_of_matrix_lem_22 w (witt_subspace_prop_lem_1036 w _ fun i => hquot i 0) (matrix_prop_lem_62 w σ),
    witt_subspace_prop_of_matrix_lem_22 w (matrix_prop_lem_62 w τ) (witt_subspace_prop_lem_60 w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← matrix_eq_lem_2116 C hp, h_step_hyp_33144]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (h_mem_hyp_2558 _ _) ?_)
    rw [map_neg_eq_map]
    exact witt_subspace_le_lem_1072 w (h_mem_hyp_2558 _ _) (h_step_hyp_22746 _ _)

end Arithmetic2.FixedDegree
