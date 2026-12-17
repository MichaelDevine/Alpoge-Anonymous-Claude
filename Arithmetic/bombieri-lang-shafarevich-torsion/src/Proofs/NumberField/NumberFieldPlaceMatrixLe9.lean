import Proofs.NumberField.NumberFieldPlaceMatrix5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix
open scoped Classical

namespace AuxNs3787

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem le_of_matrix_lem_26 {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem of_matrix_lem_178 {U V : Matrix (Fin n) (Fin n) F} (hU : placeMatrixDetDef_5 w U)
    (hV : placeMatrixDetDef_5 w V) : placeMatrixDetDef_5 w (U * V) :=
  ⟨le_of_matrix_lem_26 w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem matrix_lem_114 (σ : Equiv.Perm (Fin n)) :
    placeMatrixDetDef_5 w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrixDef_180 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def auxDef_5909 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem aux_lem_33388 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    placeMatrixDetDef_5 w (matrixDef_180 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrixDef_180, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [matrixDef_180]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrixDef_180, hij'.ne, hj]

theorem aux_lem_1882 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    placeMatrixDetDef_5 w (auxDef_5909 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [auxDef_5909, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [auxDef_5909]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [auxDef_5909, hij'.ne', hi]

theorem matrix_lem_106 : placeMatrixDetDef_5 w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem aux_le_lem_8625 {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem matrix_lem_99 (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    matrixDef_180 (fun i => -(C i 0 / C 0 0)) * C * auxDef_5909 (fun k => -(C 0 k / C 0 0)) =
      matrixDef_28 (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixDef_180, auxDef_5909, matrixDef_28,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end AuxNs3787

open AuxNs3787 in
theorem aux_lem_11195 : AuxNs3787 := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, matrix_lem_106 w, matrix_lem_106 w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [matrixDef_28, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with h_step_29206
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [h_step_29206, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have aux_sym_9176 : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have h_step_20122 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, aux_sym_9176]; exact hmax (σ i, τ k)
  have h_step_33049 : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := aux_sym_9176 ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (h_step_20122 i k) (apply_nonneg w _)
  refine ⟨matrixDef_180 (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * auxDef_5909 (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    of_matrix_lem_178 w (aux_lem_33388 w _ fun i => hquot i 0) (matrix_lem_114 w σ),
    of_matrix_lem_178 w (matrix_lem_114 w τ) (aux_lem_1882 w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← matrix_lem_99 C hp, h_step_29206]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (h_step_33049 _ _) ?_)
    rw [map_neg_eq_map]
    exact aux_le_lem_8625 w (h_step_33049 _ _) (h_step_20122 _ _)

end aux_sym_5167.AuxNs1036
