module

public import Proofs.Measure.MeasureIntegralPoly4
public import Proofs.Matrix.MatrixEnnrealNnrealEq2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
open AuxStruct26 AuxStruct26.Sub

theorem aux_sym_6670 (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    aux_sym_47 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [aux_sym_9294]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem poly_eq_lem_30 (q : ℕ) (x : Fin q → M.W) :
    aux_sym_47 M.W (polyMatrixCoeffDef_3 (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [aux_sym_9294]
  simp only [polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixDef_212 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_3864 g q ⊓ aux_sym_3244 fun i : Fin q => X i)

theorem aux_eq_zero_lem_1605 (X : ℕ → M.Sub Unit) : 𝔟.matrixDef_212 g 0 X = 0 := by
  rw [matrixDef_212, aux_eq_lem_13290 (_ ⊓ _) ⊥, aux_sym_3844.aux_eq_zero_lem_1398]

theorem eq_of_det_lem_16 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.matrixDef_212 g (q + 1) X = 𝔟.matrixDef_212 g q X + 𝔟.aux_sym_332 := by
  have pre : (aux_sym_3244 fun i : Fin (q + 1) => X i) = (aux_sym_3244 fun i : Fin q => X i).aux_sym_254 (trunc K q (q + 1)) := by
    refine aux_eq_lem_16641 fun x => ?_
    simp only [Sub.iff_of_matrix_lem, aux_iff_lem_857, aux_sym_6670, Fin.forall_fin_succ', Fin.val_last, h, Sub.aux_lem_554, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have aux_sym_545 := aux_sym_3844.eq_of_matrix_lem_354 (trunc K q (q + 1)) (𝔟.aux_sym_3864 g (q + 1))
  rw [𝔟.aux_eq_lem_2829 hg q.le_succ, 𝔟.aux_eq_lem_8157 hg, 𝔟.aux_eq_lem_8157 hg] at aux_sym_545
  rw [matrixDef_212, matrixDef_212, aux_sym_3844.eq_of_matrix_lem_354 (trunc K q (q + 1)), pre, eq_of_matrix_lem_378, 𝔟.aux_eq_lem_2829 hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.aux_lem_427 _ bot_le)]
  push_cast at aux_sym_545
  linarith

theorem eq_of_det_lem_56 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.matrixDef_212 g (q + 1) X = 𝔟.matrixDef_212 g q fun i => X (i + 1) := by
  rw [matrixDef_212, matrixDef_212, ← aux_sym_3844.eq_of_matrix_lem_640 (eq_of_poly_lem_5 (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.aux_eq_lem_10961 hg q 1, inf_comm (Sub.aux_sym_254 _ _), eq_of_matrix_lem_378, inf_comm]
  congr 2
  refine aux_eq_lem_16641 fun x => ?_
  simp only [Sub.aux_sym_206, aux_iff_lem_857, poly_eq_lem_30, Fin.forall_fin_succ, Fin.val_zero, h, Sub.aux_sym_334, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem eq_of_det_lem_49 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.matrixDef_212 g (q + n) X = 𝔟.matrixDef_212 g q X + n * 𝔟.aux_sym_332 := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.eq_of_det_lem_16 hg (h _ (by omega)), ih]; push_cast; ring

theorem eq_of_det_lem_45 (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.matrixDef_212 g (q + n) X = 𝔟.matrixDef_212 g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.eq_of_det_lem_56 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem eq_of_det_lem_28 (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.matrixDef_212 g 1 X = aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, aux_sym_47 M.W (aux_sym_271 K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [aux_sym_9294, aux_sym_271]
  have ker : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (aux_sym_271 K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.iff_of_matrix_lem, co] at hx
    exact Sub.aux_sym_334.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.aux_sym_334.1 hx) ())
  rw [matrixDef_212, ← aux_sym_3844.eq_of_matrix_lem_640 ker, ← 𝔟.aux_eq_lem_3651 hg, ← eq_of_matrix_lem_378]
  congr 3
  exact aux_eq_lem_16641 fun x => by simp [aux_iff_lem_857, co]

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
