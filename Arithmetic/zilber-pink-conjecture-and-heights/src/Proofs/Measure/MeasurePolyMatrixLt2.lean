module
public import Proofs.Measure.MeasureIntegralPoly7
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq9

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
  · rw [Fintype.sum_eq_single ⟨i, h⟩ fun j hj => ?_] <;> simp [trunc]
    exact fun e => absurd (Fin.ext e.symm) hj
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem poly_eq_lem_30 (q : ℕ) (x : Fin q → M.W) :
    aux_sym_47 M.W (polyMatrixCoeffDef_3 (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [aux_sym_9294, polyMatrixCoeffDef_3, Polynomial.coeff_X_pow, Fin.val_eq_val]

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixDef_212 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_3864 g q ⊓ aux_sym_3244 fun i : Fin q => X i)

theorem aux_eq_zero_lem_1605 (X : ℕ → M.Sub Unit) : 𝔟.matrixDef_212 g 0 X = 0 := by
  rw [matrixDef_212, AuxStruct26.Sub.aux_eq_lem_13290 (_ ⊓ _) ⊤, aux_sym_3844.aux_eq_lem_930]
  simp

theorem eq_of_det_lem_16 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.matrixDef_212 g (q + 1) X = 𝔟.matrixDef_212 g q X + 𝔟.aux_sym_332 := by
  have hD : (aux_sym_3244 fun i : Fin (q + 1) => X i) =
      (aux_sym_3244 fun i : Fin q => X i).aux_sym_254 (trunc K q (q + 1)) := by
    refine AuxStruct26.Sub.aux_eq_lem_16641 fun x => ?_
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_iff_lem_857, aux_iff_lem_857, Fin.forall_fin_succ']
    simp [aux_sym_6670, h]
    rfl
  have aux_sym_5952 := aux_sym_3844.eq_of_matrix_lem_354 (trunc K q (q + 1)) (𝔟.aux_sym_3864 g (q + 1))
  rw [𝔟.aux_eq_lem_2829 hg q.le_succ, 𝔟.aux_eq_lem_8157 hg, 𝔟.aux_eq_lem_8157 hg] at aux_sym_5952
  unfold matrixDef_212
  rw [hD, aux_sym_3844.eq_of_matrix_lem_354 (trunc K q (q + 1)) (𝔟.aux_sym_3864 g (q + 1) ⊓ _), AuxStruct26.Sub.eq_of_matrix_lem_378,
    𝔟.aux_eq_lem_2829 hg q.le_succ, inf_assoc, ← AuxStruct26.Sub.eq_of_matrix_lem_9, inf_bot_eq]
  push_cast at aux_sym_5952
  linarith

theorem eq_of_det_lem_56 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.matrixDef_212 g (q + 1) X = 𝔟.matrixDef_212 g q fun i => X (i + 1) := by
  have hinj : AuxStruct26.Sub.aux_sym_254 (polyMatrixCoeffDef_3 (Polynomial.X ^ 1 : K[X]) q (q + 1)) (⊥ : M.Sub (Fin (q + 1))) =
      ⊥ :=
    eq_bot_iff.2 fun x hx => AuxStruct26.Sub.aux_sym_334.2 <| funext fun i => by
      simpa only [poly_eq_lem_30, Fin.cons_succ, Pi.zero_apply] using congrFun (AuxStruct26.Sub.aux_sym_334.1 hx) i.succ
  have hD : (aux_sym_3244 fun i : Fin q => X (i + 1)) =
      (aux_sym_3244 fun i : Fin (q + 1) => X i).aux_sym_254 (polyMatrixCoeffDef_3 (Polynomial.X ^ 1 : K[X]) q (q + 1)) := by
    refine AuxStruct26.Sub.aux_eq_lem_16641 fun x => ?_
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_iff_lem_857, aux_iff_lem_857, poly_eq_lem_30, Fin.forall_fin_succ]
    simp
    exact fun _ => (X 0).1.zero_mem
  have hle : (aux_sym_3244 fun i : Fin (q + 1) => X i) ≤
      AuxStruct26.Sub.map (polyMatrixCoeffDef_3 (Polynomial.X ^ 1 : K[X]) q (q + 1)) ⊤ := fun y hy => by
    have h0 : (fun _ : Unit => y 0) = 0 := by simpa [h, AuxStruct26.Sub.aux_sym_334] using (aux_iff_lem_857 _ _).1 hy 0
    replace h0 : y 0 = 0 := congrFun h0 ()
    exact ⟨Fin.tail y, AuxStruct26.Sub.aux_lem_554 _, by rw [poly_eq_lem_30, ← h0, Fin.cons_self_tail]⟩
  unfold matrixDef_212
  rw [hD, ← 𝔟.aux_eq_lem_10961 hg q 1, ← AuxStruct26.Sub.eq_of_matrix_lem_9, ← aux_sym_3844.eq_of_matrix_lem_640 hinj,
    AuxStruct26.Sub.aux_eq_lem_36, inf_eq_right.2 (inf_le_right.trans hle)]

theorem eq_of_det_lem_49 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.matrixDef_212 g (q + n) X = 𝔟.matrixDef_212 g q X + n * 𝔟.aux_sym_332 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.eq_of_det_lem_16 hg (h _ (by omega)), ih]
    push_cast
    ring

theorem eq_of_det_lem_45 (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.matrixDef_212 g (q + n) X = 𝔟.matrixDef_212 g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, 𝔟.eq_of_det_lem_56 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    simp only [add_assoc]

theorem eq_of_det_lem_28 (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.matrixDef_212 g 1 X = aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X 0) := by
  have hact (x : Fin 1 → M.W) : aux_sym_47 M.W (aux_sym_271 K 1 0) x = fun _ => x 0 := by
    funext u
    simp [aux_sym_9294, aux_sym_271]
  have hinj : AuxStruct26.Sub.aux_sym_254 (aux_sym_271 K 1 0) (⊥ : M.Sub Unit) = ⊥ := eq_bot_iff.2 fun x hx =>
    AuxStruct26.Sub.aux_sym_334.2 (funext fun i => by
      simpa [hact, Subsingleton.elim i 0] using congrFun (AuxStruct26.Sub.aux_sym_334.1 hx) ())
  have hD : (aux_sym_3244 fun i : Fin 1 => X i) = (X 0).aux_sym_254 (aux_sym_271 K 1 0) :=
    AuxStruct26.Sub.aux_eq_lem_16641 fun x => by simp [aux_iff_lem_857, hact, Fin.forall_fin_one]
  unfold matrixDef_212
  rw [← aux_sym_3844.eq_of_matrix_lem_640 hinj, hD, AuxStruct26.Sub.eq_of_matrix_lem_378, 𝔟.aux_eq_lem_3651 hg]

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
