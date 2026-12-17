module

public import Proofs.MvPolynomial.MvpolyPolyMatrix12
public import Proofs.Polynomial.PolyMatrixFinset3
public import Proofs.Polynomial.PolyMatrixDetLt

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs1156
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {n : ℕ}

def aux_sym_3864 (H : Matrix (Fin 3) (Fin 3) K) : AuxNs2070 K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem aux_lem_29671 (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : aux_sym_3864 H (aux_sym_378 l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [aux_sym_3864, aux_sym_378, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem poly_coeff_le_of_matrix_lem_2 (H : Matrix (Fin 3) (Fin 3) K) (F : AuxNs2070 K) (d : ℕ) :
    ((aux_sym_3864 H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [aux_sym_3864, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, aux_sym_3864, MvPolynomial.aeval_X, ← aux_sym_3864, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev AuxNs536 (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def matrixCoeffDef_2 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → AuxNs2070 K) : Matrix (AuxNs536 q) ι K := fun a j =>
  ((aux_sym_3864 H (f j)).coeff a.1).coeff a.2
def matrixDef_8 (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (AuxNs536 q) (aux_sym_87 n) K := matrixCoeffDef_2 H q fun m => aux_sym_176 K m.1

theorem eq_of_matrix_lem_360 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → AuxNs2070 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : matrixDef_8 H q n * matrixCoeffFinsuppDef f n = matrixCoeffDef_2 H q f := by
  ext a j
  exact coeff_finsupp_eq_of_linear_map_lem (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (aux_sym_3864 H).toLinearMap) (hf j)

def aux_sym_6678 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (AuxNs536 q) :=
  AuxNs777.iInfDef_4 (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : AuxNs536 q)) fun d => A (d + 1)

theorem aux_iff_lem_1735 {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (aux_sym_6678 q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := AuxNs777.aux_iff_lem_922 _

theorem finset_sum_eq_lem_119 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    auxDef_3518 (aux_sym_6678 q A) = ∑ d ∈ Finset.range q, auxDef_3518 (A (d + 1)) := by
  rw [aux_sym_6678, sum_eq_lem_432 Function.bijective_id, Finset.sum_range fun d => auxDef_3518 (A (d + 1))]

theorem i_inf_eq_lem_9 {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, aux_sym_6678 q (A v) = aux_sym_6678 q fun e => ⨅ v, A v e :=
  aux_eq_lem_16641 fun _ => by simp only [AuxNs777.i_inf_iff_lem, aux_iff_lem_1735]; exact forall_comm

theorem poly_coeff_lt_of_matrix_lem {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : AuxNs2070 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (aux_sym_3864 H (aux_sym_378 l ^ j * F)).coeff d = polyMatrixDef_9 g 0 ^ j * f := by
  have e : aux_sym_3864 H (aux_sym_378 l) = C (polyMatrixDef_9 g 0) * C (C c) * X := by
    simp only [aux_lem_29671, hl, polyMatrixDef_9, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (poly_coeff_le_of_matrix_lem_2 H F (d - j))
    exact AuxNs231.lt_of_poly_lem_9 (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem le_of_matrix_det_lem_45 {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (matrixDef_254 g z R n).map (matrixDef_8 H q n) ≤ aux_sym_6678 q (AuxNs231.aux_sym_140 g' fun j => z.step (R - j)) := by
  rw [matrixDef_254, AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_lem_772, eq_of_matrix_lem_360 H q (of_matrix_lem_14 g)]
  rintro _ ⟨x, hx, rfl⟩
  refine aux_iff_lem_1735.2 fun d => ?_
  have e : (fun i => aux_sym_47 M.W (matrixCoeffDef_2 H q fun m : aux_sym_87 n => matrixProdDef_3 g m.1) x ⟨d, i⟩) =
      ∑ m : aux_sym_87 n, AuxNs231.aux_sym_317 (d + 1) ((aux_sym_3864 H (matrixProdDef_3 g m.1)).coeff d) (x m) := by
    funext i
    rw [aux_sym_9294, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := poly_coeff_lt_of_matrix_lem hl (m.1 0) (aux_sym_378 (g 1) ^ m.1 1 * aux_sym_378 (g 2) ^ m.1 2) d
  rw [matrixProdDef_3, Fin.prod_univ_three, mul_assoc, e]
  refine AuxNs231.mem_of_poly_matrix_lem hg' _ (fun r hr => z.anti ?_ ((aux_iff_lem_857 _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end AuxNs1156
end aux_sym_4249.aux_sym_1256
