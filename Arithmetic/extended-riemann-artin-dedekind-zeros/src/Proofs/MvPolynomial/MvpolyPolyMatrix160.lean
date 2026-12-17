module
public import Proofs.MvPolynomial.MvpolyPolyMatrix159
public import Proofs.Polynomial.PolyMatrixEnnreal
public import Proofs.Polynomial.PolyMatrixDetLt5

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
  simp only [aux_sym_3864, aux_sym_378, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem poly_coeff_le_lem_52 {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) (d : ℕ) : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx => natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem poly_coeff_le_of_matrix_lem_2 (H : Matrix (Fin 3) (Fin 3) K) (F : AuxNs2070 K) (d : ℕ) :
    ((aux_sym_3864 H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [aux_sym_3864, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine poly_coeff_le_lem_52 hp (fun e => ?_) d
    rcases e with _ | _ | e <;> simp [aux_sym_3864]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

abbrev AuxNs536 (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def matrixCoeffDef_2 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → AuxNs2070 K) : Matrix (AuxNs536 q) ι K := fun a j =>
  ((aux_sym_3864 H (f j)).coeff a.1).coeff a.2
def matrixDef_8 (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (AuxNs536 q) (aux_sym_87 n) K := matrixCoeffDef_2 H q fun m => aux_sym_176 K m.1

theorem eq_of_matrix_lem_360 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → AuxNs2070 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : matrixDef_8 H q n * matrixCoeffFinsuppDef f n = matrixCoeffDef_2 H q f := by
  ext a j
  conv_rhs => rw [matrixCoeffDef_2, coeff_sum_eq_lem_26 (hf j)]
  simp only [Matrix.mul_apply, matrixDef_8, matrixCoeffDef_2, matrixCoeffFinsuppDef, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def aux_sym_6678 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (AuxNs536 q) :=
  AuxNs777.iInfDef_4 (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : AuxNs536 q)) fun d => A (d + 1)

theorem aux_iff_lem_1735 {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (aux_sym_6678 q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  AuxNs777.aux_iff_lem_922 _

theorem finset_sum_eq_lem_119 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    auxDef_3518 (aux_sym_6678 q A) = ∑ d ∈ Finset.range q, auxDef_3518 (A (d + 1)) := by
  rw [aux_sym_6678, sum_eq_lem_432 (f := fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : AuxNs536 q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d => auxDef_3518 (A (d + 1))) q

theorem i_inf_eq_lem_9 {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, aux_sym_6678 q (A v) = aux_sym_6678 q fun e => ⨅ v, A v e := by
  simp only [aux_sym_6678, AuxNs777.iInfDef_4, aux_sym_3844.i_inf_eq_lem]; exact iInf_comm

theorem poly_coeff_lt_of_matrix_lem {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : AuxNs2070 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (aux_sym_3864 H (aux_sym_378 l ^ j * F)).coeff d = polyMatrixDef_9 g 0 ^ j * f := by
  have aux_sym_8385 : aux_sym_3864 H (aux_sym_378 l) = X * C (C c * polyMatrixDef_9 g 0) := by
    rw [aux_lem_29671, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, aux_sym_8385, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with h_step_4516
  · refine ⟨C (c ^ j) * (aux_sym_3864 H F).coeff (d - j), AuxNs231.lt_of_poly_lem_9 ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := poly_coeff_le_of_matrix_lem_2 H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

theorem le_of_matrix_det_lem_45 {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (matrixDef_254 g z R n).map (matrixDef_8 H q n) ≤ aux_sym_6678 q (AuxNs231.aux_sym_140 g' fun j => z.step (R - j)) := by
  rw [matrixDef_254, AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_lem_772, eq_of_matrix_lem_360 H q fun m => of_matrix_lem_14 g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (aux_iff_lem_857 _ x).1 hx
  have hsum : aux_sym_47 M.W (matrixCoeffDef_2 H q fun m : aux_sym_87 n => matrixProdDef_3 g m.1) x =
      ∑ m, fun a => matrixCoeffDef_2 H q (fun m : aux_sym_87 n => matrixProdDef_3 g m.1) a m • x m := by
    funext a; rw [aux_sym_9294, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => aux_iff_lem_1735.2 fun d => ?_
  obtain ⟨f, hf, hcoeff⟩ := poly_coeff_lt_of_matrix_lem hl (m.1 0) (aux_sym_378 (g 1) ^ m.1 1 * aux_sym_378 (g 2) ^ m.1 2) d
  have aux_sym_6589 : (fun i : Fin (d + 1) => matrixCoeffDef_2 H q (fun m : aux_sym_87 n => matrixProdDef_3 g m.1) ⟨d, i⟩ m • x m) =
      AuxNs231.aux_sym_317 ((d : ℕ) + 1) (polyMatrixDef_9 g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [matrixCoeffDef_2, AuxNs231.aux_sym_317, matrixProdDef_3, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [aux_sym_6589]
  refine AuxNs231.mem_of_poly_matrix_lem hg' _ (fun r hr => AuxStruct26.Sub.aux_iff_lem_16.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end AuxNs1156
end aux_sym_4249.aux_sym_1256
