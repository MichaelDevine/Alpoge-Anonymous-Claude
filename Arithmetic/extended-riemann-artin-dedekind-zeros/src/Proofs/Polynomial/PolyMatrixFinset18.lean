module

public import Proofs.Polynomial.PolyMatrixCoeff3
public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Polynomial.PolyMatrixDetEq33
public import Proofs.Polynomial.PolyFinsetSumEq2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778 aux_sym_10207.aux_sym_4778.AuxNs6776

variable {A : aux_sym_279} {k : ℕ}

private theorem poly_coeff_lem_21 (c : ℤ) (f : ℤ[X]) {N : ℕ} (hf : f.natDegree < N) (m : ℕ) :
    (Polynomial.taylor c f).coeff m =
      ∑ n : Fin N, c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ) * f.coeff n := by
  conv_lhs => rw [f.as_sum_range' N hf]
  simp only [map_sum, Polynomial.taylor_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun n => f.coeff n * (c ^ (n - m) * (n.choose m : ℤ))) N]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem poly_le_lem_12 (node : Fin k → ℤ) : (polyProdDef_9 node).natDegree ≤ k := by
  unfold polyProdDef_9
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => Polynomial.natDegree_X_sub_C_le (node w)).trans ?_
  simp

private theorem poly_lt_lem_2 (node : Fin k → ℤ) {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ) * polyProdDef_9 node ^ (p.1 : ℕ)).natDegree < 2 * R * k := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)) (q := polyProdDef_9 node ^ (p.1 : ℕ))
  have h2 : ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)).natDegree ≤ p.2 := Polynomial.natDegree_X_pow_le _
  have h3 : (polyProdDef_9 node ^ (p.1 : ℕ)).natDegree ≤ (p.1 : ℕ) * k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (poly_le_lem_12 node))
  have h4 : (p.1 : ℕ) * k + k ≤ 2 * R * k := by
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.2)
    rwa [Nat.succ_mul] at this
  have h5 := p.2.2
  omega

private theorem sum_eq_lem_897 (node : Fin k → ℤ) {R : ℕ} (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R))
    (hm : (m : ℕ) = m') (p : Fin (2 * R) × Fin k) :
    ∑ n, aux_sym_8814 (node v) (2 * R * k) m n * matrixDef_123 node R n p = aux_sym_2849 node R (m', v) p := by
  simp only [aux_sym_8814, matrixDef_123, aux_sym_2849, Matrix.of_apply]
  rw [poly_coeff_lem_21 (node v) _ (poly_lt_lem_2 node p), hm]

private theorem sum_eq_of_matrix_lem_6 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (i : μ) (j : ι) :
    (aux_sym_9362 ℚ s * aux_sym_9362 ℚ t) i j = ((∑ n, s i n * t n j : ℤ) : ℚ) := by
  simp [aux_sym_9362, Matrix.mul_apply]

theorem aux_eq_lem_6232 (E : AuxNs3693 A k) (node : Fin k → ℤ) (hg : ∀ v, E.aux_sym_9587 v = aux_sym_3825 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) :
    pull node R (aux_sym_2956 E.z R) = (E.aux_decl_973 (2 * R * k)).aux_sym_254 (aux_sym_9362 ℚ (matrixDef_123 node R)) := by
  ext x
  rw [pull, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.iff_of_matrix_lem, aux_iff_lem_427 E node hg hR]
  simp only [aux_sym_2956, AuxStruct26.Sub.aux_sym_46, aux_sym_10033.aux_iff_lem_857, aux_sym_2966]
  have key : ∀ (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R)), (m : ℕ) = m' →
      aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8814 (node v) (2 * R * k)) * aux_sym_9362 ℚ (matrixDef_123 node R)) x m =
        aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2849 node R)) x (m', v) := by
    intro v m m' hm
    rw [aux_sym_9294, aux_sym_9294]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_eq_of_matrix_lem_6, sum_eq_lem_897 node v m m' hm p]
    simp [aux_sym_9362]
  constructor
  · intro h v m
    by_cases hm : (m : ℕ) < 2 * R
    · rw [key v m ⟨m, hm⟩ rfl]
      exact h v ⟨m, hm⟩
    · have hle : ((R : ℝ) - ((m : ℕ) : ℝ)) ≤ -(E.R v : ℝ) := by
        rw [hR v]
        have : ((2 * R : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
        push_cast at this
        linarith
      rw [aux_sym_1256.AuxNs1156.aux_eq_lem_7361 (E.int v) hle]
      trivial
  · intro h v m'
    have hk : 0 < k := Fin.pos v
    have hm : (m' : ℕ) < 2 * R * k := by
      have := m'.2
      have : 2 * R ≤ 2 * R * k := Nat.le_mul_of_pos_right _ hk
      omega
    have := h v ⟨m', hm⟩
    rwa [key v ⟨m', hm⟩ m' rfl] at this


end aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676
