module
public import Proofs.Polynomial.PolyMatrixFinset16

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.PolyMatrixNs21

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10207.aux_sym_4778.AuxNs2875

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def polyFinsetProdDef_17 (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X - Polynomial.C (F.node w)) ^ b

theorem poly_lt_lem_9 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (j : ℕ) (hj : j < e') :
    (polyFinsetProdDef_17 F b m).natDegree + j < e := by
  have h1 : (polyFinsetProdDef_17 F b m).natDegree ≤ k * b := by
    unfold polyFinsetProdDef_17
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => b) fun w _ => ?_).trans ?_
    · exact (Polynomial.natDegree_pow_le_of_le b (Polynomial.natDegree_X_sub_C_le (F.node w))).trans
        (Nat.mul_one b).le
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right b ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)
  calc (polyFinsetProdDef_17 F b m).natDegree + j < k * b + e' := Nat.add_lt_add_of_le_of_lt h1 hj
    _ = e' + k * b := Nat.add_comm _ _
    _ ≤ e := he

theorem poly_coeff_eq_lem_17 (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, matrixDef_289 c b N a n * f.coeff n = (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [matrixDef_289, Matrix.of_apply]
  ring

theorem poly_coeff_lem_7 (q : ℤ[X]) (b : ℕ) {e' e : ℕ}
    (hq : ∀ i : Fin e', (q * Polynomial.X ^ (i : ℕ)).natDegree < e) (j : Fin b) (v : Fin k) (i : Fin e') :
    (F.matrixDef_120 b e * polyMatrixCoeffDef_3 q e' e) (j, v) i =
      ((q * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v))).coeff j := by
  rw [Matrix.mul_apply, ← poly_coeff_eq_lem_17 (F.node v) b e _ (hq i) j]
  rfl

theorem poly_lt_lem_17 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (i : Fin e') :
    (polyFinsetProdDef_17 F b m * Polynomial.X ^ (i : ℕ)).natDegree < e := by
  have h1 := poly_lt_lem_9 F b he m i i.2
  have h2 : (polyFinsetProdDef_17 F b m * Polynomial.X ^ (i : ℕ)).natDegree ≤ (polyFinsetProdDef_17 F b m).natDegree + i := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_pow]
  omega

theorem poly_eq_lem_190 (b : ℕ) (m : Fin k) :
    (polyFinsetProdDef_17 F b m).comp (Polynomial.X + Polynomial.C (F.node m)) = polyFinsetProdDef_13 F b m := by
  unfold polyFinsetProdDef_17 polyFinsetProdDef_13
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_sub]
  ring

theorem poly_finset_mem_lem_5 (c : ℤ) (D P : ℤ[X])
    (h_step_42762 : D.comp (Polynomial.X + Polynomial.C c) = P) (b i j : ℕ) (hj : j < b) :
    ((D * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C c)).coeff j =
      ∑ r ∈ Finset.range b, (P * Polynomial.X ^ r).coeff j * (((i.choose r : ℕ) : ℤ) * c ^ (i - r)) := by
  rw [Polynomial.mul_comp, h_step_42762, Polynomial.X_pow_comp, mul_comm P, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (j + 1) ⊆ Finset.range b := fun x hx => by
    have := Finset.mem_range.1 hx
    exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
    ring
  · intro r _ hr
    have hr' : ¬ r < j + 1 := fun h => hr (Finset.mem_range.2 h)
    rw [Polynomial.coeff_mul_X_pow', if_neg (by omega), zero_mul]

theorem aux_eq_zero_lem_1705 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    low (Fin b) m * F.matrixDef_120 b e * polyMatrixCoeffDef_3 (polyFinsetProdDef_17 F b m) e' e = 0 := by
  rw [Matrix.mul_assoc]
  ext ⟨j, v⟩ i
  simp only [low, Matrix.diagonal_mul, Matrix.zero_apply]
  rw [poly_coeff_lem_7 F _ b (poly_lt_lem_17 F b he m) j v i]
  split_ifs with aux_sym_6589
  · rw [one_mul]
    have h_step_37899 : (Polynomial.X - Polynomial.C (F.node v)) ^ b ∣ polyFinsetProdDef_17 F b m :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_6589⟩)
    have hX : (Polynomial.X : ℤ[X]) ^ b ∣
        (polyFinsetProdDef_17 F b m * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v)) := by
      obtain ⟨s, hs⟩ := h_step_37899
      rw [hs, mul_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      exact dvd_mul_right _ _
    exact (Polynomial.X_pow_dvd_iff.1 hX) j j.2
  · rw [zero_mul]

theorem aux_lem_27052 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    matrixDef_59 (Fin b) m * F.matrixDef_120 b e * polyMatrixCoeffDef_3 (polyFinsetProdDef_17 F b m) e' e =
      polyMatrixCoeffDef_3 (polyFinsetProdDef_13 F b m) b b * matrixDef_289 (F.node m) b e' := by
  rw [Matrix.mul_assoc]
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixDef_59, aux_sym_10991, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [poly_coeff_lem_7 F _ b (poly_lt_lem_17 F b he m) j m i,
    poly_finset_mem_lem_5 (F.node m) _ _ (poly_eq_lem_190 F b m) b i j j.2, Finset.sum_range]
  rfl

end aux_sym_10207.aux_sym_4778.PolyMatrixNs21
