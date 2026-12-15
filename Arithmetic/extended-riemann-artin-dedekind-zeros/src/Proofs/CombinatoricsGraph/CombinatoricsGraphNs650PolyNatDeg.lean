module
public import Proofs.CoreArithmetic.WittSubspaceNs470Matrix772

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphNs650

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def IsPolyNatDegProdLePred (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X - Polynomial.C (F.node w)) ^ b

theorem nat_deg_lt_lem_14 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (j : ℕ) (hj : j < e') :
    (IsPolyNatDegProdLePred F b m).natDegree + j < e := by
  have h1 : (IsPolyNatDegProdLePred F b m).natDegree ≤ k * b := by
    unfold IsPolyNatDegProdLePred
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => b) fun w _ => ?_).trans ?_
    · exact (Polynomial.natDegree_pow_le_of_le b (Polynomial.natDegree_X_sub_C_le (F.node w))).trans
        (Nat.mul_one b).le
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right b ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)
  calc (IsPolyNatDegProdLePred F b m).natDegree + j < k * b + e' := Nat.add_lt_add_of_le_of_lt h1 hj
    _ = e' + k * b := Nat.add_comm _ _
    _ ≤ e := he

theorem poly_coeff_eq_of_nat_deg_sum_lem_4 (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, matrixDef_772 c b N a n * f.coeff n = (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [matrixDef_772, Matrix.of_apply]
  ring

theorem poly_coeff_eq_of_nat_deg_lem_2 (q : ℤ[X]) (b : ℕ) {e' e : ℕ}
    (hq : ∀ i : Fin e', (q * Polynomial.X ^ (i : ℕ)).natDegree < e) (j : Fin b) (v : Fin k) (i : Fin e') :
    (F.matrixDef_334 b e * matrixCoeffDef_6 q e' e) (j, v) i =
      ((q * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v))).coeff j := by
  rw [Matrix.mul_apply, ← poly_coeff_eq_of_nat_deg_sum_lem_4 (F.node v) b e _ (hq i) j]
  rfl

theorem poly_nat_deg_lt_lem_10 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (i : Fin e') :
    (IsPolyNatDegProdLePred F b m * Polynomial.X ^ (i : ℕ)).natDegree < e := by
  have h1 := nat_deg_lt_lem_14 F b he m i i.2
  have h2 : (IsPolyNatDegProdLePred F b m * Polynomial.X ^ (i : ℕ)).natDegree ≤ (IsPolyNatDegProdLePred F b m).natDegree + i := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_pow]
  omega

theorem poly_eq_lem_348 (b : ℕ) (m : Fin k) :
    (IsPolyNatDegProdLePred F b m).comp (Polynomial.X + Polynomial.C (F.node m)) = IsPolyProdLtPred2 F b m := by
  unfold IsPolyNatDegProdLePred IsPolyProdLtPred2
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_sub]
  ring

theorem poly_coeff_sum_mem_lem_2 (c : ℤ) (D P : ℤ[X])
    (h_eq_hyp_7458 : D.comp (Polynomial.X + Polynomial.C c) = P) (b i j : ℕ) (hj : j < b) :
    ((D * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C c)).coeff j =
      ∑ r ∈ Finset.range b, (P * Polynomial.X ^ r).coeff j * (((i.choose r : ℕ) : ℤ) * c ^ (i - r)) := by
  rw [Polynomial.mul_comp, h_eq_hyp_7458, Polynomial.X_pow_comp, mul_comm P, Polynomial.coeff_mul,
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

theorem combinatorics_graph_eq_zero_lem_480 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    low (Fin b) m * F.matrixDef_334 b e * matrixCoeffDef_6 (IsPolyNatDegProdLePred F b m) e' e = 0 := by
  rw [Matrix.mul_assoc]
  ext ⟨j, v⟩ i
  simp only [low, Matrix.diagonal_mul, Matrix.zero_apply]
  rw [poly_coeff_eq_of_nat_deg_lem_2 F _ b (poly_nat_deg_lt_lem_10 F b he m) j v i]
  split_ifs with core_arithmetic_eq_lem_15176
  · rw [one_mul]
    have h_step_hyp_42908 : (Polynomial.X - Polynomial.C (F.node v)) ^ b ∣ IsPolyNatDegProdLePred F b m :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, core_arithmetic_eq_lem_15176⟩)
    have hX : (Polynomial.X : ℤ[X]) ^ b ∣
        (IsPolyNatDegProdLePred F b m * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v)) := by
      obtain ⟨s, hs⟩ := h_step_hyp_42908
      rw [hs, mul_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      exact dvd_mul_right _ _
    exact (Polynomial.X_pow_dvd_iff.1 hX) j j.2
  · rw [zero_mul]

theorem combinatorics_graph_eq_lem_5112 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    matrixDef_168 (Fin b) m * F.matrixDef_334 b e * matrixCoeffDef_6 (IsPolyNatDegProdLePred F b m) e' e =
      matrixCoeffDef_6 (IsPolyProdLtPred2 F b m) b b * matrixDef_772 (F.node m) b e' := by
  rw [Matrix.mul_assoc]
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixDef_168, IsCoreArithmeticExistsPred526, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [poly_coeff_eq_of_nat_deg_lem_2 F _ b (poly_nat_deg_lt_lem_10 F b he m) j m i,
    poly_coeff_sum_mem_lem_2 (F.node m) _ _ (poly_eq_lem_348 F b m) b i j j.2, Finset.sum_range]
  rfl

end ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphNs650
