module

public import Proofs.CombinatoricsGraph.AnalyticZeroFreeSumProd20
public import Proofs.CoreArithmetic.AnalyticZeroFreeVecCoeffNatDeg

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
namespace CoreArithmeticVecNs
open PlacedTensorLiouville Polynomial

section IsMonoLtPred
variable {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (s : Fin k → ℕ) (e : ℕ)

def coreArithmeticDef_160 (v : Fin k) (a : Fin 2) : ℤ × ℤ := (E.submoduleZmodDef_2 v a 0, E.submoduleZmodDef_2 v a 1)

def coreArithmeticDef_1212 (v : Fin k) (a : Fin 2) : ℚ × ℚ := (E.g v a 0, E.g v a 1)

def sumDef_36 (v : Fin k) : ℕ := 3 * s v + e - 2 * ∑ u, s u - 1

def mvpolyPolySuppDef_44 {R : Type} [CommRing R] (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) : R[X] :=
  IsNatDegLePred6 (q p.1 0) ^ (p.2 : ℕ) * IsNatDegLePred6 (q p.1 1) ^ (sumDef_36 s e p.1 - p.2) *
    ∏ u ∈ Finset.univ.erase p.1, IsNatDegLePred6 (q u 0) ^ (3 * s u)

def IsMatrixCoeffSumLePred2 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, IsNatDegLePred6 (coreArithmeticDef_160 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (mvpolyPolySuppDef_44 s e (coreArithmeticDef_160 E) p).coeff r) c

variable {s e}

theorem sum_mem_lem_1612 (he : 2 * ∑ v, s v + 1 ≤ e) (p : Σ v, Fin (s v)) :
    (p.2 : ℕ) + (sumDef_36 s e p.1 - p.2) + ∑ u ∈ Finset.univ.erase p.1, 3 * s u = e + ∑ v, s v - 1 := by
  have h1 := Finset.sum_erase_add Finset.univ (fun u => 3 * s u) (Finset.mem_univ p.1)
  have h2 : ∑ u, 3 * s u = 3 * ∑ u, s u := by rw [Finset.mul_sum]
  have h3 : s p.1 ≤ ∑ u, s u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h4 := p.2.2
  unfold sumDef_36
  omega

theorem nat_deg_sum_le_lem_4 {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) : (mvpolyPolySuppDef_44 s e q p).natDegree ≤ e + ∑ v, s v - 1 := by
  rw [← sum_mem_lem_1612 he p]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (nat_deg_sum_prod_le_lem_6 _ _) (nat_deg_sum_prod_le_lem_6 _ _))) (nat_deg_sum_prod_le_lem_4 _ _ _))

theorem sum_eq_lem_2398 {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) :
    reflect (e + ∑ v, s v - 1) (mvpolyPolySuppDef_44 s e q p) = mvpolyPolySuppDef_44 s e (fun v a => ((q v a).2, (q v a).1)) p := by
  rw [← sum_mem_lem_1612 he p, mvpolyPolySuppDef_44, mvpolyPolySuppDef_44, reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add
    (nat_deg_sum_prod_le_lem_6 _ _) (nat_deg_sum_prod_le_lem_6 _ _))) (nat_deg_sum_prod_le_lem_4 _ _ _),
    reflect_mul _ _ (nat_deg_sum_prod_le_lem_6 _ _) (nat_deg_sum_prod_le_lem_6 _ _), abs_sum_prod_mem_lem_4,
    abs_sum_prod_mem_lem_4, sum_prod_mem_lem_242]

variable (s e)

theorem core_arithmetic_eq_lem_2352 (v : Fin k) (a : Fin 2) :
    (IsNatDegLePred6 (coreArithmeticDef_160 E v a)).map (Int.castRingHom ℚ) = IsNatDegLePred6 (coreArithmeticDef_1212 E v a) := by
  simp [IsNatDegLePred6, coreArithmeticDef_160, coreArithmeticDef_1212, E.cast v, matrixMatrixDef_262]

theorem sum_prod_eq_lem_144 : sumProdDef_20 E s = ∏ v, IsNatDegLePred6 (coreArithmeticDef_1212 E v 0) ^ s v := rfl

theorem sum_eq_lem_300 (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e) r (Sum.inl j) = ConvexMeasureNs2026.matrixCoeffDef_6 (sumProdDef_20 E s) e (e + ∑ v, s v) r j := by
  have h : ((∏ v, IsNatDegLePred6 (coreArithmeticDef_160 E v 0) ^ s v) * X ^ (j : ℕ)).map (Int.castRingHom ℚ) =
      sumProdDef_20 E s * X ^ (j : ℕ) := by
    simp [Polynomial.map_prod, core_arithmetic_eq_lem_2352, sum_prod_eq_lem_144]
  simp only [matrixMatrixDef_262, Matrix.map_apply, IsMatrixCoeffSumLePred2, Sum.elim_inl, ConvexMeasureNs2026.matrixCoeffDef_6]
  rw [← h, coeff_map]
  simp

theorem coeff_eq_of_sum_lem_4 (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e) r (Sum.inr p) = (mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p).coeff r := by
  have h : (mvpolyPolySuppDef_44 s e (coreArithmeticDef_160 E) p).map (Int.castRingHom ℚ) = mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p := by
    simp [mvpolyPolySuppDef_44, Polynomial.map_prod, core_arithmetic_eq_lem_2352]
  simp only [matrixMatrixDef_262, Matrix.map_apply, IsMatrixCoeffSumLePred2, Sum.elim_inr]
  rw [← h, coeff_map]
  simp

theorem sum_eq_lem_2382 (x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W) :
    arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (IsMatrixCoeffSumLePred2 E s e)) x =
      arithmeticAction A.M.W (ConvexMeasureNs2026.matrixCoeffDef_6 (sumProdDef_20 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, IsCoeffNatDegLtPred (e + ∑ v, s v) (mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p) (x (Sum.inr p)) := by
  funext r
  simp only [matrix_sum_iff_lem_12, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, IsCoeffNatDegLtPred, sum_eq_lem_300,
    coeff_eq_of_sum_lem_4]

end IsMonoLtPred

end CoreArithmeticVecNs

end AnalyticZeroFree
