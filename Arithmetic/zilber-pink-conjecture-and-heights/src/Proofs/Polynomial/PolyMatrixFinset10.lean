module

public import Proofs.Polynomial.PolyMatrixDet50
public import Proofs.Polynomial.PolyFinsetCoeff11

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs4795
open aux_sym_4249 Polynomial

section complexDef_540
variable {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) (e : ℕ)

def auxDef_504 (v : Fin k) (a : Fin 2) : ℤ × ℤ := (E.aux_sym_9587 v a 0, E.aux_sym_9587 v a 1)

def auxDef_5831 (v : Fin k) (a : Fin 2) : ℚ × ℚ := (E.g v a 0, E.g v a 1)

def sumDef_10 (v : Fin k) : ℕ := 3 * s v + e - 2 * ∑ u, s u - 1

def auxDef_6335 {R : Type} [CommRing R] (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) : R[X] :=
  polyDef_48 (q p.1 0) ^ (p.2 : ℕ) * polyDef_48 (q p.1 1) ^ (sumDef_10 s e p.1 - p.2) *
    ∏ u ∈ Finset.univ.erase p.1, polyDef_48 (q u 0) ^ (3 * s u)

def matrixCoeffSumDef : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, polyDef_48 (auxDef_504 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (auxDef_6335 s e (auxDef_504 E) p).coeff r) c

variable {s e}

theorem finset_sum_eq_lem_126 (he : 2 * ∑ v, s v + 1 ≤ e) (p : Σ v, Fin (s v)) :
    (p.2 : ℕ) + (sumDef_10 s e p.1 - p.2) + ∑ u ∈ Finset.univ.erase p.1, 3 * s u = e + ∑ v, s v - 1 := by
  have h1 := Finset.sum_erase_add Finset.univ (fun u => 3 * s u) (Finset.mem_univ p.1)
  have h2 : ∑ u, 3 * s u = 3 * ∑ u, s u := by rw [Finset.mul_sum]
  have h3 : s p.1 ≤ ∑ u, s u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h4 := p.2.2
  unfold sumDef_10
  omega

theorem poly_sum_le_lem_3 {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) : (auxDef_6335 s e q p).natDegree ≤ e + ∑ v, s v - 1 := by
  rw [← finset_sum_eq_lem_126 he p]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (poly_le_lem_114 _ _) (poly_le_lem_114 _ _))) (poly_sum_le_of_finset_lem_3 _ _ _))

theorem sum_eq_lem_852 {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) :
    reflect (e + ∑ v, s v - 1) (auxDef_6335 s e q p) = auxDef_6335 s e (fun v a => ((q v a).2, (q v a).1)) p := by
  rw [← finset_sum_eq_lem_126 he p, auxDef_6335, auxDef_6335, reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add
    (poly_le_lem_114 _ _) (poly_le_lem_114 _ _))) (poly_sum_le_of_finset_lem_3 _ _ _),
    reflect_mul _ _ (poly_le_lem_114 _ _) (poly_le_lem_114 _ _), aux_eq_lem_916,
    aux_eq_lem_916, sum_prod_eq_of_finset_lem_36]

variable (s e)

theorem aux_eq_lem_1643 (v : Fin k) (a : Fin 2) :
    (polyDef_48 (auxDef_504 E v a)).map (Int.castRingHom ℚ) = polyDef_48 (auxDef_5831 E v a) := by
  simp [polyDef_48, auxDef_504, auxDef_5831, E.cast v, aux_sym_9362]

theorem prod_eq_lem_131 : polyProdDef_13 E s = ∏ v, polyDef_48 (auxDef_5831 E v 0) ^ s v := rfl

theorem sum_eq_lem_88 (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    aux_sym_9362 ℚ (matrixCoeffSumDef E s e) r (Sum.inl j) = aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_13 E s) e (e + ∑ v, s v) r j := by
  have h : ((∏ v, polyDef_48 (auxDef_504 E v 0) ^ s v) * X ^ (j : ℕ)).map (Int.castRingHom ℚ) =
      polyProdDef_13 E s * X ^ (j : ℕ) := by
    simp [Polynomial.map_prod, aux_eq_lem_1643, prod_eq_lem_131]
  simp only [aux_sym_9362, Matrix.map_apply, matrixCoeffSumDef, Sum.elim_inl, aux_sym_10033.polyMatrixCoeffDef_3]
  rw [← h, coeff_map]
  simp

theorem coeff_eq_of_sum_lem_2 (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    aux_sym_9362 ℚ (matrixCoeffSumDef E s e) r (Sum.inr p) = (auxDef_6335 s e (auxDef_5831 E) p).coeff r := by
  have h : (auxDef_6335 s e (auxDef_504 E) p).map (Int.castRingHom ℚ) = auxDef_6335 s e (auxDef_5831 E) p := by
    simp [auxDef_6335, Polynomial.map_prod, aux_eq_lem_1643]
  simp only [aux_sym_9362, Matrix.map_apply, matrixCoeffSumDef, Sum.elim_inr]
  rw [← h, coeff_map]
  simp

theorem sum_lem_245 (x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixCoeffSumDef E s e)) x =
      aux_sym_47 A.M.W (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_13 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, polyCoeffDef_4 (e + ∑ v, s v) (auxDef_6335 s e (auxDef_5831 E) p) (x (Sum.inr p)) := by
  funext r
  simp only [aux_sym_9294, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, polyCoeffDef_4, sum_eq_lem_88,
    coeff_eq_of_sum_lem_2]

end complexDef_540

end AuxNs4795

end aux_sym_9833
