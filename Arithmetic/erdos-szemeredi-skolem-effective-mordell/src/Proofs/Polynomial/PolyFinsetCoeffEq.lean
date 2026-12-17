module
public import Proofs.WittVector.WittMvpolyPoly35
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.aux_sym_7037

open Polynomial aux_sym_5167.V.aux_sym_7037

private theorem sum_eq_lem_396 {R : Type} [CommRing R] {g : ℕ} {h : R[X]} (hh : h.natDegree ≤ g) :
    h = ∑ k : Fin (g + 1), C (h.coeff k) * X ^ (k : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (h.coeff i) * X ^ i)]
  simp_rw [C_mul_X_pow_eq_monomial]
  exact as_sum_range' h _ (Nat.lt_succ_of_le hh)

private theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    g + g * (g + 1) + (g + 1) ≤ G' g := by
  have aux_sym_8526 : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hlift.1.2 b))
  calc g + g * (g + 1) + (g + 1) ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hlift.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hlift.2 g

theorem aux_lem_13150 : auxDef_8273 := by
  intro aux_sym_5406 G G' hlift τ g ν h hν hh hpos
  choose q r hqr hr _ aux_sym_7917 _ using fun k : Fin (g + 1) =>
    aux_sym_5406 τ g g k ν hν hpos (Nat.lt_succ_iff.mp k.2)
  have aux_sym_8921 : (∑ k : Fin (g + 1), C (h.coeff k) * r k).natDegree < ν.natDegree := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := ν.natDegree - 1) fun k _ => ?_)
      (by omega)
    exact (natDegree_C_mul_le _ _).trans (by have := hr k; omega)
  refine ⟨∑ k : Fin (g + 1), C (h.coeff k) * q k, ∑ k : Fin (g + 1), C (h.coeff k) * r k, ?_, aux_sym_8921,
    (aux_sym_8921.trans_le (hν.1.trans ((Nat.le_add_right g _).trans
      ((Nat.le_add_right _ _).trans (aux_le_lem_5447 hlift g))))).le, fun m => ?_⟩
  · conv_lhs => rw [sum_eq_lem_396 hh.1]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by linear_combination C (h.coeff k) * hqr k
  · simp only [finsetSum_coeff, coeff_C_mul]
    have h_step_12338 (k : Fin (g + 1)) : aux_sym_388 (g + g * (g + 1)) (h.coeff k * (r k).coeff m) := by
      obtain ⟨-, -, -, -, -, -, hmul, -⟩ := aux_lem_31905 τ τ g _ (h.coeff k) ((r k).coeff m)
      exact hmul (hh.2 k) (aux_sym_7917 k m).2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
      aux_lem_31905 τ (Fin (g + 1)) (g + g * (g + 1)) 0 0 0
    obtain ⟨hmono, -⟩ := aux_lem_31905 τ τ _ (G' g) (∑ k : Fin (g + 1), h.coeff k * (r k).coeff m) 0
    exact hmono (aux_le_lem_5447 hlift g) (by simpa using (hsum Finset.univ _ fun k _ => h_step_12338 k).1)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
