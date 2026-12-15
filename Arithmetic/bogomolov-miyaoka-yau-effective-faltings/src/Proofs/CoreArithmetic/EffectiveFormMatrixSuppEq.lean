module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

namespace Arithmetic2.CurveReduction.EffectiveForm

open Polynomial Arithmetic2.V.EffectiveForm

private theorem matrix_supp_eq_of_sum_lem {R : Type} [CommRing R] {g : ℕ} {h : R[X]} (hh : h.natDegree ≤ g) :
    h = ∑ k : Fin (g + 1), C (h.coeff k) * X ^ (k : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (h.coeff i) * X ^ i)]
  simp_rw [C_mul_X_pow_eq_monomial]
  exact as_sum_range' h _ (Nat.lt_succ_of_le hh)

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    g + g * (g + 1) + (g + 1) ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hlift.1.2 b))
  calc g + g * (g + 1) + (g + 1) ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hlift.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hlift.2 g

theorem coeff_nat_deg_sum_lt_lem_2 : IsWittSubspaceEqPred928 := by
  intro deriv_coeff_nat_deg_le_lem_6 G G' hlift τ g ν h hν hh hpos
  choose q r hqr hr _ supp_coeff_le_of_mvpoly_poly_lem_80 _ using fun k : Fin (g + 1) =>
    deriv_coeff_nat_deg_le_lem_6 τ g g k ν hν hpos (Nat.lt_succ_iff.mp k.2)
  have IsPolyCoeffNatDegLePred6 : (∑ k : Fin (g + 1), C (h.coeff k) * r k).natDegree < ν.natDegree := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := ν.natDegree - 1) fun k _ => ?_)
      (by omega)
    exact (natDegree_C_mul_le _ _).trans (by have := hr k; omega)
  refine ⟨∑ k : Fin (g + 1), C (h.coeff k) * q k, ∑ k : Fin (g + 1), C (h.coeff k) * r k, ?_, IsPolyCoeffNatDegLePred6,
    (IsPolyCoeffNatDegLePred6.trans_le (hν.1.trans ((Nat.le_add_right g _).trans
      ((Nat.le_add_right _ _).trans (polynomial_rings_le_lem_1000 hlift g))))).le, fun m => ?_⟩
  · conv_lhs => rw [matrix_supp_eq_of_sum_lem hh.1]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by linear_combination C (h.coeff k) * hqr k
  · simp only [finsetSum_coeff, coeff_C_mul]
    have h_abs_hyp_36 (k : Fin (g + 1)) : Bounded2 (g + g * (g + 1)) (h.coeff k * (r k).coeff m) := by
      obtain ⟨-, -, -, -, -, -, hmul, -⟩ := combinatorics_graph_eq_lem_6106 τ τ g _ (h.coeff k) ((r k).coeff m)
      exact hmul (hh.2 k) (supp_coeff_le_of_mvpoly_poly_lem_80 k m).2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
      combinatorics_graph_eq_lem_6106 τ (Fin (g + 1)) (g + g * (g + 1)) 0 0 0
    obtain ⟨hmono, -⟩ := combinatorics_graph_eq_lem_6106 τ τ _ (G' g) (∑ k : Fin (g + 1), h.coeff k * (r k).coeff m) 0
    exact hmono (polynomial_rings_le_lem_1000 hlift g) (by simpa using (hsum Finset.univ _ fun k _ => h_abs_hyp_36 k).1)

end Arithmetic2.CurveReduction.EffectiveForm
