import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial

namespace AuxNs4395

theorem poly_coeff_eq_of_mvpoly_lem_10 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyAevalDef_5 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [mvpolyPolyAevalDef_5, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem coeff_sum_eq_of_mvpoly_lem_28 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (mvpolyPolyAevalDef_5 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [poly_coeff_eq_of_mvpoly_lem_10, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem finsupp_eq_lem_28 {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem eq_of_mvpoly_ring_hom_lem_37 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyAevalDef_5 (map f G) = (mvpolyPolyAevalDef_5 G).map f := by
  rw [mvpolyPolyAevalDef_5, mvpolyPolyAevalDef_5, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom, hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end AuxNs4395

open AuxNs4395 in
theorem aux_lem_8237 : AuxNs4395 := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => eq_of_mvpoly_ring_hom_lem_37 f G⟩
  have aux_sym_8921 : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coeff_sum_eq_of_mvpoly_lem_28]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [finsupp_eq_lem_28 m (aux_sym_8921 m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := aux_sym_8921 m hm
    simp [show m 1 ≠ i by omega]

end aux_sym_5167.AuxNs477
