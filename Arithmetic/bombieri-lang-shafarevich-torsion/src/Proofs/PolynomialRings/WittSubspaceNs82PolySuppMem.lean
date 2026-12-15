import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial

namespace PolynomialRingsNs1514

theorem poly_supp_mem_of_mvpoly_lem_18 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    polyMvpolyPolyDef_2 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [polyMvpolyPolyDef_2, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem supp_coeff_mem_of_mvpoly_poly_lem_58 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (polyMvpolyPolyDef_2 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [poly_supp_mem_of_mvpoly_lem_18, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem polynomial_rings_eq_lem_1102 {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_720 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    polyMvpolyPolyDef_2 (map f G) = (polyMvpolyPolyDef_2 G).map f := by
  rw [polyMvpolyPolyDef_2, polyMvpolyPolyDef_2, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom, hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end PolynomialRingsNs1514

open PolynomialRingsNs1514 in
theorem supp_mem_lem_28 : PolynomialRingsNs1514 := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => polynomial_rings_eq_of_mvpoly_poly_lem_720 f G⟩
  have IsPolyCoeffNatDegLePred6 : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [supp_coeff_mem_of_mvpoly_poly_lem_58]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [polynomial_rings_eq_lem_1102 m (IsPolyCoeffNatDegLePred6 m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := IsPolyCoeffNatDegLePred6 m hm
    simp [show m 1 ≠ i by omega]

end Arithmetic2.WittSubspaceNs82
