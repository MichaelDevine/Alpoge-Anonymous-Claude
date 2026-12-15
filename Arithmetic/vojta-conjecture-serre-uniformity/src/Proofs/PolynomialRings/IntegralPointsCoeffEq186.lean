import Proofs.PolynomialRings.IntegralPointsArtinGaloisStruct12
import Proofs.PolynomialRings.DArtinGaloisEq
import Proofs.PolynomialRings.DRingCoreArithmeticDeriv
import Proofs.CombinatoricsGraph.DSizeCombinatoricsGraphEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial

theorem WittSubspaceNs8.coeff_eq_lem_186 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : WittSubspaceNs8 a N G) : G.coeff N = 1 := by
  have h := hG.monic.leadingCoeff
  rwa [leadingCoeff, hG.deg] at h

namespace PolynomialRingsNs1824
variable {R : Type} [CommRing R]

def sum_eq_lem_32 (d : ℕ) (c : R[X]) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

def IsMvpolyPolySuppLePred16 (a N : ℕ) (H : R[X][X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (sum_eq_lem_32 (a * (N - i)) (H.coeff i))

theorem coeff_eq_of_mvpoly_poly_lem_116 (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    (IsMvpolyPolySuppLePred16 a N H).coeff i = if i ≤ N then sum_eq_lem_32 (a * (N - i)) (H.coeff i) else 0 := by
  simp only [IsMvpolyPolySuppLePred16, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem card_eq_lem_306 (d : ℕ) (c : R[X]) : (sum_eq_lem_32 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [D.supp_deg_mem_lem_2]; simp at hj ⊢; omega

theorem mvpoly_poly_coeff_eq_lem_36 (d : ℕ) (c : R[X]) (m : Fin 2 →₀ ℕ) :
    (sum_eq_lem_32 d c).coeff m = 0 ∨ (sum_eq_lem_32 d c).coeff m = c.coeff (m 1) := by
  have h : (sum_eq_lem_32 d c).coeff m = ∑ j ∈ Finset.range (d + 1),
      if j = m 1 then (if Finsupp.single 0 (d - j) + Finsupp.single 1 j = m then c.coeff j else 0) else 0 := by
    simp only [sum_eq_lem_32, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right]
      intro he
      apply hj
      rw [← he]
      simp
  rw [h, Finset.sum_ite_eq']
  split_ifs <;> simp

theorem mvpoly_poly_eq_lem_2386 (m : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_116 {d : ℕ} {c : R[X]} (hc : c.natDegree ≤ d) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (sum_eq_lem_32 d c) = c := by
  have e : MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (sum_eq_lem_32 d c) =
      ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [sum_eq_lem_32, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvpoly_poly_eq_lem_2386]
    simp
  rw [e]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem coeff_prop_lem_14 (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    ((IsMvpolyPolySuppLePred16 a N H).coeff i).IsHomogeneous (a * (N - i)) := by
  rw [coeff_eq_of_mvpoly_poly_lem_116]
  split_ifs
  · exact card_eq_lem_306 _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_44 (a N : ℕ) (H : R[X][X]) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    ((IsMvpolyPolySuppLePred16 a N H).coeff i).coeff m = 0 ∨ ((IsMvpolyPolySuppLePred16 a N H).coeff i).coeff m = (H.coeff i).coeff (m 1) := by
  rw [coeff_eq_of_mvpoly_poly_lem_116]
  split_ifs
  · exact mvpoly_poly_coeff_eq_lem_36 _ _ _
  · exact Or.inl (by simp)

theorem coeff_nat_deg_le_lem_58 (a N : ℕ) (H : R[X][X]) : (IsMvpolyPolySuppLePred16 a N H).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [coeff_eq_of_mvpoly_poly_lem_116, ite_eq_right (by omega)]

theorem polynomial_rings_eq_of_coeff_nat_deg_lem {a N : ℕ} {H : R[X][X]} (hN : H.natDegree ≤ N)
    (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) : D.mvpolyPolyMvpolyDef_310 (IsMvpolyPolySuppLePred16 a N H) = H := by
  refine Polynomial.ext fun i => ?_
  rw [D.mvpolyPolyMvpolyDef_310, Polynomial.coeff_map, coeff_eq_of_mvpoly_poly_lem_116]
  split_ifs with hi
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_116 (hc i)
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem mvpoly_poly_eq_lem_366 {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (c : R[X]) :
    MvPolynomial.map f (sum_eq_lem_32 d c) = sum_eq_lem_32 d (c.map f) := by
  simp [sum_eq_lem_32, map_sum, MvPolynomial.map_monomial, Polynomial.coeff_map]

theorem matrix_linear_eq_of_mvpoly_poly_lem_436 {S : Type} [CommRing S] (f : R →+* S) (a N : ℕ) (H : R[X][X]) :
    (IsMvpolyPolySuppLePred16 a N H).map (MvPolynomial.map f) = IsMvpolyPolySuppLePred16 a N (H.map (mapRingHom f)) := by
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_map, coeff_eq_of_mvpoly_poly_lem_116, coeff_eq_of_mvpoly_poly_lem_116, Polynomial.coeff_map, coe_mapRingHom]
  split_ifs
  · exact mvpoly_poly_eq_lem_366 f _ _
  · exact map_zero _

theorem coeff_eq_lem_304 [Nontrivial R] {a N : ℕ} {G : R[X][X]} (hG : WittSubspaceNs8 a N G) : D.PolynomialRingsBoxNs2 a N (IsMvpolyPolySuppLePred16 a N G) := by
  have h1 : (IsMvpolyPolySuppLePred16 a N G).coeff N = 1 := by
    rw [coeff_eq_of_mvpoly_poly_lem_116, ite_eq_left le_rfl, hG.coeff_eq_lem_186, Nat.sub_self, Nat.mul_zero]
    simp [sum_eq_lem_32]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one N (coeff_nat_deg_le_lem_58 a N G) h1,
    natDegree_eq_of_le_of_coeff_ne_zero (coeff_nat_deg_le_lem_58 a N G) (by rw [h1]; exact one_ne_zero),
    fun i _ => coeff_prop_lem_14 a N G i⟩

theorem mvpoly_poly_coeff_eq_lem_170 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (j : ℕ) :
    (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] P).coeff j =
      P.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, finsetSum_coeff]
  simp only [mvpoly_poly_eq_lem_2386, coeff_C_mul_X_pow]
  have h1 : (Finsupp.single 0 (n - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by simp
  rw [Finset.sum_eq_single (Finsupp.single 0 (n - j) + Finsupp.single 1 j)]
  · rw [h1, ite_eq_left rfl]
  · intro m hm coeff_ne_zero_of_val_lem
    rw [ite_eq_right]
    intro hj
    apply coeff_ne_zero_of_val_lem
    have hsum := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [Arithmetic2.D.deg_eq_lem_84] at hsum
    ext k
    fin_cases k <;> simp <;> omega
  · intro hm
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

end PolynomialRingsNs1824

theorem WittSubspaceNs8.map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : WittSubspaceNs8 a N G) : WittSubspaceNs8 a N (G.map (mapRingHom f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  wt i := by rw [Polynomial.coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)

theorem AbelianHeightsNs314.tensor_liouville_le_lem_6 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : AbelianHeightsNs314 K Λ) : 0 ≤ Λ := by
  have h := hK 0 0
  unfold WittSubspaceNs70.logHeightFinrankDef_2 at h
  exact (Real.log_nonneg (le_max_left _ _)).trans h

theorem AbelianHeightsNs314.IsMvpolyPolySuppLePred16 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : AbelianHeightsNs314 K Λ) (a N : ℕ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N K).coeff i).coeff m : NumberField.RingOfIntegers F) : F))) ≤ Λ := by
  rcases PolynomialRingsNs1824.coeff_eq_zero_lem_44 a N K i m with h | h
  · rw [h, Arithmetic2.D.polynomial_rings_eq_zero_lem_410]
    simpa using hK.tensor_liouville_le_lem_6
  · rw [h]
    exact hK i (m 1)

end Arithmetic2.IntegralPoints

