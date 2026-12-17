import Proofs.WittVector.WittNumberFieldMvpoly43
import Proofs.MvPolynomial.MvpolyPolyLocalization2
import Proofs.NumberField.NumberFieldMvpolyPoly47
import Proofs.NumberField.NumberFieldMvpolyPolyLe17

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial

theorem AuxNs38.coeff_eq_of_poly_lem_12 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : AuxNs38 a N G) : G.coeff N = 1 := by
  have h := hG.monic.leadingCoeff
  rwa [leadingCoeff, hG.deg] at h

namespace aux_sym_8613
variable {R : Type} [CommRing R]

def aux_sym_198 (d : ℕ) (c : R[X]) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

def aux_sym_5556 (a N : ℕ) (H : R[X][X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (aux_sym_198 (a * (N - i)) (H.coeff i))

theorem coeff_lem_23 (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    (aux_sym_5556 a N H).coeff i = if i ≤ N then aux_sym_198 (a * (N - i)) (H.coeff i) else 0 := by
  simp only [aux_sym_5556, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem aux_lem_15079 (d : ℕ) (c : R[X]) : (aux_sym_198 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [D.aux_eq_lem_16158]; simp at hj ⊢; omega

theorem coeff_lem_11 (d : ℕ) (c : R[X]) (m : Fin 2 →₀ ℕ) :
    (aux_sym_198 d c).coeff m = 0 ∨ (aux_sym_198 d c).coeff m = c.coeff (m 1) := by
  have h : (aux_sym_198 d c).coeff m = ∑ j ∈ Finset.range (d + 1),
      if j = m 1 then (if Finsupp.single 0 (d - j) + Finsupp.single 1 j = m then c.coeff j else 0) else 0 := by
    simp only [aux_sym_198, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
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

theorem mvpoly_poly_eq_lem_94 (m : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem aeval_lem_9 {d : ℕ} {c : R[X]} (hc : c.natDegree ≤ d) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (aux_sym_198 d c) = c := by
  have e : MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (aux_sym_198 d c) =
      ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [aux_sym_198, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvpoly_poly_eq_lem_94]
    simp
  rw [e]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem coeff_of_poly_lem_6 (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    ((aux_sym_5556 a N H).coeff i).IsHomogeneous (a * (N - i)) := by
  rw [coeff_lem_23]
  split_ifs
  · exact aux_lem_15079 _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem aux_sym_1838 (a N : ℕ) (H : R[X][X]) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    ((aux_sym_5556 a N H).coeff i).coeff m = 0 ∨ ((aux_sym_5556 a N H).coeff i).coeff m = (H.coeff i).coeff (m 1) := by
  rw [coeff_lem_23]
  split_ifs
  · exact coeff_lem_11 _ _ _
  · exact Or.inl (by simp)

theorem poly_le_lem_104 (a N : ℕ) (H : R[X][X]) : (aux_sym_5556 a N H).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [coeff_lem_23, ite_eq_right (by omega)]

theorem eq_of_poly_coeff_lem_17 {a N : ℕ} {H : R[X][X]} (hN : H.natDegree ≤ N)
    (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) : D.mvpolyPolyAevalDef_18 (aux_sym_5556 a N H) = H := by
  refine Polynomial.ext fun i => ?_
  rw [D.mvpolyPolyAevalDef_18, Polynomial.coeff_map, coeff_lem_23]
  split_ifs with hi
  · exact aeval_lem_9 (hc i)
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem aux_lem_4785 {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (c : R[X]) :
    MvPolynomial.map f (aux_sym_198 d c) = aux_sym_198 d (c.map f) := by
  simp [aux_sym_198, map_sum, MvPolynomial.map_monomial, Polynomial.coeff_map]

theorem aux_eq_lem_12127 {S : Type} [CommRing S] (f : R →+* S) (a N : ℕ) (H : R[X][X]) :
    (aux_sym_5556 a N H).map (MvPolynomial.map f) = aux_sym_5556 a N (H.map (mapRingHom f)) := by
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_map, coeff_lem_23, coeff_lem_23, Polynomial.coeff_map, coe_mapRingHom]
  split_ifs
  · exact aux_lem_4785 f _ _
  · exact map_zero _

theorem of_poly_lem_97 [Nontrivial R] {a N : ℕ} {G : R[X][X]} (hG : AuxNs38 a N G) : D.AuxNs6769 a N (aux_sym_5556 a N G) := by
  have h1 : (aux_sym_5556 a N G).coeff N = 1 := by
    rw [coeff_lem_23, ite_eq_left le_rfl, hG.coeff_eq_of_poly_lem_12, Nat.sub_self, Nat.mul_zero]
    simp [aux_sym_198]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one N (poly_le_lem_104 a N G) h1,
    natDegree_eq_of_le_of_coeff_ne_zero (poly_le_lem_104 a N G) (by rw [h1]; exact one_ne_zero),
    fun i _ => coeff_of_poly_lem_6 a N G i⟩

theorem mvpoly_poly_lem_55 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (j : ℕ) :
    (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] P).coeff j =
      P.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, finsetSum_coeff]
  simp only [mvpoly_poly_eq_lem_94, coeff_C_mul_X_pow]
  have h1 : (Finsupp.single 0 (n - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by simp
  rw [Finset.sum_eq_single (Finsupp.single 0 (n - j) + Finsupp.single 1 j)]
  · rw [h1, ite_eq_left rfl]
  · intro m hm aux_sym_8036
    rw [ite_eq_right]
    intro hj
    apply aux_sym_8036
    have hsum := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [aux_sym_5167.D.finsupp_eq_lem_121] at hsum
    ext k
    fin_cases k <;> simp <;> omega
  · intro hm
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

end aux_sym_8613

theorem AuxNs38.map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : AuxNs38 a N G) : AuxNs38 a N (G.map (mapRingHom f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  wt i := by rw [Polynomial.coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)

theorem aux_sym_5701.aux_sym_189 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : aux_sym_5701 K Λ) : 0 ≤ Λ := by
  have h := hK 0 0
  unfold aux_sym_349.aux_sym_2211 at h
  exact (Real.log_nonneg (le_max_left _ _)).trans h

theorem aux_sym_5701.aux_sym_5556 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : aux_sym_5701 K Λ) (a N : ℕ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((aux_sym_8613.aux_sym_5556 a N K).coeff i).coeff m : NumberField.RingOfIntegers F) : F))) ≤ Λ := by
  rcases aux_sym_8613.aux_sym_1838 a N K i m with h | h
  · rw [h, aux_sym_5167.D.aux_eq_zero_lem_1736]
    simpa using hK.aux_sym_189
  · rw [h]
    exact hK i (m 1)

end aux_sym_5167.AuxNs4750

