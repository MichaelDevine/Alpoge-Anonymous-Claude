module
public import Proofs.MatrixLinear.PolynomialRingsNs518MatrixLinearStruct242

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

namespace MatrixLinearNs1094

theorem tot_deg_eq_of_mvpoly_poly_lem_28 {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  have key : ∀ i ∈ Finset.range (p.totalDegree + 1), ∀ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent (p.totalDegree + q.totalDegree)
          (homogeneousComponent i p * homogeneousComponent j q) =
        if i = p.totalDegree ∧ j = q.totalDegree then
          homogeneousComponent i p * homogeneousComponent j q else 0 := by
    intro i hi j hj
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q)))]
    simp only [Finset.mem_range] at hi hj
    exact if_congr (by omega) rfl rfl
  have e : p * q = ∑ i ∈ Finset.range (p.totalDegree + 1), ∑ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent i p * homogeneousComponent j q := by
    rw [← Finset.sum_mul_sum, sum_homogeneousComponent, sum_homogeneousComponent]
  rw [e, map_sum,
    Finset.sum_congr rfl fun i hi => (map_sum _ _ _).trans (Finset.sum_congr rfl fun j hj => key i hi j hj)]
  simp [ite_and]

theorem tot_deg_lt_of_mvpoly_poly_lem_8 {F : Type*} [Field F] {W d : MvPolynomial (Fin 2) F} {D : ℕ}
    (hW : W.IsHomogeneous D) (h_prod_ne_zero_hyp_6 : W ≠ 0) (hd : d ∣ W) (hu : ¬ IsUnit d) :
    0 < d.totalDegree ∧ homogeneousComponent d.totalDegree d ∣ W := by
  obtain ⟨q, rfl⟩ := hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := left_ne_zero_of_mul h_prod_ne_zero_hyp_6
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := right_ne_zero_of_mul h_prod_ne_zero_hyp_6
  refine ⟨Nat.pos_of_ne_zero fun h => hu ?_, ?_⟩
  · rw [totalDegree_eq_zero_iff_eq_C.1 h] at core_arithmetic_exists_lem_828 ⊢
    exact (Ne.isUnit fun h0 => core_arithmetic_exists_lem_828 (by rw [h0, map_zero])).map C
  · have IsPolyCoeffNatDegLePred6 : D = d.totalDegree + q.totalDegree := by
      rw [← hW.totalDegree h_prod_ne_zero_hyp_6, totalDegree_mul_of_isDomain core_arithmetic_exists_lem_828 polynomial_rings_eq_lem_1442]
    refine ⟨homogeneousComponent q.totalDegree q, ?_⟩
    rw [← tot_deg_eq_of_mvpoly_poly_lem_28, ← IsPolyCoeffNatDegLePred6, homogeneousComponent_eq_self hW]

theorem matrix_linear_ne_zero_of_mvpoly_poly_lem_2 {K : Type*} [Field K] [IsAlgClosed K] {h : MvPolynomial (Fin 2) K}
    {n : ℕ} (hh : h.IsHomogeneous n) (hn : 0 < n) : ∃ x : Fin 2 → K, x ≠ 0 ∧ eval x h = 0 := by
  set g : Polynomial K := aeval ![Polynomial.X, 1] h with hg
  have hgh : g.homogenize n = h := Polynomial.homogenize_eq_of_isHomogeneous hh hg.symm
  by_cases h0 : g.natDegree = 0
  · refine ⟨![1, 0], fun e => by simpa using congr_fun e 0, ?_⟩
    rw [← hgh, Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.homogenize_C]
    simp [hn.ne']
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g fun e => h0 (Polynomial.natDegree_eq_of_degree_eq_some e)
    refine ⟨![z, 1], fun e => by simpa using congr_fun e 1, ?_⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : MvPolynomial (Fin 2) K,
        Polynomial.eval z (aeval ![Polynomial.X, 1] p) = eval ![z, 1] p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => fin_cases i <;> simp [hp]
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← hg]
    exact hz

end MatrixLinearNs1094

open MatrixLinearNs1094 in
theorem matrix_linear_ne_zero_lem_522 : MatrixLinearNs1094 := by
  intro F _ U V D D' hU hV witt_subspace_eq_zero_lem_174 d hdU h_mem_hyp_2414
  by_contra hu
  have coeff_ne_zero_of_val_lem : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    have := witt_subspace_eq_zero_lem_174 ![1, 0] (by simp [hc.1]) (by simp [hc.2])
    simpa using congr_fun this 0
  have hpos : 0 < d.totalDegree ∧ ∀ {W : MvPolynomial (Fin 2) F} {E : ℕ}, W.IsHomogeneous E → d ∣ W →
      homogeneousComponent d.totalDegree d ∣ W := by
    refine ⟨?_, fun {W E} hW h_tot_deg_le_hyp_12 => ?_⟩
    · rcases coeff_ne_zero_of_val_lem with h | h
      · exact (tot_deg_lt_of_mvpoly_poly_lem_8 hU h hdU hu).1
      · exact (tot_deg_lt_of_mvpoly_poly_lem_8 hV h h_mem_hyp_2414 hu).1
    · by_cases h_prod_ne_zero_hyp_6 : W = 0
      · rw [h_prod_ne_zero_hyp_6]; exact dvd_zero _
      · exact (tot_deg_lt_of_mvpoly_poly_lem_8 hW h_prod_ne_zero_hyp_6 h_tot_deg_le_hyp_12 hu).2
  set t := homogeneousComponent d.totalDegree d
  obtain ⟨x, hx0, hx⟩ := matrix_linear_ne_zero_of_mvpoly_poly_lem_2
    ((homogeneousComponent_isHomogeneous d.totalDegree d).map (algebraMap F (AlgebraicClosure F))) hpos.1
  have hxt : aeval x t = 0 := by rwa [eval_map, ← aeval_def] at hx
  have h_step_hyp_4406 : ∀ {W : MvPolynomial (Fin 2) F}, t ∣ W → aeval x W = 0 := by
    rintro W ⟨q, rfl⟩
    rw [map_mul, hxt, zero_mul]
  exact hx0 (witt_subspace_eq_zero_lem_174 x (h_step_hyp_4406 (hpos.2 hU hdU)) (h_step_hyp_4406 (hpos.2 hV h_mem_hyp_2414)))

end Arithmetic2.PolynomialRingsNs518
