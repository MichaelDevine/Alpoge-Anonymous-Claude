module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial WittJetPolynomials.PolynomialRingsNs590

private theorem witt_subspace_eq_lem_640 (a b : ℕ) (u : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic2.Roth.wt a b) u = u 0 * a + u 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_two, Arithmetic2.Roth.wt]

private theorem weighted_homog_exists_of_mvpoly_poly_lem {σ K : Type*} [Field K] {w : σ → ℕ}
    {P Q : MvPolynomial σ K} {n : ℕ} (h : (P * Q).IsWeightedHomogeneous w n) (h0 : P * Q ≠ 0) :
    ∃ k, P.IsWeightedHomogeneous w k := by
  classical
  have hP : P ≠ 0 := left_ne_zero_of_mul h0
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h0
  have h_step_hyp_8818 : IsAbsMvpolyPolyEqZeroPred w P ≠ 0 := fun e => hP (polynomial_rings_eq_zero_of_mvpoly_poly_lem_240 e)
  have h_step_hyp_31988 : IsAbsMvpolyPolyEqZeroPred w Q ≠ 0 := fun e => hQ (polynomial_rings_eq_zero_of_mvpoly_poly_lem_240 e)
  have h_step_hyp_18768 : IsAbsMvpolyPolyEqZeroPred w P * IsAbsMvpolyPolyEqZeroPred w Q = Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    refine Polynomial.ext fun j => ?_
    rw [coeff_eq_of_mvpoly_poly_lem_124, Polynomial.coeff_monomial]
    split_ifs with hj
    · subst hj
      exact h.weightedHomogeneousComponent_same
    · exact h.weightedHomogeneousComponent_ne j (fun e => hj e.symm)
  have IsPolyCoeffNatDegLePred6 : (IsAbsMvpolyPolyEqZeroPred w P).natDegree + (IsAbsMvpolyPolyEqZeroPred w Q).natDegree = n := by
    rw [← Polynomial.natDegree_mul h_step_hyp_8818 h_step_hyp_31988, h_step_hyp_18768, Polynomial.natDegree_monomial, if_neg h0]
  have matrix_linear_mem_lem_1702 : (IsAbsMvpolyPolyEqZeroPred w P).natTrailingDegree + (IsAbsMvpolyPolyEqZeroPred w Q).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul h_step_hyp_8818 h_step_hyp_31988, h_step_hyp_18768, Polynomial.natTrailingDegree_monomial h0]
  have h1 := Polynomial.natTrailingDegree_le_natDegree (p := IsAbsMvpolyPolyEqZeroPred w P)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (p := IsAbsMvpolyPolyEqZeroPred w Q)
  refine ⟨(IsAbsMvpolyPolyEqZeroPred w P).natDegree, fun d hd => ?_⟩
  have hc : (IsAbsMvpolyPolyEqZeroPred w P).coeff (Finsupp.weight w d) ≠ 0 := by
    rw [coeff_eq_of_mvpoly_poly_lem_124]
    intro e
    have e' := WittJetPolynomials.coeff_eq_of_mvpoly_poly_lem_290 d e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, WittJetPolynomials.coeff_eq_of_mvpoly_poly_lem_16] at e'
    exact hd e'
  have h3 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have h4 := Polynomial.le_natDegree_of_ne_zero hc
  omega

private theorem coeff_eq_of_mvpoly_poly_lem_118 {K : Type*} [CommRing K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {P : MvPolynomial (Fin 2) K} (hP : P.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) 0) :
    P = C (P.coeff 0) := by
  classical
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu]
  · by_contra coeff_ne_zero_of_val_lem
    have hw := hP coeff_ne_zero_of_val_lem
    rw [witt_subspace_eq_lem_640] at hw
    have h0 : u 0 = 0 := by
      rcases Nat.eq_zero_or_pos (u 0) with h | h
      · exact h
      · have := Nat.mul_pos h ha
        omega
    have h1 : u 1 = 0 := by
      rcases Nat.eq_zero_or_pos (u 1) with h | h
      · exact h
      · have := Nat.mul_pos h hb
        omega
    exact hu (Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩))

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_736 {K : Type*} [CommRing K] (x : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    eval (fun i => (x i : K)) (map (Int.castRingHom K) P) = ((eval x P : ℤ) : K) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem witt_subspace_lt_lem_70 : IsMvpolyPolyPrimeLtPred := by
  intro p _ a b δ Φ x hD _ _ hx
  classical
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hxK : ((x 0 : CoreArithmeticNs2718 p) * (x 1 : CoreArithmeticNs2718 p)) * ((eval x Φ : ℤ) : CoreArithmeticNs2718 p) ≠ 0 := by
    intro h0
    apply hx
    rw [← CharP.intCast_eq_zero_iff (CoreArithmeticNs2718 p) p]
    push_cast
    exact h0
  have h_ne_zero_hyp_1472 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hxK).1
  have h_diff_hyp_60 := (mul_ne_zero_iff.1 hxK).2
  have c1 : ((x 1 : CoreArithmeticNs2718 p)) ^ a ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_1472.2
  have c2 : ((x 0 : CoreArithmeticNs2718 p)) ^ b ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_1472.1
  obtain ⟨L, h_log_abs_hyp_20⟩ : ∃ L, L = mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) := ⟨_, rfl⟩
  rw [← h_log_abs_hyp_20]
  have hL : L = C ((x 1 : CoreArithmeticNs2718 p) ^ a) * X 0 ^ b - C ((x 0 : CoreArithmeticNs2718 p) ^ b) * X 1 ^ a := by
    rw [h_log_abs_hyp_20]
    first
      | (simp only [mvpolyPolyMvpolyDef_204, mvpolyPolyDef_976, map_sub, map_mul, map_pow, map_C, map_X, eq_intCast]; done)
      | simp [mvpolyPolyMvpolyDef_204, mvpolyPolyDef_976]
  have coeff_ne_zero_of_val_lem : (Finsupp.single (1 : Fin 2) a) ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  have hcoeff : ∀ u, L.coeff u =
      (x 1 : CoreArithmeticNs2718 p) ^ a * (if Finsupp.single 0 b = u then 1 else 0) -
        (x 0 : CoreArithmeticNs2718 p) ^ b * (if Finsupp.single 1 a = u then 1 else 0) := by
    intro u
    rw [hL, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  have hcb : L.coeff (Finsupp.single 0 b) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg coeff_ne_zero_of_val_lem]
    simpa using c1
  have hca : L.coeff (Finsupp.single 1 a) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg (Ne.symm coeff_ne_zero_of_val_lem)]
    simpa using c2
  have h_weighted_homog_hyp_2 : L.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (a * b) := by
    intro u hu
    rw [hcoeff] at hu
    by_cases h1 : Finsupp.single 0 b = u
    · subst h1
      rw [witt_subspace_eq_lem_640]
      simp
      ring
    · by_cases h2 : Finsupp.single 1 a = u
      · subst h2
        rw [witt_subspace_eq_lem_640]
        simp
      · rw [if_neg h1, if_neg h2] at hu
        simp at hu
  have h_step_hyp_57622 : eval (fun i => (x i : CoreArithmeticNs2718 p)) L = 0 := by
    rw [hL]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_X]
    ring
  have h_le_hyp_4022 : L ≠ 0 := by
    intro h
    rw [h, WittJetPolynomials.coeff_eq_of_mvpoly_poly_lem_16] at hcb
    exact hcb rfl
  intro d h_finrank_le_hyp_120 h_step_hyp_19122
  obtain ⟨e, he⟩ := h_finrank_le_hyp_120
  have h_deriv_ne_zero_hyp_6 : d * e ≠ 0 := he ▸ h_le_hyp_4022
  have hiso : (d * e).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (a * b) := he ▸ h_weighted_homog_hyp_2
  obtain ⟨k, hk⟩ := weighted_homog_exists_of_mvpoly_poly_lem hiso h_deriv_ne_zero_hyp_6
  obtain ⟨k', hk'⟩ := weighted_homog_exists_of_mvpoly_poly_lem (P := e) (Q := d)
    (by rw [mul_comm]; exact hiso) (by rw [mul_comm]; exact h_deriv_ne_zero_hyp_6)
  have hsum : k + k' = a * b := by
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 h_deriv_ne_zero_hyp_6
    rw [← (hk.mul hk') hu, hiso hu]
  have h_le_hyp_12374 : (d * e).coeff (Finsupp.single 0 b) ≠ 0 := he ▸ hcb
  rw [coeff_mul] at h_le_hyp_12374
  obtain ⟨q, hq, h_ne_zero_hyp_142⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_le_hyp_12374
  have polynomial_rings_eq_lem_774 : q.1 1 = 0 ∧ q.2 1 = 0 := by
    have hq' : q.1 + q.2 = Finsupp.single 0 b := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | exact Finset.mem_antidiagonal.1 hq | simpa using hq
    have := congrArg (fun f => f 1) hq'
    simp at this
    omega
  have hak : a ∣ k := ⟨q.1 0, by
    have hw := hk (left_ne_zero_of_mul h_ne_zero_hyp_142)
    rw [witt_subspace_eq_lem_640, polynomial_rings_eq_lem_774.1] at hw
    rw [← hw]
    ring⟩
  have h_le_hyp_10006 : a ∣ k' := ⟨q.2 0, by
    have hw := hk' (right_ne_zero_of_mul h_ne_zero_hyp_142)
    rw [witt_subspace_eq_lem_640, polynomial_rings_eq_lem_774.2] at hw
    rw [← hw]
    ring⟩
  have h_step_hyp_29766 : (d * e).coeff (Finsupp.single 1 a) ≠ 0 := he ▸ hca
  rw [coeff_mul] at h_step_hyp_29766
  obtain ⟨r, hr, h_eq_hyp_4180⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_hyp_29766
  have hr0 : r.1 0 = 0 ∧ r.2 0 = 0 := by
    have hr' : r.1 + r.2 = Finsupp.single 1 a := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hr | exact Finset.mem_antidiagonal.1 hr | simpa using hr
    have := congrArg (fun f => f 0) hr'
    simp at this
    omega
  have h_le_hyp_774 : b ∣ k := ⟨r.1 1, by
    have hw := hk (left_ne_zero_of_mul h_eq_hyp_4180)
    rw [witt_subspace_eq_lem_640, hr0.1] at hw
    rw [← hw]
    ring⟩
  have h_dvd_hyp_32 : b ∣ k' := ⟨r.2 1, by
    have hw := hk' (right_ne_zero_of_mul h_eq_hyp_4180)
    rw [witt_subspace_eq_lem_640, hr0.2] at hw
    rw [← hw]
    ring⟩
  obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.core_arithmetic_eq_of_prime_lem_4 hak h_le_hyp_774
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.core_arithmetic_eq_of_prime_lem_4 h_le_hyp_10006 h_dvd_hyp_32
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hij : i + j = 1 := by
    have h' : a * b * (i + j) = a * b * 1 := by rw [mul_add, ← hi, ← hj, hsum, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hpos h'
  have core_arithmetic_exists_lem_828 : d ≠ 0 := left_ne_zero_of_mul h_deriv_ne_zero_hyp_6
  have he0 : e ≠ 0 := right_ne_zero_of_mul h_deriv_ne_zero_hyp_6
  rcases Nat.eq_zero_or_pos i with matrix_linear_eq_zero_lem_1390 | matrix_linear_eq_zero_lem_1390
  ·
    have core_arithmetic_exists_lem_758 : k = 0 := by rw [hi, matrix_linear_eq_zero_lem_1390, mul_zero]
    rw [core_arithmetic_exists_lem_758] at hk
    have h_mvpoly_poly_hyp_58 := coeff_eq_of_mvpoly_poly_lem_118 ha hb hk
    have hc : d.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at h_mvpoly_poly_hyp_58
      exact core_arithmetic_exists_lem_828 h_mvpoly_poly_hyp_58
    rw [h_mvpoly_poly_hyp_58]
    exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 hc)
  ·
    exfalso
    have core_arithmetic_exists_lem_758 : k' = 0 := by
      have : j = 0 := by omega
      rw [hj, this, mul_zero]
    rw [core_arithmetic_exists_lem_758] at hk'
    have heC := coeff_eq_of_mvpoly_poly_lem_118 ha hb hk'
    have hc : e.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at heC
      exact he0 heC
    have h_step_hyp_17000 : eval (fun i => (x i : CoreArithmeticNs2718 p)) d = 0 := by
      have h' := h_step_hyp_57622
      rw [he, map_mul, heC, eval_C] at h'
      exact (mul_eq_zero.1 h').resolve_right hc
    obtain ⟨g, hg⟩ := h_step_hyp_19122
    have h' := congrArg (eval (fun i => (x i : CoreArithmeticNs2718 p))) hg
    rw [map_mul, h_step_hyp_17000, zero_mul, mvpolyPolyMvpolyDef_204, polynomial_rings_eq_of_mvpoly_poly_lem_736] at h'
    exact h_diff_hyp_60 h'

end Arithmetic2.Roth.WittSubspaceNs1056
