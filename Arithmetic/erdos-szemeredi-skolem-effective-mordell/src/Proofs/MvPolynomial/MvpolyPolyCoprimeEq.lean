module
public import Proofs.MvPolynomial.MvpolyPolyDet
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial aux_sym_6310.MvpolyPolyNs22

private theorem finsupp_eq_lem_31 (a b : ℕ) (u : Fin 2 →₀ ℕ) :
    Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) u = u 0 * a + u 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt]

private theorem exists_of_mvpoly_lem_2 {σ K : Type*} [Field K] {w : σ → ℕ}
    {P Q : MvPolynomial σ K} {n : ℕ} (h : (P * Q).IsWeightedHomogeneous w n) (h0 : P * Q ≠ 0) :
    ∃ k, P.IsWeightedHomogeneous w k := by
  classical
  have hP : P ≠ 0 := left_ne_zero_of_mul h0
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h0
  have h_step_7754 : aux_decl_106 w P ≠ 0 := fun e => hP (eq_zero_of_mvpoly_lem_42 e)
  have h_step_28206 : aux_decl_106 w Q ≠ 0 := fun e => hQ (eq_zero_of_mvpoly_lem_42 e)
  have h_step_16576 : aux_decl_106 w P * aux_decl_106 w Q = Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    refine Polynomial.ext fun j => ?_
    rw [coeff_eq_of_mvpoly_lem_26, Polynomial.coeff_monomial]
    split_ifs with hj
    · subst hj
      exact h.weightedHomogeneousComponent_same
    · exact h.weightedHomogeneousComponent_ne j (fun e => hj e.symm)
  have aux_sym_8921 : (aux_decl_106 w P).natDegree + (aux_decl_106 w Q).natDegree = n := by
    rw [← Polynomial.natDegree_mul h_step_7754 h_step_28206, h_step_16576, Polynomial.natDegree_monomial, if_neg h0]
  have aux_sym_6778 : (aux_decl_106 w P).natTrailingDegree + (aux_decl_106 w Q).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul h_step_7754 h_step_28206, h_step_16576, Polynomial.natTrailingDegree_monomial h0]
  have h1 := Polynomial.natTrailingDegree_le_natDegree (p := aux_decl_106 w P)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (p := aux_decl_106 w Q)
  refine ⟨(aux_decl_106 w P).natDegree, fun d hd => ?_⟩
  have hc : (aux_decl_106 w P).coeff (Finsupp.weight w d) ≠ 0 := by
    rw [coeff_eq_of_mvpoly_lem_26]
    intro e
    have e' := aux_sym_6310.coeff_eq_of_mvpoly_lem_62 d e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, aux_sym_6310.aux_lem_572] at e'
    exact hd e'
  have h3 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have h4 := Polynomial.le_natDegree_of_ne_zero hc
  omega

private theorem coeff_eq_of_mvpoly_lem_24 {K : Type*} [CommRing K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {P : MvPolynomial (Fin 2) K} (hP : P.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) 0) :
    P = C (P.coeff 0) := by
  classical
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu]
  · by_contra aux_sym_8036
    have hw := hP aux_sym_8036
    rw [finsupp_eq_lem_31] at hw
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

private theorem eval_eq_of_mvpoly_lem_35 {K : Type*} [CommRing K] (x : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    eval (fun i => (x i : K)) (map (Int.castRingHom K) P) = ((eval x P : ℤ) : K) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem aux_lem_11013 : mvpolyPrimeEvalDef_2 := by
  intro p _ a b δ Φ x hD _ _ hx
  classical
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hxK : ((x 0 : aux_sym_7328 p) * (x 1 : aux_sym_7328 p)) * ((eval x Φ : ℤ) : aux_sym_7328 p) ≠ 0 := by
    intro h0
    apply hx
    rw [← CharP.intCast_eq_zero_iff (aux_sym_7328 p) p]
    push_cast
    exact h0
  have h_step_40697 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hxK).1
  have h_step_34320 := (mul_ne_zero_iff.1 hxK).2
  have c1 : ((x 1 : aux_sym_7328 p)) ^ a ≠ 0 := pow_ne_zero _ h_step_40697.2
  have c2 : ((x 0 : aux_sym_7328 p)) ^ b ≠ 0 := pow_ne_zero _ h_step_40697.1
  obtain ⟨L, h_step_47527⟩ : ∃ L, L = mvpolyDef_159 p (aux_sym_7392 a b x) := ⟨_, rfl⟩
  rw [← h_step_47527]
  have hL : L = C ((x 1 : aux_sym_7328 p) ^ a) * X 0 ^ b - C ((x 0 : aux_sym_7328 p) ^ b) * X 1 ^ a := by
    rw [h_step_47527]
    first
      | (simp only [mvpolyDef_159, aux_sym_7392, map_sub, map_mul, map_pow, map_C, map_X, eq_intCast]; done)
      | simp [mvpolyDef_159, aux_sym_7392]
  have aux_sym_8036 : (Finsupp.single (1 : Fin 2) a) ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  have hcoeff : ∀ u, L.coeff u =
      (x 1 : aux_sym_7328 p) ^ a * (if Finsupp.single 0 b = u then 1 else 0) -
        (x 0 : aux_sym_7328 p) ^ b * (if Finsupp.single 1 a = u then 1 else 0) := by
    intro u
    rw [hL, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  have hcb : L.coeff (Finsupp.single 0 b) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg aux_sym_8036]
    simpa using c1
  have hca : L.coeff (Finsupp.single 1 a) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg (Ne.symm aux_sym_8036)]
    simpa using c2
  have h_step_6096 : L.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (a * b) := by
    intro u hu
    rw [hcoeff] at hu
    by_cases h1 : Finsupp.single 0 b = u
    · subst h1
      rw [finsupp_eq_lem_31]
      simp
      ring
    · by_cases h2 : Finsupp.single 1 a = u
      · subst h2
        rw [finsupp_eq_lem_31]
        simp
      · rw [if_neg h1, if_neg h2] at hu
        simp at hu
  have h_step_50991 : eval (fun i => (x i : aux_sym_7328 p)) L = 0 := by
    rw [hL]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_X]
    ring
  have h_step_14704 : L ≠ 0 := by
    intro h
    rw [h, aux_sym_6310.aux_lem_572] at hcb
    exact hcb rfl
  intro d h_step_40507 h_step_16912
  obtain ⟨e, he⟩ := h_step_40507
  have h_step_27393 : d * e ≠ 0 := he ▸ h_step_14704
  have hiso : (d * e).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (a * b) := he ▸ h_step_6096
  obtain ⟨k, hk⟩ := exists_of_mvpoly_lem_2 hiso h_step_27393
  obtain ⟨k', hk'⟩ := exists_of_mvpoly_lem_2 (P := e) (Q := d)
    (by rw [mul_comm]; exact hiso) (by rw [mul_comm]; exact h_step_27393)
  have hsum : k + k' = a * b := by
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 h_step_27393
    rw [← (hk.mul hk') hu, hiso hu]
  have h_step_44413 : (d * e).coeff (Finsupp.single 0 b) ≠ 0 := he ▸ hcb
  rw [coeff_mul] at h_step_44413
  obtain ⟨q, hq, h_step_4304⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_44413
  have aux_sym_1386 : q.1 1 = 0 ∧ q.2 1 = 0 := by
    have hq' : q.1 + q.2 = Finsupp.single 0 b := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | exact Finset.mem_antidiagonal.1 hq | simpa using hq
    have := congrArg (fun f => f 1) hq'
    simp at this
    omega
  have hak : a ∣ k := ⟨q.1 0, by
    have hw := hk (left_ne_zero_of_mul h_step_4304)
    rw [finsupp_eq_lem_31, aux_sym_1386.1] at hw
    rw [← hw]
    ring⟩
  have h_step_35688 : a ∣ k' := ⟨q.2 0, by
    have hw := hk' (right_ne_zero_of_mul h_step_4304)
    rw [finsupp_eq_lem_31, aux_sym_1386.2] at hw
    rw [← hw]
    ring⟩
  have h_step_26302 : (d * e).coeff (Finsupp.single 1 a) ≠ 0 := he ▸ hca
  rw [coeff_mul] at h_step_26302
  obtain ⟨r, hr, h_step_23729⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_26302
  have hr0 : r.1 0 = 0 ∧ r.2 0 = 0 := by
    have hr' : r.1 + r.2 = Finsupp.single 1 a := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hr | exact Finset.mem_antidiagonal.1 hr | simpa using hr
    have := congrArg (fun f => f 0) hr'
    simp at this
    omega
  have h_step_2843 : b ∣ k := ⟨r.1 1, by
    have hw := hk (left_ne_zero_of_mul h_step_23729)
    rw [finsupp_eq_lem_31, hr0.1] at hw
    rw [← hw]
    ring⟩
  have h_step_7284 : b ∣ k' := ⟨r.2 1, by
    have hw := hk' (right_ne_zero_of_mul h_step_23729)
    rw [finsupp_eq_lem_31, hr0.2] at hw
    rw [← hw]
    ring⟩
  obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.aux_sym_1175 hak h_step_2843
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.aux_sym_1175 h_step_35688 h_step_7284
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hij : i + j = 1 := by
    have h' : a * b * (i + j) = a * b * 1 := by rw [mul_add, ← hi, ← hj, hsum, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hpos h'
  have aux_sym_6653 : d ≠ 0 := left_ne_zero_of_mul h_step_27393
  have he0 : e ≠ 0 := right_ne_zero_of_mul h_step_27393
  rcases Nat.eq_zero_or_pos i with aux_sym_8999 | aux_sym_8999
  ·
    have aux_sym_6142 : k = 0 := by rw [hi, aux_sym_8999, mul_zero]
    rw [aux_sym_6142] at hk
    have h_step_21744 := coeff_eq_of_mvpoly_lem_24 ha hb hk
    have hc : d.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at h_step_21744
      exact aux_sym_6653 h_step_21744
    rw [h_step_21744]
    exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 hc)
  ·
    exfalso
    have aux_sym_6142 : k' = 0 := by
      have : j = 0 := by omega
      rw [hj, this, mul_zero]
    rw [aux_sym_6142] at hk'
    have heC := coeff_eq_of_mvpoly_lem_24 ha hb hk'
    have hc : e.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at heC
      exact he0 heC
    have h_step_14986 : eval (fun i => (x i : aux_sym_7328 p)) d = 0 := by
      have h' := h_step_50991
      rw [he, map_mul, heC, eval_C] at h'
      exact (mul_eq_zero.1 h').resolve_right hc
    obtain ⟨g, hg⟩ := h_step_16912
    have h' := congrArg (eval (fun i => (x i : aux_sym_7328 p))) hg
    rw [map_mul, h_step_14986, zero_mul, mvpolyDef_159, eval_eq_of_mvpoly_lem_35] at h'
    exact h_step_34320 h'

end aux_sym_5167.AuxNs191.aux_sym_9507
