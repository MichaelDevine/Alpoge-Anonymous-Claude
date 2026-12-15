module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564

open MvPolynomial Filter Topology

namespace AbelianHeightsNs464

noncomputable def mvpolyPolySuppDef_64 {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

variable {σ : Type*}

theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    mvpolyPolySuppDef_64 P = ∑ m ∈ s, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem abelian_heights_le_of_mvpoly_poly_lem_14 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (P + Q) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (s := P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_74 (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_74 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem sum_le_of_mvpoly_poly_lem_10 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_64]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_supp_eq_zero_lem_20 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_64 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpolyPolySuppDef_64]
  · simp [mvpolyPolySuppDef_64, support_monomial, hc]

theorem mvpoly_poly_tot_deg_le_lem_34 (m : Fin 3 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 + m 2 := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three]

noncomputable def mvpolyPolyDerivDef_38 (P : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  pderiv 0 P * X 1 + pderiv 1 P * (6 * X 0 ^ 2 - X 2)

theorem abelian_heights_eq_lem_1172 (m : Fin 3 →₀ ℕ) (c : ℤ) :
    mvpolyPolyDerivDef_38 (monomial m c) =
      monomial (m - Finsupp.single 0 1 + Finsupp.single 1 1) (c * m 0) +
      (monomial (m - Finsupp.single 1 1 + Finsupp.single 0 2) (6 * (c * m 1)) +
      monomial (m - Finsupp.single 1 1 + Finsupp.single 2 1) (-(c * m 1))) := by
  have core_arithmetic_eq_lem_23628 : (6 * X 0 ^ 2 - X 2 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.single 0 2) 6 + monomial (Finsupp.single 2 1) (-1) := by
    rw [X_pow_eq_monomial, X, sub_eq_add_neg, ← map_neg, show (6 : MvPolynomial (Fin 3) ℤ) = C 6 from rfl,
      C_mul_monomial, mul_one]
  rw [mvpolyPolyDerivDef_38, pderiv_monomial, pderiv_monomial, core_arithmetic_eq_lem_23628, X, mul_add, monomial_mul_monomial, monomial_mul_monomial,
    monomial_mul_monomial]
  rw [mul_one, mul_neg_one, mul_comm _ (6 : ℤ)]

theorem sum_mem_of_mvpoly_poly_lem_30 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℤ) :
    mvpolyPolyDerivDef_38 (∑ i ∈ s, f i) = ∑ i ∈ s, mvpolyPolyDerivDef_38 (f i) := by
  simp only [mvpolyPolyDerivDef_38, map_sum, Finset.sum_mul, Finset.sum_add_distrib]

theorem tot_deg_le_lem_220 (m : Fin 3 →₀ ℕ) (i j : Fin 3) (e : ℕ) (a : ℤ) :
    (monomial (m - Finsupp.single i 1 + Finsupp.single j e) (a * m i)).totalDegree ≤
      m 0 + m 1 + m 2 + e - 1 := by
  by_cases hi : m i = 0
  · simp [hi]
  · refine (totalDegree_monomial_le _ _).trans ?_
    refine (le_of_eq (mvpoly_poly_tot_deg_le_lem_34 _)).trans ?_
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega

theorem tot_deg_le_of_mvpoly_poly_lem_268 (P : MvPolynomial (Fin 3) ℤ) :
    (mvpolyPolyDerivDef_38 P).totalDegree ≤ P.totalDegree + 1 := by
  conv_lhs => rw [P.as_sum, sum_mem_of_mvpoly_poly_lem_30]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hm' := le_totalDegree hm
  rw [mvpoly_poly_tot_deg_le_lem_34] at hm'
  rw [abelian_heights_eq_lem_1172]
  have core_arithmetic_eq_lem_23628 : 6 * (P.coeff m * m 1) = (6 * P.coeff m) * m 1 := by ring
  have hn : -(P.coeff m * m 1) = (-P.coeff m) * m 1 := by ring
  rw [core_arithmetic_eq_lem_23628, hn]
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_add _ _).trans (max_le ?_ ?_))) <;>
    refine (tot_deg_le_lem_220 _ _ _ _ _).trans ?_ <;> omega

theorem tot_deg_le_of_mvpoly_poly_lem_60 (P : MvPolynomial (Fin 3) ℤ) :
    mvpolyPolySuppDef_64 (mvpolyPolyDerivDef_38 P) ≤ 7 * P.totalDegree * mvpolyPolySuppDef_64 P := by
  conv_lhs => rw [P.as_sum, sum_mem_of_mvpoly_poly_lem_30]
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans ?_
  rw [mvpolyPolySuppDef_64, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := le_totalDegree hm
  rw [mvpoly_poly_tot_deg_le_lem_34] at hm'
  rw [abelian_heights_eq_lem_1172]
  refine (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans ((Nat.add_le_add_left (abelian_heights_le_of_mvpoly_poly_lem_14 _ _) _).trans ?_)
  simp only [mvpoly_poly_supp_eq_zero_lem_20, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  norm_num
  nlinarith [Nat.zero_le (P.coeff m).natAbs]

noncomputable def IsMvpolyPolyTotDegLePred18 (k : ℕ) : MvPolynomial (Fin 3) ℤ := mvpolyPolyDerivDef_38^[k] (X 0)

theorem tot_deg_le_lem_114 (k : ℕ) :
    (IsMvpolyPolyTotDegLePred18 k).totalDegree ≤ k + 1 ∧ mvpolyPolySuppDef_64 (IsMvpolyPolyTotDegLePred18 k) ≤ 7 ^ k * k.factorial := by
  induction k with
  | zero => simp [IsMvpolyPolyTotDegLePred18, mvpolyPolySuppDef_64, support_X]
  | succ k ih =>
    rw [IsMvpolyPolyTotDegLePred18, Function.iterate_succ_apply', ← IsMvpolyPolyTotDegLePred18]
    refine ⟨(tot_deg_le_of_mvpoly_poly_lem_268 _).trans (by omega), (tot_deg_le_of_mvpoly_poly_lem_60 _).trans ?_⟩
    rw [Nat.factorial_succ, pow_succ]
    calc 7 * (IsMvpolyPolyTotDegLePred18 k).totalDegree * mvpolyPolySuppDef_64 (IsMvpolyPolyTotDegLePred18 k) ≤ 7 * (k + 1) * (7 ^ k * k.factorial) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = 7 ^ k * 7 * ((k + 1) * k.factorial) := by ring

open PeriodPair in
theorem deriv_eq_lem_154 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    ¬ (Λ.derivWeierstrassP =ᶠ[𝓝 z] 0) := by
  intro h
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hconn : IsPreconnected (Λ.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := Λ.lattice)))).isPreconnected
  have witt_subspace_eq_zero_lem_174 : Set.EqOn Λ.derivWeierstrassP 0 (Λ.lattice : Set ℂ)ᶜ :=
    Λ.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz h
  have hconst : Set.EqOn Λ.weierstrassP (fun _ => Λ.weierstrassP z) (Λ.lattice : Set ℂ)ᶜ := by
    refine hopen.eqOn_of_deriv_eq hconn Λ.analyticOnNhd_weierstrassP.differentiableOn
      (differentiableOn_const _) (fun w hw => ?_) hz rfl
    simpa [deriv_weierstrassP] using witt_subspace_eq_zero_lem_174 hw
  have h_step_hyp_47996 : Λ.weierstrassP =ᶠ[𝓝[≠] 0] fun _ => Λ.weierstrassP z := by
    filter_upwards [nhdsWithin_le_nhds (Λ.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    exact hconst fun hl => hw ⟨hl, hw0⟩
  have h_step_hyp_30152 := Λ.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr h_step_hyp_47996, meromorphicOrderAt_const] at h_step_hyp_30152
  split_ifs at h_step_hyp_30152
  · exact WithTop.top_ne_coe (a := (-2 : ℤ)) h_step_hyp_30152
  · simp at h_step_hyp_30152

open PeriodPair in
theorem has_deriv_deriv_prop_lem_2 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasDerivAt Λ.derivWeierstrassP (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) z := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ w ∉ Λ.lattice, Λ.derivWeierstrassP w *
      (deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)) = 0 := by
    intro w hw
    have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP w) w := by
      simpa using ((Λ.analyticOnNhd_weierstrassP w hw).differentiableAt).hasDerivAt
    have hQ := ((Λ.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
    have hL := hQ.pow 2
    have hR := ((hP.pow 3).const_mul 4).sub (hP.const_mul Λ.g₂) |>.sub_const Λ.g₃
    have hE : (fun v => Λ.derivWeierstrassP v ^ 2) =ᶠ[𝓝 w]
        fun v => 4 * Λ.weierstrassP v ^ 3 - Λ.g₂ * Λ.weierstrassP v - Λ.g₃ := by
      filter_upwards [hopen.mem_nhds hw] with v core_arithmetic_eq_lem_15176 using Λ.derivWeierstrassP_sq v core_arithmetic_eq_lem_15176
    have := hL.unique (hR.congr_of_eventuallyEq hE)
    push_cast at this
    linear_combination this / 2
  have h1 := Λ.analyticOnNhd_weierstrassP z hz
  have h2 := (Λ.analyticOnNhd_derivWeierstrassP z hz).deriv
  have hA : AnalyticAt ℂ (fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)) z := by
    fun_prop
  have zmodDef_48 : deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    rcases (Λ.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (deriv_eq_lem_154 Λ hz)
    · have hlim : Tendsto (fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2))
          (𝓝[≠] z) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h, nhdsWithin_le_nhds (hopen.mem_nhds hz)] with w hw hw'
        exact ((mul_eq_zero.mp (mvpoly_poly_tot_deg_le_lem_206 w hw')).resolve_left hw).symm
      exact sub_eq_zero.mp (tendsto_nhds_unique (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  exact zmodDef_48 ▸ ((Λ.analyticOnNhd_derivWeierstrassP z hz).differentiableAt).hasDerivAt

noncomputable def mvpolyPolyCoeffDef (Λ : PeriodPair) (z : ℂ) : Fin 3 → ℂ :=
  ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2]

theorem has_deriv_eq_of_mvpoly_poly_lem (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) (P : MvPolynomial (Fin 3) ℤ) :
    HasDerivAt (fun w => aeval (mvpolyPolyCoeffDef Λ w) P) (aeval (mvpolyPolyCoeffDef Λ z) (mvpolyPolyDerivDef_38 P)) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [mvpolyPolyDerivDef_38] using hasDerivAt_const z (algebraMap ℤ ℂ a)
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp only [mvpolyPolyDerivDef_38, map_add, add_mul]
    ring
  | mul_X p i hp =>
    have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP z) z := by
      simpa using ((Λ.analyticOnNhd_weierstrassP z hz).differentiableAt).hasDerivAt
    fin_cases i
    · convert hp.mul hP using 1
      · funext w; simp [mvpolyPolyCoeffDef]
      · simp [mvpolyPolyDerivDef_38, mvpolyPolyCoeffDef, pderiv_X]; ring
    · convert hp.mul (has_deriv_deriv_prop_lem_2 Λ hz) using 1
      · funext w; simp [mvpolyPolyCoeffDef]
      · simp [mvpolyPolyDerivDef_38, mvpolyPolyCoeffDef, pderiv_X]; ring
    · convert hp.mul (hasDerivAt_const z (Λ.g₂ / 2)) using 1
      · funext w; simp [mvpolyPolyCoeffDef]
      · simp [mvpolyPolyDerivDef_38, mvpolyPolyCoeffDef, pderiv_X]; ring

theorem abelian_heights_eq_lem_12 (Λ : PeriodPair) (k : ℕ) {z : ℂ} (hz : z ∉ Λ.lattice) :
    iteratedDeriv k Λ.weierstrassP z = aeval (mvpolyPolyCoeffDef Λ z) (IsMvpolyPolyTotDegLePred18 k) := by
  induction k generalizing z with
  | zero => simp [IsMvpolyPolyTotDegLePred18, mvpolyPolyCoeffDef]
  | succ k ih =>
    have hE : iteratedDeriv k Λ.weierstrassP =ᶠ[𝓝 z] fun w => aeval (mvpolyPolyCoeffDef Λ w) (IsMvpolyPolyTotDegLePred18 k) := by
      filter_upwards [Λ.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, hE.deriv_eq, (has_deriv_eq_of_mvpoly_poly_lem Λ hz _).deriv]
    simp only [IsMvpolyPolyTotDegLePred18, Function.iterate_succ_apply']

end AbelianHeightsNs464

theorem abelian_heights_eq_lem_2030 : AbelianHeightsNs464 := fun k =>
  ⟨AbelianHeightsNs464.IsMvpolyPolyTotDegLePred18 k, (AbelianHeightsNs464.tot_deg_le_lem_114 k).1,
    (AbelianHeightsNs464.tot_deg_le_lem_114 k).2, fun Λ _ hz => AbelianHeightsNs464.abelian_heights_eq_lem_12 Λ k hz⟩

end Corollaries.CoreArithmeticNs3564
