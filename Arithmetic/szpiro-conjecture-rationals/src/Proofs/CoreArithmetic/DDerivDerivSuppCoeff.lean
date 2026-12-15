import Proofs.PolynomialRings.DRingCoreArithmeticDeriv

noncomputable section
namespace Arithmetic2.D
open Polynomial

section Deriv
variable {K : Type} [Field K]

private theorem deriv_supp_coeff_eq_lem_4 (u : K[X][X]) (i : ℕ) : (deriv_coeff_nat_deg_le_lem_2 u).coeff i = derivative (u.coeff i) := by
  unfold deriv_coeff_nat_deg_le_lem_2
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem deriv_coeff_eq_lem_72 (u v : K[X][X]) : deriv_coeff_nat_deg_le_lem_2 (u + v) = deriv_coeff_nat_deg_le_lem_2 u + deriv_coeff_nat_deg_le_lem_2 v := by
  ext1 i; simp only [deriv_supp_coeff_eq_lem_4, coeff_add, derivative_add]

private theorem deriv_coeff_eq_zero_lem_18 (u v : K[X][X]) : deriv_coeff_nat_deg_le_lem_2 (u * v) = deriv_coeff_nat_deg_le_lem_2 u * v + u * deriv_coeff_nat_deg_le_lem_2 v := by
  ext1 i
  simp only [deriv_supp_coeff_eq_lem_4, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem coeff_eq_zero_lem_150 (c : K) : deriv_coeff_nat_deg_le_lem_2 (C (C c) : K[X][X]) = 0 := by
  ext1 i; simp only [deriv_supp_coeff_eq_lem_4, coeff_C, coeff_zero]; split_ifs <;> simp

theorem core_arithmetic_eq_lem_9212 {L : Type} [Field L] (f : K →+* L) (u : K[X][X]) :
    (deriv_coeff_nat_deg_le_lem_2 u).map (mapRingHom f) = deriv_coeff_nat_deg_le_lem_2 (u.map (mapRingHom f)) := by
  ext1 i; simp only [coeff_map, deriv_supp_coeff_eq_lem_4, coe_mapRingHom, derivative_map]

private theorem deriv_eq_lem_742 (G u v : K[X][X]) : derivDef_68 G (u * v) = derivDef_68 G u * v + u * derivDef_68 G v := by
  simp only [derivDef_68, deriv_coeff_eq_zero_lem_18, derivative_mul]; ring

theorem deriv_eq_lem_176 (G u : K[X][X]) (c : K) : derivDef_68 G (C (C c) * u) = C (C c) * derivDef_68 G u := by
  rw [deriv_eq_lem_742]; simp only [derivDef_68, coeff_eq_zero_lem_150, derivative_C, mul_zero, sub_zero, zero_mul, zero_add]

theorem core_arithmetic_eq_lem_11896 {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (derivDef_68 G u).map (mapRingHom f) = derivDef_68 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp only [derivDef_68, Polynomial.map_sub, Polynomial.map_mul, core_arithmetic_eq_lem_9212, derivative_map]

theorem core_arithmetic_prop_lem_2648 {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]} (h : IsDerivEqPred G u w) :
    IsDerivEqPred (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold IsDerivEqPred at h ⊢
  rw [derivative_map, ← core_arithmetic_eq_lem_11896, ← core_arithmetic_eq_lem_11896, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← Polynomial.map_mul, h]

theorem deriv_prop_lem_32 (G₁ G₂ : K[X][X]) :
    IsDerivEqPred (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ * (derivative G₂ * deriv_coeff_nat_deg_le_lem_2 G₁ - deriv_coeff_nat_deg_le_lem_2 G₂ * derivative G₁))) +
        derivative G₂ * derivDef_68 (G₁ * G₂) (derivative G₁) - derivative G₁ * derivDef_68 (G₁ * G₂) (derivative G₂)) := by
  unfold IsDerivEqPred
  simp only [derivDef_68, deriv_coeff_eq_zero_lem_18, deriv_coeff_eq_lem_72, derivative_mul, derivative_add]
  ring

end Deriv

section Box
variable {K : Type} [Field K]

private theorem CoreArithmeticDerivNs.mono {A A' T T' : ℕ} {u : K[X][X]} (h : CoreArithmeticDerivNs A T u) (hA : A ≤ A') (hT : T ≤ T') :
    CoreArithmeticDerivNs A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

private theorem CoreArithmeticDerivNs.mul {A₁ A₂ T₁ T₂ : ℕ} {u v : K[X][X]} (hu : CoreArithmeticDerivNs A₁ T₁ u) (core_arithmetic_eq_lem_15176 : CoreArithmeticDerivNs A₂ T₂ v) :
    CoreArithmeticDerivNs (A₁ + A₂) (T₁ + T₂) (u * v) :=
  ⟨natDegree_mul_le.trans (add_le_add hu.1 core_arithmetic_eq_lem_15176.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hu.2 _) (core_arithmetic_eq_lem_15176.2 _))⟩

private theorem CoreArithmeticDerivNs.add {A T : ℕ} {u v : K[X][X]} (hu : CoreArithmeticDerivNs A T u) (core_arithmetic_eq_lem_15176 : CoreArithmeticDerivNs A T v) : CoreArithmeticDerivNs A T (u + v) :=
  ⟨(natDegree_add_le _ _).trans (max_le hu.1 core_arithmetic_eq_lem_15176.1), fun i => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hu.2 i) (core_arithmetic_eq_lem_15176.2 i))⟩

private theorem CoreArithmeticDerivNs.mvpoly_poly_eq_lem_14 {A T : ℕ} {u : K[X][X]} (hu : CoreArithmeticDerivNs A T u) : CoreArithmeticDerivNs A T (-u) :=
  ⟨by rw [natDegree_neg]; exact hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

private theorem CoreArithmeticDerivNs.core_arithmetic_prop_lem_12 {A T : ℕ} {u v : K[X][X]} (hu : CoreArithmeticDerivNs A T u) (core_arithmetic_eq_lem_15176 : CoreArithmeticDerivNs A T v) : CoreArithmeticDerivNs A T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add core_arithmetic_eq_lem_15176.mvpoly_poly_eq_lem_14

theorem CoreArithmeticDerivNs.deriv_coeff_nat_deg_eq_lem_8 {A T : ℕ} {u : K[X][X]} (c : K) (hu : CoreArithmeticDerivNs A T u) : CoreArithmeticDerivNs A T (C (C c) * u) :=
  ⟨(natDegree_C_mul_le _ _).trans hu.1, fun i => by rw [coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hu.2 i)⟩

private theorem CoreArithmeticDerivNs.mvpoly_poly_deriv_mem_lem {A T : ℕ} {u : K[X][X]} (hu : CoreArithmeticDerivNs A T u) : CoreArithmeticDerivNs (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right hu.1 1), fun i => by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hu.2 _⟩

theorem CoreArithmeticDerivNs.deriv_coeff_nat_deg_le_lem_2 {A T : ℕ} {u : K[X][X]} (hu : CoreArithmeticDerivNs A T u) : CoreArithmeticDerivNs A T (deriv_coeff_nat_deg_le_lem_2 u) :=
  ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [deriv_supp_coeff_eq_lem_4, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu.1 hn), derivative_zero],
    fun i => by rw [deriv_supp_coeff_eq_lem_4]; exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (hu.2 i))⟩

theorem coeff_nat_deg_eq_zero_lem_12 {a A n : ℕ} {u : K[X][X]} (hw : ConvexMeasureNs1494 a (n : ℕ) u) (hA : u.natDegree ≤ A) : CoreArithmeticDerivNs A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · rw [h, natDegree_zero]; exact Nat.zero_le _
  · have := hw i h
    have : (0 : ℤ) ≤ (a : ℤ) * i := by positivity
    omega

end Box

section CharP

theorem deriv_ne_zero_of_nat_deg_lem_2 {K : Type} [Field K] {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => (q.coeff (P.natDegree - 1)).coeff 0) h
  simp only [coeff_derivative, Nat.sub_add_cancel hk, hP.coeff_natDegree, one_mul, coeff_zero] at h1
  apply hc
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1
  simpa using h1

theorem nat_deg_eq_lem_28 : IsDerivNatDegExistsPred2 := by
  intro hw K _ p _ a N G G₁ G₂ hG h1 h2 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 hN h_lt_hyp_628 hwt
  have IsPolyCoeffNatDegLePred6 : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.eq_zero_of_dvd_of_lt h hkp; omega
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := hw K a N G G₁ G₂ hG h1 h2 hN hwt
  have mvpoly_poly_eq_lem_1986 : CoreArithmeticDerivNs G₁.natDegree (a * G₁.natDegree) G₁ := coeff_nat_deg_eq_zero_lem_12 abelianHeightsDef_260 le_rfl
  have polynomial_rings_eq_lem_4406 : CoreArithmeticDerivNs G₂.natDegree (a * G₂.natDegree) G₂ := coeff_nat_deg_eq_zero_lem_12 complexAnalyticDef_38 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, IsPolyCoeffNatDegLePred6]
  have hg : derivative G ≠ 0 :=
    deriv_ne_zero_of_nat_deg_lem_2 (hG ▸ h1.mul h2) (by omega) (by rw [hN]; exact hcast N (by omega) h_lt_hyp_628)
  refine ⟨hg, ?_⟩
  have has_deriv_eq_lem_62 : derivative G₂ ≠ 0 := deriv_ne_zero_of_nat_deg_lem_2 h2 core_arithmetic_eq_lem_1694 (hcast _ core_arithmetic_eq_lem_1694 (by omega))
  have bG : CoreArithmeticDerivNs N (a * N) G := by rw [hG, ← IsPolyCoeffNatDegLePred6, mul_add]; exact mvpoly_poly_eq_lem_1986.mul polynomial_rings_eq_lem_4406
  have abs_lt_lem_418 := bG.mvpoly_poly_deriv_mem_lem
  have h_eq_hyp_8750 := bG.deriv_coeff_nat_deg_le_lem_2
  have norm_le_of_abs_lem_10 := mvpoly_poly_eq_lem_1986.mvpoly_poly_deriv_mem_lem
  have norm_le_of_abs_lem_20 := polynomial_rings_eq_lem_4406.mvpoly_poly_deriv_mem_lem
  have bu : CoreArithmeticDerivNs (N - 1) (a * N) (derivative G₁ * G₂) := (norm_le_of_abs_lem_10.mul polynomial_rings_eq_lem_4406).mono (by omega) (by omega)
  have discrDef_16 : CoreArithmeticDerivNs N (a * N) (derivative G₂ * deriv_coeff_nat_deg_le_lem_2 G₁ - deriv_coeff_nat_deg_le_lem_2 G₂ * derivative G₁) :=
    ((norm_le_of_abs_lem_20.mul mvpoly_poly_eq_lem_1986.deriv_coeff_nat_deg_le_lem_2).mono (by omega) (by omega)).core_arithmetic_prop_lem_12 ((polynomial_rings_eq_lem_4406.deriv_coeff_nat_deg_le_lem_2.mul norm_le_of_abs_lem_10).mono (by omega) (by omega))
  have h_step_hyp_56130 : CoreArithmeticDerivNs (N + G₁.natDegree) (a * N + a * G₁.natDegree) (derivDef_68 G (derivative G₁)) :=
    ((abs_lt_lem_418.mul norm_le_of_abs_lem_10.deriv_coeff_nat_deg_le_lem_2).mono (by omega) (by omega)).core_arithmetic_prop_lem_12 ((h_eq_hyp_8750.mul norm_le_of_abs_lem_10.mvpoly_poly_deriv_mem_lem).mono (by omega) (by omega))
  have h_step_hyp_45766 : CoreArithmeticDerivNs (N + G₂.natDegree) (a * N + a * G₂.natDegree) (derivDef_68 G (derivative G₂)) :=
    ((abs_lt_lem_418.mul norm_le_of_abs_lem_20.deriv_coeff_nat_deg_le_lem_2).mono (by omega) (by omega)).core_arithmetic_prop_lem_12 ((h_eq_hyp_8750.mul norm_le_of_abs_lem_20.mvpoly_poly_deriv_mem_lem).mono (by omega) (by omega))
  have h_step_hyp_1990 : 2 * a * N = a * N + a * N := by ring
  have t1 : CoreArithmeticDerivNs (2 * N) (2 * a * N) (derivative G₁ * derivative G₂ *
      (derivative G₂ * deriv_coeff_nat_deg_le_lem_2 G₁ - deriv_coeff_nat_deg_le_lem_2 G₂ * derivative G₁)) := ((norm_le_of_abs_lem_10.mul norm_le_of_abs_lem_20).mul discrDef_16).mono (by omega) (by omega)
  have t2 : CoreArithmeticDerivNs (2 * N) (2 * a * N) (derivative G₂ * derivDef_68 G (derivative G₁)) :=
    (norm_le_of_abs_lem_20.mul h_step_hyp_56130).mono (by omega) (by omega)
  have matrix_linear_le_lem_2088 : CoreArithmeticDerivNs (2 * N) (2 * a * N) (derivative G₁ * derivDef_68 G (derivative G₂)) :=
    (norm_le_of_abs_lem_10.mul h_step_hyp_45766).mono (by omega) (by omega)
  have logFinPlaceDef : CoreArithmeticDerivNs (2 * N) (2 * a * N) (-(2 * (derivative G₁ * derivative G₂ *
      (derivative G₂ * deriv_coeff_nat_deg_le_lem_2 G₁ - deriv_coeff_nat_deg_le_lem_2 G₂ * derivative G₁))) + derivative G₂ * derivDef_68 G (derivative G₁) -
        derivative G₁ * derivDef_68 G (derivative G₂)) := by
    have h_eq_hyp_3670 := t1.add t1
    rw [← two_mul] at h_eq_hyp_3670
    exact (h_eq_hyp_3670.mvpoly_poly_eq_lem_14.add t2).core_arithmetic_prop_lem_12 matrix_linear_le_lem_2088
  have hR := deriv_prop_lem_32 G₁ G₂
  rw [← hG] at hR
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, norm_le_of_abs_lem_20.mvpoly_poly_eq_lem_14.mono (by omega) (by omega),
      (polynomial_rings_eq_lem_4406.deriv_coeff_nat_deg_eq_lem_8 _).mono (by omega) (by omega), ?_, Or.inl (neg_ne_zero.mpr has_deriv_eq_lem_62)⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    exact Or.inl ⟨_, _, bu, logFinPlaceDef, hR, Or.inr hex⟩

end CharP

section CharZero

theorem core_arithmetic_eq_lem_5458 : IsDerivIrredNatDegExistsPred := by
  intro hk L _ _ N G h_step_hyp_18768 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective (fun u : L[X][X] => u.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h_step_hyp_18768.map _
  have h_le_hyp_4398 : (G.map (mapRingHom ι)).natDegree = N := by rw [h_step_hyp_18768.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    deriv_ne_zero_of_nat_deg_lem_2 hmb (by omega) (by rw [h_le_hyp_4398]; exact_mod_cast (by omega : N ≠ 0))
  have matrix_linear_eq_lem_5466 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h_le_hyp_4398])
  constructor
  · intro u w hu hR
    have hRb := core_arithmetic_prop_lem_2648 ι hR
    obtain ⟨IsCoreArithmeticLtPred24, hcb⟩ := hk (AlgebraicClosure L) (G.map (mapRingHom ι)) (u.map (mapRingHom ι)) hmb hirr
      ⟨w.map (mapRingHom ι), hRb⟩
    have witt_subspace_eq_zero_lem_174 : u.map (mapRingHom ι) - C (C IsCoreArithmeticLtPred24) * derivative (G.map (mapRingHom ι)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hcb ?_
      rw [h_le_hyp_4398]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hu)
        ((natDegree_C_mul_le _ _).trans matrix_linear_eq_lem_5466))) (by omega)
    have h_ideal_mem_hyp_64 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h_step_hyp_18768.coeff_natDegree, one_mul]
    have matrix_linear_eq_lem_10524 := congrArg (fun q => (q.coeff (N - 1)).coeff 0) (sub_eq_zero.mp witt_subspace_eq_zero_lem_174)
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, derivative_map, coeff_map, h_ideal_mem_hyp_64, coe_mapRingHom,
      Polynomial.map_natCast, coeff_C_mul, natCast_coeff_zero] at matrix_linear_eq_lem_10524
    have val_fld_4070 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h_le_hyp_12374 : IsCoreArithmeticLtPred24 = ι c := by
      rw [map_div₀, matrix_linear_eq_lem_10524, map_natCast]
      exact (mul_div_cancel_right₀ IsCoreArithmeticLtPred24 (by exact_mod_cast (by omega : N ≠ 0))).symm
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      show u.map (mapRingHom ι) = (C (C c) * derivative G).map (mapRingHom ι)
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, ← h_le_hyp_12374, ← derivative_map]
      exact sub_eq_zero.mp witt_subspace_eq_zero_lem_174
    refine ⟨?_, c, hu'⟩
    unfold IsDerivEqPred at hR
    rw [hu', deriv_eq_lem_176] at hR
    have h0 : G * w = 0 := by rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h_step_hyp_18768.ne_zero
  · intro x y hy hxy
    have h_step_hyp_23152 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      have := congrArg (Polynomial.map (mapRingHom ι)) hxy
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero] using this
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination h_step_hyp_23152⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y.map (mapRingHom ι) = 0 :=
        eq_zero_of_dvd_of_natDegree_lt h (by rw [h_le_hyp_4398]; exact lt_of_le_of_lt natDegree_map_le hy)
      have h_ne_zero_hyp_98 : y = 0 := hinj (by simpa using hy0)
      rw [h_ne_zero_hyp_98, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h_step_hyp_18768.ne_zero, h_ne_zero_hyp_98⟩
    · exfalso
      have := natDegree_le_of_dvd h hgb
      omega

end CharZero

end Arithmetic2.D
