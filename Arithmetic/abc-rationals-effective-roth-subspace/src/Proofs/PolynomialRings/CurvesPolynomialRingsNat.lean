import Proofs.CoreArithmetic.CurvesCoeffLePred4
import Proofs.MatrixLinear.ExplicitBoundsDerivDvd12
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1364

noncomputable section

namespace ExplicitBounds.Curves

open Polynomial

private theorem polynomial_rings_prop_of_nat_deg_lem {K : Type} [Field K] {a A n : ℕ} {u : K[X][X]} (hw : CombinatoricsGraphNs552 a n u)
    (hA : u.natDegree ≤ A) : CoreArithmeticNs1364 A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

private theorem deriv_prop_lem_42 {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : CoreArithmeticNs1364 A T u) : CoreArithmeticNs1364 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.mvpoly_poly_deriv_mem_lem.2⟩

theorem DerivIrredNatDegStruct :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → IsDerivCoeffEqPred G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G h_step_hyp_18768 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h_step_hyp_18768.map _
  have h_le_hyp_4398 : (G.map (mapRingHom ι)).natDegree = N := by rw [h_step_hyp_18768.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    deriv_ne_zero_of_nat_deg_lem_2 hmb (by omega) (by rw [h_le_hyp_4398]; exact_mod_cast (by omega : N ≠ 0))
  have matrix_linear_eq_lem_5466 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h_le_hyp_4398])
  constructor
  · intro u w hu hR
    have hRb := core_arithmetic_prop_lem_2372 ι hR
    obtain ⟨IsCoreArithmeticLtPred24, hcb⟩ := deriv_dvd_of_irred_lem (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have witt_subspace_eq_zero_lem_174 : u.map (mapRingHom ι) = C (C IsCoreArithmeticLtPred24) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [h_le_hyp_4398]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans matrix_linear_eq_lem_5466))) (by omega)
    have h_ideal_mem_hyp_64 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h_step_hyp_18768.coeff_natDegree,
        one_mul]
    have matrix_linear_eq_lem_10524 := congrArg (fun q => (q.coeff (N - 1)).coeff 0) witt_subspace_eq_zero_lem_174
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, h_ideal_mem_hyp_64, Polynomial.map_natCast,
      natCast_coeff_zero] at matrix_linear_eq_lem_10524
    have val_fld_4070 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h_le_hyp_12374 : IsCoreArithmeticLtPred24 = ι c := by
      rw [map_div₀, matrix_linear_eq_lem_10524, map_natCast, mul_div_cancel_right₀ IsCoreArithmeticLtPred24 (by exact_mod_cast val_fld_4070)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← h_le_hyp_12374, ← derivative_map]
      exact witt_subspace_eq_zero_lem_174
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [IsDerivCoeffEqPred, derivDef_120, hu', core_arithmetic_eq_lem_19592] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h_step_hyp_18768.ne_zero
  · intro x y hy hxy
    have h_step_hyp_23152 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination h_step_hyp_23152⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [h_le_hyp_4398]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h_step_hyp_18768.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

theorem DerivNatDegStruct4 :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      CombinatoricsGraphNs552 a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], CoreArithmeticNs1364 (N - 1) (a * N) u ∧ CoreArithmeticNs1364 (2 * N) (2 * a * N) w ∧
        IsDerivCoeffEqPred G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], CoreArithmeticNs1364 (N - 1) (a * N) x ∧ CoreArithmeticNs1364 (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 hN h_lt_hyp_628 hwt
  have IsPolyCoeffNatDegLePred6 : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := core_arithmetic_eq_lem_5576 K a N G G₁ G₂ hG h1 h2 hN hwt
  have mvpoly_poly_eq_lem_1986 : CoreArithmeticNs1364 G₁.natDegree (a * G₁.natDegree) G₁ := polynomial_rings_prop_of_nat_deg_lem abelianHeightsDef_260 le_rfl
  have polynomial_rings_eq_lem_4406 : CoreArithmeticNs1364 G₂.natDegree (a * G₂.natDegree) G₂ := polynomial_rings_prop_of_nat_deg_lem complexAnalyticDef_38 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, IsPolyCoeffNatDegLePred6]
  have hg : derivative G ≠ 0 :=
    deriv_ne_zero_of_nat_deg_lem_2 (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) h_lt_hyp_628)
  refine ⟨hg, ?_⟩
  have bG : CoreArithmeticNs1364 N (a * N) G := by rw [hG, ← IsPolyCoeffNatDegLePred6, mul_add]; exact mvpoly_poly_eq_lem_1986.mul polynomial_rings_eq_lem_4406
  have norm_le_of_abs_lem_10 := deriv_prop_lem_42 mvpoly_poly_eq_lem_1986
  have norm_le_of_abs_lem_20 := deriv_prop_lem_42 polynomial_rings_eq_lem_4406
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, norm_le_of_abs_lem_20.mvpoly_poly_eq_lem_14.mono (by omega) (by omega),
      (polynomial_rings_eq_lem_4406.nat_deg_eq_lem _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (deriv_ne_zero_of_nat_deg_lem_2 h2 core_arithmetic_eq_lem_1694 (hcast _ core_arithmetic_eq_lem_1694 (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := deriv_prop_lem_44 G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (norm_le_of_abs_lem_10.mul polynomial_rings_eq_lem_4406).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have abs_lt_lem_418 := bG.mvpoly_poly_deriv_mem_lem
    have h_eq_hyp_8750 := bG.derivSuppCoeffDef
    have discrDef_16 : CoreArithmeticNs1364 N (a * N) (derivative G₂ * derivSuppCoeffDef G₁ -
        derivSuppCoeffDef G₂ * derivative G₁) :=
      ((polynomial_rings_eq_lem_4406.mvpoly_poly_deriv_mem_lem.mul mvpoly_poly_eq_lem_1986.derivSuppCoeffDef).mono (by omega) (by omega)).core_arithmetic_prop_lem_12
        ((polynomial_rings_eq_lem_4406.derivSuppCoeffDef.mul mvpoly_poly_eq_lem_1986.mvpoly_poly_deriv_mem_lem).mono (by omega) (by omega))
    have abs_le_lem_890 : ∀ {A T : ℕ} {v : K[X][X]}, CoreArithmeticNs1364 A T v →
        CoreArithmeticNs1364 (N + A) (a * N + T) (mvpolyPolyDetDef_2 G v) := fun core_arithmetic_eq_lem_15176 =>
      (abs_lt_lem_418.mul core_arithmetic_eq_lem_15176.derivSuppCoeffDef).core_arithmetic_prop_lem_12 (h_eq_hyp_8750.mul core_arithmetic_eq_lem_15176.mvpoly_poly_deriv_mem_lem)
    have h_step_hyp_1990 : 2 * a * N = a * N + a * N := by ring
    have t1 := ((mvpoly_poly_eq_lem_1986.mvpoly_poly_deriv_mem_lem.mul polynomial_rings_eq_lem_4406.mvpoly_poly_deriv_mem_lem).mul discrDef_16).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (polynomial_rings_eq_lem_4406.mvpoly_poly_deriv_mem_lem.mul (abs_le_lem_890 mvpoly_poly_eq_lem_1986.mvpoly_poly_deriv_mem_lem)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have matrix_linear_le_lem_2088 := (mvpoly_poly_eq_lem_1986.mvpoly_poly_deriv_mem_lem.mul (abs_le_lem_890 polynomial_rings_eq_lem_4406.mvpoly_poly_deriv_mem_lem)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.mvpoly_poly_eq_lem_14.add t2).core_arithmetic_prop_lem_12 matrix_linear_le_lem_2088

end ExplicitBounds.Curves
