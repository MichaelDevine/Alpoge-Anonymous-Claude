module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14
public import Proofs.Polynomial.PolyPowerSeriesIdealEq2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private lemma eq_of_ring_hom_lem_251 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (aux_sym_4300 j₀ t).map f = aux_sym_4300 j₀ (f t) := by
  unfold aux_sym_4300
  split_ifs <;> ext <;> simp [map_ofNat f]

private lemma aux_ne_zero_lem_224 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (aux_sym_4300 j₀ (0 : K)).Δ ≠ 0 := by
  unfold aux_sym_4300
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def aux_sym_57 {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    (P : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point)
    (Q : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point) : Prop :=
  ∃ (ξ η : K⟦X⟧)
    (h : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Nonsingular
      (HahnSeries.ofPowerSeries ℤ K ξ) (HahnSeries.ofPowerSeries ℤ K η))
    (h₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Nonsingular (constantCoeff ξ)
      (constantCoeff η)),
    P = .some _ _ h ∧ Q = .some _ _ h₀

private lemma aux_eq_lem_2638 {F : Type} [CommRing F] {W : Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' (hx ▸ hy ▸ h) := by
  subst hx hy
  rfl

private lemma laurent_eq_of_power_series_lem_2 {K : Type} [Field K] {d : K⟦X⟧} (hd : constantCoeff d ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K d⁻¹ = (HahnSeries.ofPowerSeries ℤ K d)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← map_mul, PowerSeries.mul_inv_cancel d hd, map_one]

private lemma eq_of_power_series_lem_18 {K : Type} [Field K] {d : K⟦X⟧} (hd : constantCoeff d ≠ 0) :
    constantCoeff d⁻¹ = (constantCoeff d)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← map_mul, PowerSeries.mul_inv_cancel d hd, map_one]

private lemma of_weierstrass_power_series_lem_10 {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {P P' : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {Q Q' : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} (hP : aux_sym_57 A P Q)
    (hP' : aux_sym_57 A P' Q') (hx : Q.xRep 0 ≠ Q'.xRep 0) : aux_sym_57 A (P + P') (Q + Q') := by
  obtain ⟨ξ, η, h, h₀, rfl, rfl⟩ := hP
  obtain ⟨aux_sym_444, η', h', h₀', rfl, rfl⟩ := hP'
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  set φ := HahnSeries.ofPowerSeries ℤ K
  have hd : constantCoeff (ξ - aux_sym_444) ≠ 0 := by rwa [map_sub, sub_ne_zero]
  have h_step_46656 : φ ξ ≠ φ aux_sym_444 := fun e => hx (by rw [HahnSeries.ofPowerSeries_injective e])
  set ℓ := (η - η') * (ξ - aux_sym_444)⁻¹
  have e1 : (A.map φ).toAffine.slope (φ ξ) (φ aux_sym_444) (φ η) (φ η') = φ ℓ := by
    rw [Affine.slope_of_X_ne h_step_46656, div_eq_mul_inv, map_mul, laurent_eq_of_power_series_lem_2 hd, map_sub,
      map_sub]
  have e0 : (A.map constantCoeff).toAffine.slope (constantCoeff ξ) (constantCoeff aux_sym_444)
      (constantCoeff η) (constantCoeff η') = constantCoeff ℓ := by
    rw [Affine.slope_of_X_ne hx, div_eq_mul_inv, map_mul, eq_of_power_series_lem_18 hd, map_sub,
      map_sub]
  rw [Affine.Point.add_of_X_ne h_step_46656, Affine.Point.add_of_X_ne hx]
  exact ⟨_, _, _, _, aux_eq_lem_2638 (by rw [e1, Affine.map_addX])
    (by rw [e1, Affine.map_addY]), aux_eq_lem_2638 (by rw [e0, Affine.map_addX])
    (by rw [e0, Affine.map_addY])⟩

private lemma of_weierstrass_power_series_lem_6 {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {P : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {Q : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} (hP : aux_sym_57 A P Q)
    (hQ : Q ≠ -Q) : aux_sym_57 A (P + P) (Q + Q) := by
  obtain ⟨ξ, η, h, h₀, rfl, rfl⟩ := hP
  set φ := HahnSeries.ofPowerSeries ℤ K
  have hy0 : constantCoeff η ≠ (A.map constantCoeff).toAffine.negY (constantCoeff ξ)
      (constantCoeff η) := by
    intro e
    apply hQ
    rw [Affine.Point.neg_some]
    exact aux_eq_lem_2638 rfl e
  have hd : constantCoeff (η - A.toAffine.negY ξ η) ≠ 0 := by
    rwa [map_sub, ← Affine.map_negY, sub_ne_zero]
  have hy : φ η ≠ (A.map φ).toAffine.negY (φ ξ) (φ η) := by
    rw [Affine.map_negY]
    intro e
    apply hy0
    rw [Affine.map_negY]
    exact congrArg _ (HahnSeries.ofPowerSeries_injective e)
  set ℓ := (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) * (η - A.toAffine.negY ξ η)⁻¹
  have hnum : φ (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) = 3 * φ ξ ^ 2 +
      2 * (A.map φ).toAffine.a₂ * φ ξ + (A.map φ).toAffine.a₄ - (A.map φ).toAffine.a₁ * φ η := by
    simp [map_ofNat φ]
  have e1 : (A.map φ).toAffine.slope (φ ξ) (φ ξ) (φ η) (φ η) = φ ℓ := by
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_mul_inv, map_mul, laurent_eq_of_power_series_lem_2 hd, hnum,
      map_sub, Affine.map_negY]
  have h_step_30978 : constantCoeff (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) =
      3 * constantCoeff ξ ^ 2 + 2 * (A.map constantCoeff).toAffine.a₂ * constantCoeff ξ +
        (A.map constantCoeff).toAffine.a₄ -
          (A.map constantCoeff).toAffine.a₁ * constantCoeff η := by
    simp [map_ofNat (constantCoeff : K⟦X⟧ →+* K)]
  have e0 : (A.map constantCoeff).toAffine.slope (constantCoeff ξ) (constantCoeff ξ)
      (constantCoeff η) (constantCoeff η) = constantCoeff ℓ := by
    rw [Affine.slope_of_Y_ne rfl hy0, div_eq_mul_inv, map_mul, eq_of_power_series_lem_18 hd, h_step_30978,
      map_sub, Affine.map_negY]
  rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.add_self_of_Y_ne hy0]
  exact ⟨_, _, _, _, aux_eq_lem_2638 (by rw [e1, Affine.map_addX])
    (by rw [e1, Affine.map_addY]), aux_eq_lem_2638 (by rw [e0, Affine.map_addX])
    (by rw [e0, Affine.map_addY])⟩

private lemma le_of_weierstrass_power_series_lem {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {T : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {P₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} {p : ℕ}
    (h5 : 5 ≤ p) (hP₀ : addOrderOf P₀ = p) (hT : aux_sym_57 A T P₀) :
    ∀ k, 1 ≤ k → k < p → aux_sym_57 A (k • T) (k • P₀) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; simpa using hT
  | succ k hk ih =>
    intro hkp
    have ih := ih (by omega)
    rw [succ_nsmul, succ_nsmul]
    rcases Nat.lt_or_ge k 2 with aux_sym_969 | aux_sym_969
    · obtain rfl : k = 1 := by omega
      rw [one_nsmul, one_nsmul]
      refine of_weierstrass_power_series_lem_6 A hT       (fun e => ?_)
      have h2 : (2 : ℕ) • P₀ = 0 := by
        rw [two_nsmul]
        nth_rewrite 2 [e]
        exact add_neg_cancel P₀
      have := Nat.le_of_dvd (by norm_num) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h2)
      omega
    · refine of_weierstrass_power_series_lem_10 A ih hT (fun e => ?_)
      obtain ⟨ξ, η, h, h₀, -, hQ⟩ := ih
      obtain ⟨aux_sym_444, η', h', h₀', -, hQ'⟩ := hT
      rw [hQ, hQ'] at e
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at e
      rcases Affine.Point.X_eq_iff.mp e with e' | e'
      · rw [← hQ, ← hQ'] at e'
        have h1 : (k - 1) • P₀ = 0 := by
          rw [← add_right_cancel_iff (a := P₀), zero_add, ← succ_nsmul,
            Nat.sub_add_cancel (by omega), e']
        have := Nat.le_of_dvd (by omega) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)
        omega
      · rw [← hQ, ← hQ'] at e'
        have h1 : (k + 1) • P₀ = 0 := by rw [succ_nsmul, e', neg_add_cancel]
        have := Nat.le_of_dvd (by omega) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)
        omega

private lemma power_series_eq_of_weierstrass_ring_hom_lem {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧) (ξ : K⟦X⟧)
    {y₀ : K} (h₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Nonsingular (constantCoeff ξ) y₀)
    (hy : y₀ ≠ (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.negY (constantCoeff ξ) y₀) :
    ∃ η : K⟦X⟧, constantCoeff η = y₀ ∧ A.toAffine.Nonsingular ξ η := by
  set g : Polynomial K⟦X⟧ := Polynomial.X ^ 2 + (Polynomial.C (A.a₁ * ξ + A.a₃) * Polynomial.X -
    Polynomial.C (ξ ^ 3 + A.a₂ * ξ ^ 2 + A.a₄ * ξ + A.a₆)) with hg
  have hmonic : g.Monic := Polynomial.monic_X_pow_add (by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))
  have heq := (Affine.equation_iff' _ _).mp h₀.1
  have hgm : g.map constantCoeff = Polynomial.X ^ 2 +
      (Polynomial.C (constantCoeff (A.a₁ * ξ + A.a₃)) * Polynomial.X -
        Polynomial.C (constantCoeff (ξ ^ 3 + A.a₂ * ξ ^ 2 + A.a₄ * ξ + A.a₆))) := by
    simp only [hg, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  have aux_sym_1515 : ∀ z : K, (g.map constantCoeff).eval z = z ^ 2 +
      (constantCoeff A.a₁ * constantCoeff ξ + constantCoeff A.a₃) * z -
      (constantCoeff ξ ^ 3 + constantCoeff A.a₂ * constantCoeff ξ ^ 2 +
        constantCoeff A.a₄ * constantCoeff ξ + constantCoeff A.a₆) := by
    intro z
    rw [hgm]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, map_pow]
    ring
  have aux_sym_2511 : ∀ z : K, (g.map constantCoeff).derivative.eval z = 2 * z +
      (constantCoeff A.a₁ * constantCoeff ξ + constantCoeff A.a₃) := by
    intro z
    rw [hgm]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, map_add, map_mul]
    push_cast
    ring
  obtain ⟨η, h_step_25833, hη⟩ := power_series_eval_eq_zero_of_poly_lem g (by rw [hmonic.leadingCoeff]; exact isUnit_one)
    y₀ (by
      rw [aux_sym_1515]
      simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
      linear_combination heq)
    (by
      rw [aux_sym_2511, isUnit_iff_ne_zero]
      intro e
      apply hy
      simp only [Affine.negY, map_a₁, map_a₃]
      linear_combination e)
  refine ⟨η, h_step_25833, (Affine.nonsingular_iff' _ _).mpr
    ⟨(Affine.equation_iff' _ _).mpr ?_, Or.inr ?_⟩⟩
  · have := hη
    simp only [hg, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at this
    linear_combination this
  · intro e
    have e' := congrArg (constantCoeff : K⟦X⟧ →+* K) e
    simp only [map_add, map_mul, map_ofNat, map_zero, h_step_25833] at e'
    apply hy
    simp only [Affine.negY, map_a₁, map_a₃]
    linear_combination e'

private lemma aux_lem_1965 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (r : (w.valuation K).valuationSubring)
    (hr : w.valuation K (r : K) = 1) : IsUnit r := by
  have hr0 : (r : K) ≠ 0 := fun h => by rw [h, map_zero] at hr; exact zero_ne_one hr
  have hmem : (r : K)⁻¹ ∈ (w.valuation K).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hr, inv_one]
  exact ⟨⟨r, ⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hr0), Subtype.ext (inv_mul_cancel₀ hr0)⟩, rfl⟩

theorem aux_lem_9308 : auxDef_12305 := by
  intro hD hS K _ _ j₀ p P₀ hj hp h5 hP₀
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h_step_48447 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have aux_sym_10693 : ∀ k, 0 < k → k < p → addOrderOf (k • P₀) = p ∧ k • P₀ ≠ 0 := by
    intro k hk hkp
    have aux_sym_8036 : k • P₀ ≠ 0 := fun h => by
      have := Nat.le_of_dvd hk (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h)
      omega
    refine ⟨addOrderOf_eq_prime ?_ aux_sym_8036, aux_sym_8036⟩
    rw [smul_smul, mul_comm, ← smul_smul, ← hP₀, addOrderOf_nsmul_eq_zero, smul_zero]
  have aux_sym_5102 : ∀ k, 0 < k → k < p →
      ((aux_sym_4300 j₀ (0 : K)).preΨ p).eval ((k • P₀).xRep 0) = 0 := by
    intro k hk hkp
    refine (hD K _ (k • P₀) p (aux_ne_zero_lem_224 j₀) hodd h_step_48447 (aux_sym_10693 k hk hkp).2).mp ?_
    rw [← addOrderOf_nsmul_eq_zero (k • P₀), (aux_sym_10693 k hk hkp).1]
  have h_step_55321 := fun k (hk : 0 < k) (hkp : k < p) => hS K j₀ p (k • P₀) hj hp h5 (aux_sym_10693 k hk hkp).1
  obtain ⟨A, hA⟩ : ∃ A : WeierstrassCurve K⟦X⟧, A = aux_sym_4300 j₀ X := ⟨_, rfl⟩
  have h_step_37854 : A.map (constantCoeff : K⟦X⟧ →+* K) = aux_sym_4300 j₀ 0 := by
    rw [hA, eq_of_ring_hom_lem_251, constantCoeff_X]
  have h_step_17891 : A.map (HahnSeries.ofPowerSeries ℤ K) = aux_sym_4300 j₀ (HahnSeries.single 1 1) := by
    rw [hA, eq_of_ring_hom_lem_251, HahnSeries.ofPowerSeries_X]
  have h_step_36501 := aux_ne_zero_lem_224 (K := K) j₀
  revert P₀
  rw [← h_step_37854, ← h_step_17891]
  intro P₀ hP₀ aux_sym_10693 aux_sym_5102 h_step_55321
  set φ := HahnSeries.ofPowerSeries ℤ K with hφ
  have h_step_53293 : Function.Injective φ := HahnSeries.ofPowerSeries_injective
  obtain ⟨x₀, y₀, h₀, h_step_44488⟩ : ∃ x₀ y₀ h₀, P₀ = Affine.Point.some x₀ y₀ h₀ := by
    cases P₀ with
    | zero =>
      rw [← Affine.Point.zero_def, addOrderOf_zero] at hP₀
      omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hpX : (p : K⟦X⟧) ≠ 0 := fun h => h_step_48447 (by simpa using congrArg constantCoeff h)
  have h_step_49765 : ¬ Even (p : ℤ) := by
    rw [Int.even_coe_nat]
    exact Nat.not_even_iff_odd.mpr hodd
  have hlead : IsUnit (A.preΨ p).leadingCoeff := by
    rw [leadingCoeff_preΨ A (by exact_mod_cast hpX)]
    simp only [h_step_49765, ↓reduceIte]
    rw [isUnit_iff_constantCoeff]
    simpa using h_step_48447
  have h_step_21156 : (A.preΨ p).map constantCoeff = (A.map constantCoeff).preΨ p := (map_preΨ _ _ _).symm
  have hneg : P₀ ≠ -P₀ := by
    intro e
    have h2 : (2 : ℕ) • P₀ = 0 := by
      rw [two_nsmul]
      nth_rewrite 2 [e]
      exact add_neg_cancel P₀
    have := Nat.le_of_dvd (by norm_num) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h2)
    omega
  have hy : y₀ ≠ (A.map constantCoeff).toAffine.negY x₀ y₀ := by
    intro e
    apply hneg
    rw [h_step_44488, Affine.Point.neg_some]
    exact aux_eq_lem_2638 rfl e
  obtain ⟨ξ, h_step_12211, hξ⟩ := power_series_eval_eq_zero_of_poly_lem (A.preΨ p) hlead x₀
    (by rw [h_step_21156]; simpa [h_step_44488] using aux_sym_5102 1 one_pos (by omega))
    (by rw [h_step_21156, isUnit_iff_ne_zero]; simpa [h_step_44488] using (h_step_55321 1 one_pos (by omega)).1)
  obtain ⟨η, h_step_25833, hns⟩ := power_series_eq_of_weierstrass_ring_hom_lem A ξ (y₀ := y₀) (h_step_12211 ▸ h₀) (h_step_12211 ▸ hy)
  set T : (A.map φ).toAffine.Point :=
    Affine.Point.some (φ ξ) (φ η) ((Affine.map_nonsingular A h_step_53293 ξ η).mpr hns) with h_step_53689
  have hT : aux_sym_57 A T P₀ :=
    ⟨ξ, η, _, h_step_12211 ▸ h_step_25833 ▸ h₀, rfl, h_step_44488.trans (aux_eq_lem_2638 h_step_12211.symm h_step_25833.symm)⟩
  have hΔ : (A.map φ).Δ ≠ 0 := by
    rw [map_Δ]
    intro e
    apply h_step_36501
    rw [← h_step_37854, map_Δ, (map_eq_zero_iff φ h_step_53293).mp e, map_zero]
  have hpL : (p : LaurentSeries K) ≠ 0 := by
    rw [← map_natCast φ]
    exact (map_ne_zero_iff φ h_step_53293).mpr hpX
  have hpT : p • T = 0 := by
    refine (hD _ (A.map φ) T p hΔ hodd hpL (Affine.Point.some_ne_zero _)).mpr ?_
    simp only [h_step_53689, Affine.Point.xRep_some, Matrix.cons_val_zero]
    rw [map_preΨ, Polynomial.eval_map_apply, hξ, map_zero]
  have hmul := le_of_weierstrass_power_series_lem A h5 hP₀ hT
  have hx : ∀ k, ∃ h_step_38658 : K⟦X⟧, 0 < k → k < p → (k • T).xRep 0 = φ h_step_38658 ∧
      constantCoeff h_step_38658 = (k • P₀).xRep 0 ∧ (A.preΨ p).eval h_step_38658 = 0 := by
    intro k
    by_cases hk : 0 < k ∧ k < p
    · obtain ⟨h_step_38658, h_step_20779, h, h', e1, e2⟩ := hmul k hk.1 hk.2
      refine ⟨h_step_38658, fun _ _ => ⟨by rw [e1]; rfl, by rw [e2]; rfl, ?_⟩⟩
      have hz : p • (k • T) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hpT, smul_zero]
      have h_step_33949 : k • T ≠ 0 := by rw [e1]; exact Affine.Point.some_ne_zero _
      have := (hD _ (A.map φ) (k • T) p hΔ hodd hpL h_step_33949).mp hz
      rw [e1, map_preΨ] at this
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at this
      rw [Polynomial.eval_map_apply] at this
      exact (map_eq_zero_iff φ h_step_53293).mp this
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose xs hxs using hx
  refine ⟨T, xs, addOrderOf_eq_prime hpT (Affine.Point.some_ne_zero _),
    fun k hk hkp => ⟨(hxs k hk hkp).1, (hxs k hk hkp).2.1, ?_⟩⟩
  intro aux_sym_1319 w hw hint n
  set R := (w.valuation K).valuationSubring with hR
  set ι : R →+* K := R.subtype with hι
  have hle : ∀ m : ℕ, w.valuation K (m : K) ≤ 1 := fun m => by
    simpa using w.valuation_le_one (m : 𝓞 K)
  have hvp : w.valuation K (p : K) = 1 := by
    refine le_antisymm (hle p) ?_
    have aux_sym_10106 : w.valuation K (6 : K) ≤ 1 := by simpa using hle 6
    calc (1 : _) = w.valuation K (6 : K) * w.valuation K (p : K) := by rw [← map_mul, hw]
      _ ≤ 1 * w.valuation K (p : K) := by gcongr
      _ = _ := one_mul _
  set B := aux_sym_4300 j₀ (X : R⟦X⟧) with hB
  have hBA : B.map (PowerSeries.map ι) = A := by rw [hB, hA, eq_of_ring_hom_lem_251, PowerSeries.map_X]
  have hfR : (B.preΨ p).map (PowerSeries.map ι) = A.preΨ p := by rw [← map_preΨ, hBA]
  have hcomp : (constantCoeff : K⟦X⟧ →+* K).comp (PowerSeries.map ι) =
      ι.comp constantCoeff := RingHom.ext fun φ => eq_of_power_series_lem_9 ι φ
  have h_step_42244 : ((B.preΨ p).map constantCoeff).map ι = (A.map constantCoeff).preΨ p := by
    rw [Polynomial.map_map, ← hcomp, ← Polynomial.map_map, hfR, map_preΨ]
  have hint' : ∀ i, 0 < i → i < p → w.valuation K ((i • (k • P₀)).xRep 0) ≤ 1 := by
    intro i hi hip
    rw [smul_smul, ← mod_addOrderOf_nsmul, hP₀]
    refine hint _ (Nat.pos_of_ne_zero fun h => ?_) (Nat.mod_lt _ hp.pos)
    rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · have := Nat.le_of_dvd hi h'; omega
    · have := Nat.le_of_dvd hk h'; omega
  have aux_sym_2511 := (h_step_55321 k hk hkp).2 aux_sym_1319 w hw hint'
  set a : R := ⟨(k • P₀).xRep 0, hint k hk hkp⟩ with ha
  have h₁ : IsUnit (((B.preΨ p).map constantCoeff).derivative.eval a) := by
    refine aux_lem_1965 w _ ?_
    change w.valuation K (ι _) = 1
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, h_step_42244]
    exact aux_sym_2511
  have h₀ : ((B.preΨ p).map constantCoeff).eval a = 0 := by
    apply Subtype.val_injective
    change ι _ = ι 0
    rw [map_zero, ← Polynomial.eval_map_apply, h_step_42244]
    exact aux_sym_5102 k hk hkp
  have h_step_40546 : IsUnit ((p : ℕ) : R) := aux_lem_1965 w _ (by simpa using hvp)
  have h_step_35672 : IsUnit (B.preΨ p).leadingCoeff := by
    have h_step_21820 : ((p : ℤ) : R⟦X⟧) ≠ 0 := fun h =>
      h_step_40546.ne_zero (by simpa using congrArg constantCoeff h)
    rw [leadingCoeff_preΨ B h_step_21820]
    simp only [h_step_49765, ↓reduceIte]
    rw [isUnit_iff_constantCoeff]
    simpa using h_step_40546
  obtain ⟨h_step_44398, h_step_33820, h_step_4402⟩ := power_series_eval_eq_zero_of_poly_lem (B.preΨ p) h_step_35672 a h₀ h₁
  have aux_sym_5060 := power_series_eq_of_poly_ring_hom_lem ι (B.preΨ p) a h₁ h_step_33820 h_step_4402 (ψ := xs k)
    (by rw [(hxs k hk hkp).2.1]; rfl) (by rw [hfR]; exact (hxs k hk hkp).2.2)
  rw [← aux_sym_5060, coeff_map]
  exact (coeff n h_step_44398).2

end AuxNs3019
