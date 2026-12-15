import Mathlib
import Proofs.AbelianHeights.AbelianHeightsGenNsGenArtinGaloisNs912
import Proofs.PolynomialRings.AbelianHeightsGenNsMvpolyPolyEq
import Proofs.WittSubspace.WittSubspaceNs956InfPlaceFin
import Proofs.WittSubspace.GInfPlaceProd

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A AbelianHeightsNs446.G MvPolynomial NumberField

noncomputable section

lemma log_height_log_norm_le_lem_2 (y : ℝ) : Real.log y ≤ Real.posLog y := by
  rw [Real.posLog]; exact le_max_right _ _

lemma convex_measure_eq_of_diff_norm_lem {K1 : Type} [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (x : K1) :
    -Height.logHeight₁ x ≤ Real.log ‖ι x‖ := by
  have h := NumberField.logHeight₁_eq (x⁻¹)
  rw [Height.logHeight₁_inv] at h
  set w := InfinitePlace.mk ι
  have hw : w (x⁻¹) = ‖ι x‖⁻¹ := by rw [InfinitePlace.apply, map_inv₀, norm_inv]
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K1, Real.posLog (v x⁻¹) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x⁻¹) ≤ ∑ v : InfinitePlace K1, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K1 => (v.mult : ℝ) * Real.posLog (v x⁻¹))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x⁻¹) ≤ (w.mult : ℝ) * Real.posLog (w x⁻¹) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 := log_height_log_norm_le_lem_2 (w x⁻¹)
  have h5 : Real.log (w x⁻¹) = -Real.log ‖ι x‖ := by rw [hw, Real.log_inv]
  linarith

lemma witt_subspace_eq_lem_2020 {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) :
    wittSubspaceDef_482 (abelianHeightsDef_556 l1 r) = abelianHeightsDef_556 l1 r ∘ (fun o : Option (Fin 9) => o.elim 0 id) := by
  funext o
  cases o with
  | none => simp [wittSubspaceDef_482, abelianHeightsDef_556]
  | some j => rfl

lemma log_height_nat_deg_le_of_poly_lem {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1)
    (G : MvPolynomial (Fin 9) ℤ) :
    Height.logHeight₁ (aeval (abelianHeightsDef_556 l1 r) G) ≤
      G.totalDegree * Height.logHeight (abelianHeightsDef_556 l1 r) + Module.finrank ℚ K1 * Real.log (mvpolyPolySuppDef_6 G) := by
  have h := AbelianHeightsNs446.G.witt_subspace_eq_zero_lem_32 K1 (Fin 9) G (abelianHeightsDef_556 l1 r)
  have h2 : Height.logHeight (wittSubspaceDef_482 (abelianHeightsDef_556 l1 r)) ≤ Height.logHeight (abelianHeightsDef_556 l1 r) := by
    rw [witt_subspace_eq_lem_2020]; exact Height.logHeight_comp_le _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) G.totalDegree)
  linarith

lemma convex_measure_le_lem_744 {l : ℂ} (Λ : AbelianHeightsNs22 l) : 1 ≤ Λ.N := by
  unfold AbelianHeightsNs22.N
  have hind := (LinearIndependent.pair_iff).1 Λ.L1.indep
  by_contra hN
  have hd : Λ.M.det = 0 := by omega
  rw [Matrix.det_fin_two] at hd
  have hd' : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) = 0 := by exact_mod_cast hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.prop_fld_1538, Λ.hM1]; push_cast; linear_combination Λ.L2.ω₁ * hd'
  have e2 : ((Λ.M 1 0 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 0 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.prop_fld_1538, Λ.hM1]; push_cast; linear_combination -Λ.L2.ω₂ * hd'
  have r1 := hind (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ)) (by simpa [Complex.real_smul] using e1)
  have r2 := hind (Λ.M 1 0 : ℝ) (-(Λ.M 0 0 : ℝ)) (by simpa [Complex.real_smul] using e2)
  have complex_analytic_eq_lem_38 : Λ.M 0 0 = 0 := by have := r2.2; exact_mod_cast neg_eq_zero.mp this
  have h_step_hyp_40066 : Λ.M 0 1 = 0 := by have := r1.2; exact_mod_cast neg_eq_zero.mp this
  have hw : Λ.L1.ω₁ = 0 := by rw [Λ.prop_fld_1538, complex_analytic_eq_lem_38, h_step_hyp_40066]; simp
  have := (hind 1 0 (by simp [hw])).1
  exact one_ne_zero this

lemma witt_subspace_le_lem_930 {K1 : Type} [Field K1] [NumberField K1] (x : K1) : 0 ≤ AbelianHeightsNs446.affineHeight x := by
  have h := AbelianHeightsNs446.G.LogHeightFinrankStruct12 K1 x
  have h0 := Height.zero_le_logHeight₁ x
  have hd : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  rw [h] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg hd (not_le.mp hneg)
  linarith

lemma matrix_linear_le_lem_2140 (L d h idealNormIdealDiscrDef_2 lL T : ℝ) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (h_step_hyp_60666 : 1000 * d * h ≤ L) (hh : 26 ≤ h)
    (h_log_ne_zero_hyp : 26 * idealNormIdealDiscrDef_2 ≤ h) (h_le_hyp_4494 : 0 ≤ idealNormIdealDiscrDef_2) (h_step_hyp_45838 : lL ≤ L) (h_le_hyp_7214 : 0 ≤ lL) (hT : 0 < T)
    (hL : 46000 ≤ L) :
    3 * T * (d * h) + d * (T * idealNormIdealDiscrDef_2 + 119 * T * lL) < L ^ 2 * T / 4 := by
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have e1 : d * h ≤ L / 1000 := by linarith
  have e2 : 26 * d ≤ L / 1000 := by nlinarith
  have matrix_linear_eq_lem_9940 : d * idealNormIdealDiscrDef_2 ≤ L / 26000 := by nlinarith
  have matrix_linear_eq_lem_662 : d * lL ≤ d * L := mul_le_mul_of_nonneg_left h_step_hyp_45838 core_arithmetic_exists_lem_828.le
  have matrix_linear_eq_lem_8308 : d * L ≤ L * L / 26000 := by nlinarith
  have core_arithmetic_eq_lem_18972 : 3 * T * (d * h) ≤ 3 * T * (L / 1000) := by nlinarith
  have h_eq_hyp_5750 : d * (T * idealNormIdealDiscrDef_2 + 119 * T * lL) = T * (d * idealNormIdealDiscrDef_2) + 119 * T * (d * lL) := by ring
  have witt_subspace_eq_lem_2668 : T * (d * idealNormIdealDiscrDef_2) ≤ T * (L / 26000) := by nlinarith
  have core_arithmetic_eq_lem_2660 : 119 * T * (d * lL) ≤ 119 * T * (L * L / 26000) := by nlinarith
  have artin_galois_ne_zero_lem_828 : 3 * T * (L / 1000) + T * (L / 26000) + 119 * T * (L * L / 26000) < L ^ 2 * T / 4 := by
    have h_mem_hyp_3310 : 0 < T * L := by nlinarith
    nlinarith
  linarith

lemma witt_subspace_le_lem_582 (ℓ : ℕ) (prop_fld_20 : 46000 ≤ ℓ) :
    4 * abelianHeightsDef_396 ℓ ≤ CoreArithmeticNs1994 ℓ ∧ CoreArithmeticNs1994 ℓ ≤ ℓ ^ 30 ∧ 1 ≤ CoreArithmeticNs1994 ℓ := by
  have h1 : 1 ≤ ℓ ^ 14 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * 10 ^ 5 ≤ ℓ ^ 2 := by nlinarith
  unfold CoreArithmeticNs1994 abelianHeightsDef_396
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 14 ℓ (by omega)]
  · calc 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 ≤ ℓ ^ 2 * (ℓ ^ 14) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = ℓ ^ 30 := by ring
  · nlinarith

lemma sum_le_lem_32 {l : ℂ} (Λ : AbelianHeightsNs22 l) (ℓ a T : ℕ) (hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ)
    (ha : a ≤ T) (hT : 1 ≤ T) (hN : 1 ≤ Λ.N) (hℓ : 1 ≤ ℓ) :
    ∑ i, (coeffDef_70 Λ a i).natAbs ≤ 10 * Λ.N * ℓ * T := by
  have e : ∑ i, (coeffDef_70 Λ a i).natAbs = (Λ.M 0 0 + a * Λ.M 0 1).natAbs +
      (Λ.M 1 0 + a * Λ.M 1 1).natAbs + 1 + a := by
    simp [coeffDef_70, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have a1 : (Λ.M 0 0 + a * Λ.M 0 1).natAbs ≤ (Λ.M 0 0).natAbs + a * (Λ.M 0 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have a2 : (Λ.M 1 0 + a * Λ.M 1 1).natAbs ≤ (Λ.M 1 0).natAbs + a * (Λ.M 1 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have mvpoly_poly_eq_lem_1986 := Nat.mul_le_mul_left a (hM 0 1)
  have polynomial_rings_eq_lem_4406 := Nat.mul_le_mul_left a (hM 1 1)
  have c1 := hM 0 0
  have c2 := hM 1 0
  have h_eq_hyp_2344 : 1 ≤ Λ.N * ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : a * (2 * Λ.N * ℓ) ≤ T * (2 * Λ.N * ℓ) := Nat.mul_le_mul_right _ ha
  have h1 : Λ.N * ℓ ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_right _ hT
  have h2 : T ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_left _ h_eq_hyp_2344
  nlinarith

lemma witt_subspace_le_lem_164 (ℓ N T k S : ℕ) (prop_fld_20 : 46000 ≤ ℓ) (hN : 1 ≤ N) (hk : k ≤ T)
    (hS : S ≤ 10 * N * ℓ * T) (hD : 4 * abelianHeightsDef_396 ℓ ≤ T) (h_le_hyp_14986 : T ≤ ℓ ^ 30) (val_fld_5822 : 1 ≤ T) :
    abelianHeightsDef_396 ℓ ^ 4 * 2 ^ T * (8 * S * (4 * abelianHeightsDef_396 ℓ + 2 * k)) ^ k ≤ N ^ T * ℓ ^ (119 * T) := by
  have h_le_hyp_13276 : 1 ≤ ℓ := by omega
  have base : 8 * S * (4 * abelianHeightsDef_396 ℓ + 2 * k) ≤ N * ℓ ^ 62 := by
    have s1 : 8 * S * (4 * abelianHeightsDef_396 ℓ + 2 * k) ≤ 8 * (10 * N * ℓ * T) * (3 * T) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (by omega)
    have s2 : 8 * (10 * N * ℓ * T) * (3 * T) = 240 * N * ℓ * (T * T) := by ring
    have witt_subspace_eq_lem_2272 : T * T ≤ ℓ ^ 30 * ℓ ^ 30 := Nat.mul_le_mul h_le_hyp_14986 h_le_hyp_14986
    have witt_subspace_eq_lem_3180 : 240 * N * ℓ * (T * T) ≤ ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) witt_subspace_eq_lem_2272
    have witt_subspace_le_lem_560 : ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) = N * ℓ ^ 62 := by ring
    omega
  have hb1 : 1 ≤ N * ℓ ^ 62 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p1 : (8 * S * (4 * abelianHeightsDef_396 ℓ + 2 * k)) ^ k ≤ (N * ℓ ^ 62) ^ T :=
    (Nat.pow_le_pow_left base k).trans (Nat.pow_le_pow_right hb1 hk)
  have p2 : abelianHeightsDef_396 ℓ ^ 4 ≤ ℓ ^ (56 * T) := by
    unfold abelianHeightsDef_396
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h_le_hyp_13276 (by omega)
  have core_arithmetic_ne_zero_lem_70 : 2 ^ T ≤ ℓ ^ T := Nat.pow_le_pow_left (by omega) T
  calc abelianHeightsDef_396 ℓ ^ 4 * 2 ^ T * (8 * S * (4 * abelianHeightsDef_396 ℓ + 2 * k)) ^ k
      ≤ ℓ ^ (56 * T) * ℓ ^ T * (N * ℓ ^ 62) ^ T := Nat.mul_le_mul (Nat.mul_le_mul p2 core_arithmetic_ne_zero_lem_70) p1
    _ = N ^ T * ℓ ^ (119 * T) := by ring

lemma log_le_lem_934 (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log (6 * N) := by
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log 6 ≤ Real.log (6 * N) := Real.log_le_log (by norm_num) (by nlinarith)
  linarith

theorem witt_subspace_eq_lem_1584 (h2g : IsAbsLePred66) : IsMvpolyPolyExpEqZeroPred2 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F IsPolyCoeffNatDegLePred6 hc a ha k hk h_step_hyp_47216
  obtain ⟨lam, hl, hγ⟩ := prod_mem_lem_284 H F a k
  set G := bind₁ lam ((⇑(sumDef_396 (coeffDef_70 Λ a)))^[k] (rename wittSubspaceDef_314 F)) with hG
  by_contra coeff_ne_zero_of_val_lem
  have hL := convex_measure_eq_of_diff_norm_lem ι (aeval (abelianHeightsDef_556 l1 r) G)
  rw [← hγ] at hL
  have hpos : 0 < ‖artinGaloisDef_1432 Λ F a k‖ := norm_pos_iff.mpr coeff_ne_zero_of_val_lem
  have mvpoly_poly_ideal_exists_lem_42 : Real.log ‖artinGaloisDef_1432 Λ F a k‖ ≤ -(rho ℓ * CoreArithmeticNs1994 ℓ / 4) := by
    have := Real.log_le_log hpos h_step_hyp_47216
    rwa [Real.log_exp] at this
  have hN := convex_measure_le_lem_744 Λ
  obtain ⟨hD, h_le_hyp_14986, val_fld_5822⟩ := witt_subspace_le_lem_582 ℓ H.prop_fld_20
  have hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ := by
    intro i j
    have h1 := h2g l Λ ℓ K1 ι l1 r H i j
    have h2 : ((Λ.M i j).natAbs : ℝ) = |(Λ.M i j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((Λ.M i j).natAbs : ℝ) ≤ ((2 * Λ.N * ℓ : ℕ) : ℝ) := by
      rw [h2]; push_cast; exact h1
    exact_mod_cast h3
  have hS := sum_le_lem_32 Λ ℓ a (CoreArithmeticNs1994 ℓ) hM ha val_fld_5822 hN (by have := H.prop_fld_20; omega)
  obtain ⟨h_eq_hyp_898, h_norm_hyp_132⟩ := tot_deg_sum_le_of_mvpoly_poly_lem (abelianHeightsDef_396 ℓ) (CoreArithmeticNs1994 ℓ) k F IsPolyCoeffNatDegLePred6 hc (coeffDef_70 Λ a) lam hl
  have hB := witt_subspace_le_lem_164 ℓ Λ.N (CoreArithmeticNs1994 ℓ) k _ H.prop_fld_20 hN hk.le hS hD h_le_hyp_14986 val_fld_5822
  have hnorm : mvpolyPolySuppDef_6 G ≤ Λ.N ^ CoreArithmeticNs1994 ℓ * ℓ ^ (119 * CoreArithmeticNs1994 ℓ) := h_norm_hyp_132.trans hB
  have h_eq_hyp_7622 := log_height_nat_deg_le_of_poly_lem l1 r G
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast hN
  have h_le_hyp_13276 : (1 : ℝ) ≤ ℓ := by have := H.prop_fld_20; exact_mod_cast (show 1 ≤ ℓ by omega)
  have h_ne_zero_hyp_96 : 0 ≤ Real.log Λ.N := Real.log_nonneg hN1
  have h_le_hyp_7214 : 0 ≤ Real.log ℓ := Real.log_nonneg h_le_hyp_13276
  have diff_on_diff_exists_lem_8 : Real.log (mvpolyPolySuppDef_6 G) ≤ CoreArithmeticNs1994 ℓ * Real.log Λ.N + 119 * CoreArithmeticNs1994 ℓ * Real.log ℓ := by
    rcases Nat.eq_zero_or_pos (mvpolyPolySuppDef_6 G) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (mvpolyPolySuppDef_6 G : ℝ) ≤ (Λ.N : ℝ) ^ CoreArithmeticNs1994 ℓ * (ℓ : ℝ) ^ (119 * CoreArithmeticNs1994 ℓ) := by
        exact_mod_cast hnorm
      have h2 := Real.log_le_log (by exact_mod_cast h0) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
  set d := (Module.finrank ℚ K1 : ℝ) with hd
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by
    have : 0 < Module.finrank ℚ K1 := Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have h_step_hyp_33808 : Height.logHeight (abelianHeightsDef_556 l1 r) ≤ d * tensorLiouvilleDef_12 l1 Λ.N := by
    have := H.hh
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have h_log_height_eq_hyp_4 := Height.logHeight_nonneg (abelianHeightsDef_556 l1 r)
  have h_log_hyp_78 : 26 * Real.log (6 * Λ.N) ≤ tensorLiouvilleDef_12 l1 Λ.N := by
    unfold tensorLiouvilleDef_12; have := witt_subspace_le_lem_930 l1; linarith
  have h_le_hyp_9492 := log_le_lem_934 Λ.N hN
  have h_log_ne_zero_hyp : Real.log Λ.N ≤ Real.log (6 * Λ.N) := Real.log_le_log (by linarith) (by linarith)
  have h_step_hyp_45838 : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_tot_deg_le_hyp_84 : (G.totalDegree : ℝ) ≤ 3 * CoreArithmeticNs1994 ℓ := by
    have : G.totalDegree ≤ 3 * CoreArithmeticNs1994 ℓ := h_eq_hyp_898.trans (by omega)
    exact_mod_cast this
  have val_fld_2864 : (0 : ℝ) < CoreArithmeticNs1994 ℓ := by exact_mod_cast val_fld_5822
  have key := matrix_linear_le_lem_2140 (ℓ : ℝ) d (tensorLiouvilleDef_12 l1 Λ.N) (Real.log Λ.N) (Real.log ℓ) (CoreArithmeticNs1994 ℓ) core_arithmetic_eq_lem_3242 H.hd
    (by linarith) (by linarith) h_ne_zero_hyp_96 h_step_hyp_45838 h_le_hyp_7214 val_fld_2864 (by exact_mod_cast H.prop_fld_20)
  have c1 : (G.totalDegree : ℝ) * Height.logHeight (abelianHeightsDef_556 l1 r) ≤ 3 * CoreArithmeticNs1994 ℓ * (d * tensorLiouvilleDef_12 l1 Λ.N) :=
    mul_le_mul h_tot_deg_le_hyp_84 h_step_hyp_33808 h_log_height_eq_hyp_4 (by positivity)
  have c2 : d * Real.log (mvpolyPolySuppDef_6 G) ≤ d * (CoreArithmeticNs1994 ℓ * Real.log Λ.N + 119 * CoreArithmeticNs1994 ℓ * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by linarith)
  have e : rho ℓ * CoreArithmeticNs1994 ℓ / 4 = (ℓ : ℝ) ^ 2 * CoreArithmeticNs1994 ℓ / 4 := by simp [rho]
  linarith

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs
