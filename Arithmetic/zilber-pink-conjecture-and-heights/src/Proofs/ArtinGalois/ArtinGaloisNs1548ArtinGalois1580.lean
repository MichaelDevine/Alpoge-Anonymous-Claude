import Proofs.PolynomialRings.ArtinGaloisNs1548PolynomialRingsNs1260
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open Matrix Complex
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)

def artinGaloisDef_1580 (n X : ℕ) : ℕ := (n + 3) * X * X
def artinGaloisDef_710 (n c X : ℕ) : ℕ := c * (artinGaloisDef_1580 n X * (n + 4 + (X ^ c + 1) * artinGaloisDef_1580 n X) ^ n) + 1
def artinGaloisDef_670 (n c X : ℕ) : ℕ := (X + artinGaloisDef_710 n c X) ^ c + X ^ c + X
def artinGaloisDef_1418 (n c X W N : ℕ) : ℕ := (W + N + N * W + N * W * artinGaloisDef_1580 n X + 2) ^ c
def IsArtinGaloisExistsPred252 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (artinGaloisDef_1418 n c' X W N + 1) +
  (X * (artinGaloisDef_1418 n c' X W N + X * ((n + 3) * (N * W))) + X + l) + X ^ c

theorem artin_galois_le_lem_542 (n c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164 → N ≤ (X + l) ^ combinatoricsGraphDef_634 →
    IsArtinGaloisExistsPred252 n c2 combinatoricsGraphDef_290 X l ((X + l) ^ matrix_linear_eq_lem_12938) N ≤ X ^ c := by
  have hR : PolynomialRingsNs1260 (artinGaloisDef_1580 n) := ((PolynomialRingsNs1260.const _).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have hK : PolynomialRingsNs1260 (artinGaloisDef_710 n c2) := ((PolynomialRingsNs1260.const _).mul (hR.mul (((PolynomialRingsNs1260.const (n + 4)).add
    (((PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow c2).add (PolynomialRingsNs1260.const 1)).mul hR)).pow n))).add (PolynomialRingsNs1260.const 1)
  have hY : PolynomialRingsNs1260 (artinGaloisDef_670 n c2) := (((PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add hK).pow c2).add (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow c2)).add PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have hl : PolynomialRingsNs1260 fun X => artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164 := hY.pow polynomial_rings_prop_lem_1164
  have hW := (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add hl).pow matrix_linear_eq_lem_12938
  have hN := (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add hl).pow combinatoricsGraphDef_634
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR)).add (PolynomialRingsNs1260.const 2)).pow combinatoricsGraphDef_290
  have hD := (PolynomialRingsNs1260.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, hc⟩ := (((hN.mul hD).add (hN.mul (hE.add (PolynomialRingsNs1260.const 1)))).add
    (((PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul (hE.add (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul hD))).add PolynomialRingsNs1260.polynomial_rings_eq_lem_6).add hl)).add (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164) ^ combinatoricsGraphDef_634 := h2.trans (by gcongr)
  have h4 : (X + l) ^ matrix_linear_eq_lem_12938 ≤ (X + artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164) ^ matrix_linear_eq_lem_12938 := by gcongr
  generalize (X + l) ^ matrix_linear_eq_lem_12938 = W at h4
  unfold IsArtinGaloisExistsPred252 artinGaloisDef_1418
  beta_reduce
  gcongr

theorem artin_galois_lt_lem_474 {n c C R N W b : ℕ} (hN : 0 < N) (hW : 0 < W)
    (h : b * (c * (R * (n + 4 + (C + 1) * R) ^ n) + 1) ≤ c * N) :
    N * W * R * b * ((n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1) ^ n < N * (N * W) ^ (n + 1) := by
  have CoreArithmeticNs646 : 0 < N * W := Nat.mul_pos hN hW
  have h1 : (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1 ≤ N * W * (n + 4 + (C + 1) * R) := by
    have : N * W * (n + 4 + (C + 1) * R) = (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + N * W := by ring
    omega
  have h2 : R * (n + 4 + (C + 1) * R) ^ n * b < N := by
    generalize R * (n + 4 + (C + 1) * R) ^ n = a at h ⊢
    by_contra hh
    have h3 := Nat.mul_le_mul_left c (not_lt.1 hh)
    have h4 : b * (c * a + 1) = c * (a * b) + b := by ring
    have : b = 0 := by omega
    subst this
    simp at hh
    omega
  calc _ ≤ N * W * R * b * (N * W * (n + 4 + (C + 1) * R)) ^ n := by gcongr
    _ = R * (n + 4 + (C + 1) * R) ^ n * b * (N * W) ^ (n + 1) := by rw [mul_pow (N * W), pow_succ (N * W)]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h2 (pow_pos CoreArithmeticNs646 _)

theorem artin_galois_le_lem_3794 {a X s b h : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hb : 0 ≤ b) (e : a * X * s ≤ b + a * h) :
    s ≤ h / X + b := by
  have MatrixLinearNs766 : 0 < X := by linarith
  have h1 : 1 ≤ a * X := one_le_mul_of_one_le_of_one_le ha hX
  have h2 : a * X * (h / X + b) = a * h + a * X * b := by field_simp
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < a * X)
  rw [h2]
  nlinarith

theorem convex_measure_le_lem_1108 {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E]
    (x : E) : (minpoly K (x : L)).natDegree ≤ Module.finrank K E := by
  rw [← IntermediateField.minpoly_eq]
  exact minpoly.natDegree_le x

theorem matrix_linear_prop_of_matrix_lem (h_log_hyp_334 : CurveReduction.IsMvpolyPolyFinrankExistsPred16) (hST : CurveReduction.PolynomialRingsStruct424) (h_step_hyp_53104 : CanonicalHeights) (hH : IsPolynomialRingsExistsPred418) (hD : IsArtinGaloisExistsPred578) (h_step_hyp_34814 : IsMvpolyPolyPrimeNeZeroPred16) (h_step_hyp_12670 : IsValExistsPred78) (h_step_hyp_4426 : IsFinrankLogAbsExistsPred)
    (h_step_hyp_13920 : IsPrimeValNormExistsPred) (hP : IsMvpolyPolyTotDegExistsPred32) (g M m n : ℕ) (lv : ConvexMeasureSitesNs g M) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (t : SchemesCurvesNs588 g M) (τ τ' : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : mvpolyPolyDef_588 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : PlacedSiteTensor g ℤ)
    (v' : ℕ → PlacedSiteTensor g ℤ) (𝒬 : Finset ℕ), ArtinGaloisNs2300 I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → CoreArithmeticNs3660 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (subsetEqualIndicator l c₀ τ) (subsetEqualIndicator l c₀ τ') O t) →
    ConvexMeasurePermNs τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, h_step_hyp_53104⟩ := h_step_hyp_53104 g M m n lv
  obtain ⟨matrix_linear_eq_lem_12938, hH⟩ := hH g M m n lv.1 (polynomial_rings_lt_lem_236 lv)
  obtain ⟨combinatoricsGraphDef_634, hD⟩ := hD g M m n lv
  obtain ⟨combinatoricsGraphDef_290, h_log_hyp_334⟩ := h_log_hyp_334 n
  obtain ⟨polynomial_rings_prop_lem_1164, hP⟩ := hP
  obtain ⟨c, hc⟩ := artin_galois_le_lem_542 n c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164
  refine ⟨c, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd IsConvexMeasureExistsPred82 hz matrix_det_le_of_cont_lem hpr hk hN₀ hQ => ?_⟩
  have PolynomialRingsNs1210 := hd.two
  have norm_le_lem_26 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X PolynomialRingsNs1210 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_hyp_53104 L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (artinGaloisDef_710 n c2 X) hd (norm_le_lem_26.trans IsConvexMeasureExistsPred82) matrix_det_le_of_cont_lem hpr hN₀ with
    h | ⟨J, CoreArithmeticNs1070, matrix_eq_zero_lem_168, h_disjoint_hyp_26, h_step_hyp_13798, h_le_hyp_4398, hl⟩
  · exact .inl (core_arithmetic_le_lem_6308 h (by exact_mod_cast norm_le_lem_26))
  right
  obtain ⟨l, lp, abelianHeightsDef_498, val_fld_2586, idealNormIdealDiscrDef_2⟩ := hP (artinGaloisDef_670 n c2 X) CoreArithmeticNs1070 (PolynomialRingsNs1210.trans (Nat.le_add_left _ _)) h_step_hyp_13798
    (h_le_hyp_4398.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have prop_fld_274 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) abelianHeightsDef_498
  obtain ⟨G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, O, hd', ok, hto, sep, matrix_linear_eventually_lem_124, hex, hB⟩ := hl l lp idealNormIdealDiscrDef_2
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) abelianHeightsDef_498)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N l G hd'.mod PolynomialRingsNs1210 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N l G hd'.mod PolynomialRingsNs1210 lp.pos ok
  have hF := hc X PolynomialRingsNs1210 l _ val_fld_2586 hN
  have MatrixLinearNs996 : 0 < Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := Module.finrank_pos
  have CoreArithmeticNs2152 : 0 < (X + l) ^ matrix_linear_eq_lem_12938 := pow_pos (by omega) _
  have TensorLiouvilleNs132 : X ^ matrix_linear_eq_lem_12938 ≤ (X + l) ^ matrix_linear_eq_lem_12938 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, polynomial_rings_eq_lem_1186, hψ, h_step_hyp_15252⟩ := h_log_hyp_334 L T hd'.mod.basis κ x ((X + l) ^ matrix_linear_eq_lem_12938) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono TensorLiouvilleNs132 (pow_le_pow_right₀ one_le_two TensorLiouvilleNs132)) matrix_eq_zero_lem_168 h_disjoint_hyp_26 sep matrix_linear_eventually_lem_124 sat
    (artin_galois_lt_lem_474 MatrixLinearNs996 CoreArithmeticNs2152 hBc)
  have IsPolyCoeffNatDegLePred6 : CurveReduction.deg_ne_lem T (ψ : L) ≤ Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := convex_measure_le_lem_1108 _ ψ
  generalize Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) = N₁ at hF MatrixLinearNs996 hψ h_step_hyp_15252 IsPolyCoeffNatDegLePred6
  generalize (X + l) ^ matrix_linear_eq_lem_12938 = W at hF CoreArithmeticNs2152 hψ h_step_hyp_15252
  have coreArithmeticDef_430 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have core_arithmetic_le_lem_5014 : N₁ * W * artinGaloisDef_1580 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold artinGaloisDef_1580; ring
  rw [coreArithmeticDef_430] at hψ
  change CoreArithmeticNs1650 T (ψ : L) _ (2 ^ artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁) at hψ
  rw [core_arithmetic_le_lem_5014] at h_step_hyp_15252
  unfold IsArtinGaloisExistsPred252 at hF
  have CoreArithmeticNs646 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_hyp_15252 CoreArithmeticNs646
  generalize artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁ = E at hF hψ
  have x0 : val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (ψ : L) ≠ 0 := fun e => polynomial_rings_eq_lem_1186 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ D E N₁ Z hd'.mod.indep hψ IsPolyCoeffNatDegLePred6 (by omega) (by omega) e))
  have WittSubspaceNs1172 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_hyp_4426 m _ L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ψ D _ hd'.mod WittSubspaceNs1172 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := h_step_hyp_13920 k (Fin m) y (y I.z) (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le WittSubspaceNs1172 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, matrix_linear_eq_lem_1198⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, wittSubspaceDef_1018, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (val_iff_lem_312 _ O' _).1 wp
      have h_dvd_hyp_218 : ¬ p ∣ N := fun h => matrix_linear_eq_lem_1198 (h.mul_right _)
      have finrank_log_ne_zero_of_inf_place_lem := val_eq_of_prime_lem_42 O' vp pp h_dvd_hyp_218
      have h_val_hyp_332 : O'.valuation (2 * N : ℂ) = 1 := by
        have := val_eq_of_prime_lem_42 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) h_dvd_hyp_218
        simpa using this
      have hM' := hM O' rfl l lp prop_fld_274 (by rintro rfl; exact matrix_linear_eq_lem_1198 (Dvd.intro_left _ rfl))
      refine h_step_hyp_12670 m n L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 matrix_linear_eventually_lem_124 finrank_log_ne_zero_of_inf_place_lem wittSubspaceDef_1018 fun σ h1 h2 => ?_
      exact h_step_hyp_15252 _ (hB σ h1 (h_step_hyp_34814 g M m n lv L I c₀ t τ τ' _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N l G v (v' l) O' (mvpoly_poly_coeff_ne_zero_lem O σ) hd' lp odd ok hto
        hz' h_val_hyp_332 wittSubspaceDef_1018 hM' (polynomial_rings_prop_lem_1022 matrix_linear_eventually_lem_124 σ) ((val_iff_lem_312 _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) sqrtNormIntegralDef
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := artin_galois_le_lem_3794 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) CoreArithmeticNs646)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := log_sum_le_of_prime_lem_58 (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have witt_subspace_eq_lem_2272 := log_le_lem_1356 (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have witt_subspace_eq_lem_3180 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith

theorem artin_galois_eq_lem_8196 : IsArtinGaloisEqPred2000 := by
  intro h2 h_log_hyp_334 hST h_step_hyp_28308 h_step_hyp_53104 hH hD h_step_hyp_34814 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_13920 hP g M m lv
  choose cn core_arithmetic_mem_lem_832 using fun n => matrix_linear_prop_of_matrix_lem h_log_hyp_334 hST h_step_hyp_53104 hH hD h_step_hyp_34814 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_13920 hP g M m n lv
  obtain ⟨c1, hR⟩ := h_step_hyp_28308 g M m
  obtain ⟨C, val_fld_5610, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial with ⟨G, Q, MatrixLinearNs1222, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, complexAnalyticDef_64, MatrixLinearNs2232, mod, log_height_le_lem_26⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have CoreArithmeticNs3954 : 0 < G.natAbs := Int.natAbs_pos.2 MatrixLinearNs1222
    have s1 := log_sum_le_of_prime_lem_58 𝒬 CoreArithmeticNs3954 fun p hp => by
      obtain ⟨pp, -, w, wp, wittSubspaceDef_1018, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := val_eq_of_prime_lem_42 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 w wittSubspaceDef_1018 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_lem_1356 (a := P ^ C') CoreArithmeticNs3954 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have witt_subspace_eq_lem_2272 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have PolynomialRingsNs1210 : 2 ≤ X := BinaryPolynomial.trans complexAnalyticDef_64
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left MatrixLinearNs2232 _)
    exact_mod_cast this
  rcases core_arithmetic_mem_lem_832 n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨PolynomialRingsNs1210, mod, log_height_le_lem_26, hat, hR _ L _ X _ T ξ ev N' I t mod PolynomialRingsNs1210 (up _ val_fld_5610) (polynomial_rings_eq_lem_4416 (algebraMap k ℂ) his complexAnalyticDef_64)⟩
    (up _ (hC n nm)) hz matrix_det_le_of_cont_lem hpr (hk.trans complexAnalyticDef_64) (hN.trans (Nat.pow_le_pow_right two_pos complexAnalyticDef_64)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wittSubspaceDef_1018, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wittSubspaceDef_1018, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt complexAnalyticDef_64 hl)⟩) with h | h
  · exact .inl (core_arithmetic_le_lem_6308 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 complexAnalyticDef_64)) top))
end MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
