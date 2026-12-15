import Proofs.PolynomialRings.ArtinGaloisNs678ContExistsCompact
import Proofs.CoreArithmetic.ArtinGaloisNs678CoreArithmeticExists
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.R (polynomial_rings_eq_of_lin_indep_lem complex_analytic_eq_lem_802 complex_analytic_eq_lem_678 complex_analytic_eq_lem_548 complex_analytic_eq_lem_356 complex_analytic_mem_lem_10 val_eq_zero_lem_8 val_lt_of_tendsto_lem val_mem_lem_76 polynomial_rings_ne_zero_lem_82)

theorem polynomial_rings_eq_lem_420 {a b : AbelianHeightsNs14 (g + r) ℤ} (ha : ∀ j, a *ᵥ low ℤ g j = low ℤ g j)
    (hb : ∀ j, b (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) : artin_galois_mem_lem_1100 (a * b) = artin_galois_mem_lem_1100 a * artin_galois_mem_lem_1100 b := by
  have cn : ∀ (i : Fin g) (k : Fin r), Fin.castAdd r i ≠ Fin.natAdd g k := fun i k e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  ext i j
  have h1 : ∀ k, a (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (.inl (Fin.natAdd g k)) = 0 := fun k => by
    have := congrFun (ha k) (Sum.map (Fin.castAdd r) (Fin.castAdd r) i)
    rw [low, mulVec_single_one, Pi.single_eq_of_ne (by rcases i with i | i <;> simp [cn])] at this
    exact this
  have h2 : ∀ k, b (.inr (Fin.natAdd g k)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j) = 0 := fun k => by
    rw [hb, Pi.single_eq_of_ne (by rcases j with j | j <;> simp [cn])]
  simp only [artin_galois_mem_lem_1100, submatrix_apply, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Sum.map_inl, Sum.map_inr]
theorem polynomial_rings_eq_lem_2436 (hA : IsArtinGaloisExistsPred200) (lw : Lw g M) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : AbelianHeightsNs16 M γ) (L : ℕ) : MatrixLinearNs16 L γ.1 :=
  (hA g r M lw (fun _ => ⟨0, polynomial_rings_lt_lem_180 lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
theorem coeff_val_le_lem_10 (l : coreArithmeticDef_1042) (hA : IsArtinGaloisExistsPred200) (lw : Lw g M) {γ δ : IsMultiplicativeSpectrumPoint (g + r)} (h : AbelianHeightsNs16 M γ) (h' : AbelianHeightsNs16 M δ) : AbelianHeightsNs16 M (γ * δ) :=
  ⟨mul_mem h.1 h'.1, CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (by
    rw [Submonoid.coe_mul, polynomial_rings_eq_lem_420 (tensor_liouville_eq_lem_816 l h.1) fun j => ((polynomial_rings_eq_lem_2436 hA lw h' 1).2.2 j).1, map_mul, CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 h.2,
      CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 h'.2, ← map_mul, mul_one])⟩
theorem polynomial_rings_ne_zero_lem_386 (hA : IsArtinGaloisExistsPred200) (lw : Lw g M) (c₀ : MatrixLinearNs1568 g M) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : AbelianHeightsNs16 M γ) {L : ℕ} (hL : 0 < L) : ∃ k : ℕ,
    ∀ T ∈ absDef_574 g r, OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ a, matrix_linear_le_lem_562 L c₀ T a = MatrixLinearNs1842.hasDerivDef_8 M ^ k * matrix_linear_le_lem_562 L c₀ (arithmeticAction γ.1 T) (γ.1 *ᵥ a) :=
  let ⟨_, _, k, hk⟩ := hA g r M lw c₀ γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)
  ⟨k, fun T h1 h2 => (hk T h1 h2 L hL).1⟩
theorem tendsto_eq_lem_16 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {β : ℂ → ArtinGaloisNs1088 (g + r)} {b : ArtinGaloisNs1088 (g + r)} (h : IsTendstoMemPred β b) {c₀ : MatrixLinearNs1568 g M}
    (h0 : OptimalSubvarieties.co M b (none, c₀) ≠ 0) (L : ℕ) (a : ArtinGaloisFramesNs (g + r)) :
    Tendsto (fun t : ℝ => matrix_linear_le_lem_562 L c₀ (β (t * I)) a) atTop (𝓝 (matrix_linear_le_lem_562 L c₀ b a)) :=
  (tendsto_eq_lem_580 mvpoly_poly_eq_lem_1986 h _).div (tendsto_eq_lem_580 mvpoly_poly_eq_lem_1986 h _) h0

set_option maxHeartbeats 600000 in
theorem polynomial_rings_prop_lem_40 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hM : ConvexMeasureNs1604) (combinatorics_graph_eq_lem_2356 : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct390) (hA : IsArtinGaloisExistsPred200) (H : IsArtinGaloisLtPred8) (deriv_eq_of_has_deriv_lem : IsValExistsPred10)
    (hi : IsValAbsSumExistsPred) : IsPrimeValLtPred2 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y MatrixLinearNs904 𝒮 Γ ρ s y k β convex_measure_exists_lem_240 R i γ κ u₀ O p n₀ 𝓗 D C P o coeffDef_70 matrix_linear_le_of_matrix_lem_2 lp MvpolyPolyIdealStruct146
    h_step_hyp_37264 q
  have artin_galois_le_lem_818 := l.val_fld_366
  have M0 := polynomial_rings_lt_lem_180 lw
  have h_eq_hyp_5168 := Nat.le_of_dvd M0 lw.1
  have CoreArithmeticNs3500 : Odd (p ^ n₀) := (lp.odd_of_ne_two (by omega)).pow
  have core_arithmetic_eq_of_prime_lem_4 : ∀ x : ℤ, 0 < x → x < p → IsCoprime x (p ^ n₀ : ℕ) := fun x h1 h2 => by
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 lp).coprime_iff_not_dvd.2 fun d => absurd (Int.le_of_dvd h1 d)
      (not_le.2 h2)).symm.pow_right
  generalize p ^ n₀ = L at *
  have h_eq_hyp_7516 := CoreArithmeticNs3500.pos
  have B := P.matrix_linear_le_of_matrix_lem_2 i
  have B' : MatrixLinearNs118 𝒮 s y fun u => IsAbsEqPred26 γ.1 (β i u) := ⟨fun u hu => (AnalyticAt.comp (g := complexAnalyticDef_36 γ.1)
      (f := fun u => (β i u).1) ((h_step_hyp_16924 _ _).2 _ ((C.IsNormLePred22.polynomial_rings_iff_lem_290.mem _ (B.2 u hu)).2 _ γ.2)).1
      (analyticAt_fst.comp (B.1 u hu))).prod (analyticAt_snd.comp (B.1 u hu)),
    fun u hu => C.IsNormLePred22.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 _ γ.2 _ (B.2 u hu)⟩
  obtain ⟨e₀, he₀⟩ := abs_sum_le_lem_180 hi lw D C
  have abs_lt_lem_58 : Differentiable ℂ fun u => (s : ℂ) * ex u := by unfold ex; fun_prop
  have h_step_hyp_48074 : ∀ {β : ℂ → TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) (Fin m)}, MatrixLinearNs118 𝒮 s y β → ∀ j a E, MatrixLinearNs2108 L a → (t.isLeft ∨ e₀ r ≤ E) →
      IsMvpolyPolyAnalyticExistsPred4 s y fun u => (s * ex u) ^ E * matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 j (β u).1) a := fun {β} B j a E h1 h2 =>
    polynomial_rings_eq_of_lin_indep_lem.2 ⟨fun u hu => ((abs_lt_lem_58.analyticAt u).pow E).mul (AnalyticAt.comp (g := fun v => matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 j v) a)
      (f := fun u => (β u).1) (polynomial_rings_eq_lem_2018 mvpoly_poly_eq_lem_1986 j (polynomial_rings_ne_zero_lem_224 C j (B.2 u hu)).1 (polynomial_rings_ne_zero_lem_224 C j (B.2 u hu)).2.1 L a)
      (analyticAt_fst.comp (B.1 u hu))), fun u hu => he₀ _ (B.2 u hu) j L r E a h_eq_hyp_7516 (abs_sum_le_lem_232 h1) h2⟩
  have hq : (convex_measure_eq_lem_4730 s y u₀, q) ∈ 𝒮 := B'.2 _ o.1
  have h₀ := B.2 _ o.1
  obtain ⟨ty, -, val_iff_lem_160⟩ := mvpoly_poly_eq_lem_2044 D C hq
  have le : ∀ i, O.valuation (q.2 i) ≤ 1 := fun i => by have := val_eq_zero_lem_8 combinatorics_graph_eq_lem_2356 o (polynomial_rings_eq_lem_4528 D C B' i); exact this
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := polynomial_rings_ne_zero_lem_224 C true hq
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨h_mem_hyp_2270, b, l1, sqrtNormIntegralDef⟩ := matrix_linear_le_of_matrix_lem_2
    obtain ⟨c', 𝒯, tac_step_4, -⟩ := lw.2.1 g (.inl rfl)
    obtain ⟨_, -, lc⟩ := matrix_linear_eq_zero_lem_1196 mvpoly_poly_eq_lem_1986 combinatorics_graph_eq_lem_2356 (hM g r M c' 𝒯 tac_step_4) D C B
    have h_step_hyp_7094 : q.2 I.ζ = MatrixLinearNs1842.hasDerivDef_8 M := (C.matrix_linear_nonempty_lem_12 _ hq).1.2.2.2.2.1
    have h_eq_hyp_3316 : O.valuation (MatrixLinearNs1842.hasDerivDef_8 M) = 1 := MatrixLinearNs2372.CoreArithmeticInjNs.core_arithmetic_eq_lem_18904 _ (by positivity) (polynomial_rings_ne_zero_lem_82 M0)
    have h_step_hyp_14908 : ∀ k : ℕ, IsMvpolyPolyAnalyticExistsPred4 s y fun _ => MatrixLinearNs1842.hasDerivDef_8 M ^ k := fun k =>
      complex_analytic_eq_lem_356 (complex_analytic_eq_lem_802 (polynomial_rings_eq_lem_4528 D C B I.ζ) fun u hu => (C.matrix_linear_nonempty_lem_12 _ (B.2 u hu)).1.2.2.2.2.1) k
    have PolynomialRingsNs498 : ∀ j a, MatrixLinearNs2108 L a → IsMvpolyPolyAnalyticExistsPred4 s y fun u => matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 j (β i u).1) a := fun j a h =>
      complex_analytic_eq_lem_802 (h_step_hyp_48074 B j a 0 h (.inl rfl)) fun u _ => by rw [pow_zero, one_mul]
    have sum_eq_lem_636 : AbelianHeightsNs16 M (ρ false γ)⁻¹ := map_inv (ρ false) γ ▸ C.st false γ⁻¹
    have polynomialRingsDef_692 : AbelianHeightsNs16 M (ρ true γ * κ * (ρ false γ)⁻¹) := coeff_val_le_lem_10 l hA lw (coeff_val_le_lem_10 l hA lw (C.st _ _) h_mem_hyp_2270) sum_eq_lem_636
    obtain ⟨k₁, mvpolyPolyDef_950⟩ := polynomial_rings_ne_zero_lem_386 hA lw c₀ sum_eq_lem_636 h_eq_hyp_7516
    obtain ⟨k₂, core_arithmetic_eq_lem_9840⟩ := polynomial_rings_ne_zero_lem_386 hA lw c₀ h_mem_hyp_2270 h_eq_hyp_7516
    obtain ⟨k₃, prop_fld_68⟩ := polynomial_rings_ne_zero_lem_386 hA lw c₀ (C.st true γ) h_eq_hyp_7516
    have back : arithmeticAction (ρ false γ)⁻¹.1 (norm_abs_exists_lem_4 false q.1) = norm_abs_exists_lem_4 false (β i u₀).1 := by
      have a1 := polynomial_rings_eq_lem_264 h_step_hyp_16924 artin_galois_le_lem_818 C γ⁻¹ hq false
      have a2 := matrix_eq_lem_114 h_step_hyp_16924 C γ⁻¹ γ h₀
      rw [inv_mul_cancel] at a2
      rw [← map_inv, ← a1]
      exact congrArg (norm_abs_exists_lem_4 false) ((congrArg Prod.fst a2).symm.trans (h_step_hyp_16924 _ _).1)
    have rel : ∀ x, MatrixLinearNs2108 L x → O.valuation (matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 false q.1) x - MatrixLinearNs1842.hasDerivDef_8 M ^ (k₁ + k₂ + k₃) *
        matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 true q.1) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x hx => by
      rw [mvpolyPolyDef_950 _ (polynomial_rings_ne_zero_lem_224 C false hq).1 (polynomial_rings_ne_zero_lem_224 C false hq).2.1, back, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec,
        ← mulVec_mulVec, pow_add, mul_assoc, show norm_abs_exists_lem_4 true q.1 = _ from polynomial_rings_eq_lem_264 h_step_hyp_16924 artin_galois_le_lem_818 C γ h₀ true,
        ← prop_fld_68 _ (polynomial_rings_ne_zero_lem_224 C true h₀).1 (polynomial_rings_ne_zero_lem_224 C true h₀).2.1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, h_eq_hyp_3316, one_pow,
        one_mul]
      have ha := (artin_galois_iff_lem_830 hA lw sum_eq_lem_636).2 hx
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a at ha
      have t0 := (tendsto_eq_lem_16 mvpoly_poly_eq_lem_1986 l1 (lc _ _ l1).1 L a).sub
        ((tendsto_eq_lem_16 mvpoly_poly_eq_lem_1986 sqrtNormIntegralDef (lc _ _ sqrtNormIntegralDef).1 L (κ.1 *ᵥ a)).const_mul (MatrixLinearNs1842.hasDerivDef_8 M ^ k₂))
      rw [← core_arithmetic_eq_lem_9840 _ l1.1 (lc _ _ l1).1, sub_self] at t0
      have := val_lt_of_tendsto_lem combinatorics_graph_eq_lem_2356 o (complex_analytic_eq_lem_548 (PolynomialRingsNs498 false a ha) (complex_analytic_eq_lem_678 (h_step_hyp_14908 k₂) (PolynomialRingsNs498 true _ ((artin_galois_iff_lem_830 hA lw h_mem_hyp_2270).2 ha)))) t0
      exact this
    rw [h_step_hyp_7094]
    refine ⟨?_, fun h => ⟨_, polynomialRingsDef_692, ⟨_, rel⟩, h⟩⟩
    rintro ⟨γ', s', ⟨k', sumDef_440⟩, h⟩
    have h0 : MatrixLinearNs1842.hasDerivDef_8 M ^ (k₁ + k₂ + k₃) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hML : (M * L : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 h_eq_hyp_7516.ne')
    refine h_step_hyp_37264 _ _ ⟨1, isCoprime_one_left, fun _ => rfl, ?_⟩ h
    rw [one_smul]
    refine (deriv_eq_of_has_deriv_lem g r M L c₀ lw.1 CoreArithmeticNs3500 _ t1 (MatrixLinearNs1842.hasDerivDef_8 M ^ k' / MatrixLinearNs1842.hasDerivDef_8 M ^ (k₁ + k₂ + k₃)) O _ _
      (val_mem_lem_76 (by have := val_eq_zero_lem_8 combinatorics_graph_eq_lem_2356 o (complex_analytic_mem_lem_10 (M * L)); push_cast at this; exact this)
        (by have := val_eq_zero_lem_8 combinatorics_graph_eq_lem_2356 o (complex_analytic_mem_lem_10 (M * L)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ hML))
      (by rw [map_div₀, map_pow, map_pow, h_eq_hyp_3316]; simp)
      ⟨fun c => matrix_linear_le_lem_2088 c ▸ (O.valuation_le_one_iff _).1 (le _), U, ty.1, fun c hc =>
        matrix_linear_le_lem_2088 c ▸ val_eq_of_prod_lem (le _) (fun _ => le _) ty.2.2.1 hc⟩ (polynomial_rings_eq_lem_2436 hA lw polynomialRingsDef_692 L) (polynomial_rings_eq_lem_2436 hA lw s' L) fun x hx => ?_).1
    have := O.valuation.map_sub_lt (sumDef_440 x hx) (rel x hx)
    rwa [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (MatrixLinearNs1842.hasDerivDef_8 M ^ k') h0, mul_assoc (MatrixLinearNs1842.hasDerivDef_8 M ^ (k₁ + k₂ + k₃)), ← mul_sub,
      map_mul, map_pow, h_eq_hyp_3316,
      one_pow, one_mul] at this
  · obtain ⟨Q, -, hQ⟩ := D.div
    have primeSpectrumIdealPrimeSpectrumDef_10 : (s : ℂ) * ex u₀ = q.2 I.z * MvPolynomial.aeval q.2 Q := val_iff_lem_160 Q hQ
    have polynomial_rings_lt_lem_158 : (s : ℂ) * ex u₀ ≠ 0 := polynomial_rings_ne_zero_lem_406 C hq
    have z0 : q.2 I.z ≠ 0 := left_ne_zero_of_mul (primeSpectrumIdealPrimeSpectrumDef_10 ▸ polynomial_rings_lt_lem_158)
    have matrix_linear_iff_lem_906 : IsMvpolyPolyAnalyticExistsPred4 s y fun u => (s : ℂ) * ex u := polynomial_rings_eq_of_lin_indep_lem.2 ⟨fun u _ => abs_lt_lem_58.analyticAt u, fun u _ => CurveReduction.artin_galois_mem_lem_198 (convex_measure_eq_lem_4730 s y u) none⟩
    have matrix_linear_eq_lem_2540 : IsTendstoExistsPred4 (fun u => (s : ℂ) * ex u) 1 := ⟨s, ofReal_ne_zero.2 P.pos.ne', tendsto_const_nhds.congr fun u => by
      rw [Rat.cast_one, one_mul, mul_div_cancel_right₀ _ (CoreArithmeticNs1376.torus_fourier_ne_zero_lem_4 u)]⟩
    have wz : O.valuation (s * ex u₀) ≤ O.valuation (q.2 I.z) := by
      rw [primeSpectrumIdealPrimeSpectrumDef_10, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
        (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 O (fun i => (O.valuation_le_one_iff _).1 (le i)) Q))
    have matrixLinearDef_936 : 0 < O.valuation (s * ex u₀) := zero_lt_iff.2 ((map_ne_zero _).2 polynomial_rings_lt_lem_158)
    have g1 : O.valuation (s * ex u₀) ≠ 1 := (lt_of_le_of_lt wz coeffDef_70).ne
    have az := polynomial_rings_eq_lem_4528 D C B I.z
    obtain ⟨s₀, s0, sz⟩ := combinatorics_graph_eq_lem_2356 _ s y _ az ⟨u₀, o.1, z0⟩
    have h_step_hyp_13292 : IsFinrankNeZeroPred10 (O.valuation (s * ex u₀)) (O.valuation (q.2 I.z)) s₀ := val_prop_lem_12 o matrix_linear_iff_lem_906 matrix_linear_eq_lem_2540 az s0 sz
    have s1 : s₀ ≤ 1 := (o.2.2 _ _ _ _ matrix_linear_iff_lem_906 az matrix_linear_eq_lem_2540 sz).1 wz
    have s2 : 0 < s₀ := not_le.1 fun h => absurd coeffDef_70 (not_lt.2 (by
      simpa using (o.2.2 _ _ _ _ (MatrixLinearNs2372.ComplexAnalyticNs108.poly_exp_le_lem s y).1 az (MatrixLinearNs2372.ComplexAnalyticNs108.poly_exp_le_lem s y).2 sz).2 h))
    obtain ⟨e0, e1, e2⟩ := P.convex_measure_exists_lem_240 i
    obtain ⟨μ, hμ⟩ := CoreArithmeticNs1376.core_arithmetic_eq_lem_25028 (w := 0) (T := convex_measure_exists_lem_240 i) sz fun u a => by
      rw [e2 u a, ← Int.cast_zero, Rat.cast_intCast, CoreArithmeticNs1376.artin_galois_ne_zero_lem_124, one_mul]; rfl
    rw [add_zero] at hμ
    have zmodDef_270 : convex_measure_exists_lem_240 i ≤ Y := by exact_mod_cast e1
    have core_arithmetic_ne_zero_lem_264 : 0 < μ := by
      have : (0 : ℚ) < μ := hμ ▸ mul_pos s2 (by exact_mod_cast e0)
      exact_mod_cast this
    have μ1 : μ ≤ convex_measure_exists_lem_240 i := by
      have : (μ : ℚ) ≤ convex_measure_exists_lem_240 i := hμ ▸ mul_le_of_le_one_left (by positivity) s1
      exact_mod_cast this
    have c2 := core_arithmetic_eq_of_prime_lem_4 2 two_pos (by omega)
    have val_fld_852 : IsCoprime (-2 * μ) L := c2.neg_left.mul_left (core_arithmetic_eq_of_prime_lem_4 μ core_arithmetic_ne_zero_lem_264 (by omega))
    have coreArithmeticDef_1016 : ρ true (γ * R i * γ⁻¹) = ρ true γ * ρ true (R i) * (ρ true γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.R.core_arithmetic_eq_zero_lem_396 (ρ true γ) _ (P.threeSiteGhzOrWittVar i true).1 (P.threeSiteGhzOrWittVar i true).2
    rw [← coreArithmeticDef_1016] at matrix_linear_eq_lem_12938 combinatoricsGraphDef_634
    have ord : ∀ a η, CoreArithmeticNs1946 L a → matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η) ≠ 0 → ∃ σ : ℚ, ∀ (D : ℕ) (k : ℤ),
        (O.valuation (matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η)) ^ D = O.valuation (q.2 I.z) ^ k ↔
          D * σ = k * s₀) ∧ (D * σ = k * s₀ → IsAbsExistsPred382 L ((ρ true (γ * R i * γ⁻¹)).1 - 1) (-2 * μ) a D k) := fun a η ha h0 => by
      have polynomial_rings_eq_lem_3548 := h_step_hyp_48074 B' true _ _ (artin_galois_eq_lem_10094 ha (2 * L) η) (.inr le_rfl)
      obtain ⟨σ, h_step_hyp_7516, polynomialRingsDef_692⟩ := combinatorics_graph_eq_lem_2356 _ s y _ polynomial_rings_eq_lem_3548 ⟨u₀, o.1, mul_ne_zero (pow_ne_zero _ polynomial_rings_lt_lem_158) h0⟩
      have v : IsFinrankNeZeroPred10 (O.valuation (s * ex u₀)) (O.valuation (s * ex u₀) ^ e₀ r *
          O.valuation (matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η))) σ := by
        rw [← map_pow, ← map_mul]; exact val_prop_lem_12 o matrix_linear_iff_lem_906 matrix_linear_eq_lem_2540 polynomial_rings_eq_lem_3548 h_step_hyp_7516 polynomialRingsDef_692
      refine ⟨_, fun D k => ⟨core_arithmetic_iff_lem_442 matrixLinearDef_936 g1 (core_arithmetic_eq_lem_19828 matrixLinearDef_936 v) h_step_hyp_13292 D k, core_arithmetic_prop_of_coprime_lem_10 hA H lw (e := convex_measure_exists_lem_240 i)
        (τ := fun u => norm_abs_exists_lem_4 true (IsAbsEqPred26 γ.1 (β i u)).1) (C.st true _) matrix_linear_eq_lem_12938 h_eq_hyp_7516 (c2.mul_left (core_arithmetic_eq_of_prime_lem_4 M (by omega) (by omega)))
        (fun u hu => ⟨(polynomial_rings_ne_zero_lem_224 C true (B'.2 u hu)).1, (polynomial_rings_ne_zero_lem_224 C true (B'.2 u hu)).2.1, ?_⟩) hμ (core_arithmetic_prop_lem_2026 P.pos polynomialRingsDef_692)⟩⟩
      have a1 := matrix_eq_lem_114 h_step_hyp_16924 C γ (R i) (B.2 u hu)
      have a2 := matrix_eq_lem_114 h_step_hyp_16924 C (γ * R i * γ⁻¹) γ (B.2 u hu)
      rw [inv_mul_cancel_right, a1] at a2
      refine Eq.trans ?_ (polynomial_rings_eq_lem_264 h_step_hyp_16924 artin_galois_le_lem_818 C (γ * R i * γ⁻¹) (B'.2 u hu) true)
      rw [e2 u hu]
      exact congrArg (fun x : TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) (Fin m) => norm_abs_exists_lem_4 true x.1) a2
    constructor
    · rintro ⟨N', s', h1, h2, h3, h4⟩
      have val_iff_lem_160 := core_arithmetic_prop_of_coprime_lem_12 (A := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1) - (-2 * μ) • N') h_eq_hyp_7516 c2 (fun a b => by
        generalize (ρ true (γ * R i * γ⁻¹)).1 - 1 = ν at combinatoricsGraphDef_634
        rw [show (s' • ν - (-2 * μ) • N')ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * (s' • ν - (-2 * μ) • N') =
          s' • (νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν) +
            (2 * μ) • (N'ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N') by
            simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
          show νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν = 0 from combinatoricsGraphDef_634, smul_zero, zero_add]
        exact (h2.1 a b).mul_left _) fun a ha => by
        obtain ⟨η, D', k', ⟨d0, d1⟩, d2⟩ := h4 a ha
        obtain ⟨σ, hσ⟩ := ord a η ha fun e => by
          rw [e, map_zero, zero_pow d0.ne'] at d1
          exact zpow_ne_zero k' ((map_ne_zero _).2 z0) d1.symm
        exact core_arithmetic_dvd_lem_64 d0 ((hσ D' k').2 ((hσ D' k').1.1 d1)) d2
      exact h_step_hyp_37264 ((ρ true (γ * R i * γ⁻¹)).1 - 1) _ (artin_galois_eq_lem_2188 (y := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1))
        (artin_galois_eq_lem_9672 ⟨s', h1, by simp, CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 rfl⟩) ⟨_, val_fld_852, by simp, val_iff_lem_160⟩) h3
    · refine fun h => ⟨(ρ true (γ * R i * γ⁻¹)).1 - 1, _, val_fld_852, ⟨fun a b => ?_, fun j a => ?_⟩, h, fun a ha => ?_⟩
      · exact Dvd.intro 0 ((mul_zero _).trans (congrFun (congrFun combinatoricsGraphDef_634 a) b).symm)
      · rw [sub_mulVec, one_mulVec, (C.IsNormLePred22.grp _).2.2 true j, sub_self]; exact dvd_zero _
      · obtain ⟨η, hη⟩ := (OptimalSubvarieties.CoreArithmeticInjNs.core_arithmetic_prop_lem_3806 H h_eq_hyp_7516.ne' t1 t2).2 ((4 : ℤ) • a)
        obtain ⟨σ, hσ⟩ := ord a η ha hη
        have e : ((σ / s₀).den : ℚ) * σ = (σ / s₀).num * s₀ := by
          rw [← Rat.den_mul_eq_num, mul_assoc, div_mul_cancel₀ _ s2.ne']
        exact ⟨η, _, _, ⟨(σ / s₀).pos, (hσ _ _).1.2 e⟩, (hσ _ _).2 e⟩
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
