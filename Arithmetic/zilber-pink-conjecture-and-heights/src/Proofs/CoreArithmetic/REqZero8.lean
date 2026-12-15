import Proofs.ComplexAnalytic.RComplexAnalyticExists
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.R
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36 IsAbsExistsPred380)
open MatrixLinearNs2372.CurveReduction (IC polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270)
variable {g M m n : ℕ}

section
variable {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem val_eq_zero_lem_8 (pu : PolynomialRingsStruct390) (o : CoreArithmeticNs28 r y u₀ O) (h : IsMvpolyPolyAnalyticExistsPred4 r y f) : O.valuation (f u₀) ≤ 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  simpa using (o.2.2 _ _ _ _ h (poly_exp_le_lem r y).1 a (poly_exp_le_lem r y).2).2 hq
theorem val_lt_of_tendsto_lem (pu : PolynomialRingsStruct390) (o : CoreArithmeticNs28 r y u₀ O) (h : IsMvpolyPolyAnalyticExistsPred4 r y f) (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0)) :
    O.valuation (f u₀) < 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨c, hc, b⟩ := tendsto_exists_lem_48 a
    exact absurd (tendsto_nhds_unique b z) hc
  · simpa using (o.2.2 _ _ _ _ (poly_exp_le_lem r y).1 h (poly_exp_le_lem r y).2 a).not.2 hq.not_ge
theorem val_mem_lem_76 {a b : ℂ} (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) (e : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm h ?_
  have := mul_le_mul' (le_refl (O.valuation a)) h'
  rwa [← map_mul, e, map_one, mul_one] at this
end
theorem polynomial_rings_ne_zero_lem_82 (hM : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← zpow_natCast, ← CoreArithmeticNs4000.polynomial_rings_eq_lem_1718]
  refine Eq.trans (congrArg ex ?_) (CoreArithmeticNs4000.artin_galois_ne_zero_lem_124 1)
  push_cast; field_simp
theorem matrix_linear_mem_lem_1038 (N : ℕ) (γ : IsMultiplicativeSpectrumPoint g) : CoreArithmeticNs4000.rho N γ.1 * CoreArithmeticNs4000.rho N (γ⁻¹).1 = 1 ∧ CoreArithmeticNs4000.rho N (γ⁻¹).1 * CoreArithmeticNs4000.rho N γ.1 = 1 := by
  constructor <;> rw [← map_mul, ← Submonoid.coe_mul] <;> simp
theorem core_arithmetic_eq_lem_13444 {N : ℕ} {γ : IsMultiplicativeSpectrumPoint g} (h : TensorLiouvilleNs68 N γ.1 1) : TensorLiouvilleNs68 N (γ⁻¹).1 1 := CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (by
  have := (matrix_linear_mem_lem_1038 N γ).1
  rwa [CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 h, map_one, one_mul, ← map_one (CoreArithmeticNs4000.rho N)] at this)
theorem val_iff_lem_74 {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {A B : Matrix ι ι ℤ} :
    CoreArithmeticNs1746 l (A - B) ↔ CoreArithmeticNs4000.rho l A = CoreArithmeticNs4000.rho l B := CoreArithmeticNs4000.matrix_zmod_iff_lem_18
theorem zmod_exists_lem_52 {l : ℕ} {a b : IsMultiplicativeSpectrumPoint g} (h : TensorLiouvilleNs68 l a.1 b.1 ∨ TensorLiouvilleNs68 l a.1 (-b.1)) : CoreArithmeticNs4000.rho l (complexAnalyticDef_70 a) = CoreArithmeticNs4000.rho l (complexAnalyticDef_70 b) := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ZMod l, ε * ε = 1 ∧ CoreArithmeticNs4000.rho l a.1 = ε • CoreArithmeticNs4000.rho l b.1 := by
    rcases h with h | h
    · exact ⟨1, by simp, by rw [one_smul]; exact CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 h⟩
    · exact ⟨-1, by simp, by rw [CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 h]; simp⟩
  have matrix_linear_eq_lem_9940 : CoreArithmeticNs4000.rho l (b⁻¹).1 = ε • CoreArithmeticNs4000.rho l (a⁻¹).1 := by
    rw [← mul_one (CoreArithmeticNs4000.rho l (b⁻¹).1), ← (matrix_linear_mem_lem_1038 l a).1, e2, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      (matrix_linear_mem_lem_1038 l b).2, one_mul]
  ext p q
  have a1 := congrFun (congrFun e2 p.1) q.1
  have a2 := congrFun (congrFun matrix_linear_eq_lem_9940 q.2) p.2
  simp only [Matrix.smul_apply, smul_eq_mul, CoreArithmeticNs4000.matrix_linear_iff_lem_812] at a1 a2
  simp only [CoreArithmeticNs4000.matrix_linear_iff_lem_812, complexAnalyticDef_70, kroneckerMap_apply, transpose_apply, Int.cast_mul, a1, a2]
  ring
theorem core_arithmetic_prop_of_prime_lem_26 {l : ℕ} (hl : l.Prime) {A N : AbelianHeightsNs14 g ℤ} {s b : ℤ} {v : PlacedSiteTensor g ℤ} (hs : ¬ (l : ℤ) ∣ s)
    (h : CoreArithmeticNs1746 l (s • A - b • N)) (h' : CoreArithmeticNs1746 l (complexAnalyticDef_68 N * v - v * complexAnalyticDef_68 N)) : CoreArithmeticNs1746 l (complexAnalyticDef_68 A * v - v * complexAnalyticDef_68 A) := by
  have := Fact.mk hl
  have h0 : (s : ZMod l) ≠ 0 := fun e => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  rw [val_iff_lem_74, CoreArithmeticNs4000.matrix_zmod_iff_lem, CoreArithmeticNs4000.matrix_zmod_iff_lem] at h
  have e : (s : ZMod l) • CoreArithmeticNs4000.rho l (complexAnalyticDef_68 A) = (b : ZMod l) • CoreArithmeticNs4000.rho l (complexAnalyticDef_68 N) := by
    ext p q
    have a1 := congrFun (congrFun h p.1) q.1
    have a2 := congrFun (congrFun h q.2) p.2
    simp only [Matrix.smul_apply, smul_eq_mul, CoreArithmeticNs4000.matrix_linear_iff_lem_812, complexAnalyticDef_68, Matrix.sub_apply, kroneckerMap_apply,
      transpose_apply, Int.cast_mul, Int.cast_sub] at a1 a2 ⊢
    linear_combination (((1 : AbelianHeightsNs14 g ℤ) p.2 q.2 : ℤ) : ZMod l) * a1 - (((1 : AbelianHeightsNs14 g ℤ) p.1 q.1 : ℤ) : ZMod l) * a2
  rw [val_iff_lem_74, map_mul, map_mul] at h' ⊢
  refine smul_right_injective _ h0 ?_
  change _ • _ = _ • _
  rw [← smul_mul_assoc, ← mul_smul_comm, e, smul_mul_assoc, mul_smul_comm, h']
theorem core_arithmetic_eq_zero_lem_396 (γ R : IsMultiplicativeSpectrumPoint g) (h : (R.1 - 1) * (R.1 - 1) = 0) (h' : PolynomialRingsNs660 (R.1 - 1)) :
    ((γ * R * γ⁻¹).1 - 1) * ((γ * R * γ⁻¹).1 - 1) = 0 ∧ PolynomialRingsNs660 ((γ * R * γ⁻¹).1 - 1) := by
  have a1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have a2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have e : (γ * R * γ⁻¹).1 - 1 = γ.1 * (R.1 - 1) * (γ⁻¹).1 := by rw [mul_sub, sub_mul, mul_one, a1]; rfl
  have a3 := SymplecticGroup.mem_iff'.1 γ.2
  rw [e]
  generalize R.1 - 1 = N at h h' ⊢
  generalize (γ⁻¹).1 = w at a1 a2 ⊢
  refine ⟨by rw [mul_assoc, mul_assoc γ.1 N w, ← mul_assoc w, a2, one_mul, ← mul_assoc, mul_assoc γ.1, h]; simp, ?_⟩
  have mvpoly_poly_eq_lem_1986 : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * w := by rw [← mul_one (γ.1ᵀ * _), ← a1, ← mul_assoc, a3]
  have polynomial_rings_eq_lem_4406 : J (Fin g) ℤ * γ.1 = wᵀ * J (Fin g) ℤ := by
    have := congrArg transpose mvpoly_poly_eq_lem_1986
    simpa [J_transpose] using this
  have : (γ.1 * N * w)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (γ.1 * N * w) = wᵀ * (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) * w := by
    rw [transpose_mul, transpose_mul, mul_assoc wᵀ, mul_assoc Nᵀ, mvpoly_poly_eq_lem_1986, ← mul_assoc (J _ _), ← mul_assoc (J _ _), polynomial_rings_eq_lem_4406]
    simp only [mul_add, add_mul, mul_assoc]
  exact this.trans (by rw [show Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N = 0 from h']; simp)
theorem core_arithmetic_eq_lem_24950 (sqrtNormIntegralDef : ArtinGaloisNs94) (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  rw [(sqrtNormIntegralDef g).1, (sqrtNormIntegralDef g).1, (sqrtNormIntegralDef g).1, Submonoid.coe_mul, CoreArithmeticNs4000.matrix_eq_lem_772,
    (((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 γ).1).2 τ h).2.2 _ ((sqrtNormIntegralDef g).2.1 δ).1]
theorem core_arithmetic_ne_zero_lem_188 (hA : IsPolynomialRingsExistsPred286) (lv : ConvexMeasureSitesNs g M) (hM : 0 < M) (c₀ : MatrixLinearNs1568 g M) {γ : IsMultiplicativeSpectrumPoint g} (h : γ ∈ artin_galois_exists_of_submodule_lem g M ∧ TensorLiouvilleNs68 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) : ∃ k : ℕ, ∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → ∀ a,
      subsetEqualIndicator l c₀ (arithmeticAction γ.1 τ) a = ex (1 / (8 * M ^ 2)) ^ k * subsetEqualIndicator l c₀ τ ((γ⁻¹).1 *ᵥ a) := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ h.1 h.2
  obtain ⟨e, he⟩ : ∃ e, 8 * M ^ 2 = e + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  refine ⟨e * k, fun τ h1 h2 a => ?_⟩
  rw [((hk τ h1 h2).2.2 l hl).1, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec,
    ← mul_assoc, ← pow_add, ← add_one_mul, ← he, pow_mul, polynomial_rings_ne_zero_lem_82 hM, one_pow, one_mul]
theorem core_arithmetic_prop_of_prime_val_lem (deriv_eq_of_has_deriv_lem : IsPrimeValLtPred) (hM : 0 < M) {l : ℕ} (hl : l.Prime) (ho : Odd l) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g)
    {c₀ : MatrixLinearNs1568 g M} {O : ValuationSubring ℂ} (h2 : O.valuation (2 * l : ℂ) = 1) (le : ∀ a, O.valuation (subsetEqualIndicator l c₀ τ a) ≤ 1)
    {T : Finset (MatrixLinearNs1568 g M)} (hT : IsCardExistsPred94 T) (one : ∀ c ∈ T, O.valuation (artin_galois_eq_lem_56 M c₀ τ c) = 1) {U : ArtinGaloisFramesNs g → ℂ} {ω : ℂ}
    (h_eq_hyp_3316 : O.valuation ω = 1) {a b : IsMultiplicativeSpectrumPoint g} (pa : PolynomialRingsRingNs 32 a.1) (pb : PolynomialRingsRingNs 32 b.1) (mvpoly_poly_tot_deg_exists_lem_18 : MatrixLinearNs100 ω U (subsetEqualIndicator l c₀ τ) O a.1)
    (IsCoreArithmeticEqPred2272 : MatrixLinearNs100 ω U (subsetEqualIndicator l c₀ τ) O b.1) : CoreArithmeticNs4000.rho l (complexAnalyticDef_70 a) = CoreArithmeticNs4000.rho l (complexAnalyticDef_70 b) := by
  obtain ⟨k, mvpoly_poly_tot_deg_exists_lem_18⟩ := mvpoly_poly_tot_deg_exists_lem_18
  obtain ⟨k', IsCoreArithmeticEqPred2272⟩ := IsCoreArithmeticEqPred2272
  have norm_sum_le_lem_4 : ∀ x, (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹ * coreArithmeticDef_854 (2 * l) τ x = subsetEqualIndicator l c₀ τ x := fun x => by rw [subsetEqualIndicator, div_eq_inv_mul]
  have h0 : ω ^ k ≠ 0 := pow_ne_zero k fun h => by simp [h] at h_eq_hyp_3316
  have F := deriv_eq_of_has_deriv_lem g l hl ho τ hτ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹ (ω ^ k' / ω ^ k) O a.1 b.1 h2
    (by rw [map_div₀, map_pow, map_pow, h_eq_hyp_3316]; simp)
    (fun c => by
      simp only [norm_sum_le_lem_4]
      obtain ⟨c', hc', cl⟩ := hT.2 c
      choose x hx using cl
      refine ⟨le _, x, ?_⟩
      rw [show (l : ℤ) • c + (2 * (l : ℤ)) • x = (l : ℤ) • (c + (2 : ℤ) • x) by module,
        complex_analytic_eq_lem_556 hM hl.pos (c := c') fun i => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hx i]
      exact one c' hc')
    pa pb (CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (congrArg _ (SymplecticGroup.mem_iff'.1 a.2)))
    (CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (congrArg _ (SymplecticGroup.mem_iff'.1 b.2))) fun x => by
      have := O.valuation.map_sub_lt (IsCoreArithmeticEqPred2272 x) (mvpoly_poly_tot_deg_exists_lem_18 x)
      rw [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ω ^ k') h0, mul_assoc, ← mul_sub, map_mul, map_pow, h_eq_hyp_3316, one_pow,
        one_mul] at this
      rwa [norm_sum_le_lem_4, norm_sum_le_lem_4]
  exact zmod_exists_lem_52 (F.imp (fun h => CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 h (Dvd.intro_left _ rfl))
    fun h => CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 h (Dvd.intro_left _ rfl))
theorem tendsto_eq_lem_406 (abs_eq_lem_212 : IsAnalyticEqPred) {β : ℂ → complexAnalyticDef_90 g} {b : complexAnalyticDef_90 g} (h : MatrixLinearNs2860 β b) {c₀ : MatrixLinearNs1568 g M} (h0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c₀ ≠ 0) (l : ℕ)
    (a : ArtinGaloisFramesNs g) : Tendsto (fun t : ℝ => subsetEqualIndicator l c₀ (sym (β (t * I))) a) atTop (𝓝 (subsetEqualIndicator l c₀ (sym b) a)) :=
  (tendsto_eq_lem_634 abs_eq_lem_212 h _).div (tendsto_eq_lem_634 abs_eq_lem_212 h _) h0

theorem core_arithmetic_eq_lem_12530 (sqrtNormIntegralDef : ArtinGaloisNs94) (abs_eq_lem_212 : IsAnalyticEqPred) (pu : PolynomialRingsStruct390) (matrix_linear_le_of_matrix_lem_2 : IsPolynomialRingsLtPred112) (hA : IsPolynomialRingsExistsPred286) (deriv_eq_of_has_deriv_lem : IsPrimeValLtPred) (det_eq_lem_170 : IsPrimeExistsPred188) : IsPrimeNeZeroPred16 := by
  intro g M m n lv L _ _ _ I c₀ t X T ξ Y J 𝒮 Γ ρ r y β e l R γ κ u₀ O v v' hT hξ ty _ C B o z0 hl h_step_hyp_8770 he convex_measure_exists_lem_240 u1 core_arithmetic_eq_lem_20322 hκ
  obtain ⟨A1, A2⟩ := matrix_linear_le_of_matrix_lem_2 g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y β hT hξ C B
  replace A2 := A2 l hl.pos
  have ⟨h_norm_lt_hyp_22, ⟨_, ⟨hM, _⟩, _⟩, _⟩ := lv
  have pt : ∀ u ∈ MatrixLinearNs4, ArtinGaloisNs1958 I c₀ (lin_indep_iff_of_mvpoly_poly_lem (β u)) (matrix_linear_iff_of_mvpoly_poly_lem_2 (β u)) (β u).2 := fun u hu => (C.matrix_linear_nonempty_lem_12 _ (B.2 u hu)).1
  have h_step_hyp_19790 : Is I X (β u₀).2 t := by
    obtain ⟨-, φ, -, a2⟩ := C.matrix_linear_nonempty_lem_12 _ (B.2 _ o.1)
    exact (funext a2 : (β u₀).2 = _) ▸ complex_analytic_eq_lem_854 φ hξ ty
  have h_step_hyp_14908 : ∀ k : ℕ, IsMvpolyPolyAnalyticExistsPred4 r y fun _ => ex (1 / (8 * M ^ 2)) ^ k := fun k =>
    complex_analytic_eq_lem_356 (complex_analytic_eq_lem_802 (A1 I.ζ) fun u hu => (pt u hu).2.2.2.2.1) k
  obtain ⟨k₁, core_arithmetic_le_lem_4728⟩ := core_arithmetic_ne_zero_lem_188 hA lv hM c₀ (C.st false γ) hl.pos
  obtain ⟨k₂, core_arithmetic_le_lem_2850⟩ := core_arithmetic_ne_zero_lem_188 hA lv hM c₀ (C.st true γ) hl.pos
  have PolynomialRingsNs994 : ∀ a, IsMvpolyPolyAnalyticExistsPred4 r y fun u => subsetEqualIndicator l c₀ (arithmeticAction (ρ false γ).1 (lin_indep_iff_of_mvpoly_poly_lem (β u))) a := fun a =>
    complex_analytic_eq_lem_802 (complex_analytic_eq_lem_678 (h_step_hyp_14908 k₁) (A2 _).1) fun u hu => (core_arithmetic_le_lem_4728 _ (pt u hu).1 (pt u hu).2.2.1 a).symm
  have PolynomialRingsNs2000 : ∀ a, IsMvpolyPolyAnalyticExistsPred4 r y fun u => subsetEqualIndicator l c₀ (arithmeticAction (ρ true γ).1 (matrix_linear_iff_of_mvpoly_poly_lem_2 (β u))) a := fun a =>
    complex_analytic_eq_lem_802 (complex_analytic_eq_lem_678 (h_step_hyp_14908 k₂) (A2 _).2) fun u hu => (core_arithmetic_le_lem_2850 _ (pt u hu).2.1 (pt u hu).2.2.2.1 a).symm
  obtain ⟨g1, k₀, mvpolyPolyDef_950⟩ := hA g M lv c₀ _ (C.st false γ).1 (C.st false γ).2
  obtain ⟨g2, k₃, core_arithmetic_eq_lem_9840⟩ := hA g M lv c₀ _ (C.st true γ).1 (C.st true γ).2
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := C.zmod_eq_lem_226 γ _ (B.2 _ o.1)
  rw [show lin_indep_iff_of_mvpoly_poly_lem (IsAbsEqPred26 γ.1 (β u₀)) = _ from witt_subspace_eq_lem_336, show matrix_linear_iff_of_mvpoly_poly_lem_2 (IsAbsEqPred26 γ.1 (β u₀)) = _ from core_arithmetic_exists_lem_182, (pt _ o.1).2.2.2.2.1]
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -, core_arithmetic_iff_lem_736⟩ := pt _ o.1
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨h_mem_hyp_2270, h_le_hyp_9606, b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hκ rfl
    obtain ⟨-, k, prop_fld_68⟩ := hA g M lv c₀ κ h_mem_hyp_2270 (CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 h_le_hyp_9606 ⟨8, rfl⟩)
    obtain ⟨prop_fld_1064, -, h_eq_hyp_8928⟩ := prop_fld_68 _ mvpoly_poly_eq_lem_1986.1 matrix_linear_eq_lem_4104
    have artin_galois_le_lem_2234 : sym (complexAnalyticDef_36 κ b) = arithmeticAction κ.1 (sym b) := matrix_eq_lem_2478 (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef κ mvpoly_poly_eq_lem_1986.1).1.1
    have h_dvd_hyp_196 : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h_norm_lt_hyp_22
    have pm : PolynomialRingsRingNs 32 (ρ true γ * κ * (ρ false γ)⁻¹).1 := Or.inl (CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 (CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 g2 h_dvd_hyp_196), CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 h_le_hyp_9606,
        CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 (core_arithmetic_eq_lem_13444 (CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 g1 h_dvd_hyp_196))]; simp))
    have h_eq_hyp_3316 : O.valuation (ex (1 / (8 * M ^ 2))) = 1 := CoreArithmeticInjNs.core_arithmetic_eq_lem_18904 _ (by positivity) (polynomial_rings_ne_zero_lem_82 hM)
    have rel : ∀ x, O.valuation (subsetEqualIndicator l c₀ (arithmeticAction (ρ false γ).1 (lin_indep_iff_of_mvpoly_poly_lem (β u₀))) x - ex (1 / (8 * M ^ 2)) ^ (k₁ + k + k₃) *
        subsetEqualIndicator l c₀ (arithmeticAction (ρ true γ).1 (matrix_linear_iff_of_mvpoly_poly_lem_2 (β u₀))) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x => by
      rw [core_arithmetic_le_lem_4728 _ p1 core_arithmetic_ne_zero_lem_70, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, pow_add, mul_assoc,
        ← ((core_arithmetic_eq_lem_9840 _ p2 matrix_linear_le_lem_512).2.2 l hl.pos).1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, h_eq_hyp_3316, one_pow, one_mul]
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a
      have t0 := (tendsto_eq_lem_406 abs_eq_lem_212 mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_4104 l a).sub
        ((tendsto_eq_lem_406 abs_eq_lem_212 polynomial_rings_eq_lem_4406 (by rw [artin_galois_le_lem_2234]; exact prop_fld_1064) l (κ.1 *ᵥ a)).const_mul (ex (1 / (8 * M ^ 2)) ^ k))
      rw [artin_galois_le_lem_2234, ← (h_eq_hyp_8928 l hl.pos).1 a, sub_self] at t0
      have := val_lt_of_tendsto_lem pu o (complex_analytic_eq_lem_548 (A2 a).1 (complex_analytic_eq_lem_678 (h_step_hyp_14908 k) (A2 (κ.1 *ᵥ a)).2)) t0
      exact this
    refine ⟨fun _ => ⟨_, pm, _, rel⟩, ?_⟩
    rintro ⟨γ', pm', sumDef_440, val_iff_lem_160⟩
    have le : ∀ i, O.valuation ((β u₀).2 i) ≤ 1 := fun i => by have := val_eq_zero_lem_8 pu o (A1 i); exact this
    have h_ne_zero_hyp_236 : (2 * l : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl.ne_zero)
    have := core_arithmetic_prop_of_prime_val_lem deriv_eq_of_has_deriv_lem hM hl (hl.odd_of_ne_two (by have := Nat.le_of_dvd hM h_norm_lt_hyp_22; omega))
      (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef (ρ true γ) p2).1
      (val_mem_lem_76 (by have := val_eq_zero_lem_8 pu o (complex_analytic_mem_lem_10 (2 * l)); push_cast at this; exact this)
        (by have := val_eq_zero_lem_8 pu o (complex_analytic_mem_lem_10 (2 * l)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ h_ne_zero_hyp_236))
      (fun a => by have := val_eq_zero_lem_8 pu o (PolynomialRingsNs2000 a); exact this) h_step_hyp_19790.1 (fun c' hc' => by
        have := h_step_hyp_19790.2.2.1
        rw [← Finset.mul_prod_erase _ _ hc', mul_left_comm] at this
        rw [(core_arithmetic_eq_lem_9840 _ p2 matrix_linear_le_lem_512).2.1, ← (core_arithmetic_iff_lem_736 c').2]
        refine val_mem_lem_76 (le _) ?_ this
        rw [map_mul, map_prod]
        exact mul_le_one' (le _) (Finset.prod_le_one' fun _ _ => le _)) h_eq_hyp_3316 pm pm' ⟨_, rel⟩ sumDef_440
    refine val_iff_lem_74.2 ?_
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; exact val_iff_lem_74.1 val_iff_lem_160
  · refine ⟨by simp, ?_⟩
    rintro ⟨N, s, hs, matrixLinearDef_216, ha⟩
    obtain ⟨s₀, -, az⟩ := pu _ r y _ (A1 I.z) ⟨u₀, o.1, z0⟩
    have coreArithmeticDef_1016 : ρ false (γ * R * γ⁻¹) = ρ false γ * ρ false R * (ρ false γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c1, c2⟩ := core_arithmetic_eq_zero_lem_396 (ρ false γ) _ u1 core_arithmetic_eq_lem_20322
    rw [← coreArithmeticDef_1016] at c1 c2
    obtain ⟨b, hb⟩ := det_eq_lem_170 g M lv c₀ (fun u => arithmeticAction (ρ false γ).1 (lin_indep_iff_of_mvpoly_poly_lem (β u))) (fun u => (β u).2 I.z) _ e l s₀ N s hl h_step_hyp_8770 he (C.st false _).1
      (C.st false _).2 c1 c2 (fun u hu => ⟨(CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef _ (pt u hu).1).1, (mvpolyPolyDef_950 _ (pt u hu).1 (pt u hu).2.2.1).1, by
        rw [convex_measure_exists_lem_240 u hu, show lin_indep_iff_of_mvpoly_poly_lem (IsAbsEqPred26 R.1 (β u)) = _ from (C.zmod_eq_lem_226 R _ (B.2 u hu)).1, ← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ (pt u hu).1,
          ← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ (pt u hu).1, coreArithmeticDef_1016, inv_mul_cancel_right], by rw [convex_measure_exists_lem_240 u hu]; rfl⟩) az matrixLinearDef_216.1 fun a => by
        obtain ⟨η, D, k, ⟨hD, sl⟩, qc⟩ := ha a
        rw [← map_pow, ← map_pow] at sl
        obtain ⟨q, -, artin_galois_le_lem_2152⟩ := pu _ r y _ (PolynomialRingsNs994 ((4 : ℤ) • a + (2 * l : ℤ) • η)) ⟨u₀, o.1, fun h => by
          rw [h, zero_pow hD.ne', map_zero] at sl
          exact pow_ne_zero k z0 ((map_eq_zero _).1 sl.symm)⟩
        exact ⟨η, D, k, q, hD, artin_galois_le_lem_2152, le_antisymm
          ((o.2.2 _ _ _ _ (complex_analytic_eq_lem_356 (A1 _) k) (complex_analytic_eq_lem_356 (PolynomialRingsNs994 _) D) (complex_analytic_eq_lem_952 az k) (complex_analytic_eq_lem_952 artin_galois_le_lem_2152 D)).1 sl.ge)
          ((o.2.2 _ _ _ _ (complex_analytic_eq_lem_356 (PolynomialRingsNs994 _) D) (complex_analytic_eq_lem_356 (A1 _) k) (complex_analytic_eq_lem_952 artin_galois_le_lem_2152 D) (complex_analytic_eq_lem_952 az k)).1 sl.le), qc⟩
    exact core_arithmetic_prop_of_prime_lem_26 hl hs hb matrixLinearDef_216.2

end MatrixLinearNs2372.ComplexAnalyticNs108.R
