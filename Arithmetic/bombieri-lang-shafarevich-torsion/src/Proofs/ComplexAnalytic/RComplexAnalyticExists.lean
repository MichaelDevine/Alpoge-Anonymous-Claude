import Proofs.CoreArithmetic.RCoreArithmeticExists
import Proofs.ArtinGalois.ComplexAnalyticNs108WittSubspaceMem
import Proofs.CoreArithmetic.CoreArithmeticInjNsValAbsNeZero
import Proofs.PolynomialRings.CoreArithmeticNs4000PolynomialRingsExistsPart2
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.R
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36 IsAbsExistsPred380)
open MatrixLinearNs2372.CurveReduction (IC polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270)
variable {g M m n : ℕ}

theorem complex_analytic_exists_lem_40 (hM : 0 < M) (h4 : 4 ∣ M) (b : ArtinGaloisFramesNs g) : ∃ (c : MatrixLinearNs1568 g M) (b₀ k : ArtinGaloisFramesNs g), b = b₀ + (4 : ℤ) • k ∧
    ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b₀ i := by
  obtain ⟨e, rfl⟩ := h4
  have h : ∀ i, ∃ a : ℕ, a < 4 ∧ (a : ℤ) = b i % 4 := fun i => ⟨(b i % 4).toNat, by omega, by omega⟩
  choose a h1 h2 using h
  refine ⟨fun i => ⟨a i * e, Nat.mul_lt_mul_of_pos_right (h1 i) (by omega)⟩, fun i => a i, fun i => b i / 4,
    funext fun i => ?_, fun i => by push_cast; ring⟩
  have := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
theorem complex_analytic_exists_lem_118 {F : Type} [CommRing F] {l : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs g → F} (S : WittSubspaceNs1120 (2 * l) ζ u) (b k : ArtinGaloisFramesNs g) :
    ∃ j, u (l • (b + (4 : ℤ) • k)) = ζ j * u (l • b) :=
  ⟨_, by rw [← S.convex_measure_exists_lem_240 (l • b) k]; congr 1; module⟩
theorem complex_analytic_eq_lem_990 (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : MatrixLinearNs1568 g M} {b : ArtinGaloisFramesNs g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (τ : ArtinGaloisNs1088 g) : coreArithmeticDef_854 (2 * l) τ ((l : ℤ) • b) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c := by
  rw [coreArithmeticDef_854, matrix_linear_eq_zero_of_mvpoly_poly_lem_124]; congr 1; ext i
  have : (4 : ℚ) * (c i : ℕ) = M * b i := by exact_mod_cast h i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp; linear_combination -this
theorem complex_analytic_eq_lem_556 (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : MatrixLinearNs1568 g M} {b : ArtinGaloisFramesNs g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (c₀ : MatrixLinearNs1568 g M) (τ : ArtinGaloisNs1088 g) : subsetEqualIndicator l c₀ τ ((l : ℤ) • b) = artin_galois_eq_lem_56 M c₀ τ c := by rw [subsetEqualIndicator, complex_analytic_eq_lem_990 hM hl h, artin_galois_eq_lem_56]
theorem complex_analytic_prop_lem_100 (H : IsCoreArithmeticLtPred76) {l : ℕ} (hl : 0 < l) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    WittSubspaceNs1120 (2 * (l : ℤ)) (coreArithmeticDef_2886 (2 * l)) (coreArithmeticDef_854 (2 * l) τ) ∧ PolynomialRingsNs300 (2 * (l : ℤ)) (coreArithmeticDef_854 (2 * l) τ) := H g (2 * l) (by omega) τ hτ
theorem artin_galois_prop_lem_422 (H : IsCoreArithmeticLtPred76) {l : ℕ} (hl : 0 < l) (c₀ : MatrixLinearNs1568 g M) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    WittSubspaceNs1120 (2 * (l : ℤ)) (coreArithmeticDef_2886 (2 * l)) (subsetEqualIndicator l c₀ τ) := by
  have : subsetEqualIndicator l c₀ τ = fun a => (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹ * coreArithmeticDef_854 (2 * l) τ a := by ext a; rw [subsetEqualIndicator, div_eq_inv_mul]
  rw [this]; exact CoreArithmeticInjNs.matrix_linear_eq_lem_6698 (complex_analytic_prop_lem_100 H hl hτ).1 _
theorem complex_analytic_mem_lem_80 {F : Type} [Field F] (hM : 0 < M) (h4 : 4 ∣ M) {l : ℤ} (hl : l ≠ 0) {ζ : ℤ → F} {u : ArtinGaloisFramesNs g → F}
    (S : WittSubspaceNs1120 (2 * l) ζ u) (s : Set F)
    (h : ∀ (b : ArtinGaloisFramesNs g) (c : MatrixLinearNs1568 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → u (l • b) ∈ IC s) :
    (∀ k, ζ k ∈ IC s) ∧ ∀ a, 2 ^ g * u a ∈ IC s := by
  have h0 : 2 * l ≠ 0 := by omega
  refine ⟨fun k => CurveReduction.val_iff_lem_282.2 fun O _ => (O.valuation_le_one_iff _).1 (CoreArithmeticInjNs.core_arithmetic_eq_lem_13824 _ S h0 k).le,
    fun a => CurveReduction.val_iff_lem_282.2 fun O hO => (O.valuation_le_one_iff _).1 (CoreArithmeticInjNs.core_arithmetic_le_of_exp_lem_10 _ S h0 (fun x => ?_) a)⟩
  obtain ⟨c, b, k, e, hc⟩ := complex_analytic_exists_lem_40 hM h4 ((2 : ℤ) • x)
  obtain ⟨j, hj⟩ := complex_analytic_exists_lem_118 S b k
  rw [mul_comm, mul_smul, e, hj, map_mul, CoreArithmeticInjNs.core_arithmetic_eq_lem_13824 _ S h0, one_mul]
  exact (O.valuation_le_one_iff _).2 (CurveReduction.val_iff_lem_282.1 (h b c hc) O hO)

theorem mvpoly_poly_iff_lem_130 {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} :
    (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.IsIntegralElem a ↔ a ∈ mvpolyPolyDef_588 T := by
  rw [CurveReduction.artin_galois_iff_lem_806, CurveReduction.artin_galois_mem_lem_256]
  refine ⟨fun h O h1 h2 => h O fun x => ?_, fun h O h1 => h O (fun i => by simpa using h1 (MvPolynomial.X i))
    fun q => by simpa using h1 (MvPolynomial.C q)⟩
  induction x using MvPolynomial.induction_on with
  | C q => simpa using h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using h1 i)
theorem complex_analytic_mem_lem_82 {σ L : Type} [Field L] [CharZero L] {T : σ → L} (φ : mvpolyPolyDef_588 T →+* ℂ) {a : L} (h : a ∈ mvpolyPolyDef_588 T) :
    val φ a ∈ mvpolyPolyDef_588 fun i => val φ (T i) := by
  obtain ⟨P, hP, e⟩ := mvpoly_poly_iff_lem_130.2 h
  let j := (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.codRestrict (mvpolyPolyDef_588 T) fun x =>
    mvpoly_poly_iff_lem_130.1 (RingHom.isIntegralElem_map _)
  have h1 : P.eval₂ j ⟨a, h⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ P j (mvpolyPolyDef_588 T).subtype _).trans e)
  have h2 : (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom = φ.comp j :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      refine (MvPolynomial.aeval_X _ i).trans ((CurveReduction.artin_galois_eq_lem_2930 φ (CurveReduction.artin_galois_mem_lem_198 T i)).trans (congrArg φ (Subtype.ext ?_)))
      exact (MvPolynomial.aeval_X T i).symm
  refine mvpoly_poly_iff_lem_130.1 ⟨P, hP, ?_⟩
  rw [h2, CurveReduction.artin_galois_eq_lem_2930 φ h, ← Polynomial.hom_eval₂, h1, map_zero]
theorem complex_analytic_eq_lem_854 {L : Type} [Field L] {A : Subring L} (φ : A →+* ℂ) {I : CoreArithmeticNs30 g M m} {X : ℕ} {ξ : Fin m → L}
    (hξ : ∀ i, ξ i ∈ A) {t : SchemesCurvesNs588 g M} (h : Is I X ξ t) : Is I X (fun i => val φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · rw [← CurveReduction.prod_mem_lem_162 φ T fun c _ => hξ _, ← CurveReduction.artin_galois_mem_lem_24 φ (hξ _) (prod_mem fun c _ => hξ _), h2, CurveReduction.tensor_liouville_eq_zero_lem_2]
    · rw [← CurveReduction.prod_mem_lem_162 φ T fun c _ => hξ _, ← CurveReduction.artin_galois_mem_lem_24 φ (hξ _) (prod_mem fun c _ => hξ _), h3, CurveReduction.tensor_liouville_eq_zero_lem_2]
    · exact (congrArg (val φ) h4).trans (CurveReduction.artin_galois_mem_lem_14 φ (hξ _) (hξ _))
    · exact (CurveReduction.artin_galois_mem_lem_14 φ (hξ _) (hξ _)).symm.trans ((congrArg (val φ) (h5 c)).trans (CurveReduction.artin_galois_mem_lem_24 φ (hξ _) (hξ _)))
  · obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
    refine ⟨h1, h2, h3, congrArg (val φ) h4, fun c => congrArg (val φ) (h5 c),
      fun c hc => (congrArg (val φ) (core_arithmetic_eq_lem_23628 c hc)).trans (CurveReduction.artin_galois_eq_zero_lem_6 φ), fun c hc => ⟨?_, ?_⟩, h_dvd_hyp_98⟩
    · rw [← CurveReduction.artin_galois_eq_zero_lem_8 φ (hξ _), ← CurveReduction.artin_galois_eq_zero_lem_8 φ (hξ _), ← CurveReduction.artin_galois_mem_lem_24 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1]
    · rw [← CurveReduction.artin_galois_mem_lem_24 φ (hξ _) (hξ _), (h7 c hc).2, CurveReduction.tensor_liouville_eq_zero_lem_2]

section
variable {d : Type} [Fintype d] {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}
theorem polynomial_rings_eq_of_lin_indep_lem : IsMvpolyPolyAnalyticExistsPred4 r y f ↔ AnalyticOnNhd ℂ f MatrixLinearNs4 ∧ ∀ u ∈ MatrixLinearNs4, f u ∈ mvpolyPolyDef_588 (convex_measure_eq_lem_4730 r y u) := by
  refine ⟨fun ⟨a, P, b, c⟩ => ⟨a, fun u hu => mvpoly_poly_iff_lem_130.1 ⟨P, b, c u hu⟩⟩, fun ⟨a, b⟩ => ⟨a, CoreArithmeticNs4000.mvpoly_poly_eq_zero_lem_28
    (isOpen_lt continuous_const continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩) ?_ a
    fun u hu => mvpoly_poly_iff_lem_130.2 (b u hu)⟩⟩
  rintro (_ | i)
  · exact fun u _ => (CoreArithmeticNs4000.diff_cont_eq_lem_2.const_mul (r : ℂ)).analyticAt u
  · exact analyticOnNhd_const
theorem complex_analytic_eq_lem_678 (h : IsMvpolyPolyAnalyticExistsPred4 r y f) (h' : IsMvpolyPolyAnalyticExistsPred4 r y f') : IsMvpolyPolyAnalyticExistsPred4 r y fun u => f u * f' u :=
  polynomial_rings_eq_of_lin_indep_lem.2 ⟨h.1.mul h'.1, fun u hu => mul_mem ((polynomial_rings_eq_of_lin_indep_lem.1 h).2 u hu) ((polynomial_rings_eq_of_lin_indep_lem.1 h').2 u hu)⟩
theorem complex_analytic_eq_lem_548 (h : IsMvpolyPolyAnalyticExistsPred4 r y f) (h' : IsMvpolyPolyAnalyticExistsPred4 r y f') : IsMvpolyPolyAnalyticExistsPred4 r y fun u => f u - f' u :=
  polynomial_rings_eq_of_lin_indep_lem.2 ⟨h.1.sub h'.1, fun u hu => sub_mem ((polynomial_rings_eq_of_lin_indep_lem.1 h).2 u hu) ((polynomial_rings_eq_of_lin_indep_lem.1 h').2 u hu)⟩
theorem complex_analytic_eq_lem_356 (h : IsMvpolyPolyAnalyticExistsPred4 r y f) (k : ℕ) : IsMvpolyPolyAnalyticExistsPred4 r y fun u => f u ^ k :=
  polynomial_rings_eq_of_lin_indep_lem.2 ⟨h.1.pow k, fun u hu => pow_mem ((polynomial_rings_eq_of_lin_indep_lem.1 h).2 u hu) k⟩
theorem complex_analytic_mem_lem_10 (q : ℚ) : IsMvpolyPolyAnalyticExistsPred4 r y fun _ => (q : ℂ) := polynomial_rings_eq_of_lin_indep_lem.2 ⟨analyticOnNhd_const, fun _ _ => CurveReduction.mvpoly_poly_mem_lem_24 _ q⟩
theorem complex_analytic_eq_lem_802 (h : IsMvpolyPolyAnalyticExistsPred4 r y f) (e : ∀ u ∈ MatrixLinearNs4, f u = f' u) : IsMvpolyPolyAnalyticExistsPred4 r y f' :=
  polynomial_rings_eq_of_lin_indep_lem.2 ⟨h.1.congr (isOpen_lt continuous_const continuous_im) e, fun u hu => e u hu ▸ (polynomial_rings_eq_of_lin_indep_lem.1 h).2 u hu⟩
theorem complex_analytic_eq_lem_952 {q : ℚ} (h : IsTendstoExistsPred4 f q) (k : ℕ) : IsTendstoExistsPred4 (fun u => f u ^ k) (k * q) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_ne_zero k hc, (h.pow k).congr fun u => ?_⟩
  rw [div_pow, ← zpow_natCast (ex _), ← CoreArithmeticNs4000.polynomial_rings_eq_lem_1718]; congr 2; push_cast; ring
theorem convexMeasureDef_898 : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (comap im atTop) :=
  tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp)
theorem tendsto_eq_lem_426 {q : ℚ} (h : IsTendstoExistsPred4 f q) (hq : 0 < q) : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0) := by
  obtain ⟨c, -, h⟩ := h
  have h1 : Tendsto (fun t : ℝ => ex (q * (t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := 2 * Real.pi * q) (by positivity))).congr fun t => ?_
    simp [CoreArithmeticNs4000.exp_norm_eq_lem_4, mul_assoc]
  have := (h.comp convexMeasureDef_898).mul h1
  rw [mul_zero] at this
  exact this.congr fun t => div_mul_cancel₀ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)
theorem tendsto_exists_lem_48 (h : IsTendstoExistsPred4 f 0) : ∃ c, c ≠ 0 ∧ Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, (h.comp convexMeasureDef_898).congr fun t => by simp [CoreArithmeticNs4000.torus_fourier_ne_zero_lem]⟩
theorem tendsto_exists_lem_18 (pu : PolynomialRingsStruct390) (h : IsMvpolyPolyAnalyticExistsPred4 r y f) : ∃ c, Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  by_cases h0 : ∃ u ∈ MatrixLinearNs4, f u ≠ 0
  · obtain ⟨q, hq, a⟩ := pu d r y f h h0
    rcases hq.eq_or_lt with rfl | hq
    · exact let ⟨c, _, b⟩ := tendsto_exists_lem_48 a; ⟨c, b⟩
    · exact ⟨0, tendsto_eq_lem_426 a hq⟩
  · refine ⟨0, tendsto_const_nhds.congr' ((convexMeasureDef_898.eventually core_arithmetic_eventually_lem_48).mono fun t ht => ?_)⟩
    by_contra e; exact h0 ⟨_, ht, Ne.symm e⟩
end
theorem matrix_eq_lem_2478 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) : sym (mvpolyPolySuppDef_10 τ) = τ := by
  ext i j; simp only [sym, mvpolyPolySuppDef_10, of_apply]; split_ifs
  exacts [rfl, h.apply i j]
theorem core_arithmetic_eq_lem_766 (v : complexAnalyticDef_90 g) : mvpolyPolySuppDef_10 (sym v) = v := by ext p; simp [sym, mvpolyPolySuppDef_10, p.2]
theorem tendsto_eq_lem_634 (abs_eq_lem_212 : IsAnalyticEqPred) {β : ℂ → complexAnalyticDef_90 g} {b : complexAnalyticDef_90 g} (h : MatrixLinearNs2860 β b) (x : artinGaloisDef_1040 g → ℚ) :
    Tendsto (fun t : ℝ => mvpolyPolyDef_720 (sym (β (t * I))) x) atTop (𝓝 (mvpolyPolyDef_720 (sym b) x)) :=
  (abs_eq_lem_212 g x b h.1).continuousAt.tendsto.comp h.2

end MatrixLinearNs2372.ComplexAnalyticNs108.R
