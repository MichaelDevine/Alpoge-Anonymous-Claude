import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ComplexAnalyticEqPart2
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart9
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
variable {G g r : ℕ}

theorem matrix_le_lem_254 (H : AbelianHeightsNs14 g ℝ) (x y : MatrixLinearNs2262 g r ℝ) : mvpolyPolyDef_1412 H x y = (xᵀ * (H * y)).trace := by rw [mvpolyPolyDef_1412, Matrix.mul_assoc]

theorem abs_eq_lem_1260 {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ MatrixLinearNs4, φ u ^ 2 ≤ C * ackermannBound u) : IsAbsExistsPred294 φ := fun ε hε => by
  refine ⟨max 1 (5 * |C| / ε ^ 2), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have hu : u ∈ MatrixLinearNs4 := zero_lt_one.trans_le a1
  have a3 : ackermannBound u ≤ 5 * u.im := by
    rw [ackermannBound, div_le_iff₀ hu, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im]
    nlinarith [abs_le.1 hx]
  have polynomial_rings_le_lem_1128 := mul_le_mul (le_abs_self C) a3 (zero_le_one.trans (complex_analytic_le_lem_62 hu)) (abs_nonneg C)
  exact norm_le_lem_1052 (by nlinarith [h u hu]) (by positivity)
where norm_le_lem_1052 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem deriv_eq_zero_lem_130 {f : ℂ → ℝ} {u : ℂ} {c : ℝ} (h : ∀ᶠ z in 𝓝 u, f z = c) : derivDef_38 f u = 0 := by
  have hz : ∀ s : ℂ, (fun z => fderiv ℝ f z s) =ᶠ[𝓝 u] fun _ => 0 := fun s =>
    (Filter.EventuallyEq.fderiv (𝕜 := ℝ) (f := fun _ => c) h).mono fun z hz => by simp [hz]
  rw [derivDef_38, (hz 1).fderiv_eq, (hz I).fderiv_eq]
  simp

theorem tensor_liouville_le_lem_108 {H : AbelianHeightsNs14 g ℝ} (hH : H.PosDef) (P : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] MatrixLinearNs2262 g r ℝ) (h1 : ∀ x, P (P x) = P x)
    (h2 : ∀ x y, mvpolyPolyDef_1412 H (P x) y = mvpolyPolyDef_1412 H x (P y)) (x : MatrixLinearNs2262 g r ℝ) : mvpolyPolyDef_1412 H (x - P x) (x - P x) ≤ mvpolyPolyDef_1412 H x x := by
  have a1 := h2 x (P x)
  have a2 := h2 x x
  have a3 := (matrix_linear_eq_zero_of_matrix_lem_80 hH (P x)).1
  simp only [matrix_le_lem_254, h1, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at *
  linarith

theorem matrix_eq_lem_2140 (R : Type) [CommRing R] (γ δ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R (γ * δ) = complexAnalyticDef_30 R γ * complexAnalyticDef_30 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_eq_lem_2302 (R : Type) [CommRing R] : complexAnalyticDef_30 R (1 : IsMultiplicativeSpectrumPoint g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_eq_lem_1986 (γ : IsMultiplicativeSpectrumPoint g) (x : MatrixLinearNs2262 g r ℚ) : submoduleMatrixMatrixDef_2 (complexAnalyticDef_30 ℚ γ * x) = complexAnalyticDef_30 ℝ γ * submoduleMatrixMatrixDef_2 x := by
  ext i j
  simp [submoduleMatrixMatrixDef_2, complexAnalyticDef_30, Matrix.mul_apply]
theorem matrix_eq_lem_1226 {m n : Type} (x y : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (x - y) = submoduleMatrixMatrixDef_2 x - submoduleMatrixMatrixDef_2 y := by
  ext i j
  simp [submoduleMatrixMatrixDef_2]
theorem matrix_eq_lem_938 {m n : Type} (x y : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (x + y) = submoduleMatrixMatrixDef_2 x + submoduleMatrixMatrixDef_2 y := by
  ext i j
  simp [submoduleMatrixMatrixDef_2]
theorem polynomial_rings_eq_of_matrix_lem_24 {m n : Type} (c : ℚ) (x : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (c • x) = (c : ℝ) • submoduleMatrixMatrixDef_2 x := by
  ext i j
  simp [submoduleMatrixMatrixDef_2]
theorem submodule_matrix_mem_lem_38 {m n : Type} {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : submoduleMatrixMatrixDef_2 x ∈ submoduleMatrixSubmoduleDef ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem matrix_linear_mem_of_submodule_matrix_lem_4 {m n V : Type} [AddCommGroup V] [Module ℝ V] {K : Submodule ℚ (Matrix m n ℚ)} (N : Submodule ℝ V)
    (T : Matrix m n ℝ →ₗ[ℝ] V) (h : ∀ x ∈ K, T (submoduleMatrixMatrixDef_2 x) ∈ N) : ∀ x ∈ submoduleMatrixSubmoduleDef ℝ K, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem matrix_linear_eq_zero_lem_464 {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℝ V] {π : Γ →* IsMultiplicativeSpectrumPoint g} {a : AbelianHeightsNs14 g ℝ} (h : IsSumExistsPred90 π ℝ a)
    (χ : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] V) {x : MatrixLinearNs2262 g r ℝ} (hx : ∀ γ, χ (complexAnalyticDef_30 ℝ (π γ) * x) = χ x) : χ (a * x) = 0 := by
  obtain ⟨s, t, rfl, -⟩ := h
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, map_sum, map_smul, map_sub, hx,
    sub_self, smul_zero, Finset.sum_const_zero]
theorem matrix_linear_eq_lem_10622 {Γ : Type} [Group Γ] {π : Γ →* IsMultiplicativeSpectrumPoint g} {v v' : complexAnalyticDef_90 g} (h : IsSumExistsPred90 π ℝ (IsAbsExistsPred380 v - IsAbsExistsPred380 v'))
    {x : MatrixLinearNs2262 g r ℝ} (hx : ∀ γ, complexAnalyticDef_30 ℝ (π γ) * x = x) : mvpolyPolyDef_1412 (PolynomialRingsNs216 v) x x = mvpolyPolyDef_1412 (PolynomialRingsNs216 v') x x := by
  have := matrix_linear_eq_zero_lem_464 h LinearMap.id hx
  rw [LinearMap.id_apply, Matrix.sub_mul, sub_eq_zero] at this
  simp only [matrix_le_lem_254, PolynomialRingsNs216, Matrix.neg_mul, Matrix.mul_assoc, this]

section
variable {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}
  (X : MvpolyPolyStruct104 h S Γ g r)
theorem matrix_linear_eq_lem_12306 : IsAnalyticMatrixMatrixEqPred ℝ (fun p : WittSubspaceNs134 G d e => X.v p.2.1) S ∧ IsAnalyticMatrixMatrixEqPred ℝ (fun p : WittSubspaceNs134 G d e => X.s₁ p.2.1) S ∧
    IsAnalyticMatrixMatrixEqPred ℝ (fun p : WittSubspaceNs134 G d e => X.s₂ p.2.1) S :=
  have a : ∀ p : WittSubspaceNs134 G d e, AnalyticAt ℂ (fun p : WittSubspaceNs134 G d e => p.2.1) p := fun _ => analyticAt_fst.comp analyticAt_snd
  ⟨fun i j p hp => matrix_linear_eq_of_matrix_lem_166 (X.ran p hp).1 (a p) rfl i j p rfl,
    fun i j p hp => matrix_linear_eq_of_matrix_lem_166 (X.ran p hp).2.1 (a p) rfl i j p rfl,
    fun i j p hp => matrix_linear_eq_of_matrix_lem_166 (X.ran p hp).2.2.1 (a p) rfl i j p rfl⟩
theorem matrix_linear_eq_lem_1676 {β : ℂ → WittSubspaceNs134 G d e} {u : ℂ} (hβ : AnalyticAt ℂ β u) (hu : β u ∈ S) (w : ℂ) :
    convexMeasureDef_96 ℝ (fun t => X.v (β t).2.1) u (I * w) = -(IsAbsExistsPred380 (X.pr (β u).2.1) * convexMeasureDef_96 ℝ (fun t => X.v (β t).2.1) u w) ∧
    convexMeasureDef_96 ℝ (fun t => X.s₂ (β t).2.1) u (I * w) = convexMeasureDef_96 ℝ (fun t => X.s₁ (β t).2.1) u w -
      (2 : ℝ)⁻¹ • matrixLinearDef_962 (X.v (β u).2.1) (convexMeasureDef_96 ℝ (fun t => X.v (β t).2.1) u w) := by
  have a : AnalyticAt ℂ (fun t => (β t).2.1) u := analyticAt_fst.comp (analyticAt_snd.comp hβ)
  obtain ⟨h1, h2, h3, -⟩ := X.ran _ hu
  rw [(deriv_eq_of_matrix_lem_8 h1 a rfl w).1, (deriv_eq_of_matrix_lem_8 h1 a rfl w).2, (deriv_eq_of_matrix_lem_8 h2 a rfl w).1, (deriv_eq_of_matrix_lem_8 h3 a rfl w).2]
  exact X.cr _ hu _
end

theorem matrix_linear_eq_lem_6250 : IsMatrixLinearEqPred886 := by
  intro u1 mvpolyPolyDef_950 prop_fld_68 prop_fld_1064 complex_analytic_eq_lem_732 sq mvpoly_poly_tot_deg_le_lem_236 h_step_hyp_19354 G g r d e _ _ h S Γ hc hconn X K hK hb
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h_step_hyp_19354 G g r d e h S Γ hc hconn X K hK
  let Q : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] MatrixLinearNs2262 g r ℝ := LinearMap.id - P
  have hQ : ∀ x, Q x = x - P x := fun _ => rfl
  let T : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] MatrixLinearNs2262 g r ℝ :=
    { toFun := fun z => of fun i j => mvpolyPolyDef_1412 (Matrix.J (Fin g) ℝ) (Q (single i j 1)) z
      map_add' := fun x y => by ext i j; simp [mvpolyPolyDef_1412, Matrix.mul_add]
      map_smul' := fun c x => by ext i j; simp [mvpolyPolyDef_1412] }
  have hT : ∀ p ∈ S, ∀ x, PolynomialRingsNs216 (X.pr p.2.1) * Q x = T (-(IsAbsExistsPred380 (X.pr p.2.1) * x)) := fun p hp x => by
    ext i j
    have h1 := matrix_linear_le_lem_512 p hp (single i j 1) x
    have h2 : (PolynomialRingsNs216 (X.pr p.2.1) * Q x) i j = mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr p.2.1)) (single i j 1) (Q x) := by
      rw [matrix_le_lem_254, transpose_single, trace_single_mul, one_smul]
    rw [h2]
    show _ = mvpolyPolyDef_1412 _ _ _
    simp only [hQ, matrix_le_lem_254, PolynomialRingsNs216, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.neg_mul,
      Matrix.mul_neg, trace_neg, Matrix.mul_assoc] at h1 ⊢
    linarith
  have hpos : ∀ p ∈ S, (PolynomialRingsNs216 (X.pr p.2.1)).PosDef := fun p hp => (mvpolyPolyDef_950 g _ (X.matrix_linear_eq_lem_6810 p hp).2).2.1.2.2
  have IsIntegralExistsPred := (matrix_linear_eq_lem_12306 X).1
  have core_arithmetic_eq_lem_8390 : IsAnalyticMatrixMatrixEqPred ℝ (fun p : WittSubspaceNs134 G d e => IsAbsExistsPred380 (X.pr p.2.1)) S := fun i j p hp =>
    matrix_linear_eq_of_matrix_lem_166 (prop_fld_68 g).2.1 (matrix_linear_eq_lem_3262 X.toConvexMeasureNs2114 hp) (X.matrix_linear_eq_lem_6810 p hp).2 i j p rfl
  have aH : IsAnalyticMatrixMatrixEqPred ℝ (fun p : WittSubspaceNs134 G d e => PolynomialRingsNs216 (X.pr p.2.1)) S := (matrix_linear_mem_of_matrix_lem_64 (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) core_arithmetic_eq_lem_8390).1
  have ay := (matrix_linear_mem_of_matrix_lem_64 Q IsIntegralExistsPred).1
  have hy : ∀ γ : Γ, ∀ p ∈ S, Q (X.v (complexAnalyticDef_36 γ.1 p.2.1)) = complexAnalyticDef_30 ℝ (X.π γ) * Q (X.v p.2.1) := fun γ p hp => by
    rw [(X.law γ p hp).1, map_add, hQ, hQ, hQ, core_arithmetic_ne_zero_lem_70, p2 _ (submodule_matrix_mem_lem_38 (hb γ)), sub_self, add_zero, Matrix.mul_sub]
  let φ : WittSubspaceNs134 G d e → ℝ := fun p => √(1 + mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)))
  have h0 : ∀ p ∈ S, 0 ≤ mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)) := fun p hp =>
    matrix_le_lem_254 _ _ _ ▸ (matrix_linear_eq_zero_of_matrix_lem_80 (hpos p hp) _).1
  have key : ∀ (β : ℂ → WittSubspaceNs134 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) →
      0 ≤ derivDef_38 (fun t => φ (β t)) u ∧ (derivDef_38 (fun t => φ (β t)) u = 0 → convexMeasureDef_96 ℝ (fun t => Q (X.v (β t).2.1)) u 1 = 0) :=
    fun β u hβ hS => by
    have hu := hS.self_of_nhds
    refine sq _ _ _ _ _ _ u (matrix_linear_eq_of_matrix_lem_166 aH hβ hu) (matrix_linear_eq_of_matrix_lem_166 core_arithmetic_eq_lem_8390 hβ hu) (matrix_linear_eq_of_matrix_lem_166 ay hβ hu)
      (matrix_linear_eq_of_matrix_lem_166 (matrix_linear_mem_of_matrix_lem_64 T IsIntegralExistsPred).1 hβ hu) ?_
    filter_upwards [hS, hβ.eventually_analyticAt] with t ht hβ'
    refine ⟨hpos _ ht, fun w => ⟨?_, ?_⟩⟩
    · have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) t := AnalyticAt.comp (f := β) (matrix_linear_eq_lem_3262 X.toConvexMeasureNs2114 ht) hβ'
      obtain ⟨h1, h2⟩ := deriv_eq_of_matrix_lem_8 (prop_fld_68 g).2.1 hτ (X.matrix_linear_eq_lem_6810 _ ht).2 w
      have h3 : IsAbsExistsPred380 (X.pr (β t).2.1) * IsAbsExistsPred380 (X.pr (β t).2.1) = -1 := (mvpolyPolyDef_950 g _ (X.matrix_linear_eq_lem_6810 _ ht).2).2.1.1
      refine ((matrix_linear_mem_of_matrix_lem_64 (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) (matrix_linear_eq_of_matrix_lem_166 core_arithmetic_eq_lem_8390 hβ' ht)).2 t rfl w).trans ?_
      rw [h2, (prop_fld_1064 g _ (X.matrix_linear_eq_lem_6810 _ ht).2 _).1, ← h1, PolynomialRingsNs216, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (IsAbsExistsPred380 _), h3,
        neg_one_mul, mul_neg]
      rfl
    · rw [(matrix_linear_mem_of_matrix_lem_64 Q (matrix_linear_eq_of_matrix_lem_166 IsIntegralExistsPred hβ' ht)).2 t rfl, (matrix_linear_mem_of_matrix_lem_64 T (matrix_linear_eq_of_matrix_lem_166 IsIntegralExistsPred hβ' ht)).2 t rfl,
        (matrix_linear_eq_lem_1676 X hβ' ht w).1, hT _ ht]
  have hφ := complex_analytic_eq_lem_732 G d e h S Γ hc hconn.isPreconnected φ (fun p hp => by
      have h1 := ((u1 ℝ _ S).1 _ _ _ _ _ ((u1 ℝ _ S).1 _ _ _ (fun p : WittSubspaceNs134 G d e => (Q (X.v p.2.1))ᵀ) _
        (fun i j => ay j i) aH).1 ay).1
      have h2 := analyticAt_const (v := (1 : ℝ)).fun_add (matrix_linear_eq_of_matrix_lem_1420 (traceLinearMap _ ℝ ℝ) fun i j => h1 i j p hp)
      exact ((h2.contDiffAt (n := ⊤)).sqrt (add_pos_of_pos_of_nonneg one_pos (h0 p hp)).ne').analyticAt)
    (fun γ hγ p hp => by
      have h1 : complexAnalyticDef_30 ℝ (X.π ⟨γ, hγ⟩)⁻¹ * complexAnalyticDef_30 ℝ (X.π ⟨γ, hγ⟩) = 1 := by rw [← matrix_eq_lem_2140, inv_mul_cancel, matrix_eq_lem_2302]
      have h2 : (complexAnalyticDef_30 ℝ (X.π ⟨γ, hγ⟩))ᵀ * PolynomialRingsNs216 (X.pr (complexAnalyticDef_36 γ p.2.1)) * complexAnalyticDef_30 ℝ (X.π ⟨γ, hγ⟩) = PolynomialRingsNs216 (X.pr p.2.1) := by
        rw [X.zmod_eq_lem_226 ⟨γ, hγ⟩ p hp, PolynomialRingsNs216, PolynomialRingsNs216, ((prop_fld_68 g).2.2 _).2 _ (X.matrix_linear_eq_lem_6810 p hp).2, complexAnalyticDef_136]
        conv_rhs => rw [← core_arithmetic_eq_lem_11582 ℝ (X.π ⟨γ, hγ⟩)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      simp only [φ, IsAbsEqPred26]
      rw [hy ⟨γ, hγ⟩ p hp, ← h2]
      simp only [mvpolyPolyDef_1412, transpose_mul, Matrix.mul_assoc])
    (fun β u hβ hS => (key β u hβ hS).1) fun β hβ => by
      obtain ⟨C, hC⟩ := X.submodule_mem_lem_284 β hβ
      refine abs_eq_lem_1260 (C := 1 + C) fun u hu => ?_
      have h1 := tensor_liouville_le_lem_108 (hpos _ (hβ.mem u hu)) P (fun x => p2 _ (p1 x)) (matrix_linear_le_lem_512 _ (hβ.mem u hu)) (X.v (β u).2.1)
      rw [Real.sq_sqrt (add_nonneg zero_le_one (h0 _ (hβ.mem u hu))), hQ]
      linarith [(hC u hu).1, complex_analytic_le_lem_62 hu]
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hcst : ∀ p ∈ S, Q (X.v p0.2.1) = Q (X.v p.2.1) := fun p hp => by
    ext i j
    exact mvpoly_poly_tot_deg_le_lem_236 G d e h S Γ hc hconn.isPreconnected (fun p => Q (X.v p.2.1) i j) (ay i j) (fun β hβ hS =>
      congrFun (congrFun ((key β 0 hβ hS).2 (deriv_eq_zero_lem_130 (hS.mono fun t ht => hφ _ ht p0 hp0))) i) j) p0 hp0 p hp
  refine ⟨Q (X.v p0.2.1), fun γ => (hy γ p0 hp0).symm.trans (hcst _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 p0 hp0)).symm, fun p hp => ?_⟩
  rw [hcst p hp, hQ, sub_sub_cancel]
  exact p1 _

theorem submodule_eq_lem_12 : IsMatrixLinearEqPred552 := by
  intro mvpolyPolyDef_950 matrix_linear_le_lem_1930 h_step_hyp_19354 G g r d e _ _ h S Γ hc hconn X B _ χ hχ
  let K : Submodule ℚ (MatrixLinearNs2262 g r ℚ) := Submodule.span ℚ {z | ∃ γ, ∃ x ∈ B, z = complexAnalyticDef_30 ℚ (X.π γ) * x - x}
  have hK : ∀ γ, ∀ x ∈ B, complexAnalyticDef_30 ℚ (X.π γ) * x - x ∈ K := fun γ x hx => Submodule.subset_span ⟨γ, x, hx, rfl⟩
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h_step_hyp_19354 G g r d e h S Γ hc hconn X K fun δ z hz => by
    refine Submodule.span_le (p := K.comap (mulLeftLinearMap _ ℚ (complexAnalyticDef_30 ℚ (X.π δ)))) |>.2 ?_ hz
    rintro _ ⟨γ, x, hx, rfl⟩
    have := K.sub_mem (hK (δ * γ) x hx) (hK δ x hx)
    rw [sub_sub_sub_cancel_right, map_mul, matrix_eq_lem_2140, Matrix.mul_assoc, ← Matrix.mul_sub] at this
    exact this
  have h1 : ∀ z ∈ submoduleMatrixSubmoduleDef ℝ K, χ z = 0 := matrix_linear_mem_of_submodule_matrix_lem_4 ⊥ χ fun z hz => by
    show χ (submoduleMatrixMatrixDef_2 z) = 0
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨γ, x, hx, rfl⟩ := hz
      rw [matrix_eq_lem_1226, matrix_eq_lem_1986, map_sub, hχ γ _ (submodule_matrix_mem_lem_38 hx), sub_self]
    | zero => rw [← sub_self 0, matrix_eq_lem_1226, sub_self, map_zero]
    | add x y _ _ hx hy => rw [matrix_eq_lem_938, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [polynomial_rings_eq_of_matrix_lem_24, map_smul, hx, smul_zero]
  have h2 : ∀ γ, ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, complexAnalyticDef_30 ℝ (X.π γ) * x - x ∈ submoduleMatrixSubmoduleDef ℝ K := fun γ =>
    matrix_linear_mem_of_submodule_matrix_lem_4 _ (mulLeftLinearMap _ ℝ (complexAnalyticDef_30 ℝ (X.π γ)) - LinearMap.id) fun x hx => by
      have := submodule_matrix_mem_lem_38 (hK γ x hx)
      rwa [matrix_eq_lem_1226, matrix_eq_lem_1986] at this
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hpos : ∀ p ∈ S, (PolynomialRingsNs216 (X.pr p.2.1)).PosDef := fun p hp => (mvpolyPolyDef_950 g _ (X.matrix_linear_eq_lem_6810 p hp).2).2.1.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : MatrixLinearNs2262 g r ℝ, ∀ z, χ z = (zᵀ * (PolynomialRingsNs216 (X.pr p0.2.1) * μ)).trace :=
    ⟨(PolynomialRingsNs216 (X.pr p0.2.1))⁻¹ * of fun i j => χ (single i j 1), fun z => by
      rw [mul_nonsing_inv_cancel_left _ _ (hpos p0 hp0).det_pos.ne'.isUnit, sum_eq_of_matrix_lem_176 χ z, Finset.sum_comm]
      rfl⟩
  refine ⟨(μᵀ * (PolynomialRingsNs216 (X.pr p0.2.1) * μ)).trace, fun p hp x hx => ?_⟩
  have h3 : ∀ γ, complexAnalyticDef_30 ℝ (X.π γ) * (x - P x) = x - P x := fun γ => by
    have := p2 _ (h2 γ x hx)
    rw [map_sub, core_arithmetic_ne_zero_lem_70, sub_eq_sub_iff_sub_eq_sub, ← neg_inj, neg_sub, neg_sub] at this
    rw [Matrix.mul_sub, this]
  have h4 := matrix_linear_le_of_matrix_lem_86 (hpos p0 hp0) (x - P x) μ
  rw [← hμ, map_sub, h1 _ (p1 x), sub_zero, ← matrix_le_lem_254,
    matrix_linear_eq_lem_10622 ((matrix_linear_le_lem_1930 G d e h S Γ hc hconn g X.toConvexMeasureNs2114).1 p0 hp0 p hp) h3, mul_comm] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (tensor_liouville_le_lem_108 (hpos p hp) P (fun x => p2 _ (p1 x)) (matrix_linear_le_lem_512 p hp) x)
    (matrix_linear_eq_zero_of_matrix_lem_80 (hpos p0 hp0) μ).1)

end OptimalSubvarieties.MatrixLinearNs1428
