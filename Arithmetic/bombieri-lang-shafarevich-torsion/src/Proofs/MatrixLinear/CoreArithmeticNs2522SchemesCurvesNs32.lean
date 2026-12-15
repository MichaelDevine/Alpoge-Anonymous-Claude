import Proofs.ArtinGalois.CoreArithmeticNs2522SumEq276
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 Matrix CategoryTheory

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {g k N m : ℕ} (X : ArtinGaloisNs422 A σ g k N m)

namespace ArtinGaloisNs422

noncomputable def SchemesCurvesNs32 : V (Fin g) →+ ArtinGaloisNs1088 A σ :=
  .mk' (fun x => X.exp (X.linear *ᵥ convex_measure_exists_lem_240 X.Ω x)) fun a b => by rw [matrix_linear_eq_lem_7036, mulVec_add, map_add]

private def artinGaloisDef_50 : PolynomialRingsNs410.SchemesCurvesNs6 A.X (Fin m) :=
  let c := X.artin_galois_iff_of_mvpoly_poly_lem_72
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem surj_eq_lem_76 : Function.Surjective X.SchemesCurvesNs32 := fun Q => by
  obtain ⟨v, rfl⟩ := X.val_fld_6328.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]; rfl⟩

theorem matrix_linear_eq_zero_lem_1328 (l) : X.SchemesCurvesNs32 ((k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_of_matrix_lem_46 X.Ω (Sum.elim l.1 l.2)).symm⟩

theorem matrix_linear_iff_lem_10 (l) : AbelianHeightsNs520 (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.coreArithmeticDef_1122 l, fun v => X.periodic l _ (Eq.trans (congrArg X.SchemesCurvesNs32 (by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem] <;> ring))
    (X.matrix_linear_eq_zero_lem_1328 (2 • v)))⟩

theorem matrix_linear_iff_lem_490 {R : Type} [Field R] (ψ : R →+* ℂ) {i : K →+* R} (hi : ψ.comp i = σ) {P : ArtinGaloisNs1088 A i} {y : Fin m → R}
    (h : X.artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 P.artinGaloisDef_16 y) (x) : ArtinGaloisNs1088.map A ψ hi P = X.SchemesCurvesNs32 x ↔ PolynomialRingsRepresentsNs ψ y (X.form · x) := by
  have k : X.artinGaloisDef_50.ArtinGaloisNs1958 (ArtinGaloisNs1088.map A ψ hi P).hom.left fun l => ψ (y l) := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map X.artinGaloisDef_50 ψ h
  refine ⟨fun e => ?_, fun ⟨κ, inf_place_fld_8, e⟩ => PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.ext X.artinGaloisDef_50
    ((PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul X.artinGaloisDef_50 k).2 ⟨Units.mk0 κ inf_place_fld_8, e⟩) (X.mvpolyPolyDef_1202 x)⟩
  rw [e] at k
  obtain ⟨u, hu⟩ := (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul X.artinGaloisDef_50 k).1 (X.mvpolyPolyDef_1202 x)
  exact ⟨u, u.ne_zero, hu⟩

theorem matrix_linear_exists_lem_1376 {R : Type} [Field R] {i : K →+* R} (P : ArtinGaloisNs1088 A i) : ∃ y, X.artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 P.artinGaloisDef_16 y :=
  X.artinGaloisDef_50.schemes_curves_exists_lem_120 P.artinGaloisDef_16

private theorem matrix_linear_ne_zero_lem_174 (x) : (X.form · x) ≠ 0 := fun z => by
  obtain ⟨l, -, u, -⟩ := X.mvpolyPolyDef_1202 x
  exact u.ne_zero (congrFun z l)

private theorem matrix_linear_eq_lem_2348 (x y) : X.SchemesCurvesNs32 x = X.SchemesCurvesNs32 y ↔ ∃ c : ℂ, (X.form · x) = c • (X.form · y) := by
  have k : X.artinGaloisDef_50.ArtinGaloisNs1958 (X.SchemesCurvesNs32 y).hom.left (X.form · y) := X.mvpolyPolyDef_1202 y
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.ext X.artinGaloisDef_50 (X.mvpolyPolyDef_1202 x) ((PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul X.artinGaloisDef_50 k).2
    ⟨Units.mk0 c (left_ne_zero_of_smul (e ▸ X.matrix_linear_ne_zero_lem_174 x)), e⟩)⟩
  rw [← e] at k
  obtain ⟨u, hu⟩ := (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul X.artinGaloisDef_50 k).1 (X.mvpolyPolyDef_1202 x)
  exact ⟨u, hu⟩

theorem matrix_linear_ne_zero_lem_524 (N₀ : N ≠ 0) (hN : Even N) : ∃ f Λ, ComplexAnalyticNs28 f Λ ∧ (∀ x, convex_measure_exists_lem_240 X.Ω x ∈ Λ ↔ X.SchemesCurvesNs32 x = 0) ∧
    ∀ x, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • f (convex_measure_exists_lem_240 X.Ω x) := by
  choose f hf e using X.coreArithmeticDef_1122
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  have value (x) : (X.form · x) = ex ((N : ℂ) ^ 2 * (artinGaloisDef_132 x.1 ⬝ᵥ convex_measure_exists_lem_240 X.Ω x)) • fun l => f l (convex_measure_exists_lem_240 X.Ω x) :=
    funext fun l => by simpa using e l x
  have diff : Differentiable ℂ fun z l => f l z := differentiable_pi.2 hf
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.matrix_linear_eq_zero_of_matrix_sum_lem b)
  let B : (Fin m → ℂ) →L[ℂ] (MatrixLinearNs1568 (Fin g) N → ℂ) := (of C).mulVecLin.toContinuousLinearMap
  have comp : abelianHeightsDef_556 N X.Ω = B ∘ fun z l => f l z := funext fun z => by
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    refine smul_right_injective _ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 ((N : ℂ) ^ 2 * (artinGaloisDef_132 x.1 ⬝ᵥ convex_measure_exists_lem_240 X.Ω x))) ?_
    beta_reduce
    rw [← X.absDef_314.complex_analytic_eq_lem_190, Function.comp_apply, ← map_smul, ← value]
    funext b
    rw [CoreArithmeticNs1168.K.suppCoeffDef, ← witt_subspace_ne_zero_lem_248 X.absDef_314, ← congrFun (hC b) x]
    simp [B, mulVec, dotProduct]
  refine ⟨fun z l => f l z, (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).ker, ⟨diff, fun z o => ?_, fun z t c h => ?_,
    fun z w => ?_, R '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image R.continuous, fun z => ?_⟩,
    fun _ => Iff.rfl, fun x => ⟨_, PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _, value x⟩⟩
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    exact X.matrix_linear_ne_zero_lem_174 x (by rw [value, o, smul_zero])
  · refine (core_arithmetic_eq_lem_1250 X.absDef_314 hN N₀).deriv_eq_zero_fld z t c ?_
    rw [comp, fderiv_comp z B.differentiableAt (diff z), B.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]
    rfl
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    obtain ⟨y, rfl⟩ := hR ▸ R.surjective w
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine Iff.trans ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ?_⟩ (X.matrix_linear_eq_lem_2348 x y).symm
    · exact ⟨_, by rw [value, value y, h, smul_smul, smul_smul, div_mul_cancel₀ _ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _)]⟩
    · rw [value, value y, smul_smul, ← eq_inv_smul_iff₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), smul_smul] at h
      exact ⟨_, h⟩
  · obtain ⟨a, rfl⟩ := R.surjective z
    have p : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    obtain ⟨a, rfl⟩ : ∃ a', (k : ℝ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨R ((k : ℝ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · rw [← map_sub, hR, ← smul_sub]
      refine Eq.trans (congrArg (fun y => X.SchemesCurvesNs32 ((k : ℝ) • y)) ?_) (X.matrix_linear_eq_zero_lem_1328 (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

end ArtinGaloisNs422

end CoreArithmeticNs2522
