import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs124CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1558DerivEq6
import Proofs.MatrixLinear.MatrixLinearNs2092ConvexMeasureEq

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace ArtinGaloisNs94
variable {n : ℕ} {Z X : MatrixLinearNs2890 n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c d : ComplexAnalyticNs64 n Z.M} {c' d' : ComplexAnalyticNs64 n X.M} {z : Z.M}

theorem hat {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} {y : E n} (h : IsMatrixLinearEventuallyPred26 f y) :
    DifferentiableAt ℂ f y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ f t) h

theorem matrix_linear_prop_of_diff_lem {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} (hc : z ∈ c.source)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ f (c x)) : IsMatrixLinearEventuallyPred26 f (c z) :=
  (c.eventually_nhds (fun y => DifferentiableAt ℂ f y) hc).2 h

theorem matrix_linear_mem_lem_1368 {W : Type} {f g : E n → W} (hc : z ∈ c.source) (h : ∀ᶠ x in 𝓝 z, f (c x) = g (c x)) : f =ᶠ[𝓝 (c z)] g :=
  (c.eventually_nhds (fun y => f y = g y) hc).2 h

theorem cont_eventually_lem_24 (h : z ∈ c.source) : core_arithmetic_eq_lem_236 ψ c c' (c z) = c' (ψ z) := congrArg (fun x => c' (ψ x)) (c.left_inv h)

theorem matrix_linear_eventually_of_cont_lem (hψ : Continuous ψ) (h : Pair ψ c c' z) : ∀ᶠ x in 𝓝 z, Pair ψ c c' x := by
  filter_upwards [c.open_source.mem_nhds h.2.2.1,
    hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds h.2.2.2)] with x h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

theorem matrix_linear_mem_lem_1498 (ψ : Z.M → X.M) (z : Z.M) : Pair ψ (chartAt (E n) z) (chartAt (E n) (ψ z)) z :=
  ⟨Z.artin_galois_prop_lem_1672 z, X.artin_galois_prop_lem_1672 _, mem_chart_source _ _, mem_chart_source _ _⟩

theorem cont_mem_lem_4 (hc : z ∈ c.source) (hd : z ∈ d.source) : core_arithmetic_eq_lem_236 ψ c c' =ᶠ[𝓝 (c z)] core_arithmetic_eq_lem_236 ψ d c' ∘ (d ∘ c.symm) := by
  refine matrix_linear_mem_lem_1368 hc ?_
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd] with x h1 h2
  show c' (ψ (c.symm (c x))) = c' (ψ (d.symm (d (c.symm (c x)))))
  rw [c.left_inv h1, d.left_inv h2]

theorem matrix_linear_eq_of_cont_lem_18 (hψ : Continuous ψ) (hc : z ∈ c.source) (hd : ψ z ∈ c'.source) :
    core_arithmetic_eq_lem_236 ψ c d' =ᶠ[𝓝 (c z)] (d' ∘ c'.symm) ∘ core_arithmetic_eq_lem_236 ψ c c' := by
  refine matrix_linear_mem_lem_1368 hc ?_
  filter_upwards [c.open_source.mem_nhds hc, hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hd)] with x h1 h2
  have h3 : ψ x ∈ c'.source := h2
  show d' (ψ (c.symm (c x))) = d' (c'.symm (c' (ψ (c.symm (c x)))))
  rw [c.left_inv h1, c'.left_inv h3]

theorem diff_det_mem_lem (C : PolynomialRingsNs32) (hc : IsDiffMemPred c) (h : z ∈ c.source) : IsConvexMeasureEqPred100 (toP c (c z)) :=
  (((C.D1 n Z).1 c hc).2 _ (c.map_source h)).1

theorem polynomial_rings_prop_of_matrix_det_lem_6 (C : PolynomialRingsNs32) (hc : IsDiffMemPred c) (hd : IsDiffMemPred d) (h1 : z ∈ c.source) (h2 : z ∈ d.source) :
    DifferentiableAt ℂ (d ∘ c.symm) (c z) ∧
      (matrix_linear_eq_lem_128 (toP c (c z))).det = (matrix_linear_eq_lem_128 (toP d (d z))).det * (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c d (c z))).det := by
  obtain ⟨a1, -, -, polynomial_rings_le_lem_1128, -⟩ := C.D1 n Z
  obtain ⟨-, -, polynomial_rings_eq_lem_3516, -, -, val_fld_2500⟩ := polynomial_rings_le_lem_1128 c d (a1 c hc).1 (a1 d hd).1 z ⟨h1, h2⟩
  refine ⟨(val_fld_2500 hc hd).1, ?_⟩
  rw [polynomial_rings_eq_lem_3516, ((C.MatrixLinearNs1222 n).1 _ (diff_det_mem_lem C hd h2)).2.2.1, Matrix.det_mul]

theorem diff_det_deriv_eq_lem (C : PolynomialRingsNs32) {f : E n → E n} {y : E n} (h : IsMatrixLinearEventuallyPred26 f y) :
    DifferentiableAt ℂ (fun y => (matrix_linear_eq_lem_128 (fderiv ℝ f y)).det) y := by
  obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (show ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t from h)
  exact MatrixLinearNs1558.diff_matrix_det_eq_lem ((C.PolynomialRingsNs498 _ _ f O h2 fun t ht => (h1 t ht).differentiableWithinAt).contDiffAt (h2.mem_nhds h3))

theorem abelian_heights_lt_lem_46 (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (core_arithmetic_eq_lem_236 ψ c c') (c z) := by
  obtain ⟨d, d', p, hd, -⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (core_arithmetic_eq_lem_236 ψ d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 : DifferentiableAt ℂ (core_arithmetic_eq_lem_236 ψ c d') (c z) :=
    (hd'.comp (c z) (polynomial_rings_prop_of_matrix_det_lem_6 C h.1 p.1 h.2.2.1 p.2.2.1).1).congr_of_eventuallyEq (cont_mem_lem_4 h.2.2.1 p.2.2.1)
  have h2 : DifferentiableAt ℂ (c' ∘ d'.symm) (core_arithmetic_eq_lem_236 ψ c d' (c z)) := by
    rw [cont_eventually_lem_24 h.2.2.1]; exact (polynomial_rings_prop_of_matrix_det_lem_6 C p.2.1 h.2.1 p.2.2.2 h.2.2.2).1
  exact (h2.comp (c z) h1).congr_of_eventuallyEq (matrix_linear_eq_of_cont_lem_18 hψ.1 h.2.2.1 p.2.2.2)

theorem artin_galois_prop_lem_1672 (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) : IsMatrixLinearEventuallyPred26 (core_arithmetic_eq_lem_236 ψ c c') (c z) :=
  matrix_linear_prop_of_diff_lem h.2.2.1 ((matrix_linear_eventually_of_cont_lem hψ.1 h).mono fun _ q => abelian_heights_lt_lem_46 C hψ q)

theorem deriv_eq_lem_288 (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (z : Z.M) : IsConvexMeasureEqPred100 (matrix_det_prod_eq_lem ψ z) := fun v => MatrixLinearNs2092.matrix_linear_prop_of_mvpoly_poly_lem_16 (abelian_heights_lt_lem_46 C hψ (matrix_linear_mem_lem_1498 ψ z)) v

theorem deriv_eq_lem_426 (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) (p : Pair ψ d d' z) :
    fderiv ℝ (core_arithmetic_eq_lem_236 ψ d d') (d z) ∘L mvpoly_poly_eq_lem_4 c d (c z) = mvpoly_poly_eq_lem_4 c' d' (c' (ψ z)) ∘L fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z) := by
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have h1 : HasFDerivAt (core_arithmetic_eq_lem_236 ψ d d') (fderiv ℝ (core_arithmetic_eq_lem_236 ψ d d') (d z)) ((d ∘ c.symm) (c z)) := by
    rw [e1]; exact ((abelian_heights_lt_lem_46 C hψ p).restrictScalars ℝ).hasFDerivAt
  have h0 : HasFDerivAt (d ∘ c.symm) (mvpoly_poly_eq_lem_4 c d (c z)) (c z) :=
    ((polynomial_rings_prop_of_matrix_det_lem_6 C h.1 p.1 h.2.2.1 p.2.2.1).1.restrictScalars ℝ).hasFDerivAt
  have h2 := (h1.comp (c z) h0).congr_of_eventuallyEq (cont_mem_lem_4 h.2.2.1 p.2.2.1)
  have h3 : HasFDerivAt (d' ∘ c'.symm) (mvpoly_poly_eq_lem_4 c' d' (c' (ψ z))) (core_arithmetic_eq_lem_236 ψ c c' (c z)) := by
    rw [cont_eventually_lem_24 h.2.2.1]; exact ((polynomial_rings_prop_of_matrix_det_lem_6 C h.2.1 p.2.1 h.2.2.2 p.2.2.2).1.restrictScalars ℝ).hasFDerivAt
  have h5 : HasFDerivAt (core_arithmetic_eq_lem_236 ψ c c') (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z)) (c z) := ((abelian_heights_lt_lem_46 C hψ h).restrictScalars ℝ).hasFDerivAt
  have h4 := (h3.comp (c z) h5).congr_of_eventuallyEq (matrix_linear_eq_of_cont_lem_18 hψ.1 h.2.2.1 h.2.2.2)
  exact h2.unique h4

theorem deriv_eq_lem_220 (h : z ∈ c.source) : toP c (c z) = mvpoly_poly_eq_lem_4 c (chartAt (E n) z) (c z) := by
  unfold toP
  rw [c.left_inv h]

theorem sum_eq_lem_20 (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) :
    matrix_det_prod_eq_lem ψ z ∘L toP c (c z) = toP c' (c' (ψ z)) ∘L fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z) := by
  rw [deriv_eq_lem_220 h.2.2.1, deriv_eq_lem_220 h.2.2.2]
  exact deriv_eq_lem_426 C hψ h (matrix_linear_mem_lem_1498 ψ z)

def absDef_232 (ψ : Z.M → X.M) (F : Z.M → ℂ) (c : ComplexAnalyticNs64 n Z.M) (c' : ComplexAnalyticNs64 n X.M) (y : E n) : ℂ :=
  (matrix_linear_eq_lem_128 (toP c' (core_arithmetic_eq_lem_236 ψ c c' y))).det * F (c.symm y)

theorem diff_det_eq_lem_4 (h : z ∈ c.source) : absDef_232 ψ F c c' (c z) = (matrix_linear_eq_lem_128 (toP c' (c' (ψ z)))).det * F z := by
  unfold absDef_232
  rw [cont_eventually_lem_24 h, c.left_inv h]

theorem diff_eq_lem_38 (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (absDef_232 ψ F c c') (c z) := by
  obtain ⟨d, d', p, -, hd⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (absDef_232 ψ F d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 := hd'.comp (c z) (polynomial_rings_prop_of_matrix_det_lem_6 C h.1 p.1 h.2.2.1 p.2.2.1).1
  have h2 : IsMatrixLinearEventuallyPred26 (d' ∘ c'.symm) (c' (ψ z)) := matrix_linear_prop_of_diff_lem h.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds h.2.2.2, d'.open_source.mem_nhds p.2.2.2] with x h3 h4
    exact (polynomial_rings_prop_of_matrix_det_lem_6 C h.2.1 p.2.1 h3 h4).1)
  have h3 : DifferentiableAt ℂ (fun y => (matrix_linear_eq_lem_128 (fderiv ℝ (d' ∘ c'.symm) y)).det) (core_arithmetic_eq_lem_236 ψ c c' (c z)) := by
    rw [cont_eventually_lem_24 h.2.2.1]; exact diff_det_deriv_eq_lem C h2
  refine (h1.mul (h3.comp (c z) (abelian_heights_lt_lem_46 C hψ h))).congr_of_eventuallyEq (matrix_linear_mem_lem_1368 h.2.2.1 ?_)
  filter_upwards [matrix_linear_eventually_of_cont_lem hψ.1 h, matrix_linear_eventually_of_cont_lem hψ.1 p] with x q r
  show absDef_232 ψ F c c' (c x) = absDef_232 ψ F d d' (d (c.symm (c x))) * (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c' d' (core_arithmetic_eq_lem_236 ψ c c' (c x)))).det
  rw [c.left_inv q.2.2.1, diff_det_eq_lem_4 q.2.2.1, diff_det_eq_lem_4 r.2.2.1, cont_eventually_lem_24 q.2.2.1, (polynomial_rings_prop_of_matrix_det_lem_6 C q.2.1 r.2.1 q.2.2.2 r.2.2.2).2]
  ring

theorem det_deriv_eq_lem_2 (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) : (matrix_linear_eq_lem_128 (toP c (c z))).det * (F z * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det) =
    absDef_232 ψ F c c' (c z) * (matrix_linear_eq_lem_128 (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z))).det := by
  have k : (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z ∘L toP c (c z))).det = (matrix_linear_eq_lem_128 (toP c' (c' (ψ z)) ∘L fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z))).det := by
    rw [sum_eq_lem_20 C hψ h]
  rw [((C.MatrixLinearNs1222 n).1 _ (deriv_eq_lem_288 C hψ z)).2.2.1, ((C.MatrixLinearNs1222 n).1 _ (diff_det_mem_lem C h.2.1 h.2.2.2)).2.2.1, Matrix.det_mul,
    Matrix.det_mul] at k
  rw [diff_det_eq_lem_4 h.2.2.1]
  linear_combination F z * k

theorem top (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) :
    IsMatrixLinearEventuallyPred26 (detDef_4 (fun z => F z * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det) c) (c z) := by
  refine matrix_linear_prop_of_diff_lem h.2.2.1 ((matrix_linear_eventually_of_cont_lem hψ.1 h).mono fun x q => ?_)
  refine ((diff_eq_lem_38 C hψ q).mul (diff_det_deriv_eq_lem C (artin_galois_prop_lem_1672 C hψ q))).congr_of_eventuallyEq (matrix_linear_mem_lem_1368 q.2.2.1 ((matrix_linear_eventually_of_cont_lem hψ.1 q).mono fun x' r => ?_))
  show (matrix_linear_eq_lem_128 (toP c (c x'))).det * (F (c.symm (c x')) * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ (c.symm (c x')))).det) =
    absDef_232 ψ F c c' (c x') * (matrix_linear_eq_lem_128 (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c x'))).det
  rw [c.left_inv r.2.2.1]
  exact det_deriv_eq_lem_2 C hψ r

theorem cont_matrix_eq_lem_4 : matrix_linear_eq_lem_128 (ContinuousLinearMap.id ℝ (E n)) = 1 := by
  ext i j
  simp [matrix_linear_eq_lem_128, Matrix.one_apply, Pi.single_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem matrix_linear_exists_lem_20 {T : E n → V →L[ℂ] V} {y : E n} (u : V) (h : ContDiffAt ℝ ∞ T y) : ContDiffAt ℝ ∞ (fun y => T y u) y :=
  ((ContinuousLinearMap.apply ℂ V u).contDiff.restrict_scalars ℝ).contDiffAt.comp y h

variable [FiniteDimensional ℂ V]

theorem cont_eq_lem (C : PolynomialRingsNs32) (G : ConvexMeasureNs1070 n V) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) :
    ContinuousAt (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) z := by
  obtain ⟨p, s, -⟩ := (C.MatrixLinearNs238 n V G X).2.2.1 c' h.2.1 _ (c'.map_source h.2.2.2)
  have h1 : ContinuousAt (convexMeasureDef_610 X.g c') (c' (ψ z)) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun x => c' (ψ x)) z :=
    ContinuousAt.comp (g := c') (c'.continuousAt h.2.2.2) hψ.1.continuousAt
  have h0 : Continuous fun g : CoreArithmeticNs1920 n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun x => (convexMeasureDef_610 X.g c' (c' (ψ x))).det.re) z :=
    h0.continuousAt.comp (ContinuousAt.comp (g := convexMeasureDef_610 X.g c') (f := fun x => c' (ψ x)) h1 h2)
  have h4 : ContinuousAt (fun x => absDef_232 ψ F c c' (c x)) z :=
    ContinuousAt.comp (g := absDef_232 ψ F c c') (diff_eq_lem_38 C hψ h).continuousAt (c.continuousAt h.2.2.1)
  have h5 : ContinuousAt (fun x => ‖absDef_232 ψ F c c' (c x)‖ ^ 2 / (convexMeasureDef_610 X.g c' (c' (ψ x))).det.re) z :=
    (h4.norm.pow 2).div h3 ((C.MatrixLinearNs1222 n).2.1 _ p).1.ne'
  refine h5.congr ?_
  filter_upwards [matrix_linear_eventually_of_cont_lem hψ.1 h] with x q
  obtain ⟨l1, -, -, -, -, core_arithmetic_le_lem_4034⟩ := (C.MatrixLinearNs1222 n).1 _ (diff_det_mem_lem C q.2.1 q.2.2.2)
  have pos : 0 < (toP c' (c' (ψ x))).det :=
    ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' q.2.1).1 _ (c'.map_source q.2.2.2)).2.2
  rw [diff_det_eq_lem_4 q.2.2.1, convexMeasureDef_610, c'.left_inv q.2.2.2, (core_arithmetic_le_lem_4034 _).2.2.1, Complex.re_ofReal_mul, norm_mul, mul_pow, ← l1,
    mul_div_mul_left _ _ pos.ne']

theorem rep (C : PolynomialRingsNs32) (G : ConvexMeasureNs1070 n V) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) (a : Z.M → V →L[ℂ] V) :
    G.rep (G.over ψ F a) c (c z) = ((matrix_linear_eq_lem_128 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (convexMeasureDef_260 c' (c' (ψ z)))) G.top) := by
  obtain ⟨-, g2, -, -, -, artin_galois_eq_lem_4184⟩ := C.G2 n V G
  have l := ((C.D1 n X).1 c' h.2.1).2 _ (c'.map_source h.2.2.2)
  have i := ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' h.2.1).1 _ (c'.map_source h.2.2.2)).1
  have one : (matrix_linear_eq_lem_128 (toP c' (c' (ψ z)))).det * (matrix_linear_eq_lem_128 (convexMeasureDef_260 c' (c' (ψ z)))).det = 1 := by
    rw [← Matrix.det_mul, ← ((C.MatrixLinearNs1222 n).1 _ l.1).2.2.1, i, cont_matrix_eq_lem_4, Matrix.det_one]
  have k : G.Γ (toP c (c z)) * G.Γ (matrix_det_prod_eq_lem ψ z) = G.Γ (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z)) * G.Γ (toP c' (c' (ψ z))) := by
    rw [← g2, ← g2, sum_eq_lem_20 C hψ h]
  have k' : G.Γ (toP c (c z)) (G.Γ (matrix_det_prod_eq_lem ψ z) (a z G.top)) =
      G.Γ (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z G.top)) :=
    congrArg (fun T : V →L[ℂ] V => T (a z G.top)) k
  show G.Γ (toP c (c z)) (G.over ψ F a (c.symm (c z))) = ((matrix_linear_eq_lem_128 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z (G.Γ (convexMeasureDef_260 c' (c' (ψ z))) G.top)))
  have sc : (matrix_linear_eq_lem_128 (toP c' (c' (ψ z)))).det * F z * (matrix_linear_eq_lem_128 (convexMeasureDef_260 c' (c' (ψ z)))).det = F z := by
    linear_combination F z * one
  rw [c.left_inv h.2.2.1, ConvexMeasureNs1070.over, map_smul, k', (artin_galois_eq_lem_4184 _ l.2).1, map_smul, map_smul, map_smul, smul_smul, sc]

theorem matrix_linear_eq_zero_lem_982 (C : PolynomialRingsNs32) (G : ConvexMeasureNs1070 n V) (hc : IsDiffMemPred c') (l : List (X.M → E n →L[ℝ] E n)) (hl : ∀ ν ∈ l, IsConvexMeasureExistsPred108 ν) :
    ∀ x ∈ c'.source, ContDiffAt ℝ ∞ (G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 l) c') (c' x) ∧
      G.matrixLinearDef_544 (fun y => G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 l) c' y G.top) (c' x) = 0 := by
  obtain ⟨-, t2, matrix_linear_le_lem_2088, -⟩ := C.MatrixLinearNs238 n V G X
  have matrix_linear_le_lem_2338 := ((C.D1 n X).1 c' hc).1
  induction l with
  | nil =>
    intro x hx
    have e : G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 []) c' =ᶠ[𝓝 (c' x)] fun _ => 1 := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx)] with y hy
      exact (t2 c' matrix_linear_le_lem_2338 y hy).2.1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, (CoreArithmeticNs124.deriv_eq_lem_580 G (f' := fun _ => G.top)
      (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    simp [ConvexMeasureNs1070.matrixLinearDef_544, polynomialRingsDef_2]
  | cons ν l ih =>
    intro x hx
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := ih (fun ν' h => hl ν' (List.mem_cons_of_mem _ h)) x hx
    obtain ⟨c0, CoreArithmeticNs2152, h0⟩ := hl ν (by simp) x
    obtain ⟨W, hW⟩ : ∃ W, ConvexMeasureNs16 ν c' W x := ⟨_, (C.MatrixLinearNs1558 n X c0 c' x h0.1 hc h0.2.1 hx).1 ν CoreArithmeticNs2152 h0⟩
    have w : ContDiffAt ℝ ∞ W (c' x) := hW.2.2.self_of_nhds.1
    have e0 : G.convex_measure_le_lem_2416 (ν :: l) = (fun x => G.sumDef_80 (ν x)) * G.convex_measure_le_lem_2416 l := funext fun x => by simp [ConvexMeasureNs1070.convex_measure_le_lem_2416]
    have e : G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 (ν :: l)) c' =ᶠ[𝓝 (c' x)] fun y => G.sumDef_80 (fderiv ℝ W y) * G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 l) c' y := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx), hW.2.2] with y hy hy'
      rw [e0, ((t2 c' matrix_linear_le_lem_2338 y hy).1 _).2.2, ((matrix_linear_le_lem_2088 c' hc y hy).2.2.2.2.2.2.1 ν).1, (CoreArithmeticNs124.core_arithmetic_eq_lem_9230 G hy'.2).1]
    have s1 : ContDiffAt ℝ ∞ (fun y => G.sumDef_80 (fderiv ℝ W y)) (c' x) := (CoreArithmeticNs124.core_arithmetic_eq_lem_3490 G).contDiffAt.comp _ (CoreArithmeticNs124.deriv_eq_lem_6 w)
    refine ⟨(s1.mul core_arithmetic_le_lem_4728).congr_of_eventuallyEq e,
      (CoreArithmeticNs124.deriv_eq_lem_580 G (f' := fun y => G.sumDef_80 (fderiv ℝ W y) (G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 l) c' y G.top))
        (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    exact ((C.CoreArithmeticNs3744 n V G _ _ (matrix_linear_exists_lem_20 G.top core_arithmetic_le_lem_4728)).2.2.2.2.2.2.2.2.2.2.2 W w).2.trans (by rw [core_arithmetic_le_lem_2850, map_zero])

end ArtinGaloisNs94

theorem matrix_linear_eq_lem_8590 : PolynomialRingsNs32 → IsMatrixLinearEqPred1522 := by
  intro C n V _ _ _ G Z X ψ F hψ
  refine ⟨fun z => ⟨_, Z.artin_galois_prop_lem_1672 z, mem_chart_source _ z, ArtinGaloisNs94.top C hψ (ArtinGaloisNs94.matrix_linear_mem_lem_1498 ψ z)⟩, ArtinGaloisNs94.deriv_eq_lem_288 C hψ,
    continuous_iff_continuousAt.2 fun z => ArtinGaloisNs94.cont_eq_lem C G hψ (ArtinGaloisNs94.matrix_linear_mem_lem_1498 ψ z), fun c c' z h => ⟨ArtinGaloisNs94.artin_galois_prop_lem_1672 C hψ h,
      ArtinGaloisNs94.matrix_linear_prop_of_diff_lem h.2.2.1 ((ArtinGaloisNs94.matrix_linear_eventually_of_cont_lem hψ.1 h).mono fun x q => ArtinGaloisNs94.diff_eq_lem_38 C hψ q), ArtinGaloisNs94.rep C G hψ h, fun l hl => ?_⟩⟩
  refine (c'.eventually_nhds _ h.2.2.2).2 ?_
  filter_upwards [c'.open_source.mem_nhds h.2.2.2] with x hx
  exact ⟨ArtinGaloisNs94.matrix_linear_exists_lem_20 G.top (ArtinGaloisNs94.matrix_linear_eq_zero_lem_982 C G h.2.1 l hl x hx).1, (ArtinGaloisNs94.matrix_linear_eq_zero_lem_982 C G h.2.1 l hl x hx).2⟩

end ProjectiveVarieties.CoreArithmeticNs3214
