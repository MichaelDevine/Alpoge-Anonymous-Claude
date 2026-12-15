import Proofs.CoreArithmetic.PMatrixEq1374
import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.MatrixLinear.MatrixLinearNs844Lam

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.P
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30 IsDiffExistsPred10)
variable {D : PolynomialRingsNs280} {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {γ δ : matrixLinearDef_768 D.n}

theorem matrix_linear_le_lem_14 (y : IsPolynomialRingsEqPred490 D.n ℝ) : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
theorem core_arithmetic_mem_lem_1202 (h : f ∈ D.IsNormAbsExistsPred8) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.IsNormAbsExistsPred8 :=
  let ⟨⟨φ, a, b⟩, C, k, c⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
theorem core_arithmetic_eq_lem_2016 (h : D.ComplexAnalyticNs154 f) (h' : D.ComplexAnalyticNs154 f') (z : ∀ y ∈ D.X, f' y ≠ 0) (k : ℕ) : D.ComplexAnalyticNs154 fun y => f y / f' y ^ k :=
  let ⟨φ, a, b⟩ := h; let ⟨ψ, a', b'⟩ := h'
  ⟨fun ξ => φ ξ * (ψ ξ ^ k)⁻¹, a.mul ((a'.pow k).inv (by rintro _ ⟨y, hy, rfl⟩; exact pow_ne_zero k (b' y hy ▸ z y hy))),
    fun y hy => by simp only [b y hy, b' y hy, div_eq_mul_inv]⟩
theorem sum_eq_of_matrix_lem_268 {ι : Type} {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i, D.ComplexAnalyticNs154 (F i)) (s : Finset ι) : D.ComplexAnalyticNs154 fun y => ∑ i ∈ s, F i y := by
  choose φ a b using h
  exact ⟨fun ξ => ∑ i ∈ s, φ i ξ, DifferentiableOn.fun_sum fun i _ => a i,
    fun y hy => Finset.sum_congr rfl fun i _ => b i y hy⟩

variable (D) in
def CoreArithmeticNs3660 : Subalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) where
  carrier := D.IsNormAbsExistsPred8
  mul_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩, C * C', k + k', fun y hy => by
      rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul (c y hy) (c' y hy) (norm_nonneg _) ((norm_nonneg _).trans (c y hy))⟩
  add_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩, |C| + |C'|, k + k', fun y hy => by
      rw [add_mul]
      exact norm_add_le_of_le ((c y hy).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (matrix_linear_le_lem_14 y) le_self_add)
        (by positivity) (abs_nonneg _))) ((c' y hy).trans (mul_le_mul (le_abs_self C')
          (pow_le_pow_right₀ (matrix_linear_le_lem_14 y) le_add_self) (by positivity) (abs_nonneg _)))⟩
  algebraMap_mem' := fun r => ⟨⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩, ‖r‖, 0, fun _ _ => by simp⟩

def CoreArithmeticNs3780 (F : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ) : Prop := ∀ i j, (fun y => F y i j) ∈ CoreArithmeticNs3660 D
section
variable {F F' : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ}
theorem artin_galois_lt_of_sum_lem {ι : Type} (s : Finset ι) {u : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i, u i ∈ CoreArithmeticNs3660 D) : (fun y => ∑ i ∈ s, u i y) ∈ CoreArithmeticNs3660 D :=
  Finset.sum_fn s u ▸ sum_mem fun i _ => h i
theorem CoreArithmeticNs3780.const (A : CoreArithmeticNs1920 D.n ℂ) : CoreArithmeticNs3780 fun _ => A := fun i j => (CoreArithmeticNs3660 D).algebraMap_mem (A i j)
theorem CoreArithmeticNs3780.add (h : CoreArithmeticNs3780 F) (h' : CoreArithmeticNs3780 F') : CoreArithmeticNs3780 fun y => F y + F' y := fun i j => add_mem (h i j) (h' i j)
theorem CoreArithmeticNs3780.smul (h : CoreArithmeticNs3780 F) (c : ℂ) : CoreArithmeticNs3780 fun y => c • F y := fun i j => (CoreArithmeticNs3660 D).smul_mem (h i j) c
theorem CoreArithmeticNs3780.mul (h : CoreArithmeticNs3780 F) (h' : CoreArithmeticNs3780 F') : CoreArithmeticNs3780 fun y => F y * F' y := fun i j =>
  artin_galois_lt_of_sum_lem Finset.univ fun k => mul_mem (h i k) (h' k j)
theorem CoreArithmeticNs3780.det (h : CoreArithmeticNs3780 F) : (fun y => (F y).det) ∈ CoreArithmeticNs3660 D := by
  simp only [det_apply']
  exact artin_galois_lt_of_sum_lem _ fun σ => mul_mem ((CoreArithmeticNs3660 D).algebraMap_mem _)
    (Finset.prod_fn Finset.univ (fun i y => F y (σ i) i) ▸ prod_mem fun i _ => h _ _)
end

theorem polynomial_rings_iff_lem_422 (c : ComplexAnalyticNs30 D) : D.ComplexAnalyticNs154 f ↔ DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v core_arithmetic_eq_lem_15176 => by
      rw [← (c.bij.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1).2.2, (c.bij.1 v core_arithmetic_eq_lem_15176).2]
    exact (a.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v core_arithmetic_eq_lem_15176 => ⟨_, (c.bij.1 v core_arithmetic_eq_lem_15176).1, e v core_arithmetic_eq_lem_15176⟩).congr
      fun v core_arithmetic_eq_lem_15176 => (b _ (c.bij.1 v core_arithmetic_eq_lem_15176).1).trans (congrArg φ (e v core_arithmetic_eq_lem_15176))
  · obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = c.cd y := fun y hy => by
      rw [← (c.bij.2 y hy).2.2]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (c.pt (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.bij.2 y hy).1), fun y hy => by simp only [e' y hy, (c.bij.2 y hy).2.1]⟩
theorem cont_deriv_eq_lem_2 (c : ComplexAnalyticNs30 D) (h : D.ComplexAnalyticNs154 f) : ContinuousOn f D.X :=
  ((((polynomial_rings_iff_lem_422 c).1 h).continuousOn.comp c.matrix_linear_eq_lem_6810.2 fun y hy => (c.bij.2 y hy).1)).congr
    fun y hy => congrArg f (c.bij.2 y hy).2.1.symm
theorem sum_ne_zero_of_abs_lem (c : ComplexAnalyticNs30 D) {v : Fin c.N → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ c.Ω) : ∃ r > 0, ball v r ⊆ c.Ω ∧ ∃ K ⊆ D.X, IsCompact K ∧
    ball v r ⊆ c.pt ⁻¹' K := by
  obtain ⟨r, p, s⟩ := nhds_basis_closedBall.mem_iff.1 (c.op.1.mem_nhds core_arithmetic_eq_lem_15176)
  exact ⟨r, p, ball_subset_closedBall.trans s, _, by rintro _ ⟨w, h, rfl⟩; exact (c.bij.1 w (s h)).1,
    (isCompact_closedBall v r).image_of_continuousOn (c.matrix_linear_eq_lem_6810.1.continuousOn.mono s),
    fun w h => ⟨w, ball_subset_closedBall h, rfl⟩⟩
theorem core_arithmetic_prop_of_compact_tendsto_lem (c : ComplexAnalyticNs30 D) {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i, D.ComplexAnalyticNs154 (F i))
    (u : ∀ K ⊆ D.X, IsCompact K → TendstoUniformlyOn F f l K) : D.ComplexAnalyticNs154 f := (polynomial_rings_iff_lem_422 c).2 fun v core_arithmetic_eq_lem_15176 => by
  obtain ⟨r, p, s, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := sum_ne_zero_of_abs_lem c core_arithmetic_eq_lem_15176
  have t := ((u K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500).comp c.pt).mono linear_recurrence_eq_lem_320
  have d := fun i => ((polynomial_rings_iff_lem_422 c).1 (h i)).mono s
  exact (MatrixLinearNs642.MatrixLinearNs844.matrix_linear_prop_of_diff_on_diff_lem p (t.continuousOn (Frequently.of_forall fun i => (d i).continuousOn)) fun x hx j =>
    ((t.comp (Function.update x j)).mono fun w hw => MatrixLinearNs642.MatrixLinearNs844.matrix_eq_lem_724 hx hw).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => MatrixLinearNs642.MatrixLinearNs844.poly_eq_lem_2 (d i) hx j) isOpen_ball).differentiableAt.differentiableWithinAt

theorem polynomial_rings_mem_lem_578 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hy : y ∈ D.X) : arithmeticAction γ y ∈ D.X := h.2.subset ⟨y, hy, rfl⟩
theorem core_arithmetic_eq_lem_24950 (γ δ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_940 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem core_arithmetic_eq_lem_248 (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (1 : matrixLinearDef_768 D.n) y = y := (congrArg (· *ᵥ y) matrix_eq_lem_1670).trans (one_mulVec y)
theorem matrix_eq_lem_372 (γ δ : matrixLinearDef_768 D.n) : IsAbsPropPred2 D (γ * δ) = IsAbsPropPred2 D γ * IsAbsPropPred2 D δ := matrix_eq_lem_940 γ δ
theorem core_arithmetic_mem_lem_998 (c : ComplexAnalyticNs30 D) (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (m : f ∈ D.IsNormAbsExistsPred8) : (fun y => f (arithmeticAction γ y)) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (core_arithmetic_eq_lem_15176 : v ∈ c.Ω) => c.bij.2 _ (polynomial_rings_mem_lem_578 h (c.bij.1 v core_arithmetic_eq_lem_15176).1)
  obtain ⟨A, p, e⟩ := (artinGaloisDef_1108 ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(polynomial_rings_iff_lem_422 c).2 ((((polynomial_rings_iff_lem_422 c).1 a).comp (c.artin_galois_prop_lem_1672 γ h).differentiableOn fun v core_arithmetic_eq_lem_15176 => (mm v core_arithmetic_eq_lem_15176).1).congr
    fun v core_arithmetic_eq_lem_15176 => congrArg f (mm v core_arithmetic_eq_lem_15176).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (polynomial_rings_mem_lem_578 h hy)).trans ?_⟩
  have : ‖arithmeticAction γ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

variable (cn : IsDiffAbsExistsPred)
include cn
theorem core_arithmetic_eq_lem_15772 : CoreArithmeticNs3780 (E D) := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have a : CoreArithmeticNs3780 fun y => ad D.L ℂ (D.co D.y₀ y) := fun p q => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact artin_galois_lt_of_sum_lem _ fun i => mul_mem (a := fun y => D.co D.y₀ y i) ⟨⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn,
      fun _ _ => rfl⟩, C, 0, fun y hy => by
        rw [pow_zero, mul_one]; exact (norm_le_pi_norm _ i).trans (h y hy).2.2.2.2⟩ ((CoreArithmeticNs3660 D).algebraMap_mem _)
  have := ((CoreArithmeticNs3780.const 1).add a).add ((a.mul a).smul 2⁻¹)
  simp only [← sq] at this
  exact this
theorem det_norm_ne_zero_lem (g : CoreArithmeticNs1920 D.n ℂ) : D.detDef_26 g ∈ D.IsNormAbsExistsPred8 :=
  ((((CoreArithmeticNs3780.const _).mul (core_arithmetic_eq_lem_15772 cn)).mul (CoreArithmeticNs3780.const _)).add (CoreArithmeticNs3780.const _)).det
theorem schemesCurvesDef_654 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hy : y ∈ D.X) : D.detDef_26 (IsAbsPropPred2 D γ) y ≠ 0 ∧
    (∀ g, D.detDef_26 (g * IsAbsPropPred2 D γ) y = D.detDef_26 g (arithmeticAction γ y) * D.detDef_26 (IsAbsPropPred2 D γ) y) ∧
      matrixMatrixDef_4 D (arithmeticAction γ y) * ‖D.detDef_26 (IsAbsPropPred2 D γ) y‖ ^ 2 = matrixMatrixDef_4 D y := by
  obtain ⟨a, b, c⟩ := (cn D).1 _ (core_arithmetic_mem_lem_812 h).1 y hy _ ((core_arithmetic_mem_lem_812 h).2.2 y hy)
  rw [show (IsAbsPropPred2 D γ).map star = IsAbsPropPred2 D γ from Matrix.ext fun _ _ => star_intCast _,
    nonsing_inv_mul_cancel_right _ _ (core_arithmetic_mem_lem_812 h).1.1] at c
  exact ⟨a, b, c⟩
theorem core_arithmetic_eq_lem_21562 (hy : y ∈ D.X) : D.detDef_26 1 y = 1 := by
  obtain ⟨a, b, -⟩ := (cn D).1 1 ⟨by simp, by simp⟩ y hy y ⟨hy, by simp⟩
  exact mul_left_cancel₀ a (by rw [← b, mul_one, mul_one])

theorem core_arithmetic_eq_lem_1398 (matrix_linear_le_lem_368 : IsDiffExistsPred10) (lv : F.CanonicalHeights) : IsTensorLiouvilleIffPred8 := fun D => by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have m : ∀ γ k f, IsMatrixLinearEqPred634 D.L D.y₀ γ → f ∈ D.IsNormAbsExistsPred8 → idealIdealDef D γ k f ∈ D.IsNormAbsExistsPred8 := fun γ k f h m =>
    core_arithmetic_mem_lem_1202 (core_arithmetic_mem_lem_998 c h ((CoreArithmeticNs3660 D).mul_mem m ((CoreArithmeticNs3660 D).pow_mem (det_norm_ne_zero_lem cn (IsAbsPropPred2 D γ⁻¹)) k))) fun y hy => by
      have e := (schemesCurvesDef_654 cn h hy).2.1 (IsAbsPropPred2 D γ⁻¹)
      rw [show IsAbsPropPred2 D γ⁻¹ * IsAbsPropPred2 D γ = 1 from (matrix_linear_eq_lem_8980 γ).2, core_arithmetic_eq_lem_21562 cn hy] at e
      rw [idealIdealDef, div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
  refine ⟨⟨CoreArithmeticNs3660 D, fun _ => Iff.rfl⟩, det_norm_ne_zero_lem cn, fun γ k f h => ⟨m γ k f h, fun M a => ⟨m γ k f h a.1, fun δ b y hy => ?_⟩,
    fun ⟨C, a⟩ => ⟨C, fun y hy => le_of_eq_of_le ?_ (a _ (polynomial_rings_mem_lem_578 h hy))⟩⟩⟩
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ((lv D M).1 δ).1 b
    have i := fun β hβ => ((lv D 1).1 β).2 ⟨hβ, fun _ _ => one_dvd _⟩
    have e := a.2 (γ * δ * γ⁻¹) (((lv D M).1 _).2 ⟨(((lv D 1).1 _).1 (mul_mem (mul_mem (i γ h) (i δ mvpoly_poly_eq_lem_1986)) (inv_mem (i γ h)))).1,
      fun p q => by
        rw [show (γ * δ * γ⁻¹).1 - 1 = γ.1 * (δ.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl]
        simp only [Matrix.mul_apply]
        exact Finset.dvd_sum fun r _ => (Finset.dvd_sum fun s _ => (polynomial_rings_eq_lem_4406 s r).mul_left _).mul_right _⟩) _ (polynomial_rings_mem_lem_578 h hy)
    have e1 := (schemesCurvesDef_654 cn h hy).2.1 (IsAbsPropPred2 D (γ * δ * γ⁻¹))
    rw [← matrix_eq_lem_372, inv_mul_cancel_right, matrix_eq_lem_372, (schemesCurvesDef_654 cn mvpoly_poly_eq_lem_1986 hy).2.1] at e1
    rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel_right, core_arithmetic_eq_lem_24950, ← IsAbsPropPred2] at e
    rw [idealIdealDef, idealIdealDef, e, ← IsAbsPropPred2, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (schemesCurvesDef_654 cn h (polynomial_rings_mem_lem_578 mvpoly_poly_eq_lem_1986 hy)).1)
      (pow_ne_zero _ (schemesCurvesDef_654 cn h hy).1), mul_right_comm, ← mul_pow, ← e1, mul_pow]
    ring
  · have := norm_ne_zero_iff.2 (schemesCurvesDef_654 cn h hy).1
    rw [idealIdealDef, norm_div, norm_pow, ← (schemesCurvesDef_654 cn h hy).2.2]
    field_simp
    ring

end PureShimura.CombinatoricsGraphNs1064.P
