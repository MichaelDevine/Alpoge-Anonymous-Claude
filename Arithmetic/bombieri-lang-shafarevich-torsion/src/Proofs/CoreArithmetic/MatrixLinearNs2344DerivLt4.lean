import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs2598CompactAbsLe
import Proofs.CoreArithmetic.KSqrt2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K.MatrixLinearNs2344

open Metric Set Module CoreArithmeticNs1292 CombinatoricsGraphNs926 MatrixLinearNs2240 CoreArithmeticNs2598

theorem has_deriv_lt_lem_4 (t : ℝ) : sqrtDef_2 t ^ 2 < 1 ∧ t = sqrtDef_2 t * (1 - sqrtDef_2 t * sqrtDef_2 t)⁻¹ ∧
    HasDerivAt sqrtDef_2 ((1 - sqrtDef_2 t * sqrtDef_2 t) * (1 - sqrtDef_2 t * sqrtDef_2 t) * (1 + sqrtDef_2 t * sqrtDef_2 t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have diff_deriv_eq_lem_12 := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold sqrtDef_2
  refine ⟨?_, ?_, diff_deriv_eq_lem_12.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem has_deriv_lt_lem (u : ℝ) : 0 < sqrtDef_16 u ∧ u = sqrtDef_16 u + (-1) * (sqrtDef_16 u)⁻¹ ∧
    HasDerivAt sqrtDef_16 (sqrtDef_16 u * sqrtDef_16 u * (1 + sqrtDef_16 u * sqrtDef_16 u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have diff_deriv_eq_lem_12 := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold sqrtDef_16
  refine ⟨?_, ?_, diff_deriv_eq_lem_12.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem core_arithmetic_eq_lem_1948 (t u : ℝ) : (coreArithmeticDef_1264 t u).re = sqrtDef_2 t := by simp [coreArithmeticDef_1264]
theorem abs_lt_lem_518 (t u : ℝ) : (coreArithmeticDef_1264 t u).im = 3 / 4 + sqrtDef_16 u := by simp [coreArithmeticDef_1264]

theorem abs_lt_lem_52 (t u : ℝ) : |(coreArithmeticDef_1264 t u).re| < 1 ∧ 3 / 4 < (coreArithmeticDef_1264 t u).im := by
  rw [core_arithmetic_eq_lem_1948, abs_lt_lem_518]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (has_deriv_lt_lem_4 t).1, by linarith [(has_deriv_lt_lem u).1]⟩

theorem core_arithmetic_eq_lem_14024 (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => coreArithmeticDef_1264 p.1 p.2) := by
  have h1 : ContDiff ℝ k sqrtDef_2 := by
    unfold sqrtDef_2
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k sqrtDef_16 := by
    unfold sqrtDef_16
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold coreArithmeticDef_1264
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

theorem abs_lt_lem_448 : range (fun p : ℝ × ℝ => coreArithmeticDef_1264 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im} := by
  ext z
  refine ⟨by rintro ⟨p, rfl⟩; exact abs_lt_lem_52 _ _, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  have hy : 0 < z.im - 3 / 4 := by linarith
  refine ⟨(z.re / (1 - z.re ^ 2), (z.im - 3 / 4) - 1 / (z.im - 3 / 4)), Complex.ext ?_ ?_⟩
  · show (coreArithmeticDef_1264 _ _).re = _
    rw [core_arithmetic_eq_lem_1948, sqrtDef_2, show 1 + 4 * (z.re / (1 - z.re ^ 2)) ^ 2 = ((1 + z.re ^ 2) / (1 - z.re ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity),
      show 1 + (1 + z.re ^ 2) / (1 - z.re ^ 2) = 2 / (1 - z.re ^ 2) by field_simp; ring]
    field_simp
  · show (coreArithmeticDef_1264 _ _).im = _
    rw [abs_lt_lem_518, sqrtDef_16]
    generalize hY : z.im - 3 / 4 = Y at hy
    rw [show (Y - 1 / Y) ^ 2 + 4 = (Y + 1 / Y) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
    linarith

noncomputable def coreArithmeticDef_1042 : List (ℂ → ℂ) := [id, coreArithmeticDef_660, coreArithmeticDef_482, coreArithmeticDef_1016, fun z => (discrDef_14 z)⁻¹]
noncomputable def log_height_finrank_eq_lem (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def artinGaloisDef_18 (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def MatrixLinearNs1452 : List (ℂ → ℝ) :=
  log_height_finrank_eq_lem :: artinGaloisDef_18 :: (coreArithmeticDef_1042.map (fun f z => (f z).re) ++ coreArithmeticDef_1042.map (fun f z => (f z).im))

theorem core_arithmetic_iff_lem_54 {h : ℂ → ℝ} : h ∈ MatrixLinearNs1452 ↔ h = log_height_finrank_eq_lem ∨ h = artinGaloisDef_18 ∨ (∃ f ∈ coreArithmeticDef_1042, (fun z => (f z).re) = h) ∨
    ∃ f ∈ coreArithmeticDef_1042, (fun z => (f z).im) = h := by
  simp only [MatrixLinearNs1452, List.mem_cons, List.mem_append, List.mem_map]

theorem core_arithmetic_iff_lem_440 {f : ℂ → ℂ} : f ∈ coreArithmeticDef_1042 ↔ f = id ∨ f = coreArithmeticDef_660 ∨ f = coreArithmeticDef_482 ∨ f = coreArithmeticDef_1016 ∨ f = fun z => (discrDef_14 z)⁻¹ := by
  simp only [coreArithmeticDef_1042, List.mem_cons, List.not_mem_nil, or_false]

theorem complex_analytic_eq_lem_792 : IsOpen PolynomialRingsNs360.MatrixLinearNs4 := isOpen_lt continuous_const Complex.continuous_im

theorem has_deriv_eq_lem_26 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) {z : ℂ} (hz : z ∈ PolynomialRingsNs360.MatrixLinearNs4) :
    HasDerivAt (fun z => (discrDef_14 z)⁻¹) (-coreArithmeticDef_1614 * (coreArithmeticDef_660 z * (discrDef_14 z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := ideal_zmod_eventually_lem.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (complex_analytic_eq_lem_792.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, core_arithmetic_le_lem_14]; push_cast; field_simp
  · show (discrDef_14 w)⁻¹ = (coreArithmeticDef_2286 w ^ 6)⁻¹
    rw [(ideal_zmod_eventually_lem.1 w hw).2.1]

theorem diff_on_diff_eq_lem_16 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) {f : ℂ → ℂ} (hf : f ∈ coreArithmeticDef_1042) (k : ℕ) : ContDiffOn ℝ k f PolynomialRingsNs360.MatrixLinearNs4 := by
  have : DifferentiableOn ℂ f PolynomialRingsNs360.MatrixLinearNs4 := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := ideal_zmod_eventually_lem.1 z hz
    rcases core_arithmetic_iff_lem_440.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (has_deriv_eq_lem_26 ideal_zmod_eventually_lem hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn complex_analytic_eq_lem_792).restrict_scalars ℝ

theorem core_arithmetic_eq_lem_7078 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) {h : ℂ → ℝ} (hh : h ∈ MatrixLinearNs1452) (k : ℕ) : ContDiffOn ℝ k h PolynomialRingsNs360.MatrixLinearNs4 := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases core_arithmetic_iff_lem_54.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (diff_on_diff_eq_lem_16 ideal_zmod_eventually_lem hf k)
  · exact c2.comp_contDiffOn (diff_on_diff_eq_lem_16 ideal_zmod_eventually_lem hf k)

def MatrixLinearNs96 : CoreArithmeticNs812 ℂ := ⟨PolynomialRingsNs360.MatrixLinearNs4, {h | h ∈ MatrixLinearNs1452}⟩

theorem core_arithmetic_eq_lem_1792 {f : ℂ → ℂ} (hf : f ∈ coreArithmeticDef_1042) : IsCoreArithmeticEqPred2632 MatrixLinearNs96 1 f :=
  (matrix_linear_iff_lem_216 _ _).2 ⟨.gen (core_arithmetic_iff_lem_54.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))),
    .gen (core_arithmetic_iff_lem_54.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))))⟩

theorem matrix_det_eq_zero_lem_2 {d e : ℕ} {f g : ℂ → ℂ} (hf : IsCoreArithmeticEqPred2632 MatrixLinearNs96 d f) (hg : IsCoreArithmeticEqPred2632 MatrixLinearNs96 e g) :
    IsCoreArithmeticEqPred2632 MatrixLinearNs96 (d + e) (fun z => f z * g z) := (matrix_linear_eq_lem_2720 ℂ MatrixLinearNs96).2.2.2.2.2.2 d e f g hf hg

theorem core_arithmetic_prop_lem_2006 {f g h : ℂ → ℂ} (hf : IsCoreArithmeticEqPred2632 MatrixLinearNs96 2 f) (hg : IsCoreArithmeticEqPred2632 MatrixLinearNs96 2 g) (a b : ℂ)
    (e : ∀ z ∈ PolynomialRingsNs360.MatrixLinearNs4, h z = a * f z + b * g z) : IsCoreArithmeticEqPred2632 MatrixLinearNs96 3 h := fun l =>
  .congr (fun z hz => by rw [e z hz, map_add]) (.mono (by omega)
    (.add (matrix_det_eq_zero_lem_2 (d := 0) (f := fun _ => a) (fun _ => .const _) hf l)
      (matrix_det_eq_zero_lem_2 (d := 0) (f := fun _ => b) (fun _ => .const _) hg l)))

theorem has_deriv_deriv_eq_lem_22 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) {f : ℂ → ℂ} (hf : f ∈ coreArithmeticDef_1042) (e : ℂ) : IsCoreArithmeticEqPred2632 MatrixLinearNs96 3 (fun z => fderiv ℝ f z e) := by
  have fd : ∀ {f : ℂ → ℂ} {w z : ℂ}, HasDerivAt f w z → fderiv ℝ f z e = e * w := fun h => by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have P := core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inr (Or.inl rfl)))
  have Q := core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inr (Or.inr (Or.inl rfl))))
  have R := core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have I := core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rcases core_arithmetic_iff_lem_440.1 hf with rfl | rfl | rfl | rfl | rfl
  · exact fun l => .congr (fun z _ => congrArg l (DFunLike.congr_fun fderiv_id e)) (.mono (Nat.zero_le _) (.const (l e)))
  · exact core_arithmetic_prop_lem_2006 (matrix_det_eq_zero_lem_2 P P) (core_arithmetic_prop_lem_1040 Q (by omega)) (e * coreArithmeticDef_1614 / 12) (-(e * coreArithmeticDef_1614 / 12)) fun z hz => by
      rw [fd (ideal_zmod_eventually_lem.1 z hz).2.2.2.2.2.2.2.2.1]; ring
  · exact core_arithmetic_prop_lem_2006 (matrix_det_eq_zero_lem_2 P Q) (core_arithmetic_prop_lem_1040 R (by omega)) (e * coreArithmeticDef_1614 / 3) (-(e * coreArithmeticDef_1614 / 3)) fun z hz => by
      rw [fd (ideal_zmod_eventually_lem.1 z hz).2.2.2.2.2.2.2.2.2.1]; ring
  · exact core_arithmetic_prop_lem_2006 (matrix_det_eq_zero_lem_2 P R) (matrix_det_eq_zero_lem_2 Q Q) (e * coreArithmeticDef_1614 / 2) (-(e * coreArithmeticDef_1614 / 2)) fun z hz => by
      rw [fd (ideal_zmod_eventually_lem.1 z hz).2.2.2.2.2.2.2.2.2.2]; ring
  · exact core_arithmetic_prop_lem_2006 (matrix_det_eq_zero_lem_2 P I) (matrix_det_eq_zero_lem_2 P I) (-(e * coreArithmeticDef_1614)) 0 fun z hz => by rw [fd (has_deriv_eq_lem_26 ideal_zmod_eventually_lem hz)]; ring

theorem pre : MatrixLinearNs2040 MatrixLinearNs96 1 (fun z => z.re) := ((matrix_linear_iff_lem_216 _ _).1 (core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inl rfl)))).1
theorem core_arithmetic_eq_lem_16666 : MatrixLinearNs2040 MatrixLinearNs96 1 (fun z => z.im - 3 / 4) := .congr (fun z _ => sub_eq_add_neg _ _)
  (.add ((matrix_linear_iff_lem_216 _ _).1 (core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inl rfl)))).2 (.mono (by omega) (.const (-(3 / 4)))))
theorem core_arithmetic_eq_lem_24310 : MatrixLinearNs2040 MatrixLinearNs96 1 log_height_finrank_eq_lem := .gen (core_arithmetic_iff_lem_54.2 (Or.inl rfl))
theorem deriv_mem_lem_36 : MatrixLinearNs2040 MatrixLinearNs96 1 artinGaloisDef_18 := .gen (core_arithmetic_iff_lem_54.2 (Or.inr (Or.inl rfl)))

theorem deriv_eq_lem_700 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) {h : ℂ → ℝ} (hh : h ∈ MatrixLinearNs1452) (e : ℂ) : MatrixLinearNs2040 MatrixLinearNs96 3 (fun z => fderiv ℝ h z e) := by
  have key : ∀ (a : ℂ → ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ), HasFDerivAt a l z →
      fderiv ℝ (fun z => (1 + a z * a z)⁻¹) z e =
        (-2 * l e) * (a z * (1 + a z * a z)⁻¹ * (1 + a z * a z)⁻¹) := by
    intro a l z ha
    have coeff_ne_zero_of_val_lem : 1 + a z * a z ≠ 0 := by have := mul_self_nonneg (a z); positivity
    have := ((hasDerivAt_inv coeff_ne_zero_of_val_lem).comp_hasFDerivAt z ((ha.fun_mul ha).const_add 1)).fderiv
    show fderiv ℝ ((fun y => y⁻¹) ∘ fun z => 1 + a z * a z) z e = _
    rw [this]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hl : ∀ f ∈ coreArithmeticDef_1042, ∀ l : ℂ →L[ℝ] ℝ, MatrixLinearNs2040 MatrixLinearNs96 3 fun z => fderiv ℝ (fun z => l (f z)) z e :=
    fun f hf l => .congr (fun z hz => DFunLike.congr_fun (l.hasFDerivAt.comp z
      (((diff_on_diff_eq_lem_16 ideal_zmod_eventually_lem hf 1).differentiableOn (by simp)).differentiableAt
        (complex_analytic_eq_lem_792.mem_nhds hz)).hasFDerivAt).fderiv _) (has_deriv_deriv_eq_lem_22 ideal_zmod_eventually_lem hf e l)
  rcases core_arithmetic_iff_lem_54.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact .congr (fun z _ => key _ _ z Complex.reCLM.hasFDerivAt) (matrix_linear_eq_lem_13268 (.mul (.mul pre core_arithmetic_eq_lem_24310) core_arithmetic_eq_lem_24310) _)
  · exact .congr (fun z _ => key _ _ z (Complex.imCLM.hasFDerivAt.sub_const (3 / 4)))
      (matrix_linear_eq_lem_13268 (.mul (.mul core_arithmetic_eq_lem_16666 deriv_mem_lem_36) deriv_mem_lem_36) _)
  · exact hl f hf Complex.reCLM
  · exact hl f hf Complex.imCLM

theorem core_arithmetic_eq_lem_18604 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) : IsCoreArithmeticEqPred2632 MatrixLinearNs96 4 PolynomialRingsNs360.artinGaloisDef_834 := by
  have Q := core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inr (Or.inr (Or.inl rfl))))
  have I := core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine fun l => .congr (fun z hz => congrArg l ?_) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 Q Q) Q) I l)
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128, -⟩ := ideal_zmod_eventually_lem.1 z hz
  rw [polynomial_rings_le_lem_1128, ← a2, coreArithmeticDef_14]; field_simp

end MatrixLinearNs610.K.MatrixLinearNs2344
