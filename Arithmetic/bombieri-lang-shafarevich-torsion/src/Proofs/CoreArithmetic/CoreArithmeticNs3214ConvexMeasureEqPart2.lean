import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
set_option autoImplicit false

noncomputable section
open Filter Topology Complex Matrix
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs3178
variable {n N : ℕ} {y v : E n}

theorem convex_measure_eq_lem_828 {f g : E n → E N} {f' g' : E N} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => tensorLiouvilleDef_126 (f z) (g z)) (tensorLiouvilleDef_126 f' (g y) + tensorLiouvilleDef_126 (f y) g') y v := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.1 hf i).star.fun_mul (hasDerivAt_pi.1 hg i)
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at this
  exact this

theorem core_arithmetic_eq_lem_25430 {f g : E n → ℂ} {f' g' : ℂ} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => f z * g z) (f' * g y + f y * g') y v := by
  have := HasDerivAt.fun_mul hf hg
  simp only [zero_smul, add_zero] at this
  exact this

theorem deriv_prop_lem_50 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) (v : E n) :
    HasLineDerivAt ℝ f (fderiv ℂ f y v) y v := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt v

theorem core_arithmetic_eq_lem_18178 {c : E n → E n →L[ℂ] E N} {c' : E n →L[ℂ] E N} {w : E n → E n} {w' : E n} (hc : HasLineDerivAt ℝ c c' y v)
    (hw : HasLineDerivAt ℝ w w' y v) : HasLineDerivAt ℝ (fun z => c z (w z)) (c' (w y) + c y w') y v := by
  have := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E N) ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).clm_apply hw
  simp only [Function.comp, zero_smul, add_zero] at this
  exact this

theorem core_arithmetic_eq_lem_11078 (c : ℂ) (a b : E N) : tensorLiouvilleDef_126 (c • a) b = star c * tensorLiouvilleDef_126 a b := by rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, star_smul, smul_dotProduct, smul_eq_mul]
theorem core_arithmetic_eq_lem_4960 (c : ℂ) (a b : E N) : tensorLiouvilleDef_126 a (c • b) = c * tensorLiouvilleDef_126 a b := by rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, dotProduct_smul, smul_eq_mul]
theorem core_arithmetic_eq_lem_10506 (a b b' : E N) : tensorLiouvilleDef_126 a (b + b') = tensorLiouvilleDef_126 a b + tensorLiouvilleDef_126 a b' := dotProduct_add _ _ _
theorem core_arithmetic_ne_zero_lem_404 (a b b' : E N) : tensorLiouvilleDef_126 a (b - b') = tensorLiouvilleDef_126 a b - tensorLiouvilleDef_126 a b' := dotProduct_sub _ _ _
theorem core_arithmetic_ne_zero_lem_804 {p : E n → E N} (h : IsDerivEqZeroPred8 p y) : tensorLiouvilleDef_126 (p y) (p y) ≠ 0 := fun z =>
  one_ne_zero (h.2 1 0 (by rw [one_smul, map_zero, add_zero]; open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 z)).1
theorem clear {x a b : E N} (h : tensorLiouvilleDef_126 x x ≠ 0) : tensorLiouvilleDef_162 x a b = (tensorLiouvilleDef_126 b a * tensorLiouvilleDef_126 x x - tensorLiouvilleDef_126 x a * tensorLiouvilleDef_126 b x) / tensorLiouvilleDef_126 x x ^ 2 := by
  rw [tensorLiouvilleDef_162]; field_simp
end CoreArithmeticNs3178
open CoreArithmeticNs3178

theorem core_arithmetic_eq_lem_18660 : IsDerivSumIffPred2 → IsDerivEqPred16 := by
  intro fs n N p Y y u u' hp hY
  obtain ⟨ev, -, -, -, -, matrix_linear_le_lem_2338, -⟩ := fs n N p Y y hp
  have z0 : ∀ z, IsDerivEqZeroPred8 p z → ∀ a, tensorLiouvilleDef_126 (fderiv ℂ p z a) (Y z - fderiv ℂ p z (tensorLiouvilleDef_46 p Y z)) * tensorLiouvilleDef_126 (p z) (p z) -
      tensorLiouvilleDef_126 (p z) (Y z - fderiv ℂ p z (tensorLiouvilleDef_46 p Y z)) * tensorLiouvilleDef_126 (fderiv ℂ p z a) (p z) = 0 := fun z hz a => by
    have := ((fs n N p Y z hz).2.2.2.2.1 _).1 rfl a
    rw [clear (core_arithmetic_ne_zero_lem_804 hz)] at this
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (core_arithmetic_ne_zero_lem_804 hz))
  have hw := ((matrix_linear_le_lem_2338 (hY.contDiffAt.restrict_scalars ℝ)).differentiableAt (by simp)).hasFDerivAt
  have hq : AnalyticAt ℂ (fun z => fderiv ℂ p z u') y :=
    ((ContinuousLinearMap.apply ℂ (E N) u').analyticAt _).comp hp.1.fderiv
  have hV := fun v => HasDerivAt.fun_sub (deriv_prop_lem_50 hY v) (core_arithmetic_eq_lem_18178 (deriv_prop_lem_50 hp.1.fderiv v) (hw.hasLineDerivAt v))
  have key := fun v => HasDerivAt.unique
    (HasDerivAt.fun_sub (core_arithmetic_eq_lem_25430 (convex_measure_eq_lem_828 (g := fun z => Y z - fderiv ℂ p z (tensorLiouvilleDef_46 p Y z)) (deriv_prop_lem_50 hq v) (hV v)) (convex_measure_eq_lem_828 (deriv_prop_lem_50 hp.1 v) (deriv_prop_lem_50 hp.1 v)))
      (core_arithmetic_eq_lem_25430 (convex_measure_eq_lem_828 (g := fun z => Y z - fderiv ℂ p z (tensorLiouvilleDef_46 p Y z)) (deriv_prop_lem_50 hp.1 v) (hV v)) (convex_measure_eq_lem_828 (deriv_prop_lem_50 hq v) (deriv_prop_lem_50 hp.1 v))))
    (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) y).congr_of_eventuallyEq (ev.mono fun z hz => z0 z hz u')).hasLineDerivAt v)
  have linear_recurrence_eq_lem_486 := key u
  have linear_recurrence_eq_lem_500 := key (I • u)
  have a1 := z0 y hp u
  have a2 := z0 y hp u'
  have matrix_linear_eq_lem_6810 : norm_sum_le_lem (fderiv ℝ (tensorLiouvilleDef_46 p Y) y) u = (1 / 2 : ℂ) • (fderiv ℝ (tensorLiouvilleDef_46 p Y) y u + I • fderiv ℝ (tensorLiouvilleDef_46 p Y) y (I • u)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.coe_smul]
    rfl
  rw [clear (core_arithmetic_ne_zero_lem_804 hp), clear (core_arithmetic_ne_zero_lem_804 hp), matrix_linear_eq_lem_6810]
  congr 1
  generalize Y y - fderiv ℂ p y (tensorLiouvilleDef_46 p Y y) = V at *
  simp only [map_smul, map_add, _root_.smul_apply, _root_.zero_apply, core_arithmetic_eq_lem_11078, core_arithmetic_eq_lem_4960, core_arithmetic_eq_lem_10506, core_arithmetic_ne_zero_lem_404,
    star_def, conj_I] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⊢
  refine mul_left_cancel₀ (core_arithmetic_ne_zero_lem_804 hp) ?_
  have core_arithmetic_le_lem_2850 := I_mul_I
  grind

end ProjectiveVarieties.CoreArithmeticNs3214
