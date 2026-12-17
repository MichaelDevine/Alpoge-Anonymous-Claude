import Proofs.MvPolynomial.MvpolyMatrixDet30
set_option autoImplicit false

noncomputable section
open Filter Topology Complex Matrix
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701
namespace AuxNs5441
variable {n N : ℕ} {y v : E n}

theorem aux_sym_1324 {f g : E n → E N} {f' g' : E N} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => aux_sym_6129 (f z) (g z)) (aux_sym_6129 f' (g y) + aux_sym_6129 (f y) g') y v := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.1 hf i).star.fun_mul (hasDerivAt_pi.1 hg i)
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at this
  exact this

theorem of_complex_lem_953 {f g : E n → ℂ} {f' g' : ℂ} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => f z * g z) (f' * g y + f y * g') y v := by
  have := HasDerivAt.fun_mul hf hg
  simp only [zero_smul, add_zero] at this
  exact this

theorem complex_deriv_of_analytic_lem_9 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) (v : E n) :
    HasLineDerivAt ℝ f (fderiv ℂ f y v) y v := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt v

theorem aux_decl_840 {c : E n → E n →L[ℂ] E N} {c' : E n →L[ℂ] E N} {w : E n → E n} {w' : E n} (hc : HasLineDerivAt ℝ c c' y v)
    (hw : HasLineDerivAt ℝ w w' y v) : HasLineDerivAt ℝ (fun z => c z (w z)) (c' (w y) + c y w') y v := by
  have := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E N) ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).clm_apply hw
  simp only [Function.comp, zero_smul, add_zero] at this
  exact this

theorem eq_of_complex_lem_464 (c : ℂ) (a b : E N) : aux_sym_6129 (c • a) b = star c * aux_sym_6129 a b := by rw [aux_sym_6129, aux_sym_6129, star_smul, smul_dotProduct, smul_eq_mul]
theorem eq_of_complex_lem_208 (c : ℂ) (a b : E N) : aux_sym_6129 a (c • b) = c * aux_sym_6129 a b := by rw [aux_sym_6129, aux_sym_6129, dotProduct_smul, smul_eq_mul]
theorem aux_eq_lem_6757 (a b b' : E N) : aux_sym_6129 a (b + b') = aux_sym_6129 a b + aux_sym_6129 a b' := dotProduct_add _ _ _
theorem aux_lem_16798 (a b b' : E N) : aux_sym_6129 a (b - b') = aux_sym_6129 a b - aux_sym_6129 a b' := dotProduct_sub _ _ _
theorem aux_lem_33221 {p : E n → E N} (h : auxDef_8270 p y) : aux_sym_6129 (p y) (p y) ≠ 0 := fun z =>
  one_ne_zero (h.2 1 0 (by rw [one_smul, map_zero, add_zero]; open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 z)).1
theorem clear {x a b : E N} (h : aux_sym_6129 x x ≠ 0) : complexDef_530 x a b = (aux_sym_6129 b a * aux_sym_6129 x x - aux_sym_6129 x a * aux_sym_6129 b x) / aux_sym_6129 x x ^ 2 := by
  rw [complexDef_530]; field_simp
end AuxNs5441
open AuxNs5441

theorem aux_lem_24220 : complexAnalyticDerivDef_6 → complexAnalyticDerivDef_16 := by
  intro fs n N p Y y u u' hp hY
  obtain ⟨ev, -, -, -, -, aux_sym_10448, -⟩ := fs n N p Y y hp
  have z0 : ∀ z, auxDef_8270 p z → ∀ a, aux_sym_6129 (fderiv ℂ p z a) (Y z - fderiv ℂ p z (aux_decl_538 p Y z)) * aux_sym_6129 (p z) (p z) -
      aux_sym_6129 (p z) (Y z - fderiv ℂ p z (aux_decl_538 p Y z)) * aux_sym_6129 (fderiv ℂ p z a) (p z) = 0 := fun z hz a => by
    have := ((fs n N p Y z hz).2.2.2.2.1 _).1 rfl a
    rw [clear (aux_lem_33221 hz)] at this
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (aux_lem_33221 hz))
  have hw := ((aux_sym_10448 (hY.contDiffAt.restrict_scalars ℝ)).differentiableAt (by simp)).hasFDerivAt
  have hq : AnalyticAt ℂ (fun z => fderiv ℂ p z u') y :=
    ((ContinuousLinearMap.apply ℂ (E N) u').analyticAt _).comp hp.1.fderiv
  have hV := fun v => HasDerivAt.fun_sub (complex_deriv_of_analytic_lem_9 hY v) (aux_decl_840 (complex_deriv_of_analytic_lem_9 hp.1.fderiv v) (hw.hasLineDerivAt v))
  have key := fun v => HasDerivAt.unique
    (HasDerivAt.fun_sub (of_complex_lem_953 (aux_sym_1324 (g := fun z => Y z - fderiv ℂ p z (aux_decl_538 p Y z)) (complex_deriv_of_analytic_lem_9 hq v) (hV v)) (aux_sym_1324 (complex_deriv_of_analytic_lem_9 hp.1 v) (complex_deriv_of_analytic_lem_9 hp.1 v)))
      (of_complex_lem_953 (aux_sym_1324 (g := fun z => Y z - fderiv ℂ p z (aux_decl_538 p Y z)) (complex_deriv_of_analytic_lem_9 hp.1 v) (hV v)) (aux_sym_1324 (complex_deriv_of_analytic_lem_9 hq v) (complex_deriv_of_analytic_lem_9 hp.1 v))))
    (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) y).congr_of_eventuallyEq (ev.mono fun z hz => z0 z hz u')).hasLineDerivAt v)
  have aux_sym_5336 := key u
  have aux_sym_5555 := key (I • u)
  have a1 := z0 y hp u
  have a2 := z0 y hp u'
  have aux_sym_5420 : aux_sym_19 (fderiv ℝ (aux_decl_538 p Y) y) u = (1 / 2 : ℂ) • (fderiv ℝ (aux_decl_538 p Y) y u + I • fderiv ℝ (aux_decl_538 p Y) y (I • u)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.coe_smul]
    rfl
  rw [clear (aux_lem_33221 hp), clear (aux_lem_33221 hp), aux_sym_5420]
  congr 1
  generalize Y y - fderiv ℂ p y (aux_decl_538 p Y y) = V at *
  simp only [map_smul, map_add, _root_.smul_apply, _root_.zero_apply, eq_of_complex_lem_464, eq_of_complex_lem_208, aux_eq_lem_6757, aux_lem_16798,
    star_def, conj_I] at aux_sym_5336 aux_sym_5555 ⊢
  refine mul_left_cancel₀ (aux_lem_33221 hp) ?_
  have aux_sym_4725 := I_mul_I
  grind

end aux_sym_7646.aux_sym_8701
