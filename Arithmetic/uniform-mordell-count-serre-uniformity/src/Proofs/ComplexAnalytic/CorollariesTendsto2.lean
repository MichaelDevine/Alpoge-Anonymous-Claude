module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic794
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart10

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

private theorem tendsto_prop_lem_2 {g : ℝ → ℂ} (hg : Tendsto (fun y ↦ (g y).im) atTop atTop) :
    Tendsto (fun y ↦ polynomialRingsDef_838 (g y) * cexp (2 * Real.pi * I * g y)) atTop (𝓝 1) :=
  tendsto_prop_lem_44.comp (tendsto_comap_iff.mpr hg)

private theorem tendsto_prop_lem_48 {p : ℕ} (hp0 : 0 < p) (m : ℕ) :
    Tendsto (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) atTop atTop := by
  have e : (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) = fun y : ℝ ↦ y / (p : ℝ) := by
    funext y
    simp [Complex.div_natCast_im]
  rw [e]
  exact tendsto_id.atTop_div_const (Nat.cast_pos.mpr hp0)

private theorem complex_analytic_ne_lem_8 {p : ℕ} (hp0 : 0 < p) {k l : ℕ} (hk : k < p) (hl : l < p)
    (artin_galois_exists_lem_838 : k ≠ l) :
    ∀ᶠ y : ℝ in atTop,
      polynomialRingsDef_838 ((y * I + k) / p) ≠ polynomialRingsDef_838 ((y * I + l) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set ω := cexp (2 * Real.pi * I * (((k : ℂ) - l) / p)) with hω
  have h_eq_hyp_6882 : ω ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_comm (n : ℂ)] at hn
    have h2 := mul_left_cancel₀ hpi hn
    rw [div_eq_iff hp'] at h2
    have h3 : (k : ℤ) - l = n * p := by exact_mod_cast h2
    have hk' : (k : ℤ) < p := by exact_mod_cast hk
    have hl' : (l : ℤ) < p := by exact_mod_cast hl
    have core_arithmetic_exists_lem_758 : (0 : ℤ) ≤ k := by positivity
    have h_ne_zero_hyp_608 : (0 : ℤ) ≤ l := by positivity
    rcases lt_trichotomy n 0 with core_arithmetic_le_lem_1142 | core_arithmetic_le_lem_1142 | core_arithmetic_le_lem_1142
    · nlinarith
    · subst core_arithmetic_le_lem_1142
      simp only [zero_mul, sub_eq_zero] at h3
      exact artin_galois_exists_lem_838 (by exact_mod_cast h3)
    · nlinarith
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * ((y * I + k) / p)) =
      cexp (2 * Real.pi * I * ((y * I + l) / p)) * ω := by
    intro y
    rw [hω, ← Complex.exp_add]
    congr 1
    ring
  have hF := (tendsto_prop_lem_2 (tendsto_prop_lem_48 hp0 k)).sub
    ((tendsto_prop_lem_2 (tendsto_prop_lem_48 hp0 l)).mul_const ω)
  rw [one_mul] at hF
  have h_ne_zero_hyp_1156 : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm h_eq_hyp_6882)
  filter_upwards [hF.eventually (eventually_ne_nhds h_ne_zero_hyp_1156)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem complex_analytic_ne_lem_10 {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, polynomialRingsDef_838 (p * (y * I)) ≠ polynomialRingsDef_838 ((y * I + k) / p) := by
  have hp0 : 0 < p := by omega
  have h_eq_hyp_7056 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinf : Tendsto (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) = fun y ↦ (p : ℝ) * y := by
      funext y
      simp
    rw [e]
    exact tendsto_id.const_mul_atTop (Nat.cast_pos.mpr hp0)
  set c : ℝ := 2 * Real.pi / p - 2 * Real.pi * p with hc
  have h_lt_hyp_934 : c < 0 := by
    have h1 : 2 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 : 4 * Real.pi ≤ 2 * Real.pi * p := by nlinarith [Real.pi_pos]
    rw [hc]
    nlinarith [Real.pi_pos]
  set R : ℝ → ℂ := fun y ↦
    cexp (2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p)) with h_eq_hyp_7114
  have hR : Tendsto R atTop (𝓝 0) := by
    have e : ∀ y : ℝ, 2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p) =
        ((y * c : ℝ) : ℂ) + (-(2 * Real.pi * I * k / p)) := by
      intro y
      rw [hc]
      push_cast
      linear_combination (2 * Real.pi * p * y - 2 * Real.pi * y / p) * I_sq
    have e2 : R = fun y : ℝ ↦ ((Real.exp (y * c) : ℝ) : ℂ) * cexp (-(2 * Real.pi * I * k / p)) := by
      funext y
      simp only [h_eq_hyp_7114, e, Complex.exp_add, Complex.ofReal_exp]
    rw [e2]
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (y * c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg h_lt_hyp_934)
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const
      (cexp (-(2 * Real.pi * I * k / p)))
    simpa using h2
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * (p * (y * I))) =
      cexp (2 * Real.pi * I * ((y * I + k) / p)) * R y := by
    intro y
    simp only [h_eq_hyp_7114]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hF := (tendsto_prop_lem_2 hinf).sub
    ((tendsto_prop_lem_2 (tendsto_prop_lem_48 hp0 k)).mul hR)
  have h_step_hyp_48100 : (1 : ℂ) - 1 * 0 ≠ 0 := by norm_num
  filter_upwards [hF.eventually (eventually_ne_nhds h_step_hyp_48100)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem tendsto_norm_prop_lem :
    Tendsto (fun y : ℝ ↦ ‖polynomialRingsDef_838 (y * I)‖) atTop atTop := by
  have core_arithmetic_eq_of_has_deriv_lem : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((y : ℂ) * I).im) = id := by
      funext y
      simp
    rw [e]
    exact tendsto_id
  have hT := (tendsto_prop_lem_2 core_arithmetic_eq_of_has_deriv_lem).norm
  rw [norm_one] at hT
  have e : ∀ y : ℝ, ‖polynomialRingsDef_838 (y * I)‖ =
      ‖polynomialRingsDef_838 (y * I) * cexp (2 * Real.pi * I * (y * I))‖ *
        Real.exp (2 * Real.pi * y) := by
    intro y
    rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    have : (2 * Real.pi * I * (y * I)).re + 2 * Real.pi * y = 0 := by
      simp
    rw [this, Real.exp_zero, mul_one]
  simp_rw [e]
  exact hT.pos_mul_atTop one_pos
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity)))

open MvPolynomial in
private theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_2 {p : ℕ} {A : MvPolynomial (Fin 2) ℂ}
    (hA : A.degreeOf 1 ≤ p) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ x ∈ S, ∃ f : Fin (p + 1) → ℂ, Function.Injective f ∧ ∀ i, eval ![x, f i] A = 0) :
    A = 0 := by
  set A' := rename (Equiv.swap (0 : Fin 2) 1) A with hA'
  set B := finSuccEquiv ℂ 1 A' with hB
  have IsPolyCoeffNatDegLePred6 : B.natDegree ≤ p := by
    have matrix_linear_le_lem_662 := degreeOf_rename_of_injective (p := A) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1
    rw [Equiv.swap_apply_right] at matrix_linear_le_lem_662
    rw [hB, natDegree_finSuccEquiv, hA', matrix_linear_le_lem_662]
    exact hA
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x y : ℂ, Polynomial.eval y (Polynomial.map (eval ![x]) B) = eval ![x, y] A := by
    intro x y
    rw [hB, ← eval_eq_eval_mv_eval', hA', eval_rename]
    have core_arithmetic_eq_lem_15176 : (Fin.cons y ![x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) : Fin 2 → ℂ) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [core_arithmetic_eq_lem_15176]
  have hcoeff : ∀ m, B.coeff m = 0 := by
    intro m
    apply funext_set (fun _ ↦ S) (fun _ ↦ hS)
    intro v core_arithmetic_eq_lem_15176
    have abs_sum_le_lem_246 : v 0 ∈ S := core_arithmetic_eq_lem_15176 0 (Set.mem_univ _)
    obtain ⟨f, hf, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := h (v 0) abs_sum_le_lem_246
    have hQ : Polynomial.map (eval ![v 0]) B = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf (fun i ↦ ?_) ?_
      · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
        exact witt_subspace_prop_of_mvpoly_poly_lem_138 i
      · rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans IsPolyCoeffNatDegLePred6) (Nat.lt_succ_self p)
    have hm := congrArg (fun q ↦ Polynomial.coeff q m) hQ
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
    have hv1 : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [map_zero, hv1]
    exact hm
  have hB0 : B = 0 := Polynomial.ext fun m ↦ by rw [hcoeff m, Polynomial.coeff_zero]
  have h_ne_zero_hyp_1368 : A' = 0 := (finSuccEquiv ℂ 1).injective (by rw [← hB, hB0, map_zero])
  exact rename_injective _ (Equiv.injective _) (by rw [map_zero]; exact h_ne_zero_hyp_1368)

private theorem complex_analytic_ne_zero_lem_82 {a b c d : ℤ} (diff_det_eq_of_matrix_lem_6 : a * d - b * c ≠ 0) {τ : ℂ}
    (hτ : 0 < τ.im) : (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have core_arithmetic_eq_of_has_deriv_lem : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by exact_mod_cast (by simpa using h : (d : ℂ) = 0)
  simp [hd] at diff_det_eq_of_matrix_lem_6

private theorem complex_analytic_lt_lem_24 {a b c d : ℤ} (diff_det_eq_of_matrix_lem_6 : 0 < a * d - b * c) {τ : ℂ}
    (hτ : 0 < τ.im) : 0 < (polynomialRingsDef_410 a b c d τ).im := by
  have hw := complex_analytic_ne_zero_lem_82 diff_det_eq_of_matrix_lem_6.ne' hτ
  have hn : 0 < Complex.normSq ((c : ℂ) * τ + d) := Complex.normSq_pos.mpr hw
  have key : (polynomialRingsDef_410 a b c d τ).im =
      ((a * d - b * c : ℤ) : ℝ) * τ.im / Complex.normSq ((c : ℂ) * τ + d) := by
    rw [polynomialRingsDef_410, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]
    push_cast
    field_simp
    ring
  rw [key]
  exact div_pos (mul_pos (by exact_mod_cast diff_det_eq_of_matrix_lem_6) hτ) hn

private theorem complex_analytic_prop_lem_126 {a b c d : ℤ} {τ : ℂ} (hτ : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (polynomialRingsDef_410 a b c d) τ := by
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (a : ℂ) * z + b) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) * z + d) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact h1.div h2 hτ

private theorem mvpoly_poly_eq_lem_776 {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun τ ↦ MvPolynomial.eval ![f τ, g τ] A) z := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hP.mul ?_
    fin_cases i
    · simpa using hf
    · simpa using hg

private theorem complex_analytic_eq_lem_400 {a b c d x y z w : ℤ} {τ : ℂ} (h₁ : (z : ℂ) * τ + w ≠ 0) :
    polynomialRingsDef_410 a b c d (polynomialRingsDef_410 x y z w τ) =
      polynomialRingsDef_410 (a * x + b * z) (a * y + b * w) (c * x + d * z) (c * y + d * w) τ := by
  have e₁ : (a : ℂ) * ((x * τ + y) / (z * τ + w)) + b =
      ((a * x + b * z) * τ + (a * y + b * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  have e₂ : (c : ℂ) * ((x * τ + y) / (z * τ + w)) + d =
      ((c * x + d * z) * τ + (c * y + d * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  simp only [polynomialRingsDef_410]
  rw [e₁, e₂, div_div_div_cancel_right₀ h₁]
  push_cast
  ring

private theorem complex_analytic_eq_lem_644 (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    polynomialRingsDef_838 (τ + k) = polynomialRingsDef_838 τ := by
  have := matrix_linear_eq_lem_4094 (a := 1) (b := k) (c := 0) (d := 1) (by ring) hτ
  simpa [polynomialRingsDef_410] using this

private theorem complex_analytic_lt_lem_14 {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [polynomialRingsDef_410] using complex_analytic_lt_lem_24 (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) hτ

private theorem complex_analytic_eq_lem_292 {τ : ℂ} (hτ : 0 < τ.im) :
    polynomialRingsDef_838 (-1 / τ) = polynomialRingsDef_838 τ := by
  have := matrix_linear_eq_lem_4094 (a := 0) (b := -1) (c := 1) (d := 0) (by ring) hτ
  simpa [polynomialRingsDef_410] using this

private theorem matrix_linear_lt_lem_448 {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((p : ℂ) * τ).im := by
  simpa using mul_pos (Nat.cast_pos.mpr hp) hτ

private theorem complex_analytic_lt_lem_38 {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / (p : ℂ)).im := by
  simpa using div_pos hτ (Nat.cast_pos.mpr hp)

private theorem mvpoly_poly_eq_zero_lem_42 {p : ℕ} (hp0 : 0 < p) {a b c d : ℤ}
    (diff_det_eq_of_matrix_lem_6 : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ} {τ₀ : ℂ} (h_step_hyp_15398 : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ)] A = 0 := by
  have hdet' : 0 < a * d - b * c := by rw [diff_det_eq_of_matrix_lem_6]; exact_mod_cast hp0
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have han : AnalyticOnNhd ℂ (fun τ ↦ MvPolynomial.eval
      ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ)] A) {z : ℂ | 0 < z.im} :=
    fun τ hτ ↦ mvpoly_poly_eq_lem_776 (diff_on_diff_eq_lem_34 hτ)
      ((diff_on_diff_eq_lem_34 (complex_analytic_lt_lem_24 hdet' hτ)).comp
        (complex_analytic_prop_lem_126 (complex_analytic_ne_zero_lem_82 hdet'.ne' hτ))) A
  intro τ hτ
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h_step_hyp_15398 h hτ

private theorem mvpoly_poly_eq_zero_lem_66 {p : ℕ} (hp : p.Prime) {a b c d : ℤ}
    (diff_det_eq_of_matrix_lem_6 : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ)] A = 0) :
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (p * τ)] A = 0) ∨
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (τ / p)] A = 0) := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    rw [hc.1, hc.2] at diff_det_eq_of_matrix_lem_6
    simp at diff_det_eq_of_matrix_lem_6
    exact hp.ne_zero (by exact_mod_cast diff_det_eq_of_matrix_lem_6.symm)
  set mvpolyPolySuppDef_90 := Int.gcd c d with hgn
  have h_lt_hyp_1018 : 0 < mvpolyPolySuppDef_90 := Int.gcd_pos_iff.mpr hcd
  have h_step_hyp_22856 : (mvpolyPolySuppDef_90 : ℤ) = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab c d
  obtain ⟨c', hc'⟩ : (mvpolyPolySuppDef_90 : ℤ) ∣ c := Int.gcd_dvd_left c d
  obtain ⟨d', hd'⟩ : (mvpolyPolySuppDef_90 : ℤ) ∣ d := Int.gcd_dvd_right c d
  have hg0 : (mvpolyPolySuppDef_90 : ℤ) ≠ 0 := by exact_mod_cast h_lt_hyp_1018.ne'
  have hγ : d' * Int.gcdB c d - Int.gcdA c d * (-c') = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    calc (mvpolyPolySuppDef_90 : ℤ) * (d' * Int.gcdB c d - Int.gcdA c d * -c')
        = (mvpolyPolySuppDef_90 * c') * Int.gcdA c d + (mvpolyPolySuppDef_90 * d') * Int.gcdB c d := by ring
      _ = c * Int.gcdA c d + d * Int.gcdB c d := by rw [← hc', ← hd']
      _ = mvpolyPolySuppDef_90 := h_step_hyp_22856.symm
  set α := a * d' - b * c' with hα
  set β := a * Int.gcdA c d + b * Int.gcdB c d with hβ
  have h_step_hyp_8126 : α * mvpolyPolySuppDef_90 = p := by rw [← diff_det_eq_of_matrix_lem_6, hα, hc', hd']; ring
  have hcomp : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 ((α * τ + β) / mvpolyPolySuppDef_90)] A = 0 := by
    intro τ hτ
    have h_abs_lt_hyp_2 : 0 < d' * Int.gcdB c d - Int.gcdA c d * (-c') := by rw [hγ]; norm_num
    have hσ := complex_analytic_lt_lem_24 h_abs_lt_hyp_2 hτ
    have h1 := h _ hσ
    rw [matrix_linear_eq_lem_4094 hγ hτ,
      complex_analytic_eq_lem_400 (complex_analytic_ne_zero_lem_82 h_abs_lt_hyp_2.ne' hτ)] at h1
    have e1 : c * d' + d * -c' = 0 := by rw [hc', hd']; ring
    have e2 : c * Int.gcdA c d + d * Int.gcdB c d = mvpolyPolySuppDef_90 := h_step_hyp_22856.symm
    rw [e1, e2] at h1
    have matrix_linear_eq_lem_9940 : polynomialRingsDef_410 (a * d' + b * -c') (a * Int.gcdA c d + b * Int.gcdB c d) 0 mvpolyPolySuppDef_90 τ =
        (α * τ + β) / mvpolyPolySuppDef_90 := by
      simp only [polynomialRingsDef_410, hα, hβ]
      push_cast
      ring
    rwa [matrix_linear_eq_lem_9940] at h1
  have hdvd : mvpolyPolySuppDef_90 ∣ p := by
    have : (mvpolyPolySuppDef_90 : ℤ) ∣ (p : ℤ) := ⟨α, by rw [← h_step_hyp_8126]; ring⟩
    exact_mod_cast this
  rcases hp.eq_one_or_self_of_dvd mvpolyPolySuppDef_90 hdvd with h1 | h1
  · left
    intro τ hτ
    have h_step_hyp_4492 : (α : ℂ) = p := by
      have : α = p := by simpa [h1] using h_step_hyp_8126
      rw [this]; push_cast; ring
    have := hcomp τ hτ
    rw [h1, h_step_hyp_4492] at this
    simp only [Nat.cast_one, div_one] at this
    rwa [complex_analytic_eq_lem_644 β (matrix_linear_lt_lem_448 hp.pos hτ)] at this
  · right
    intro τ hτ
    have hα1 : (α : ℂ) = 1 := by
      have : α * p = 1 * p := by rw [one_mul]; simpa [h1] using h_step_hyp_8126
      have := mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) this
      rw [this]; push_cast; ring
    have hτ' : 0 < (τ + ((-β : ℤ) : ℂ)).im := by simpa using hτ
    have := hcomp _ hτ'
    rw [hα1, h1, complex_analytic_eq_lem_644 (-β) hτ] at this
    have e : (1 * (τ + ((-β : ℤ) : ℂ)) + β) / ((p : ℤ) : ℂ) = τ / p := by push_cast; ring
    simpa [e] using this

private theorem mvpoly_poly_eq_zero_lem_180 {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (τ / p)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (p * τ)] A = 0 := by
  intro τ hτ
  have h1 := h _ (complex_analytic_lt_lem_14 hτ)
  have hpτ := matrix_linear_lt_lem_448 hp0 hτ
  have coeff_ne_zero_of_val_lem : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have e : -1 / τ / (p : ℂ) = -1 / (p * τ) := by
    field_simp
  rw [complex_analytic_eq_lem_292 hτ, e, complex_analytic_eq_lem_292 hpτ] at h1
  exact h1

private theorem mvpoly_poly_eq_zero_lem_194 {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (p * τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (τ / p)] A = 0 := by
  intro τ hτ
  have h1 := h _ (complex_analytic_lt_lem_14 hτ)
  have h_step_hyp_34902 := complex_analytic_lt_lem_38 hp0 hτ
  have coeff_ne_zero_of_val_lem : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have e : (p : ℂ) * (-1 / τ) = -1 / (τ / p) := by
    field_simp
  rw [complex_analytic_eq_lem_292 hτ, e, complex_analytic_eq_lem_292 h_step_hyp_34902] at h1
  exact h1

theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_8 {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (diff_det_eq_of_matrix_lem_6 : a * d - b * c = p)
    {A : MvPolynomial (Fin 2) ℂ} (hA : A.degreeOf 1 ≤ p) {τ₀ : ℂ} (h_step_hyp_15398 : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ)] A = 0) :
    A = 0 := by
  have hp0 : 0 < p := hp.pos
  have core_arithmetic_eq_lem_7230 := mvpoly_poly_eq_zero_lem_42 hp0 diff_det_eq_of_matrix_lem_6 h_step_hyp_15398 h
  have hmul : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (p * τ)] A = 0 := by
    rcases mvpoly_poly_eq_zero_lem_66 hp diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_7230 with h1 | h1
    · exact h1
    · exact mvpoly_poly_eq_zero_lem_180 hp0 h1
  have log_height_le_lem_26 := mvpoly_poly_eq_zero_lem_194 hp0 hmul
  have hk : ∀ (k : ℕ) (τ : ℂ), 0 < τ.im →
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 ((τ + k) / p)] A = 0 := by
    intro k τ hτ
    have h_step_hyp_30222 : 0 < (τ + ((k : ℤ) : ℂ)).im := by simpa using hτ
    have := log_height_le_lem_26 _ h_step_hyp_30222
    rw [complex_analytic_eq_lem_644 k hτ] at this
    simpa using this
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y : ℝ in atTop, 0 < y ∧
      (∀ k l : Fin p, k ≠ l → polynomialRingsDef_838 ((y * I + (k : ℕ)) / p) ≠
        polynomialRingsDef_838 ((y * I + (l : ℕ)) / p)) ∧
      ∀ k : Fin p, polynomialRingsDef_838 (p * (y * I)) ≠ polynomialRingsDef_838 ((y * I + (k : ℕ)) / p) := by
    refine (eventually_gt_atTop 0).and ((Filter.eventually_all.mpr fun k ↦
      Filter.eventually_all.mpr fun l ↦ ?_).and
        (Filter.eventually_all.mpr fun k ↦ complex_analytic_ne_lem_10 hp.two_le k))
    by_cases artin_galois_exists_lem_838 : k = l
    · exact Filter.Eventually.of_forall fun y h ↦ absurd artin_galois_exists_lem_838 h
    · exact (complex_analytic_ne_lem_8 hp0 k.2 l.2 (fun h ↦ artin_galois_exists_lem_838 (Fin.ext h))).mono
        fun y hy _ ↦ hy
  obtain ⟨Y, hY⟩ := eventually_atTop.mp matrix_linear_eq_of_mvpoly_poly_lem_12
  have hS : ((fun y : ℝ ↦ polynomialRingsDef_838 (y * I)) '' Set.Ici Y).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
    obtain ⟨y, hy1, hy2⟩ :=
      ((tendsto_norm_prop_lem.eventually_gt_atTop R).and (eventually_ge_atTop Y)).exists
    exact absurd (hR _ ⟨y, hy2, rfl⟩) (not_le.mpr hy1)
  apply complex_analytic_eq_zero_of_mvpoly_poly_lem_2 hA hS
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨hy0, artin_galois_exists_lem_838, hinf⟩ := hY y hy
  have hyI : 0 < ((y : ℂ) * I).im := by simpa using hy0
  refine ⟨Fin.cons (polynomialRingsDef_838 (p * (y * I)))
    (fun k : Fin p ↦ polynomialRingsDef_838 ((y * I + (k : ℕ)) / p)), ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, fun k l h_le_hyp_2592 ↦ ?_⟩
    · rintro ⟨k, hk⟩
      exact hinf k hk.symm
    · by_contra coeff_ne_zero_of_val_lem
      exact artin_galois_exists_lem_838 k l coeff_ne_zero_of_val_lem h_le_hyp_2592
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa using hmul _ hyI
    · simpa using hk k _ hyI

end Corollaries
