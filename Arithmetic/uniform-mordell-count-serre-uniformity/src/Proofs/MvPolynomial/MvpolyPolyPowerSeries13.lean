module
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic3
public import Proofs.PowerSeries.PowerSeriesMatrixComplexEq

@[expose] public section

namespace AuxNs3019

open PowerSeries Complex Filter Topology

private theorem tendsto_nhds_of_complex_lem_5 {g : ℝ → ℂ} (hg : Tendsto (fun y ↦ (g y).im) atTop atTop) :
    Tendsto (fun y ↦ aux_sym_7319 (g y) * cexp (2 * Real.pi * I * g y)) atTop (𝓝 1) :=
  tendsto_nhds_lem_293.comp (tendsto_comap_iff.mpr hg)

private theorem complex_tendsto_lem_14 {p : ℕ} (hp0 : 0 < p) (m : ℕ) :
    Tendsto (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) atTop atTop := by
  have e : (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) = fun y : ℝ ↦ y / (p : ℝ) := by
    funext y
    simp [Complex.div_natCast_im]
  rw [e]
  exact tendsto_id.atTop_div_const (Nat.cast_pos.mpr hp0)

private theorem eventually_filter_ne_lem_2 {p : ℕ} (hp0 : 0 < p) {k l : ℕ} (hk : k < p) (hl : l < p)
    (aux_sym_8910 : k ≠ l) :
    ∀ᶠ y : ℝ in atTop,
      aux_sym_7319 ((y * I + k) / p) ≠ aux_sym_7319 ((y * I + l) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set ω := cexp (2 * Real.pi * I * (((k : ℂ) - l) / p)) with hω
  have h_step_39489 : ω ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_comm (n : ℂ)] at hn
    have h2 := mul_left_cancel₀ hpi hn
    rw [div_eq_iff hp'] at h2
    have h3 : (k : ℤ) - l = n * p := by exact_mod_cast h2
    have hk' : (k : ℤ) < p := by exact_mod_cast hk
    have hl' : (l : ℤ) < p := by exact_mod_cast hl
    have aux_sym_6142 : (0 : ℤ) ≤ k := by positivity
    have h_step_17229 : (0 : ℤ) ≤ l := by positivity
    rcases lt_trichotomy n 0 with aux_sym_1930 | aux_sym_1930 | aux_sym_1930
    · nlinarith
    · subst aux_sym_1930
      simp only [zero_mul, sub_eq_zero] at h3
      exact aux_sym_8910 (by exact_mod_cast h3)
    · nlinarith
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * ((y * I + k) / p)) =
      cexp (2 * Real.pi * I * ((y * I + l) / p)) * ω := by
    intro y
    rw [hω, ← Complex.exp_add]
    congr 1
    ring
  have hF := (tendsto_nhds_of_complex_lem_5 (complex_tendsto_lem_14 hp0 k)).sub
    ((tendsto_nhds_of_complex_lem_5 (complex_tendsto_lem_14 hp0 l)).mul_const ω)
  rw [one_mul] at hF
  have h_step_31824 : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm h_step_39489)
  filter_upwards [hF.eventually (eventually_ne_nhds h_step_31824)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem aux_sym_9802 {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, aux_sym_7319 (p * (y * I)) ≠ aux_sym_7319 ((y * I + k) / p) := by
  have hp0 : 0 < p := by omega
  have h_step_40546 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinf : Tendsto (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) = fun y ↦ (p : ℝ) * y := by
      funext y
      simp
    rw [e]
    exact tendsto_id.const_mul_atTop (Nat.cast_pos.mpr hp0)
  set c : ℝ := 2 * Real.pi / p - 2 * Real.pi * p with hc
  have h_step_23527 : c < 0 := by
    have h1 : 2 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 : 4 * Real.pi ≤ 2 * Real.pi * p := by nlinarith [Real.pi_pos]
    rw [hc]
    nlinarith [Real.pi_pos]
  set R : ℝ → ℂ := fun y ↦
    cexp (2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p)) with h_step_40938
  have hR : Tendsto R atTop (𝓝 0) := by
    have e : ∀ y : ℝ, 2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p) =
        ((y * c : ℝ) : ℂ) + (-(2 * Real.pi * I * k / p)) := by
      intro y
      rw [hc]
      push_cast
      linear_combination (2 * Real.pi * p * y - 2 * Real.pi * y / p) * I_sq
    have e2 : R = fun y : ℝ ↦ ((Real.exp (y * c) : ℝ) : ℂ) * cexp (-(2 * Real.pi * I * k / p)) := by
      funext y
      simp only [h_step_40938, e, Complex.exp_add, Complex.ofReal_exp]
    rw [e2]
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (y * c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg h_step_23527)
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const
      (cexp (-(2 * Real.pi * I * k / p)))
    simpa using h2
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * (p * (y * I))) =
      cexp (2 * Real.pi * I * ((y * I + k) / p)) * R y := by
    intro y
    simp only [h_step_40938]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hF := (tendsto_nhds_of_complex_lem_5 hinf).sub
    ((tendsto_nhds_of_complex_lem_5 (complex_tendsto_lem_14 hp0 k)).mul hR)
  have h_step_42554 : (1 : ℂ) - 1 * 0 ≠ 0 := by norm_num
  filter_upwards [hF.eventually (eventually_ne_nhds h_step_42554)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem tendsto_filter_lem_10 :
    Tendsto (fun y : ℝ ↦ ‖aux_sym_7319 (y * I)‖) atTop atTop := by
  have aux_sym_6739 : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((y : ℂ) * I).im) = id := by
      funext y
      simp
    rw [e]
    exact tendsto_id
  have hT := (tendsto_nhds_of_complex_lem_5 aux_sym_6739).norm
  rw [norm_one] at hT
  have e : ∀ y : ℝ, ‖aux_sym_7319 (y * I)‖ =
      ‖aux_sym_7319 (y * I) * cexp (2 * Real.pi * I * (y * I))‖ *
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
private theorem eq_zero_of_mvpoly_complex_lem_3 {p : ℕ} {A : MvPolynomial (Fin 2) ℂ}
    (hA : A.degreeOf 1 ≤ p) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ x ∈ S, ∃ f : Fin (p + 1) → ℂ, Function.Injective f ∧ ∀ i, eval ![x, f i] A = 0) :
    A = 0 := by
  set A' := rename (Equiv.swap (0 : Fin 2) 1) A with hA'
  set B := finSuccEquiv ℂ 1 A' with hB
  have aux_sym_8921 : B.natDegree ≤ p := by
    have aux_sym_3145 := degreeOf_rename_of_injective (p := A) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1
    rw [Equiv.swap_apply_right] at aux_sym_3145
    rw [hB, natDegree_finSuccEquiv, hA', aux_sym_3145]
    exact hA
  have aux_sym_398 : ∀ x y : ℂ, Polynomial.eval y (Polynomial.map (eval ![x]) B) = eval ![x, y] A := by
    intro x y
    rw [hB, ← eval_eq_eval_mv_eval', hA', eval_rename]
    have aux_sym_6589 : (Fin.cons y ![x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) : Fin 2 → ℂ) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [aux_sym_6589]
  have hcoeff : ∀ m, B.coeff m = 0 := by
    intro m
    apply funext_set (fun _ ↦ S) (fun _ ↦ hS)
    intro v aux_sym_6589
    have aux_sym_10642 : v 0 ∈ S := aux_sym_6589 0 (Set.mem_univ _)
    obtain ⟨f, hf, aux_sym_5102⟩ := h (v 0) aux_sym_10642
    have hQ : Polynomial.map (eval ![v 0]) B = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf (fun i ↦ ?_) ?_
      · rw [aux_sym_398]
        exact aux_sym_5102 i
      · rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans aux_sym_8921) (Nat.lt_succ_self p)
    have hm := congrArg (fun q ↦ Polynomial.coeff q m) hQ
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
    have hv1 : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [map_zero, hv1]
    exact hm
  have hB0 : B = 0 := Polynomial.ext fun m ↦ by rw [hcoeff m, Polynomial.coeff_zero]
  have h_step_37854 : A' = 0 := (finSuccEquiv ℂ 1).injective (by rw [← hB, hB0, map_zero])
  exact rename_injective _ (Equiv.injective _) (by rw [map_zero]; exact h_step_37854)

private theorem complex_ne_zero_lem_93 {a b c d : ℤ} (aux_sym_6395 : a * d - b * c ≠ 0) {τ : ℂ}
    (hτ : 0 < τ.im) : (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have aux_sym_6739 : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp aux_sym_6739).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by exact_mod_cast (by simpa using h : (d : ℂ) = 0)
  simp [hd] at aux_sym_6395

private theorem lt_of_complex_lem_19 {a b c d : ℤ} (aux_sym_6395 : 0 < a * d - b * c) {τ : ℂ}
    (hτ : 0 < τ.im) : 0 < (aux_sym_3585 a b c d τ).im := by
  have hw := complex_ne_zero_lem_93 aux_sym_6395.ne' hτ
  have hn : 0 < Complex.normSq ((c : ℂ) * τ + d) := Complex.normSq_pos.mpr hw
  have key : (aux_sym_3585 a b c d τ).im =
      ((a * d - b * c : ℤ) : ℝ) * τ.im / Complex.normSq ((c : ℂ) * τ + d) := by
    rw [aux_sym_3585, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]
    push_cast
    field_simp
    ring
  rw [key]
  exact div_pos (mul_pos (by exact_mod_cast aux_sym_6395) hτ) hn

private theorem complex_analytic_lem_143 {a b c d : ℤ} {τ : ℂ} (hτ : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (aux_sym_3585 a b c d) τ := by
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (a : ℂ) * z + b) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) * z + d) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact h1.div h2 hτ

private theorem aux_sym_3368 {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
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

private theorem of_complex_lem_358 {a b c d x y z w : ℤ} {τ : ℂ} (h₁ : (z : ℂ) * τ + w ≠ 0) :
    aux_sym_3585 a b c d (aux_sym_3585 x y z w τ) =
      aux_sym_3585 (a * x + b * z) (a * y + b * w) (c * x + d * z) (c * y + d * w) τ := by
  have e₁ : (a : ℂ) * ((x * τ + y) / (z * τ + w)) + b =
      ((a * x + b * z) * τ + (a * y + b * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  have e₂ : (c : ℂ) * ((x * τ + y) / (z * τ + w)) + d =
      ((c * x + d * z) * τ + (c * y + d * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  simp only [aux_sym_3585]
  rw [e₁, e₂, div_div_div_cancel_right₀ h₁]
  push_cast
  ring

private theorem eq_of_complex_lem_679 (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    aux_sym_7319 (τ + k) = aux_sym_7319 τ := by
  have := eq_of_complex_lem_311 (a := 1) (b := k) (c := 0) (d := 1) (by ring) hτ
  simpa [aux_sym_3585] using this

private theorem lt_of_complex_lem_11 {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [aux_sym_3585] using lt_of_complex_lem_19 (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) hτ

private theorem eq_of_complex_lem_299 {τ : ℂ} (hτ : 0 < τ.im) :
    aux_sym_7319 (-1 / τ) = aux_sym_7319 τ := by
  have := eq_of_complex_lem_311 (a := 0) (b := -1) (c := 1) (d := 0) (by ring) hτ
  simpa [aux_sym_3585] using this

private theorem complex_lt_lem_30 {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((p : ℂ) * τ).im := by
  simpa using mul_pos (Nat.cast_pos.mpr hp) hτ

private theorem complex_lt_lem_26 {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / (p : ℂ)).im := by
  simpa using div_pos hτ (Nat.cast_pos.mpr hp)

private theorem mvpoly_complex_eq_zero_of_eventually_lem {p : ℕ} (hp0 : 0 < p) {a b c d : ℤ}
    (aux_sym_6395 : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ} {τ₀ : ℂ} (h_step_13602 : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (aux_sym_3585 a b c d τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (aux_sym_3585 a b c d τ)] A = 0 := by
  have hdet' : 0 < a * d - b * c := by rw [aux_sym_6395]; exact_mod_cast hp0
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have han : AnalyticOnNhd ℂ (fun τ ↦ MvPolynomial.eval
      ![aux_sym_7319 τ, aux_sym_7319 (aux_sym_3585 a b c d τ)] A) {z : ℂ | 0 < z.im} :=
    fun τ hτ ↦ aux_sym_3368 (aux_sym_7401 hτ)
      ((aux_sym_7401 (lt_of_complex_lem_19 hdet' hτ)).comp
        (complex_analytic_lem_143 (complex_ne_zero_lem_93 hdet'.ne' hτ))) A
  intro τ hτ
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h_step_13602 h hτ

private theorem aux_sym_1901 {p : ℕ} (hp : p.Prime) {a b c d : ℤ}
    (aux_sym_6395 : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (aux_sym_3585 a b c d τ)] A = 0) :
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (p * τ)] A = 0) ∨
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (τ / p)] A = 0) := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    rw [hc.1, hc.2] at aux_sym_6395
    simp at aux_sym_6395
    exact hp.ne_zero (by exact_mod_cast aux_sym_6395.symm)
  set aux_sym_10007 := Int.gcd c d with hgn
  have h_step_25605 : 0 < aux_sym_10007 := Int.gcd_pos_iff.mpr hcd
  have h_step_20222 : (aux_sym_10007 : ℤ) = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab c d
  obtain ⟨c', hc'⟩ : (aux_sym_10007 : ℤ) ∣ c := Int.gcd_dvd_left c d
  obtain ⟨d', hd'⟩ : (aux_sym_10007 : ℤ) ∣ d := Int.gcd_dvd_right c d
  have hg0 : (aux_sym_10007 : ℤ) ≠ 0 := by exact_mod_cast h_step_25605.ne'
  have hγ : d' * Int.gcdB c d - Int.gcdA c d * (-c') = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    calc (aux_sym_10007 : ℤ) * (d' * Int.gcdB c d - Int.gcdA c d * -c')
        = (aux_sym_10007 * c') * Int.gcdA c d + (aux_sym_10007 * d') * Int.gcdB c d := by ring
      _ = c * Int.gcdA c d + d * Int.gcdB c d := by rw [← hc', ← hd']
      _ = aux_sym_10007 := h_step_20222.symm
  set α := a * d' - b * c' with hα
  set β := a * Int.gcdA c d + b * Int.gcdB c d with hβ
  have h_step_7144 : α * aux_sym_10007 = p := by rw [← aux_sym_6395, hα, hc', hd']; ring
  have hcomp : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 ((α * τ + β) / aux_sym_10007)] A = 0 := by
    intro τ hτ
    have h_step_4359 : 0 < d' * Int.gcdB c d - Int.gcdA c d * (-c') := by rw [hγ]; norm_num
    have hσ := lt_of_complex_lem_19 h_step_4359 hτ
    have h1 := h _ hσ
    rw [eq_of_complex_lem_311 hγ hτ,
      of_complex_lem_358 (complex_ne_zero_lem_93 h_step_4359.ne' hτ)] at h1
    have e1 : c * d' + d * -c' = 0 := by rw [hc', hd']; ring
    have e2 : c * Int.gcdA c d + d * Int.gcdB c d = aux_sym_10007 := h_step_20222.symm
    rw [e1, e2] at h1
    have aux_sym_7858 : aux_sym_3585 (a * d' + b * -c') (a * Int.gcdA c d + b * Int.gcdB c d) 0 aux_sym_10007 τ =
        (α * τ + β) / aux_sym_10007 := by
      simp only [aux_sym_3585, hα, hβ]
      push_cast
      ring
    rwa [aux_sym_7858] at h1
  have hdvd : aux_sym_10007 ∣ p := by
    have : (aux_sym_10007 : ℤ) ∣ (p : ℤ) := ⟨α, by rw [← h_step_7144]; ring⟩
    exact_mod_cast this
  rcases hp.eq_one_or_self_of_dvd aux_sym_10007 hdvd with h1 | h1
  · left
    intro τ hτ
    have h_step_3941 : (α : ℂ) = p := by
      have : α = p := by simpa [h1] using h_step_7144
      rw [this]; push_cast; ring
    have := hcomp τ hτ
    rw [h1, h_step_3941] at this
    simp only [Nat.cast_one, div_one] at this
    rwa [eq_of_complex_lem_679 β (complex_lt_lem_30 hp.pos hτ)] at this
  · right
    intro τ hτ
    have hα1 : (α : ℂ) = 1 := by
      have : α * p = 1 * p := by rw [one_mul]; simpa [h1] using h_step_7144
      have := mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) this
      rw [this]; push_cast; ring
    have hτ' : 0 < (τ + ((-β : ℤ) : ℂ)).im := by simpa using hτ
    have := hcomp _ hτ'
    rw [hα1, h1, eq_of_complex_lem_679 (-β) hτ] at this
    have e : (1 * (τ + ((-β : ℤ) : ℂ)) + β) / ((p : ℤ) : ℂ) = τ / p := by push_cast; ring
    simpa [e] using this

private theorem mvpoly_complex_eq_zero_lem_12 {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (τ / p)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (p * τ)] A = 0 := by
  intro τ hτ
  have h1 := h _ (lt_of_complex_lem_11 hτ)
  have hpτ := complex_lt_lem_30 hp0 hτ
  have aux_sym_8036 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have e : -1 / τ / (p : ℂ) = -1 / (p * τ) := by
    field_simp
  rw [eq_of_complex_lem_299 hτ, e, eq_of_complex_lem_299 hpτ] at h1
  exact h1

private theorem mvpoly_complex_eq_zero_lem_13 {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (p * τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (τ / p)] A = 0 := by
  intro τ hτ
  have h1 := h _ (lt_of_complex_lem_11 hτ)
  have h_step_30769 := complex_lt_lem_26 hp0 hτ
  have aux_sym_8036 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have e : (p : ℂ) * (-1 / τ) = -1 / (τ / p) := by
    field_simp
  rw [eq_of_complex_lem_299 hτ, e, eq_of_complex_lem_299 h_step_30769] at h1
  exact h1

theorem aux_sym_2865 {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (aux_sym_6395 : a * d - b * c = p)
    {A : MvPolynomial (Fin 2) ℂ} (hA : A.degreeOf 1 ≤ p) {τ₀ : ℂ} (h_step_13602 : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (aux_sym_3585 a b c d τ)] A = 0) :
    A = 0 := by
  have hp0 : 0 < p := hp.pos
  have aux_sym_3246 := mvpoly_complex_eq_zero_of_eventually_lem hp0 aux_sym_6395 h_step_13602 h
  have hmul : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (p * τ)] A = 0 := by
    rcases aux_sym_1901 hp aux_sym_6395 aux_sym_3246 with h1 | h1
    · exact h1
    · exact mvpoly_complex_eq_zero_lem_12 hp0 h1
  have aux_sym_2075 := mvpoly_complex_eq_zero_lem_13 hp0 hmul
  have hk : ∀ (k : ℕ) (τ : ℂ), 0 < τ.im →
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 ((τ + k) / p)] A = 0 := by
    intro k τ hτ
    have h_step_26672 : 0 < (τ + ((k : ℤ) : ℂ)).im := by simpa using hτ
    have := aux_sym_2075 _ h_step_26672
    rw [eq_of_complex_lem_679 k hτ] at this
    simpa using this
  have aux_sym_398 : ∀ᶠ y : ℝ in atTop, 0 < y ∧
      (∀ k l : Fin p, k ≠ l → aux_sym_7319 ((y * I + (k : ℕ)) / p) ≠
        aux_sym_7319 ((y * I + (l : ℕ)) / p)) ∧
      ∀ k : Fin p, aux_sym_7319 (p * (y * I)) ≠ aux_sym_7319 ((y * I + (k : ℕ)) / p) := by
    refine (eventually_gt_atTop 0).and ((Filter.eventually_all.mpr fun k ↦
      Filter.eventually_all.mpr fun l ↦ ?_).and
        (Filter.eventually_all.mpr fun k ↦ aux_sym_9802 hp.two_le k))
    by_cases aux_sym_8910 : k = l
    · exact Filter.Eventually.of_forall fun y h ↦ absurd aux_sym_8910 h
    · exact (eventually_filter_ne_lem_2 hp0 k.2 l.2 (fun h ↦ aux_sym_8910 (Fin.ext h))).mono
        fun y hy _ ↦ hy
  obtain ⟨Y, hY⟩ := eventually_atTop.mp aux_sym_398
  have hS : ((fun y : ℝ ↦ aux_sym_7319 (y * I)) '' Set.Ici Y).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
    obtain ⟨y, hy1, hy2⟩ :=
      ((tendsto_filter_lem_10.eventually_gt_atTop R).and (eventually_ge_atTop Y)).exists
    exact absurd (hR _ ⟨y, hy2, rfl⟩) (not_le.mpr hy1)
  apply eq_zero_of_mvpoly_complex_lem_3 hA hS
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨hy0, aux_sym_8910, hinf⟩ := hY y hy
  have hyI : 0 < ((y : ℂ) * I).im := by simpa using hy0
  refine ⟨Fin.cons (aux_sym_7319 (p * (y * I)))
    (fun k : Fin p ↦ aux_sym_7319 ((y * I + (k : ℕ)) / p)), ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, fun k l h_step_9585 ↦ ?_⟩
    · rintro ⟨k, hk⟩
      exact hinf k hk.symm
    · by_contra aux_sym_8036
      exact aux_sym_8910 k l aux_sym_8036 h_step_9585
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa using hmul _ hyI
    · simpa using hk k _ hyI

end AuxNs3019
