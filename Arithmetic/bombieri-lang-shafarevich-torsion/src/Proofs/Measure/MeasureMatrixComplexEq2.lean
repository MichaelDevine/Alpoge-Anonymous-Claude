import Proofs.Matrix.MatrixComplexDerivLe2
import Proofs.MvPolynomial.MvpolyMatrixDetIff
import Proofs.Measure.MeasurableMeasureComplexNeZero

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem aux_eq_lem_12245 (h : aux_sym_4990 Ω) (a : V (Fin g)) (b : aux_sym_6119 (Fin g) M) :
    aux_sym_3667 M Ω (aux_sym_5201 Ω a) b = ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * complexDef_561 b * aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) a := by
  have e := congrFun (aux_eq_lem_3299 (P := (Ω, aux_sym_5201 Ω a)) h b) (.inl (.inl true))
  simp only [complexDerivDef_40, complexDef_294, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10,
    aux_sym_5662, one_mul] at e
  rw [e, sum_lem_80 h.1, mul_mul_mul_comm, ← eq_of_complex_lem_376, neg_add_cancel, aux_eq_lem_5886, one_mul]

theorem complex_ne_zero_lem_57 (h : aux_sym_4990 Ω) (a : V (Fin g)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ b : aux_sym_6119 (Fin g) M, aux_sym_3667 M Ω (aux_sym_5201 Ω a) b = d * complexDef_561 b * aux_sym_296 M Ω a b := by
  exact ⟨_, ne_zero_of_complex_lem_37 _, fun b => by rw [aux_eq_lem_12245 h, aux_eq_lem_13289 h]⟩

theorem complex_deriv_lem_25 (h : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) M) :
    Differentiable ℂ fun z => aux_sym_3667 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.aux_sym_5811.aux_sym_79 h (aux_sym_283 b)
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have e : (fun z => aux_sym_3667 M Ω z b) = fun z => complexDef_561 b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, aux_eq_lem_12245 h, f₂, ofReal_one, one_mul, mul_mul_mul_comm, ← eq_of_complex_lem_376, neg_add_cancel,
      aux_eq_lem_5886, one_mul]
  rw [e]
  exact f₁.const_mul _

theorem aux_ne_zero_lem_1154 (h : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) M) : (fun z => aux_sym_3667 M Ω z b) ≠ 0 := by
  refine fun e => h.aux_ne_zero_lem_255 (funext fun a => ?_)
  have e₁ := congrFun e (aux_sym_5201 Ω (a - aux_sym_283 b))
  rw [aux_eq_lem_12245 h, aux_sym_79, sub_add_cancel] at e₁
  simpa [complexDef_561, ne_zero_of_complex_lem_37] using e₁

private theorem eq_of_complex_lem_954 (h : aux_sym_4990 Ω) (hM : M ≠ 0) {a a' : V (Fin g)} {c : ℂ}
    (e : aux_sym_296 M Ω a = c • aux_sym_296 M Ω a') (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_79 1 (aux_decl_185 M u) (aux_sym_4578 Ω) a = c * aux_sym_79 1 (aux_decl_185 M u) (aux_sym_4578 Ω) a' := by
  have : NeZero M := ⟨hM⟩
  obtain ⟨r, hr⟩ := aux_sym_27 (m := M) u
  obtain ⟨v, aux_sym_6589⟩ := hr 0
  have e₀ : up (0 : aux_sym_6119 (Fin g) M) = 0 := by ext <;> simp [up]
  rw [e₀, zero_add, zero_add] at aux_sym_6589
  have e₁ : aux_decl_185 M u = aux_sym_283 r + aux_sym_5846 v := by
    rw [aux_decl_185, aux_sym_6589, aux_lem_8507, aux_eq_lem_10001, smul_add, aux_sym_10726, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hM)]
  have e₂ := eq_of_complex_lem_1000 1 (aux_sym_283 r) (aux_sym_5846 v) (aux_sym_4578 Ω)
  rw [h.complex_eq_lem_402, aux_eq_lem_401] at e₂
  have e₃ := congrFun e r
  rw [Pi.smul_apply, aux_eq_lem_13289 h, aux_eq_lem_13289 h, smul_eq_mul] at e₃
  have e₄ := congrFun e₂ a
  have e₅ := congrFun e₂ a'
  simp only [Pi.smul_apply, smul_eq_mul] at e₄ e₅
  rw [e₁]
  refine mul_left_cancel₀ (aux_ne_zero_lem_866 ((1 : ℝ) * sym (aux_sym_5846 v) (aux_sym_283 r))) ?_
  rw [mul_left_comm, ← e₄, ← e₅, e₃, mul_left_comm]

theorem eq_of_complex_lem_706 (h : aux_sym_4990 Ω) (hM : M ≠ 0) (h₂ : Even M) {a a' : V (Fin g)} {c : ℂ}
    (e : aux_sym_296 M Ω a = c • aux_sym_296 M Ω a') : ∃ l, a - a' = (M : ℝ) • aux_sym_5846 l := by
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨j, hj⟩ := h₂
  have aux_sym_8482 (u) (t : aux_sym_6119 (Fin g) 2) : aux_decl_185 M (u + (j : ℤ) • up t) = aux_decl_185 M u + aux_sym_283 t := by
    rw [aux_decl_185, aux_decl_185, aux_lem_8507, aux_eq_lem_10001, smul_add, aux_sym_10726, smul_smul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ M₀, hj]
    push_cast
    ring
  have zero : aux_decl_185 M (0 : (Fin g → ℤ) × (Fin g → ℤ)) = 0 := by rw [aux_decl_185, aux_eq_zero_lem_1117, smul_zero]
  obtain ⟨m, hm⟩ := h.aux_lem_494 (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun t => by
    have e₁ := eq_of_complex_lem_954 h hM e (0 + (j : ℤ) • up t)
    rw [aux_sym_8482, zero, zero_add] at e₁
    simpa only [AuxNs2092.K.aux_sym_317, Nat.cast_ofNat, smul_inv_smul₀ (two_ne_zero' ℝ), Pi.smul_apply, smul_eq_mul] using e₁)
  have ha : a = a' + aux_sym_5846 ((2 : ℤ) • m) := by
    rw [inv_smul_eq_iff₀ two_ne_zero, smul_add, smul_inv_smul₀ two_ne_zero] at hm
    rw [hm, aux_eq_lem_10001, Int.cast_ofNat]
  set l := (2 : ℤ) • m with hl
  have phase (u) : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (aux_sym_5846 l) a' : ℝ)) *
      ex ((2 * sym (aux_decl_185 M u) (aux_sym_5846 l) : ℝ) : ℂ) = c := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h even_two two_ne_zero (a' + aux_decl_185 M u))
    have e₁ := eq_of_complex_lem_954 h hM e (u + (j : ℤ) • up t)
    rw [aux_sym_8482, ha, complex_eq_lem_250 h] at e₁
    have n₁ : aux_sym_79 1 (aux_decl_185 M u + aux_sym_283 t) (aux_sym_4578 Ω) a' ≠ 0 := by
      rw [aux_eq_lem_13289 h, aux_sym_79, add_assoc] at ht
      exact mul_ne_zero (aux_ne_zero_lem_866 _) (right_ne_zero_of_mul ht)
    have e₂ : sym (aux_sym_283 t) (aux_sym_5846 l) = sym (aux_sym_5846 (up t)) (aux_sym_5846 m) := by
      rw [hl, aux_eq_lem_10001, aux_sym_10726, aux_eq_lem_6377, aux_eq_lem_9227]
      push_cast
      ring
    rw [← mul_right_cancel₀ n₁ e₁, aux_eq_lem_12285, e₂, aux_eq_lem_5543]
    congr 1
    refine (eq_of_complex_lem_13 ((up t).1 ⬝ᵥ m.2 - (up t).2 ⬝ᵥ m.1) ?_).symm
    push_cast
    ring
  have int (u) : ∃ k : ℤ, sym (aux_sym_5846 u) (aux_sym_5846 l) = M * k := by
    have e₁ := (phase u).trans (phase 0).symm
    rw [zero, aux_eq_lem_11395 (aux_sym_5846 l) 0, aux_eq_zero_lem_719, neg_zero, mul_zero, ofReal_zero, aux_eq_lem_5043,
      mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (aux_ne_zero_lem_866 _))] at e₁
    obtain ⟨k, hk⟩ := eq_of_complex_lem_481 e₁
    rw [aux_decl_185, aux_eq_lem_6377, inv_mul_eq_iff_eq_mul₀ M₀] at hk
    exact ⟨k, hk⟩
  choose k₂ hk₂ using fun i => int (Pi.single i 1, 0)
  choose k₁ hk₁ using fun i => int (0, Pi.single i 1)
  refine ⟨(-k₁, k₂), ?_⟩
  rw [ha, add_sub_cancel_left]
  ext i
  · have := hk₁ i
    rw [aux_eq_lem_9316] at this
    simp [sym, aux_sym_5846] at this ⊢
    linarith
  · have := hk₂ i
    rw [aux_eq_lem_1092] at this
    simpa [sym, aux_sym_5846] using this

theorem measure_complex_ne_zero_lem (h : AuxNs1421 Ω) (hM : M ≠ 0) (h₂ : Even M) (b : aux_sym_10374 g M) :
    ∃ Z : Set (Fin g → ℂ), MeasureTheory.volume Z = 0 ∧ (∀ z ∉ Z, aux_sym_3667 M Ω z b ≠ 0) ∧
      ∀ p q p' q' : Fin g → ℝ, (∀ j, p j ∈ Set.Ico (0 : ℝ) M ∧ q j ∈ Set.Ico (0 : ℝ) M) →
        (∀ j, p' j ∈ Set.Ico (0 : ℝ) M ∧ q' j ∈ Set.Ico (0 : ℝ) M) → ∀ z ∉ Z, ∀ z' ∉ Z,
          z = (fun j => (p j : ℂ)) + Ω *ᵥ (fun j => (q j : ℂ)) → z' = (fun j => (p' j : ℂ)) + Ω *ᵥ (fun j => (q' j : ℂ)) →
          z ≠ z' → ∃ c, aux_sym_3667 M Ω z c / aux_sym_3667 M Ω z b ≠
            aux_sym_3667 M Ω z' c / aux_sym_3667 M Ω z' b := by
  refine ⟨_, measure_eq_zero_of_complex_deriv_lem_5 (complex_deriv_lem_25 (M := M) h b) (aux_ne_zero_lem_1154 h b),
    fun _ hz => hz, fun p q p' q' hp hp' z hz z' hz' aux_sym_3994 h_step_11545 ne => ?_⟩
  by_contra hc
  push Not at hc
  have h_step_6842 : z = aux_sym_5201 Ω (q, p) := aux_sym_3994.trans (add_comm _ _)
  have h_step_458 : z' = aux_sym_5201 Ω (q', p') := h_step_11545.trans (add_comm _ _)
  obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_57 (M := M) h (q, p)
  obtain ⟨d', -, hd'⟩ := complex_ne_zero_lem_57 (M := M) h (q', p')
  rw [← h_step_6842] at hd
  rw [← h_step_458] at hd'
  obtain ⟨l, hl⟩ := eq_of_complex_lem_706 h hM h₂ (a := (q, p)) (a' := (q', p'))
    (c := d' * aux_sym_3667 M Ω z b / (d * aux_sym_3667 M Ω z' b)) (funext fun c => by
      have e := hc c
      have n₁ : aux_sym_3667 M Ω z b ≠ 0 := hz
      have n₂ : aux_sym_3667 M Ω z' b ≠ 0 := hz'
      have n₃ : complexDef_561 c ≠ 0 := ne_zero_of_complex_lem_37 _
      rw [div_eq_div_iff n₁ n₂, hd c, hd' c] at e
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero d₀ n₂)]
      exact mul_left_cancel₀ n₃ (by linear_combination e))
  have key {x y : ℝ} {k : ℤ} (hx : x ∈ Set.Ico (0 : ℝ) M) (hy : y ∈ Set.Ico (0 : ℝ) M) (e : x - y = M * k) :
      x = y := by
    have M₀ : (0 : ℝ) < M := hx.1.trans_lt hx.2
    have k₁ : (k : ℝ) < 1 := lt_of_mul_lt_mul_left (by linarith [hx.2, hy.1]) M₀.le
    have k₂ : (-1 : ℝ) < k := lt_of_mul_lt_mul_left (by linarith [hx.1, hy.2]) M₀.le
    have k₀ : k = 0 := by
      have : k < 1 := by exact_mod_cast k₁
      have : -1 < k := by exact_mod_cast k₂
      omega
    simpa [k₀, sub_eq_zero] using e
  have e₁ : q = q' := funext fun i => key (hp i).2 (hp' i).2 (congrFun (congrArg Prod.fst hl) i)
  have e₂ : p = p' := funext fun i => key (hp i).1 (hp' i).1 (congrFun (congrArg Prod.snd hl) i)
  exact ne (by rw [aux_sym_3994, h_step_11545, e₁, e₂])

end AuxNs4304
