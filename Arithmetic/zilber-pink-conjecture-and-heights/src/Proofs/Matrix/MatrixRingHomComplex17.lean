import Proofs.MvPolynomial.MvpolyMatrixComplex100
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex Filter Topology aux_sym_9078 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_6091
open Real (posLog)
variable {g M : ℕ}

section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E : ℝ} {n m : ℕ} {a b : k}
def aux_sym_8252 (v : AbsoluteValue k ℝ) (E : ℝ) (n : ℕ) (a : k) : Prop := v a ≤ E ^ n
theorem aux_sym_8252.mul (ha : aux_sym_8252 v E n a) (hb : aux_sym_8252 v E m b) : aux_sym_8252 v E (n + m) (a * b) := by
  rw [aux_sym_8252, map_mul, pow_add]; exact mul_le_mul ha hb (v.nonneg _) ((v.nonneg _).trans ha)
theorem aux_sym_8252.pow (ha : aux_sym_8252 v E m a) (n : ℕ) : aux_sym_8252 v E (m * n) (a ^ n) := by
  rw [aux_sym_8252, map_pow, pow_mul]; exact pow_le_pow_left₀ (v.nonneg _) ha n
theorem aux_sym_8252.aux_sym_191 (ha : aux_sym_8252 v E n a) : aux_sym_8252 v E n (-a) := (v.map_neg a).trans_le ha
variable (h1 : 1 ≤ E) (hE : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include h1
theorem aux_sym_8252.mono (ha : aux_sym_8252 v E n a) (h : n ≤ m) : aux_sym_8252 v E m a := le_trans ha (pow_le_pow_right₀ h1 h)
theorem aux_sym_8252.aux_sym_256 : aux_sym_8252 v E n 0 := v.map_zero.trans_le (by positivity)
include hE
theorem aux_sym_8252.add (ha : aux_sym_8252 v E n a) (hb : aux_sym_8252 v E n b) : aux_sym_8252 v E (n + 1) (a + b) :=
  (hE a b).trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (max_le ha hb) (zero_le_one.trans h1))
theorem aux_sym_8252.aux_sym_39 {ι : Type} {f : ι → k} (h : ∀ i, aux_sym_8252 v E n (f i)) (s : Finset ι) : aux_sym_8252 v E (n + s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact .aux_sym_256 h1
  | cons i s _ ih => rw [Finset.sum_cons, Finset.card_cons]; exact aux_sym_8252.add h1 hE (aux_sym_8252.mono h1 (h i) le_self_add) ih
theorem aux_sym_8252.aux_sym_378 {H κ : Type} [Fintype H] [DecidableEq κ] {w : H → k} {y : κ → k} (hw : ∀ η, aux_sym_8252 v E 0 (w η))
    (hy : ∀ e, aux_sym_8252 v E 0 (y e)) (i j : H → κ) (c : κ) : aux_sym_8252 v E (1 + Fintype.card H) (aux_sym_378 w i j y c) :=
  have t : ∀ (p : Prop) [Decidable p] e, aux_sym_8252 v E 0 (if p then y e else 0) := fun p _ e => by
    split_ifs; exacts [hy e, .aux_sym_256 h1]
  aux_sym_8252.aux_sym_39 h1 hE (fun η => (hw η).mul (aux_sym_8252.add h1 hE (t _ _) (t _ _))) _
end

theorem aux_sym_2320 (h4 : 4 ∣ M) (h : 0 < M) : ∃ n : ℕ, ∀ τ ∈ aux_sym_5808 g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : aux_sym_6119 g M) z
    (u x : aux_sym_6119 g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → aux_sym_9136 M τ c₀ ≠ 0 → aux_sym_2003 M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = aux_sym_177 M c₀ τ c ∧ φ (x c) = aux_sym_2003 M τ c z / aux_sym_2003 M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
    (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (aux_sym_6119 g M) (aux_sym_6119 g M) k,
      (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
      ∀ w b, aux_sym_10281 M τ c₀ 0 w b = ∑ c, φ (A b c) * aux_sym_10281 M τ c₁ z w c := by
  refine ⟨g + g + 7 + 2 * Fintype.card (aux_sym_6975 g → Fin 2), fun τ hτ k _ φ c₀ c₁ z u x v κ ζ hζ z0 aux_sym_7014 hx h_step_15108 hκ => ?_⟩
  choose hu hx aux_sym_3409 using hx
  rw [Real.exp_nat_mul]
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))) = E := ⟨_, rfl⟩
  have p0 := @Real.posLog_nonneg
  have s0 := fun e => Finset.single_le_sum (f := fun e => posLog (v (u e)) + posLog (v (u e)⁻¹))
    (fun e _ => add_nonneg p0 p0) (Finset.mem_univ e)
  generalize ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹)) = S at s0 hE ⊢
  have s1 := (add_nonneg p0 p0).trans (s0 c₀)
  have aux_sym_9077 : ∀ a, posLog (v a) ≤ κ + posLog (v 2⁻¹) + S → aux_sym_8252 v E 1 a := fun a b => ((Real.le_exp_log _).trans
    (Real.exp_le_exp.2 ((le_max_right _ _).trans b))).trans (hE.trans (pow_one E).symm).le
  have h1 : 1 ≤ E := hE ▸ Real.one_le_exp (add_nonneg (add_nonneg h_step_15108 p0) s1)
  have hA : ∀ p q, v (p + q) ≤ E * max (v p) (v q) := fun p q => (hκ p q).trans (mul_le_mul_of_nonneg_right
    (hE ▸ Real.exp_le_exp.2 (by linarith [@p0 (v 2⁻¹)])) ((v.nonneg _).trans (le_max_left _ _)))
  have aux_sym_6691 := aux_sym_9077 2⁻¹ (by linarith)
  have bu := fun e => aux_sym_9077 (u e) (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e)⁻¹)])
  have bi := fun e => aux_sym_9077 (u e)⁻¹ (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e))])
  replace aux_sym_3409 : ∀ c, aux_sym_8252 v E 0 (x c) := fun c => (aux_sym_3409 c).trans (pow_zero E).ge
  have aux_sym_2850 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have aux_sym_490 : ∀ n : ℕ, aux_sym_8252 v E 0 (ζ ^ n) := fun n => by
    rw [aux_sym_8252, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, eq_of_complex_lem_637, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (aux_lem_5761 1)), map_one]),
      one_pow, pow_zero]
  rw [hE]
  choose q aux_sym_1323 aux_sym_1492 using fun a b => aux_sym_205 h4 h hτ (aux_sym_2291 a + aux_sym_2291 b + aux_sym_2291 c₀)
  choose n p H using fun a b => aux_sym_5847 h4 h a b (q a b) c₀ (aux_sym_1492 a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (aux_sym_2003 M τ c₁ t) (aux_sym_2003 M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : aux_sym_6119 g M → k, ∀ a, φ (y a) = 2 ^ g * aux_sym_2003 M τ a (z + z) * aux_sym_9136 M τ c₀ ^ 3 / aux_sym_2003 M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := aux_sym_1323 a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, aux_eq_lem_12928, aux_sym_177]
        field_simp⟩
  obtain ⟨n', p', D⟩ := aux_lem_16822 (.trans ⟨2, rfl⟩ h4) h (a := aux_sym_2291 c₁) (b := aux_sym_2291 c₁) (c := aux_sym_2291 c₁) (d := -aux_sym_2291 c₁) (s := aux_sym_2291 c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [eq_of_complex_lem_1107, add_neg_cancel, neg_zero, aux_eq_lem_12928, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero aux_sym_7014 aux_sym_7014) aux_sym_7014) aux_sym_7014)),
      map_sum, eq_comm, div_eq_iff (by simpa using aux_sym_7014), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, aux_sym_177, inv_pow, pow_add]
    field_simp)
  have : Nonempty (aux_sym_6119 g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have aux_sym_3129 : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : aux_sym_8252 v E (1 * (g + g) + 3 + Fintype.card (aux_sym_6975 g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact aux_sym_8252.aux_sym_39 h1 hA (fun η => (((((aux_sym_6691.pow _).mul (aux_sym_490 _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : aux_sym_6119 g M → aux_sym_6119 g M → k := fun b =>
    aux_sym_378 (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, aux_sym_8252 v E (1 + Fintype.card (aux_sym_6975 g → Fin 2)) (L b c) := fun b => aux_sym_8252.aux_sym_378 h1 hA (fun η => (aux_sym_490 _).mul ((aux_sym_3409 _).mul (aux_sym_3409 _))) aux_sym_3409 _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    aux_sym_8252.mono h1 (bi'.mul (aux_sym_8252.add h1 hA (aux_sym_8252.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).aux_sym_191))
      (by omega), fun w b => ?_⟩
  have aux_sym_2634 := (aux_eq_lem_12928 τ c₀).trans_ne z0
  have := aux_sym_243 (κ := aux_sym_177 M c₀ τ (q a b)) (κ' := aux_sym_177 M c₀ τ (q a c₀)) (complex_deriv_lem_207 hτ w aux_sym_2634 b)
    (deriv_sum_of_complex_lem_4 _ (p a b · 0) (p a b · 1) (complex_deriv_lem_207 hτ w aux_sym_7014)) (deriv_sum_of_complex_lem_4 _ (p a c₀ · 0) (p a c₀ · 1) (complex_deriv_lem_207 hτ w aux_sym_7014)) (by
      filter_upwards [aux_lem_19921 hτ w aux_sym_7014, aux_lem_19921 hτ w aux_sym_2634] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, aux_sym_177, aux_sym_177]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, aux_eq_lem_12928, aux_sym_177] at this
  have aux_sym_2778 := (map_ne_zero φ).2 aux_sym_3129
  have e : 2 ^ g * (aux_sym_2003 M τ a (z + z) * aux_sym_9136 M τ c₀ * aux_sym_9136 M τ (q a c₀) * aux_sym_9136 M τ c₀) / (aux_sym_2003 M τ c₁ z ^ 2 * aux_sym_2003 M τ c₁ z ^ 2) =
      φ (y a) * (aux_sym_9136 M τ (q a c₀) / aux_sym_9136 M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, aux_eq_lem_1133, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, aux_sym_177]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (aux_sym_1323 a c₀) z0)).2 this]
  have := aux_sym_1323 a b
  have := aux_sym_1323 a c₀
  field_simp
  ring

end aux_sym_2832.aux_sym_10572
