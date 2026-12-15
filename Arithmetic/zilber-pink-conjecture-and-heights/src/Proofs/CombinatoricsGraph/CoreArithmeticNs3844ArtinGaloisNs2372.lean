import Proofs.PolynomialRings.CoreArithmeticNs3844MatrixLinearMvpoly
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex Filter Topology MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.ComplexAnalyticNs108
open Real (posLog)
variable {g M : ℕ}

section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E : ℝ} {n m : ℕ} {a b : k}
def ArtinGaloisNs2372 (v : AbsoluteValue k ℝ) (E : ℝ) (n : ℕ) (a : k) : Prop := v a ≤ E ^ n
theorem ArtinGaloisNs2372.mul (ha : ArtinGaloisNs2372 v E n a) (hb : ArtinGaloisNs2372 v E m b) : ArtinGaloisNs2372 v E (n + m) (a * b) := by
  rw [ArtinGaloisNs2372, map_mul, pow_add]; exact mul_le_mul ha hb (v.nonneg _) ((v.nonneg _).trans ha)
theorem ArtinGaloisNs2372.pow (ha : ArtinGaloisNs2372 v E m a) (n : ℕ) : ArtinGaloisNs2372 v E (m * n) (a ^ n) := by
  rw [ArtinGaloisNs2372, map_pow, pow_mul]; exact pow_le_pow_left₀ (v.nonneg _) ha n
theorem ArtinGaloisNs2372.mvpoly_poly_eq_lem_14 (ha : ArtinGaloisNs2372 v E n a) : ArtinGaloisNs2372 v E n (-a) := (v.map_neg a).trans_le ha
variable (h1 : 1 ≤ E) (hE : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include h1
theorem ArtinGaloisNs2372.mono (ha : ArtinGaloisNs2372 v E n a) (h : n ≤ m) : ArtinGaloisNs2372 v E m a := le_trans ha (pow_le_pow_right₀ h1 h)
theorem ArtinGaloisNs2372.mvpoly_poly_eq_lem_20 : ArtinGaloisNs2372 v E n 0 := v.map_zero.trans_le (by positivity)
include hE
theorem ArtinGaloisNs2372.add (ha : ArtinGaloisNs2372 v E n a) (hb : ArtinGaloisNs2372 v E n b) : ArtinGaloisNs2372 v E (n + 1) (a + b) :=
  (hE a b).trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (max_le ha hb) (zero_le_one.trans h1))
theorem ArtinGaloisNs2372.core_arithmetic_prop_lem_8 {ι : Type} {f : ι → k} (h : ∀ i, ArtinGaloisNs2372 v E n (f i)) (s : Finset ι) : ArtinGaloisNs2372 v E (n + s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact .mvpoly_poly_eq_lem_20 h1
  | cons i s _ ih => rw [Finset.sum_cons, Finset.card_cons]; exact ArtinGaloisNs2372.add h1 hE (ArtinGaloisNs2372.mono h1 (h i) le_self_add) ih
theorem ArtinGaloisNs2372.matrix_linear_prop_of_mvpoly_poly_lem_16 {H κ : Type} [Fintype H] [DecidableEq κ] {w : H → k} {y : κ → k} (hw : ∀ η, ArtinGaloisNs2372 v E 0 (w η))
    (hy : ∀ e, ArtinGaloisNs2372 v E 0 (y e)) (i j : H → κ) (c : κ) : ArtinGaloisNs2372 v E (1 + Fintype.card H) (matrix_linear_prop_of_mvpoly_poly_lem_16 w i j y c) :=
  have t : ∀ (p : Prop) [Decidable p] e, ArtinGaloisNs2372 v E 0 (if p then y e else 0) := fun p _ e => by
    split_ifs; exacts [hy e, .mvpoly_poly_eq_lem_20 h1]
  ArtinGaloisNs2372.core_arithmetic_prop_lem_8 h1 hE (fun η => (hw η).mul (ArtinGaloisNs2372.add h1 hE (t _ _) (t _ _))) _
end

theorem matrix_exp_sum_le_lem (h4 : 4 ∣ M) (h : 0 < M) : ∃ n : ℕ, ∀ τ ∈ absDef_314 g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : MatrixLinearNs1568 g M) z
    (u x : MatrixLinearNs1568 g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → artin_galois_eq_lem_1714 M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = artin_galois_eq_lem_56 M c₀ τ c ∧ φ (x c) = artin_galois_eq_lem_1714 M τ c z / artin_galois_eq_lem_1714 M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
    (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (MatrixLinearNs1568 g M) (MatrixLinearNs1568 g M) k,
      (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
      ∀ w b, logSumDef_26 M τ c₀ 0 w b = ∑ c, φ (A b c) * logSumDef_26 M τ c₁ z w c := by
  refine ⟨g + g + 7 + 2 * Fintype.card (artinGaloisDef_1040 g → Fin 2), fun τ hτ k _ φ c₀ c₁ z u x v κ ζ hζ z0 matrix_linear_mem_lem_1776 hx h_ne_zero_hyp_520 hκ => ?_⟩
  choose hu hx artin_galois_eq_lem_2998 using hx
  rw [Real.exp_nat_mul]
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))) = E := ⟨_, rfl⟩
  have p0 := @Real.posLog_nonneg
  have s0 := fun e => Finset.single_le_sum (f := fun e => posLog (v (u e)) + posLog (v (u e)⁻¹))
    (fun e _ => add_nonneg p0 p0) (Finset.mem_univ e)
  generalize ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹)) = S at s0 hE ⊢
  have s1 := (add_nonneg p0 p0).trans (s0 c₀)
  have polynomial_rings_eq_lem_6110 : ∀ a, posLog (v a) ≤ κ + posLog (v 2⁻¹) + S → ArtinGaloisNs2372 v E 1 a := fun a b => ((Real.le_exp_log _).trans
    (Real.exp_le_exp.2 ((le_max_right _ _).trans b))).trans (hE.trans (pow_one E).symm).le
  have h1 : 1 ≤ E := hE ▸ Real.one_le_exp (add_nonneg (add_nonneg h_ne_zero_hyp_520 p0) s1)
  have hA : ∀ p q, v (p + q) ≤ E * max (v p) (v q) := fun p q => (hκ p q).trans (mul_le_mul_of_nonneg_right
    (hE ▸ Real.exp_le_exp.2 (by linarith [@p0 (v 2⁻¹)])) ((v.nonneg _).trans (le_max_left _ _)))
  have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_6110 2⁻¹ (by linarith)
  have bu := fun e => polynomial_rings_eq_lem_6110 (u e) (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e)⁻¹)])
  have bi := fun e => polynomial_rings_eq_lem_6110 (u e)⁻¹ (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e))])
  replace artin_galois_eq_lem_2998 : ∀ c, ArtinGaloisNs2372 v E 0 (x c) := fun c => (artin_galois_eq_lem_2998 c).trans (pow_zero E).ge
  have abelianHeightsDef_240 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have combinatoricsGraphDef_40 : ∀ n : ℕ, ArtinGaloisNs2372 v E 0 (ζ ^ n) := fun n => by
    rw [ArtinGaloisNs2372, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, core_arithmetic_exists_lem_816, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (artin_galois_ne_zero_lem_124 1)), map_one]),
      one_pow, pow_zero]
  rw [hE]
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun a b => IsSubmoduleIffPred h4 h hτ (linearRecurrenceDef_38 a + linearRecurrenceDef_38 b + linearRecurrenceDef_38 c₀)
  choose n p H using fun a b => card_abs_eq_zero_lem_10 h4 h a b (q a b) c₀ (core_arithmetic_exists_lem_182 a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (artin_galois_eq_lem_1714 M τ c₁ t) (artin_galois_eq_lem_1714 M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : MatrixLinearNs1568 g M → k, ∀ a, φ (y a) = 2 ^ g * artin_galois_eq_lem_1714 M τ a (z + z) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ^ 3 / artin_galois_eq_lem_1714 M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := witt_subspace_eq_lem_336 a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, core_arithmetic_exists_lem_1064, artin_galois_eq_lem_56]
        field_simp⟩
  obtain ⟨n', p', D⟩ := core_arithmetic_exists_lem_700 (.trans ⟨2, rfl⟩ h4) h (a := linearRecurrenceDef_38 c₁) (b := linearRecurrenceDef_38 c₁) (c := linearRecurrenceDef_38 c₁) (d := -linearRecurrenceDef_38 c₁) (s := linearRecurrenceDef_38 c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [core_arithmetic_eq_lem_25502, add_neg_cancel, neg_zero, core_arithmetic_exists_lem_1064, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero matrix_linear_mem_lem_1776 matrix_linear_mem_lem_1776) matrix_linear_mem_lem_1776) matrix_linear_mem_lem_1776)),
      map_sum, eq_comm, div_eq_iff (by simpa using matrix_linear_mem_lem_1776), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, artin_galois_eq_lem_56, inv_pow, pow_add]
    field_simp)
  have : Nonempty (MatrixLinearNs1568 g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have sumDef_200 : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : ArtinGaloisNs2372 v E (1 * (g + g) + 3 + Fintype.card (artinGaloisDef_1040 g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact ArtinGaloisNs2372.core_arithmetic_prop_lem_8 h1 hA (fun η => (((((polynomial_rings_eq_lem_4406.pow _).mul (combinatoricsGraphDef_40 _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → k := fun b =>
    matrix_linear_prop_of_mvpoly_poly_lem_16 (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, ArtinGaloisNs2372 v E (1 + Fintype.card (artinGaloisDef_1040 g → Fin 2)) (L b c) := fun b => ArtinGaloisNs2372.matrix_linear_prop_of_mvpoly_poly_lem_16 h1 hA (fun η => (combinatoricsGraphDef_40 _).mul ((artin_galois_eq_lem_2998 _).mul (artin_galois_eq_lem_2998 _))) artin_galois_eq_lem_2998 _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    ArtinGaloisNs2372.mono h1 (bi'.mul (ArtinGaloisNs2372.add h1 hA (ArtinGaloisNs2372.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).mvpoly_poly_eq_lem_14))
      (by omega), fun w b => ?_⟩
  have matrix_linear_mem_lem_616 := (core_arithmetic_exists_lem_1064 τ c₀).trans_ne z0
  have := tensorLiouvilleDef_8 (κ := artin_galois_eq_lem_56 M c₀ τ (q a b)) (κ' := artin_galois_eq_lem_56 M c₀ τ (q a c₀)) (has_deriv_eq_lem_106 hτ w matrix_linear_mem_lem_616 b)
    (has_deriv_sum_eq_lem_8 _ (p a b · 0) (p a b · 1) (has_deriv_eq_lem_106 hτ w matrix_linear_mem_lem_1776)) (has_deriv_sum_eq_lem_8 _ (p a c₀ · 0) (p a c₀ · 1) (has_deriv_eq_lem_106 hτ w matrix_linear_mem_lem_1776)) (by
      filter_upwards [abelian_heights_eventually_lem_10 hτ w matrix_linear_mem_lem_1776, abelian_heights_eventually_lem_10 hτ w matrix_linear_mem_lem_616] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, artin_galois_eq_lem_56, artin_galois_eq_lem_56]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, core_arithmetic_exists_lem_1064, artin_galois_eq_lem_56] at this
  have core_arithmetic_le_lem_1694 := (map_ne_zero φ).2 sumDef_200
  have e : 2 ^ g * (artin_galois_eq_lem_1714 M τ a (z + z) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (q a c₀) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀) / (artin_galois_eq_lem_1714 M τ c₁ z ^ 2 * artin_galois_eq_lem_1714 M τ c₁ z ^ 2) =
      φ (y a) * (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (q a c₀) / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, polynomial_rings_eq_lem_446, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, artin_galois_eq_lem_56]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (witt_subspace_eq_lem_336 a c₀) z0)).2 this]
  have := witt_subspace_eq_lem_336 a b
  have := witt_subspace_eq_lem_336 a c₀
  field_simp
  ring

end OptimalSubvarieties.CoreArithmeticNs3844
