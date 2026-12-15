import Mathlib
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs192.MatrixLinearNs1270
open Filter Topology

variable {G X : Type} [Group G] [MulAction G X] (h : X → X → ℂ) (j : G → X → ℂ) (n : X → ℝ)
def rho (x y : X) : ℝ := ‖h x y‖ / (n x * n y)
structure ConvexMeasureNs32 : Prop where
  pos : ∀ x, 0 < n x
  IsAbsPropPred42 : ∀ γ δ x, j (γ * δ) x = j γ (δ • x) * j δ x
  IsAbsExistsPred342 : ∀ γ x, n (γ • x) * ‖j γ x‖ = n x
  diag : ∀ x, h x x = (n x * n x : ℝ)
  one : ∀ x y, x ≠ y → 1 < rho h n x y
  det_eq_lem_342 : ∃ (C : ℝ) (c : ℕ), ∀ (γ : G) x y, rho h n (γ • y) y ≤ C * (rho h n x y * rho h n (γ • x) y) ^ c
  sum : ∀ y, ∃ m : ℕ, Summable fun γ : G => (rho h n (γ • y) y)⁻¹ ^ m
def term (k : ℕ) (y x : X) (γ : G) : ℂ := (h (γ • x) y * j γ x)⁻¹ ^ k
def sumDef_340 (k : ℕ) (y x : X) : ℂ := ∑' γ, term h j k y x γ

variable {h j n} (K : ConvexMeasureNs32 h j n)
include K
theorem ConvexMeasureNs32.mvpoly_poly_matrix_exists_lem_12 (γ : G) (x : X) : j γ x ≠ 0 := fun e => (K.pos x).ne' (by rw [← K.IsAbsExistsPred342 γ x, e, norm_zero, mul_zero])
theorem ConvexMeasureNs32.self (x : X) : rho h n x x = 1 := by
  have := mul_pos (K.pos x) (K.pos x)
  rw [rho, K.diag, Complex.norm_real, Real.norm_of_nonneg this.le, div_self this.ne']
theorem ConvexMeasureNs32.suppSumProdDef (x y : X) : 1 ≤ rho h n x y := by
  by_cases e : x = y
  · rw [e, K.self]
  · exact (K.one x y e).le
theorem ConvexMeasureNs32.coeff_ne_zero_of_val_lem (x y : X) : h x y ≠ 0 := fun e => by
  have := K.suppSumProdDef x y
  rw [rho, e, norm_zero, zero_div] at this
  exact absurd this (by norm_num)
theorem ConvexMeasureNs32.exp_norm_eq_lem_48 (k : ℕ) (y x : X) (γ : G) :
    ‖term h j k y x γ‖ * (n x * n y) ^ k = (rho h n (γ • x) y)⁻¹ ^ k := by
  have h1 := norm_pos_iff.2 (K.mvpoly_poly_matrix_exists_lem_12 γ x)
  have h2 := norm_pos_iff.2 (K.coeff_ne_zero_of_val_lem (γ • x) y)
  rw [term, norm_pow, ← mul_pow, norm_inv, norm_mul, rho, inv_div, ← K.IsAbsExistsPred342 γ x]
  congr 1
  field_simp
theorem ConvexMeasureNs32.schemes_curves_eq_lem_2 (k : ℕ) (y x : X) (δ : G) : sumDef_340 h j k y (δ • x) = j δ x ^ k * sumDef_340 h j k y x := by
  rw [sumDef_340, sumDef_340, ← tsum_mul_left, ← (Equiv.mulRight δ).tsum_eq fun γ => j δ x ^ k * term h j k y x γ]
  refine tsum_congr fun γ => ?_
  have := K.mvpoly_poly_matrix_exists_lem_12 δ x
  rw [Equiv.coe_mulRight, term, term, ← mul_pow, K.IsAbsPropPred42, mul_smul, ← mul_assoc, mul_inv _ (j δ x), mul_comm (j δ x),
    inv_mul_cancel_right₀ this]
theorem ConvexMeasureNs32.combinatorics_graph_exists_lem_156 (y : X) : ∃ (m : ℕ) (u : G → ℝ), Summable u ∧ ∀ (γ : G) x,
    (rho h n x y * rho h n (γ • x) y)⁻¹ ^ m ≤ u γ := by
  obtain ⟨C, c, hC⟩ := K.det_eq_lem_342
  obtain ⟨m, hm⟩ := K.sum y
  refine ⟨c * m, _, hm.mul_left (C ^ m), fun γ x => ?_⟩
  have h1 := K.suppSumProdDef (γ • y) y
  have h2 := mul_pos (one_pos.trans_le (K.suppSumProdDef x y)) (one_pos.trans_le (K.suppSumProdDef (γ • x) y))
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
  exact hC γ x y
theorem ConvexMeasureNs32.exp_norm_exists_lem_6 (y : X) : ∃ m : ℕ, ∀ R : ℝ, ∃ u : G → ℝ, Summable u ∧ ∀ k, m ≤ k → ∀ x, rho h n x y ≤ R → ∀ γ,
    ‖term h j k y x γ‖ * (n x * n y) ^ k ≤ u γ := by
  obtain ⟨m, u, hu, h1⟩ := K.combinatorics_graph_exists_lem_156 y
  refine ⟨m, fun R => ⟨_, hu.mul_left (R ^ m), fun k hk x hx γ => ?_⟩⟩
  have a1 := K.suppSumProdDef x y
  have a2 := K.suppSumProdDef (γ • x) y
  rw [K.exp_norm_eq_lem_48]
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ a2) hk).trans
    (le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hx m) (h1 γ x) (by positivity)
      (pow_nonneg (by linarith) m)))
  rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by linarith)]
theorem ConvexMeasureNs32.core_arithmetic_eq_lem_244 (y : X) : ∃ m : ℕ, ∀ k, m ≤ k → ∃ B : ℝ, ∀ x, ‖sumDef_340 h j k y x‖ * n x ^ k ≤ B := by
  obtain ⟨m, u, hu, h1⟩ := K.combinatorics_graph_exists_lem_156 y
  refine ⟨2 * m, fun k hk => ⟨(∑' γ, 2 ^ m * u γ) / n y ^ k, fun x => ?_⟩⟩
  have matrix_det_ne_zero_of_lin_indep_lem_4 : BddBelow (Set.range fun γ : G => rho h n (γ • x) y) := ⟨1, Set.forall_mem_range.2 fun γ => K.suppSumProdDef _ _⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => rho h n (γ • x) y) one_pos
  have p1 := K.pos (δ • x)
  have p2 := K.pos y
  have h2 : ∀ γ, ‖term h j k y (δ • x) γ * ((n (δ • x) * n y) ^ k : ℝ)‖ ≤ 2 ^ m * u γ := fun γ => by
    have a1 := K.suppSumProdDef (δ • x) y
    have a2 := K.suppSumProdDef (γ • δ • x) y
    have a3 := csInf_le matrix_det_ne_zero_of_lin_indep_lem_4 ⟨γ * δ, rfl⟩
    simp only [mul_smul] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.exp_norm_eq_lem_48]
    refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ a2) hk).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ (δ • x)) (by positivity)))
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded (hu.mul_left (2 ^ m)).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, term h j k y (δ • x) γ = _ from K.schemes_curves_eq_lem_2 k y x δ, norm_mul, norm_pow] at h3
  rw [le_div_iff₀ (by positivity), ← K.IsAbsExistsPred342 δ x]
  refine le_of_eq_of_le ?_ h3
  rw [mul_pow, mul_pow]
  ring
theorem ConvexMeasureNs32.fin (y : X) : Finite (MulAction.stabilizer G y) := by
  obtain ⟨m, hm⟩ := K.sum y
  refine Set.Finite.subset (hm.tendsto_cofinite_zero.eventually_lt_const one_pos) fun γ (hγ : γ • y = y) hh => ?_
  simp only [Set.mem_setOf_eq, hγ, K.self, inv_one, one_pow, lt_irrefl] at hh
open Classical in
theorem ConvexMeasureNs32.convexMeasureDef_2 (y x : X) (e : ℕ) (he : 0 < e) (hx : ∀ γ : G, γ • x = y → x = y ∧ j γ x ^ e = 1) :
    Tendsto (fun m => sumDef_340 h j (e * m) y x * ((n x * n y) ^ (e * m) : ℝ)) atTop
      (𝓝 (∑' γ : G, if γ • x = y then 1 else 0)) := by
  obtain ⟨m₀, hm⟩ := K.exp_norm_exists_lem_6 y
  obtain ⟨u, hu, h1⟩ := hm (rho h n x y)
  have p := mul_pos (K.pos x) (K.pos y)
  have mvpoly_poly_eq_lem_1152 : ∀ k γ, ‖term h j k y x γ * ((n x * n y) ^ k : ℝ)‖ = ‖term h j k y x γ‖ * (n x * n y) ^ k := fun k γ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [sumDef_340, ← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence hu (fun γ => ?_) ((eventually_ge_atTop m₀).mono fun m hm γ =>
    (mvpoly_poly_eq_lem_1152 _ γ).trans_le (h1 _ (hm.trans (Nat.le_mul_of_pos_left m he)) x le_rfl γ))
  split_ifs with a
  · obtain ⟨rfl, a1⟩ := hx γ a
    refine tendsto_const_nhds.congr fun m => ?_
    rw [term, a, K.diag, Complex.ofReal_pow, ← mul_pow, mul_inv, mul_right_comm,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 p.ne'), one_mul, pow_mul, inv_pow, a1, inv_one, one_pow]
  · have a1 := K.one _ _ a
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [mvpoly_poly_eq_lem_1152, K.exp_norm_eq_lem_48, pow_mul (rho h n _ _)⁻¹]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ a1) he.ne')
theorem ConvexMeasureNs32.matrix_dvd_lem_2 (y : X) : ∃ e₀ : ℕ, 0 < e₀ ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ e, 0 < e → e₀ ∣ e →
    Tendsto (fun m => sumDef_340 h j (e * m) y y * ((n y * n y) ^ (e * m) : ℝ)) atTop (𝓝 s) := by
  classical
  have := K.fin y
  have hf : (MulAction.stabilizer G y : Set G).Finite := Set.toFinite _
  let χ : MulAction.stabilizer G y →* ℂˣ := MonoidHom.mk' (fun γ => Units.mk0 (j γ y) (K.mvpoly_poly_matrix_exists_lem_12 _ _)) fun γ δ =>
    Units.ext ((K.IsAbsPropPred42 γ δ y).trans (by rw [δ.2]; rfl))
  refine ⟨Nat.card (MulAction.stabilizer G y), Nat.card_pos, _, ?_, fun e he ⟨d, hd⟩ => K.convexMeasureDef_2 y y e he fun γ hγ => ⟨rfl, ?_⟩⟩
  · rw [tsum_eq_sum (s := hf.toFinset) fun γ hγ => if_neg fun a : γ • y = y => hγ (hf.mem_toFinset.2 a),
      Finset.sum_congr rfl fun γ hγ => if_pos (show γ • y = y from hf.mem_toFinset.1 hγ), Finset.sum_const, nsmul_one]
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hf.mem_toFinset.2 (one_smul G y)))
  · have h1 := congrArg Units.val ((map_pow χ ⟨γ, hγ⟩ _).symm.trans ((congrArg χ pow_card_eq_one').trans (map_one χ)))
    rw [Units.val_pow_eq_pow_val] at h1
    rw [hd, pow_mul, show j γ y ^ _ = 1 from h1, one_pow]
theorem ConvexMeasureNs32.matrix_linear_ne_zero_of_matrix_lem_2 (y : X) : ∃ e : ℕ, 0 < e ∧ ∀ᶠ m in atTop, sumDef_340 h j (e * m) y y ≠ 0 := by
  obtain ⟨e, he, s, hs, h1⟩ := K.matrix_dvd_lem_2 y
  exact ⟨e, he, ((h1 e he dvd_rfl).eventually_ne hs).mono fun m hm => left_ne_zero_of_mul hm⟩
theorem ConvexMeasureNs32.sum_exists_lem_6 (y t : X) (polynomial_rings_le_lem_1006 : ∀ γ : G, γ • y ≠ t) : ∃ e : ℕ, 0 < e ∧ ∀ᶠ m in atTop,
    sumDef_340 h j (e * m) t t * sumDef_340 h j (e * m) y y - sumDef_340 h j (e * m) y t * sumDef_340 h j (e * m) t y ≠ 0 := by
  obtain ⟨e, he, s, hs, h1⟩ := K.matrix_dvd_lem_2 y
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, s', hs', h_eq_hyp_8490⟩ := K.matrix_dvd_lem_2 t
  have p := mul_pos he matrix_linear_eq_zero_lem_1192
  have h2 := K.convexMeasureDef_2 t y _ p fun γ a => absurd a (polynomial_rings_le_lem_1006 γ)
  have h3 := K.convexMeasureDef_2 y t _ p fun γ a => absurd (inv_smul_eq_iff.2 a.symm) (polynomial_rings_le_lem_1006 γ⁻¹)
  simp only [polynomial_rings_le_lem_1006, if_false, tsum_zero] at h2
  have h4 := ((h_eq_hyp_8490 _ p (dvd_mul_left _ _)).mul (h1 _ p (dvd_mul_right _ _))).sub (h3.mul h2)
  rw [mul_zero, sub_zero] at h4
  refine ⟨_, p, (h4.eventually_ne (mul_ne_zero hs' hs)).mono fun m hm e0 => hm ?_⟩
  push_cast
  simp only [mul_pow]
  linear_combination ((n t : ℂ) ^ (e * e' * m) * (n y : ℂ) ^ (e * e' * m)) ^ 2 * e0

end CoreArithmeticNs192.MatrixLinearNs1270
