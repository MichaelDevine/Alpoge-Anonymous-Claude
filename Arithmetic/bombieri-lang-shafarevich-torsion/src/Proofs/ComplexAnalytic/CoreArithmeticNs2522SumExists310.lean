import Proofs.AbelianHeights.CoreArithmeticNs2522SumProdEqPart2
import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 PolynomialRingsNs410 MvPolynomial Filter Topology
open private sum_eq_lem_364 abelian_heights_ne_zero_lem_16 from Proofs.AbelianHeights.CoreArithmeticNs2522SumProdEqPart2

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem sum_exists_lem_310 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : MatrixLinearNs1568 (Fin g) N → MatrixLinearNs1568 (Fin g) N,
    (∀ b, core_arithmetic_nonempty_lem N Ω 0 (w b) ≠ 0) ∧ ∀ (b : MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N), ∃ (u : MatrixLinearNs1568 (Fin g) 2 → ℂ)
      (t : _ → (MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N) × MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (core_arithmetic_nonempty_lem N Ω (x + y) b.1 * core_arithmetic_nonempty_lem N Ω 0 (w b.1) * (core_arithmetic_nonempty_lem N Ω (x - y) b.2 * core_arithmetic_nonempty_lem N Ω 0 (w b.2))) =
        ∑ d, u d * (core_arithmetic_nonempty_lem N Ω y (t d).1.1 * core_arithmetic_nonempty_lem N Ω y (t d).1.2 *
          (core_arithmetic_nonempty_lem N Ω x (t d).2.1 * core_arithmetic_nonempty_lem N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (core_arithmetic_eq_lem_118 N) fun l l' => by rw [core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, smul_add, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118]).range
  have mem (b : MatrixLinearNs1568 (Fin g) N) : IsConvexMeasureExistsPred2 b ∈ S := ⟨up b, (witt_eq_of_prime_lem_20 b).symm⟩
  have det_eq_lem_278 (p : MatrixLinearNs1568 (Fin g) 2) : (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, witt_eq_of_prime_lem_20, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : MatrixLinearNs1568 (Fin g) 2) : IsConvexMeasureExistsPred2 p = (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p + (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p := by module
  have two (p : MatrixLinearNs1568 (Fin g) 2) : IsConvexMeasureExistsPred2 p ∈ S := double p ▸ add_mem (det_eq_lem_278 p) (det_eq_lem_278 p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : MatrixLinearNs1568 (Fin g) N), IsOfFinOrder u ∧
      ∀ a, mvpoly_poly_eq_lem_4 1 β (CoreArithmeticNs1748 Ω) a = u * core_arithmetic_nonempty_lem N Ω a r := hβ.elim fun l e => e ▸ abelian_heights_exists_lem_100 h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : MatrixLinearNs1568 (Fin g) N => abelian_heights_ne_zero_lem_16 h (IsConvexMeasureExistsPred2 b)
  choose v w core_arithmetic_eq_lem_15176 e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b + IsConvexMeasureExistsPred2 (p b)) = v b * core_arithmetic_nonempty_lem N Ω 0 (w b) := by simpa [mvpoly_poly_eq_lem_4, sym, torus_fourier_ne_zero_lem] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (core_arithmetic_eq_lem_15176 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := sum_eq_lem_364 h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, IsConvexMeasureExistsPred2 b₁ + IsConvexMeasureExistsPred2 b₂ + (IsConvexMeasureExistsPred2 b₁ + IsConvexMeasureExistsPred2 (p b₁)) + (IsConvexMeasureExistsPred2 b₂ + IsConvexMeasureExistsPred2 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (det_eq_lem_278 (p b₁)) (det_eq_lem_278 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : MatrixLinearNs1568 (Fin g) 2) : β - σ + IsConvexMeasureExistsPred2 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose tensorLiouvilleDef_56 r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((combinatorics_graph_prop_lem_1286 (c d)).mul (core_arithmetic_prop_lem_2496 (matrix_linear_exists_lem_354 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))),
    fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← witt_subspace_ne_zero_lem_248 h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem witt_subspace_exists_of_inf_place_fin_place_lem_2 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ}
    {a : V (Fin g)} {x y : MatrixLinearNs1568 (Fin g) N → L} (hx : PolynomialRingsRepresentsNs i x (core_arithmetic_nonempty_lem N Ω a)) (hy : PolynomialRingsRepresentsNs i y (core_arithmetic_nonempty_lem N Ω 0)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ), ∀ n : ℕ, ∃ z, PolynomialRingsRepresentsNs j z (core_arithmetic_nonempty_lem N Ω (n • a)) := by
  obtain ⟨w, w₀, law⟩ := sum_exists_lem_310 h N₀ hN
  choose u t fin law using law
  obtain ⟨K, _, _, j, f, -, v, hf, -, core_arithmetic_eq_lem_15176⟩ := artin_galois_mem_lem_324 i i (x := fun s : _ × _ => u s.1 s.2) fun s =>
    let ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (fin s.1 s.2)
    .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨κ, inf_place_fld_8, hx⟩ := hx
  obtain ⟨μ, μ₀, hy⟩ := hy
  refine ⟨K, _, ‹_›, j, Nat.twoStepInduction ⟨f ∘ y, μ, μ₀, by simp [hy, funext_iff, hf]⟩
    ⟨f ∘ x, κ, inf_place_fld_8, by simp [hx, funext_iff, hf]⟩ ?_⟩
  rintro n - ⟨z, ν, h_step_hyp_23374, hz⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ hN)) N₀ (n • a))
  have c₀ := mul_ne_zero hc (w₀ c)
  have m₀ : 2 ^ g * μ ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) μ₀
  refine ⟨fun b => (∑ d, v ((b, c), d) * (f (x (t (b, c) d).1.1) * f (x (t (b, c) d).1.2) *
    (z (t (b, c) d).2.1 * z (t (b, c) d).2.2))) / f (y (w b)), κ ^ 2 * ν ^ 2 / (2 ^ g * μ * _),
    div_ne_zero (by positivity) (mul_ne_zero m₀ c₀), funext fun b => ?_⟩
  have e := law (b, c) ((n + 1) • a) a
  have b₀ := w₀ b
  rw [← succ_nsmul, succ_nsmul a n, add_sub_cancel_right, ← succ_nsmul, hz, hx, congrFun hy (w b)] at e
  rw [hy] at b₀
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul, map_div₀, map_sum, map_mul, core_arithmetic_eq_lem_15176, hf] at e b₀ ⊢
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero m₀ c₀) (right_ne_zero_of_mul b₀)),
    Finset.mul_sum]
  exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))

theorem complex_analytic_ne_zero_of_diff_lem (h : MatrixLinearNs1282 Ω) : ∃ φ : MatrixLinearNs1568 (Fin g) N → (Fin g → ℂ) → ℂ, (∀ b, Differentiable ℂ (φ b)) ∧
    ∀ a, ∃ c : ℂ, c ≠ 0 ∧ core_arithmetic_nonempty_lem N Ω a = c • fun b => φ b (convex_measure_exists_lem_240 Ω a) := by
  choose φ d e using fun b : MatrixLinearNs1568 (Fin g) N => h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h (IsConvexMeasureExistsPred2 b)
  refine ⟨φ, d, fun a => ⟨_, matrix_linear_ne_zero_lem_362 ((1 : ℝ) * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)), funext fun b => ?_⟩⟩
  rw [witt_subspace_ne_zero_lem_248 h, e, Pi.smul_apply, smul_eq_mul]

theorem mvpoly_poly_eq_zero_lem_190 {ι : Type} {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) {c : ℂ} (c₀ : c ≠ 0)
    (v : ι → ℂ) : eval (c • v) Q = 0 ↔ eval v Q = 0 := by
  simpa using PolynomialRingsRepresentsNs.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (i := RingHom.id ℂ) ⟨c, c₀, rfl⟩ hQ

private theorem complex_analytic_ne_zero_lem_16 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (a : V (Fin g)) (l) :
    ∃ c : ℂ, c ≠ 0 ∧ core_arithmetic_nonempty_lem N Ω a = c • core_arithmetic_nonempty_lem N Ω (a + polynomial_rings_ne_zero_of_matrix_abs_lem ((N : ℤ) • l)) := by
  have n : (-1 : ℂ) ^ (((N : ℤ) • l).1 ⬝ᵥ ((N : ℤ) • l).2) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨_, div_ne_zero (matrix_linear_ne_zero_lem_362 (sym (polynomial_rings_ne_zero_of_matrix_abs_lem ((N : ℤ) • l)) a)) n, funext fun b => ?_⟩
  have e := congrFun (h.complex_analytic_eq_lem_544 ((N : ℤ) • l)) (a + IsConvexMeasureExistsPred2 b)
  have s : sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem ((N : ℤ) • l)) = sym (polynomial_rings_ne_zero_of_matrix_abs_lem (up b)) (polynomial_rings_ne_zero_of_matrix_abs_lem l) := by
    rw [witt_eq_of_prime_lem_20, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_lem_7888, matrix_linear_eq_lem_5380, Int.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 N₀)]
  simp only [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e ⊢
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_assoc, mul_comm (CoreArithmeticNs1748 _ _), ← e, add_right_comm, ← mul_assoc, ← mul_assoc,
    ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, eq_comm, complex_analytic_exists_lem_2 ((up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1)]
  rw [matrix_linear_eq_lem_9632, matrix_linear_eq_lem_9632, matrix_linear_eq_zero_lem_214 _ (IsConvexMeasureExistsPred2 b), s, matrix_linear_eq_lem_4696]
  push_cast
  ring

theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_16 {Ω : Matrix (Fin 1) (Fin 1) ℂ} (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) {a : V (Fin 1)} (ha : ¬ IsRat a)
    {Q : MvPolynomial (MatrixLinearNs1568 (Fin 1) N) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j : ℕ, eval (core_arithmetic_nonempty_lem N Ω (j • a)) Q = 0) (x) : eval (core_arithmetic_nonempty_lem N Ω x) Q = 0 := by
  obtain ⟨φ, d, e⟩ := complex_analytic_ne_zero_of_diff_lem (N := N) h
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  let G (w : ℂ) := eval (fun b => φ b fun _ => w) Q
  have hG : ∀ x, G (P x 0) = 0 ↔ eval (core_arithmetic_nonempty_lem N Ω x) Q = 0 := fun x => by
    obtain ⟨c, c₀, k⟩ := e x
    rw [k, mvpoly_poly_eq_zero_lem_190 hQ c₀, ← hP, show P x = fun _ => P x 0 from funext fun i => by rw [Subsingleton.elim i 0]]
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ G Set.univ := by
    refine fun w _ => Differentiable.analyticAt ?_ w
    simp only [G, eval_eq']
    exact .fun_sum fun _ _ => .const_mul (.fun_finsetProd fun b _ => ((d b).comp (by fun_prop)).pow _) _
  have N₁ : (0 : ℝ) < N := by positivity
  have cut : ∀ r : ℝ, ‖r + ((N : ℤ) • -⌊r / N⌋ : ℤ)‖ ≤ N := fun r => by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_le]
    push_cast
    constructor <;> linarith [Int.sub_floor_div_mul_nonneg r N₁, Int.sub_floor_div_mul_lt r N₁]
  choose l hl using fun j : ℕ => show ∃ l, j • a + polynomial_rings_ne_zero_of_matrix_abs_lem ((N : ℤ) • l) ∈ Metric.closedBall 0 (N : ℝ) from
    ⟨(fun i => -⌊(j • a).1 i / N⌋, fun i => -⌊(j • a).2 i / N⌋), mem_closedBall_zero_iff.2 (max_le
      ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _) ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _))⟩
  have inj : Function.Injective fun j : ℕ => P (j • a + polynomial_rings_ne_zero_of_matrix_abs_lem ((N : ℤ) • l j)) 0 :=
    Function.Injective.of_lt_imp_ne fun j k lt q => ha ⟨k - j, (N : ℤ) • l j - (N : ℤ) • l k, by omega, by
      have := P.injective (funext fun i => Subsingleton.elim 0 i ▸ q)
      rw [Nat.cast_smul_eq_nsmul, sub_nsmul _ lt.le, eq_sub_of_add_eq this, neg_sub, ← sub_sub,
        add_sub, add_sub_cancel]
      ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩
  obtain ⟨w, -, acc⟩ := (Set.infinite_range_of_injective inj).exists_accPt_of_subset_isCompact
    ((isCompact_closedBall (0 : V (Fin 1)) N).image (f := fun x => P x 0) (by fun_prop))
    (Set.range_subset_iff.2 fun j => ⟨_, hl j, rfl⟩)
  refine (hG x).1 (matrix_linear_eq_lem_6810.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
    ((accPt_iff_frequently_nhdsNE.1 acc).mono ?_) trivial)
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, c₀, k⟩ := complex_analytic_ne_zero_lem_16 h N₀ (j • a) (l j)
  rw [hG, ← mvpoly_poly_eq_zero_lem_190 hQ c₀, ← k, zero]

end CoreArithmeticNs2522
