import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs864CoreArithmetic3092
import Proofs.ComplexAnalytic.ComplexAnalyticNs208ComplexAnalyticMem

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic.Log2

open CoreArithmeticNs864 ComplexAnalyticNs208

variable {N M : ℕ}

private theorem mvpoly_poly_eq_lem_864 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (x : Space2 N) : MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : (m.sum fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, ← hd, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  ring

private theorem mvpoly_poly_eq_lem_712 (p : MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ fun x : Space2 N => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private theorem polynomial_rings_lt_lem_202 {x : Space2 N} (hx : x ≠ 0) : 0 < matrixNormSumDef x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem norm_le_lem_182 (c : ℂ) (v : Space2 N) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp [matrixNormSumDef, mul_pow, Finset.mul_sum]

private theorem polynomial_rings_le_lem_1180 (v : Space2 N) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def contNormDef (ρ : ℝ) (y x : Space2 N) : ℝ :=
  ρ * ‖star y ⬝ᵥ x‖ ^ 2 - matrixNormSumDef ((matrixNormSumDef y : ℂ) • x - (star y ⬝ᵥ x) • y)

private theorem cont_norm_eq_lem_2 (ρ : ℝ) (y : Space2 N) : Continuous (contNormDef ρ y) := by
  show Continuous fun x => contNormDef ρ y x
  simp only [contNormDef, matrixNormSumDef, dotProduct]
  fun_prop

private theorem norm_eq_lem_414 (ρ : ℝ) (y x : Space2 N) (c : ℂ) :
    contNormDef ρ y (c • x) = ‖c‖ ^ 2 * contNormDef ρ y x := by
  have h1 : (matrixNormSumDef y : ℂ) • (c • x) - (star y ⬝ᵥ (c • x)) • y =
      c • ((matrixNormSumDef y : ℂ) • x - (star y ⬝ᵥ x) • y) := by
    rw [dotProduct_smul, smul_eq_mul, smul_sub, smul_comm c (matrixNormSumDef y : ℂ) x, mul_smul]
  rw [contNormDef, contNormDef, h1, norm_le_lem_182, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

private theorem norm_eq_lem_274 (ρ : ℝ) (y : Space2 N) (c : ℂ) :
    contNormDef ρ y (c • y) = ρ * ‖c‖ ^ 2 * matrixNormSumDef y ^ 2 := by
  have h_step_hyp_19990 : star y ⬝ᵥ y = (matrixNormSumDef y : ℂ) := by
    simp [dotProduct, matrixNormSumDef, Complex.conj_mul']
  have h0 : (matrixNormSumDef y : ℂ) • (c • y) - (star y ⬝ᵥ (c • y)) • y = 0 := by
    rw [dotProduct_smul, h_step_hyp_19990, smul_smul, smul_eq_mul, mul_comm c, sub_self]
  rw [contNormDef, h0, dotProduct_smul, h_step_hyp_19990, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (polynomial_rings_le_lem_1180 y)]
  simp [matrixNormSumDef]
  ring

private theorem polynomial_rings_le_lem_1184 {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y x : Space2 N) : contNormDef ρ y x ≤ contNormDef ρ' y x := by
  unfold contNormDef
  gcongr

private theorem polynomial_rings_le_lem_1558 (u v : Space2 N) : matrixNormSumDef (u + v) ≤ 2 * matrixNormSumDef u + 2 * matrixNormSumDef v := by
  unfold matrixNormSumDef
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := norm_add_le (u i) (v i)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)]

private theorem norm_sum_le_lem_82 (v : Space2 N) : matrixNormSumDef v ≤ N * ‖v‖ ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private theorem sqrt_norm_le_lem_2 (v : Space2 N) : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private theorem polynomial_rings_ne_zero_lem_328 {y x : Space2 N} (hy : 0 < matrixNormSumDef y) {ρ : ℝ} (hρ : ρ ≤ matrixNormSumDef y / 4)
    (hx : 0 < contNormDef ρ y x) : star y ⬝ᵥ x ≠ 0 ∧ matrixNormSumDef ((star y ⬝ᵥ x)⁻¹ • x) ≤ 3 / matrixNormSumDef y ∧
      1 / (4 * matrixNormSumDef y) ≤ matrixNormSumDef ((star y ⬝ᵥ x)⁻¹ • x) := by
  unfold contNormDef at hx
  set l := star y ⬝ᵥ x with h_step_hyp_316
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    nlinarith [polynomial_rings_le_lem_1180 ((matrixNormSumDef y : ℂ) • x - (0 : ℂ) • y)]
  set Z := l⁻¹ • x
  set W := (matrixNormSumDef y : ℂ) • Z - y
  have hW : (matrixNormSumDef y : ℂ) • x - l • y = l • W := by
    ext i
    simp only [W, Z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < ‖l‖ ^ 2 := by positivity
  have h_lt_hyp_2096 : matrixNormSumDef W < ρ := by
    rw [hW, norm_le_lem_182] at hx
    nlinarith
  have h_step_hyp_15810 : matrixNormSumDef ((matrixNormSumDef y : ℂ) • Z) = matrixNormSumDef y ^ 2 * matrixNormSumDef Z := by
    rw [norm_le_lem_182, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have mvpoly_poly_ideal_exists_lem_42 := polynomial_rings_le_lem_1558 W y
  have hlo := polynomial_rings_le_lem_1558 ((matrixNormSumDef y : ℂ) • Z) (-W)
  rw [show W + y = (matrixNormSumDef y : ℂ) • Z by simp [W], h_step_hyp_15810] at mvpoly_poly_ideal_exists_lem_42
  rw [show (matrixNormSumDef y : ℂ) • Z + -W = y by simp [W], h_step_hyp_15810,
    show matrixNormSumDef (-W) = matrixNormSumDef W by simpa using norm_le_lem_182 (-1) W] at hlo
  have h0 := polynomial_rings_le_lem_1180 W
  refine ⟨hl, ?_, ?_⟩
  · rw [le_div_iff₀ hy]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

private theorem diff_on_diff_deriv_le_lem (hG : CoreArithmeticStruct482) {y : Space2 N} (hy : y ≠ 0) {ρ : ℝ}
    (hρ : ρ ≤ matrixNormSumDef y / 4) : ∃ K : ℝ, ∀ (X : ℂ → Space2 N) (s : ℝ), 0 < s → DifferentiableOn ℂ X (ball 0 s) →
      (∀ z ∈ ball (0 : ℂ) s, 0 < contNormDef ρ y (X z)) → matrixNormDef (X 0) (deriv X 0) ≤ K / s ^ 2 := by
  have hny : 0 < matrixNormSumDef y := polynomial_rings_lt_lem_202 hy
  refine ⟨48 * N, fun X s hs hX h_le_hyp_860 => ?_⟩
  set l : Space2 N → ℂ := fun x => star y ⬝ᵥ x with h_step_hyp_316
  have h_diff_hyp_84 : Differentiable ℂ l := by
    simp only [h_step_hyp_316, dotProduct]
    fun_prop
  set Z : ℂ → Space2 N := fun z => (l (X z))⁻¹ • X z with h_step_hyp_32496
  have hb := fun z hz => polynomial_rings_ne_zero_lem_328 hny hρ (h_le_hyp_860 z hz)
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have h_diff_on_diff_hyp_36 : DifferentiableOn ℂ (fun z => l (X z)) (ball 0 s) := h_diff_hyp_84.comp_differentiableOn hX
  have h_diff_on_diff_hyp_30 : DifferentiableOn ℂ Z (ball 0 s) :=
    (h_diff_on_diff_hyp_36.inv fun z hz => (hb z hz).1).smul hX
  have h_diff_hyp : DifferentiableAt ℂ Z 0 := h_diff_on_diff_hyp_30.differentiableAt (isOpen_ball.mem_nhds h0s)
  have h_ne_zero_hyp_608 : DifferentiableAt ℂ (fun z => l (X z)) 0 := h_diff_on_diff_hyp_36.differentiableAt (isOpen_ball.mem_nhds h0s)
  have heq : (fun z => l (X z) • Z z) =ᶠ[𝓝 0] X := by
    filter_upwards [isOpen_ball.mem_nhds h0s] with z hz
    simp only [Z]
    rw [smul_smul, mul_inv_cancel₀ (show l (X z) ≠ 0 from (hb z hz).1), one_smul]
  have diff_deriv_eq_lem_12 : deriv X 0 = l (X 0) • deriv Z 0 + deriv (fun z => l (X z)) 0 • Z 0 :=
    ((h_ne_zero_hyp_608.hasDerivAt.smul h_diff_hyp.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  have h_step_hyp_61424 : X 0 = l (X 0) • Z 0 := heq.eq_of_nhds.symm
  obtain ⟨hl, h_le_hyp_9636, h_step_hyp_38316⟩ := hb 0 h0s
  have h_lt_hyp_530 : 0 < matrixNormSumDef (Z 0) := lt_of_lt_of_le (by positivity) h_step_hyp_38316
  have hZne : Z 0 ≠ 0 := fun h => by simp [h, matrixNormSumDef] at h_lt_hyp_530
  obtain ⟨-, -, h_val_hyp_300, hinv⟩ := ((hG N 0).2 (Z 0) hZne).2 (deriv Z 0)
  have hf : matrixNormDef (X 0) (deriv X 0) = matrixNormDef (Z 0) (deriv Z 0) := by
    have h1 := hinv (l (X 0)) (deriv (fun z => l (X z)) 0) hl
    rw [← h_step_hyp_61424, ← diff_deriv_eq_lem_12] at h1
    exact h1
  set T := Real.sqrt (3 / matrixNormSumDef y)
  have det_eq_lem_132 : 0 < s / 2 := half_pos hs
  have h_step_hyp_48136 : closedBall (0 : ℂ) (s / 2) ⊆ ball 0 s := closedBall_subset_ball (half_lt_self hs)
  have polynomial_rings_eq_lem_148 : closure (ball (0 : ℂ) (s / 2)) ⊆ ball 0 s := by rwa [closure_ball _ det_eq_lem_132.ne']
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le det_eq_lem_132 (h_diff_on_diff_hyp_30.mono polynomial_rings_eq_lem_148).diffContOnCl
    (C := T) fun z hz => (sqrt_norm_le_lem_2 _).trans (Real.sqrt_le_sqrt
      (hb z (h_step_hyp_48136 (sphere_subset_closedBall hz))).2.1)
  have val_fld_6406 : T ^ 2 = 3 / matrixNormSumDef y := Real.sq_sqrt (by positivity)
  have has_deriv_eq_lem_62 : ‖deriv Z 0‖ ^ 2 ≤ (T / (s / 2)) ^ 2 := by gcongr
  have hN := norm_sum_le_lem_82 (deriv Z 0)
  have hfd := h_val_hyp_300
  rw [hf]
  calc matrixNormDef (Z 0) (deriv Z 0) ≤ matrixNormSumDef (deriv Z 0) / matrixNormSumDef (Z 0) := hfd
    _ ≤ matrixNormSumDef (deriv Z 0) * (4 * matrixNormSumDef y) := by
        rw [div_le_iff₀ h_lt_hyp_530]
        have := polynomial_rings_le_lem_1180 (deriv Z 0)
        rw [div_le_iff₀ (by positivity)] at h_step_hyp_38316
        nlinarith
    _ ≤ N * (T / (s / 2)) ^ 2 * (4 * matrixNormSumDef y) := by
        gcongr
        exact hN.trans (by gcongr)
    _ = 48 * N / s ^ 2 := by
        rw [div_pow, val_fld_6406]
        field_simp
        ring

private theorem polynomial_rings_eq_zero_lem_158 {x : Space2 N} (hx : matrixNormSumDef x = 0) : x = 0 := by
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hx i (Finset.mem_univ _)
  simpa using h

private theorem polynomial_rings_ne_zero_lem_486 (val_fld_4704 : IsMvpolyPolyCompactIffPred) {n : ℕ} {C : Cone N n} {x : Space2 N} (hx : x ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ • x ∈ C.matrix_linear_nonempty_lem_12 ∧ matrixNormSumDef (s⁻¹ • x) = 1 ∧ x = s • (s⁻¹ • x) := by
  have hpos := polynomial_rings_lt_lem_202 hx.1
  have hs : (Real.sqrt (matrixNormSumDef x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  refine ⟨Real.sqrt (matrixNormSumDef x), hs, (((val_fld_4704 N n C).2.2 x hx).1 _ (inv_ne_zero hs)).1, ?_, ?_⟩
  · rw [norm_le_lem_182, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem polynomial_rings_exists_of_closed_abs_lem (val_fld_4704 : IsMvpolyPolyCompactIffPred) {n : ℕ} {C : Cone N n} {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12)
    {Q : Space2 N → Prop} (hQ : IsClosed {x | Q x}) (hQs : ∀ x ∈ C.matrix_linear_nonempty_lem_12, ∀ c : ℂ, c ≠ 0 → Q (c • x) → Q x)
    (h_step_hyp_38968 : ∀ c : ℂ, c ≠ 0 → ¬ Q (c • y)) : ∃ ρ > 0, ∀ x ∈ C.matrix_linear_nonempty_lem_12, 0 ≤ contNormDef ρ y x → ¬ Q x := by
  set Z := {x ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef x = 1} ∩ {x | Q x} with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : IsCompact Z := (val_fld_4704 N n C).1.inter_right hQ
  set g : Space2 N → ℝ := fun x => matrixNormSumDef ((matrixNormSumDef y : ℂ) • x - (star y ⬝ᵥ x) • y) with h_step_hyp_50890
  set f : Space2 N → ℝ := fun x => ‖star y ⬝ᵥ x‖ ^ 2 with h_step_hyp_24744
  have h_step_hyp_20044 : ∀ ρ x, contNormDef ρ y x = ρ * f x - g x := fun ρ x => rfl
  have matrix_linear_mem_lem_2216 : Continuous g := by
    have h1 := cont_norm_eq_lem_2 0 y
    have : g = fun x => - contNormDef 0 y x := by funext x; simp [h_step_hyp_20044, f]
    rw [this]; exact h1.neg
  have hfc : Continuous f := by
    have h1 := (cont_norm_eq_lem_2 1 y).add matrix_linear_mem_lem_2216
    have : f = fun x => contNormDef 1 y x + g x := by funext x; simp [h_step_hyp_20044]
    rw [this]; exact h1
  have h_lt_hyp_1028 : ∀ x ∈ Z, 0 < g x := by
    rintro x ⟨⟨hx, hx1⟩, hQx⟩
    rcases (show (0 : ℝ) ≤ g x from Finset.sum_nonneg fun _ _ => by positivity).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := polynomial_rings_eq_zero_lem_158 h.symm
    have hny : (matrixNormSumDef y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (polynomial_rings_lt_lem_202 hy.1).ne'
    have hxy : x = ((matrixNormSumDef y : ℂ)⁻¹ * (star y ⬝ᵥ x)) • y := by
      rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hny, one_smul]
    have hc : (matrixNormSumDef y : ℂ)⁻¹ * (star y ⬝ᵥ x) ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hxy
      rw [hxy] at hx1
      simp [matrixNormSumDef] at hx1
    exact h_step_hyp_38968 _ hc (hxy ▸ hQx)
  obtain ⟨ρ, hρ, h_step_hyp_4080⟩ : ∃ ρ > 0, ∀ x ∈ Z, contNormDef ρ y x < 0 := by
    rcases Z.eq_empty_or_nonempty with hE | coeff_ne_zero_of_val_lem
    · exact ⟨1, one_pos, by simp [hE]⟩
    obtain ⟨wittSubspaceDef_836, hxm, artin_galois_exists_of_submodule_matrix_lem⟩ := IsConvexMeasureExistsPred82.exists_isMinOn coeff_ne_zero_of_val_lem matrix_linear_mem_lem_2216.continuousOn
    obtain ⟨xM, h_step_hyp_48178, hmax⟩ := IsConvexMeasureExistsPred82.exists_isMaxOn coeff_ne_zero_of_val_lem hfc.continuousOn
    have hm := h_lt_hyp_1028 wittSubspaceDef_836 hxm
    have hB : 0 ≤ f xM := by positivity
    refine ⟨g wittSubspaceDef_836 / (f xM + 1), by positivity, fun x hx => ?_⟩
    rw [h_step_hyp_20044]
    have h1 : f x ≤ f xM := hmax hx
    have h2 : g wittSubspaceDef_836 ≤ g x := artin_galois_exists_of_submodule_matrix_lem hx
    have h3 : g wittSubspaceDef_836 / (f xM + 1) * f x ≤ g wittSubspaceDef_836 / (f xM + 1) * f xM := by gcongr
    have h4 : g wittSubspaceDef_836 / (f xM + 1) * f xM < g wittSubspaceDef_836 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨ρ, hρ, fun x hx hw hQx => ?_⟩
  obtain ⟨s, hs, hx1, hn1, hxs⟩ := polynomial_rings_ne_zero_lem_486 val_fld_4704 hx
  have h_step_hyp_9322 : Q (s⁻¹ • x) := hQs _ hx1 s hs (hxs ▸ hQx)
  have hw1 := h_step_hyp_4080 _ ⟨⟨hx1, hn1⟩, h_step_hyp_9322⟩
  rw [hxs, norm_eq_lem_414] at hw
  have : 0 < ‖s‖ ^ 2 := by positivity
  nlinarith

private theorem polynomial_rings_prop_of_diff_lem_2 (val_fld_4704 : IsMvpolyPolyCompactIffPred) {n : ℕ} {C : Cone N n} {S Δ : Set (Space2 M)}
    (h_mem_hyp_4196 : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → c • p ∈ S) (h_step_hyp_3106 : IsPolynomialRingsExistsPred476 S Δ) {A : Space2 N → Space2 M} {d : ℕ}
    (hA : Differentiable ℂ A) (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (Space2 N)}
    (hU : IsOpen U) (h_step_hyp_146 : ∀ x ∈ C.matrix_linear_nonempty_lem_12 ∩ U, A x ∈ S) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hyU : y ∈ U)
    (h_step_hyp_58184 : A y ∉ Δ) {ρ : ℝ} (hρ : 0 < ρ) (h_le_hyp_860 : ∀ x ∈ C.matrix_linear_nonempty_lem_12, 0 ≤ contNormDef ρ y x → x ∈ U)
    (hinj : ∀ x ∈ C.matrix_linear_nonempty_lem_12, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y) :
    ∃ δ > 0, ∀ x ∈ C.matrix_linear_nonempty_lem_12, contNormDef ρ y x = 0 → ∀ c : ℂ, c ≠ 0 → ∀ L, Chain2 S L (A y) (c • A x) → δ ≤ L := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  set K := {x ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef x = 1} ∩ {x | contNormDef ρ y x = 0} with h_step_hyp_26958
  have hK : IsCompact K := (val_fld_4704 N n C).1.inter_right (isClosed_eq (cont_norm_eq_lem_2 ρ y) continuous_const)
  have hseq : ∀ k : ℕ, ∃ u ∈ K, ∃ L < 1 / ((k : ℝ) + 1), Chain2 S L (A y) (A u) := by
    intro k
    obtain ⟨x, hx, hw, c, hc, L, hL, h_le_hyp_12380⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, hx1, hn1, hxs⟩ := polynomial_rings_ne_zero_lem_486 val_fld_4704 hx
    refine ⟨s⁻¹ • x, ⟨⟨hx1, hn1⟩, ?_⟩, L, h_le_hyp_12380, ?_⟩
    · show contNormDef ρ y (s⁻¹ • x) = 0
      rw [norm_eq_lem_414, hw, mul_zero]
    · have h2 := core_arithmetic_prop_lem_3092 hL (inv_ne_zero (mul_ne_zero hc (pow_ne_zero d hs)))
      have e1 : (c * s ^ d)⁻¹ * c * s ^ d = 1 := by
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc (pow_ne_zero d hs))]
      rwa [hxs, hAs, smul_smul, smul_smul, e1, one_smul] at h2
  choose u hu L hL hch using hseq
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  have h_mem_hyp_3738 : xs ∈ C.matrix_linear_nonempty_lem_12 := hxs.1.1
  have h_mem_hyp_82 : xs ∈ U := h_le_hyp_860 xs h_mem_hyp_3738 (le_of_eq hxs.2.symm)
  have h_tendsto_hyp_30 : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝[C.matrix_linear_nonempty_lem_12] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun k => (hu (φ k)).1.1⟩
  have witt_subspace_eq_zero_lem_174 : ∀ ε > 0, ∃ L < ε, Chain2 S L (A y) (A xs) := by
    intro ε hε
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := h_tendsto_hyp_30.eventually (core_arithmetic_exists_of_diff_lem val_fld_4704 h_mem_hyp_4196 hA hAs hU h_step_hyp_146 h_mem_hyp_3738 h_mem_hyp_82 (half_pos hε))
    have h_step_hyp_47216 : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hε)
      refine Filter.eventually_atTop.2 ⟨k₀, fun k hk => lt_of_le_of_lt ?_ hk₀⟩
      have : (k₀ : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      gcongr
    obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and h_step_hyp_47216).exists
    obtain ⟨L', hL', h_eq_hyp_3726⟩ := (schemes_curves_mem_lem_272 1 one_ne_zero).2
    rw [one_smul] at h_eq_hyp_3726
    exact ⟨L (φ k) + L', by linarith [hL (φ k)], core_arithmetic_prop_lem_2508 (hch (φ k)) h_eq_hyp_3726⟩
  rcases h_step_hyp_3106 (A y) (h_step_hyp_146 y ⟨hy, hyU⟩) (A xs) (h_step_hyp_146 xs ⟨h_mem_hyp_3738, h_mem_hyp_82⟩) witt_subspace_eq_zero_lem_174 with ⟨c, hc⟩ | ⟨h_mem_hyp_2138, -⟩
  · obtain ⟨μ, hμ, h_norm_le_hyp_88⟩ := hinj xs h_mem_hyp_3738 h_mem_hyp_82 c hc
    have h1 : contNormDef ρ y xs = 0 := hxs.2
    rw [h_norm_le_hyp_88, norm_eq_lem_274] at h1
    have hny := polynomial_rings_lt_lem_202 hy.1
    have : 0 < ρ * ‖μ‖ ^ 2 * matrixNormSumDef y ^ 2 := by positivity
    linarith
  · exact h_step_hyp_58184 h_mem_hyp_2138

private theorem log_le_lem_150 {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < 1 ∧ ∀ s : ℝ, 0 ≤ s → s < ε → Real.log ((1 + s) / (1 - s)) < δ := by
  have hc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun s hs0 hs => ?_⟩
  have h1 := hε (x := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs.trans_le (min_le_left _ _))
  simp only [add_zero, sub_zero, div_one, Real.log_one, Real.dist_eq] at h1
  exact (le_abs_self _).trans_lt h1

private theorem polynomial_rings_mem_lem_632 (val_fld_4704 : IsMvpolyPolyCompactIffPred) {n : ℕ} (C : Pair N n) {x : Space2 N} (hx : x ∈ C.tot_deg_ne_zero_lem_2)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ C.tot_deg_ne_zero_lem_2 := by
  have hcx : c • x ∈ C.matrix_linear_nonempty_lem_12 := (((val_fld_4704 N n C.toCone).2.2 x hx.1).1 c hc).1
  refine ⟨hcx, ((C.fibre _ hcx).2.2.2.2).1 fun V hV => ?_⟩
  have hVx : C.ConvexMeasureConeNs6 x V := by
    have := (((val_fld_4704 N n C.toCone).2.2 (c • x) hcx).1 c⁻¹ (inv_ne_zero hc)).2 V hV
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨c', hc'⟩ := ((C.fibre x hx.1).2.2.2.2).2 hx.2 V hVx
  refine ⟨(c ^ C.e)⁻¹ • c', ?_⟩
  rw [← hc']
  funext l
  simp only [schemes_curves_prop_lem_8, Pi.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_864 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hce : c ^ C.e ≠ 0 := pow_ne_zero _ hc
  field_simp

theorem polynomial_rings_eq_lem_756 : IsCoreArithmeticEqPred2864 := by
  intro hG val_fld_4704 N n M e e' C S Δ a₀ b h hS0 h_mem_hyp_4196 h_step_hyp_3106 he hb ha hloc hab y hy hhy h_step_hyp_58184
  set A : Space2 N → Space2 M := fun x i => MvPolynomial.eval x (a₀ i) with h_step_hyp_60346
  set B : Space2 M → Space2 N := fun q l => MvPolynomial.eval q (b l) with h_step_hyp_21066
  have combinatoricsGraphDef_90 : Differentiable ℂ A := differentiable_pi.2 fun i => mvpoly_poly_eq_lem_712 (a₀ i)
  have hAs : ∀ (c : ℂ) x, A (c • x) = c ^ e' • A x := fun c x => funext fun i => by
    simp [A, mvpoly_poly_eq_lem_864 (ha i)]
  have hBs : ∀ (c : ℂ) q, B (c • q) = c ^ e • B q := fun c q => funext fun l => by
    simp [B, mvpoly_poly_eq_lem_864 (hb l)]
  have hBA : ∀ x ∈ C.matrix_linear_nonempty_lem_12, B (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [B, A] using hab x hx l
  have hB0 : B 0 = 0 := by
    have := hBs 0 0
    rwa [zero_smul, zero_pow he.ne', zero_smul] at this
  have h_mem_hyp_3880 : ∀ x ∈ C.tot_deg_ne_zero_lem_2, A x ∈ insert 0 S := by
    intro x hx
    obtain ⟨a, haS, hrel⟩ := hloc x hx
    by_cases h0 : A x = 0
    · exact Or.inl h0
    refine Or.inr (complex_analytic_mem_lem_130 hS0 h_mem_hyp_4196 haS h0 fun i j => ?_)
    simpa [A] using hrel x hx.1 i j
  set U : Set (Space2 N) := {x | MvPolynomial.eval x h ≠ 0} ∩ {x | ∃ l, MvPolynomial.eval x (C.idealAbsDef_24 l) ≠ 0}
    with h_step_hyp_7584
  have hU : IsOpen U := by
    refine (isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const).inter ?_
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have h_step_hyp_146 : ∀ x ∈ C.matrix_linear_nonempty_lem_12 ∩ U, A x ∈ S := by
    rintro x ⟨hx, hxU⟩
    rcases h_mem_hyp_3880 x ⟨hx, hxU.2⟩ with h0 | h0
    · exfalso
      have h1 := hBA x hx
      rw [show A x = 0 from h0, hB0] at h1
      exact smul_ne_zero hxU.1 hx.1 h1.symm
    · exact h0
  have h_mem_hyp_2430 : ∀ x ∈ C.matrix_linear_nonempty_lem_12, ∀ c : ℂ, c ≠ 0 → c • x ∈ C.matrix_linear_nonempty_lem_12 := fun x hx c hc =>
    (((val_fld_4704 N n C.toCone).2.2 x hx).1 c hc).1
  have hUs : ∀ x ∈ C.matrix_linear_nonempty_lem_12, ∀ c : ℂ, c ≠ 0 → x ∈ U → c • x ∈ U := by
    intro x hx c hc hxU
    refine ⟨fun hcx => ?_, (polynomial_rings_mem_lem_632 val_fld_4704 C ⟨hx, hxU.2⟩ hc).2⟩
    have h1 := hBA (c • x) (h_mem_hyp_2430 x hx c hc)
    rw [hAs, hBs, hBA x hx] at h1
    have h2 : MvPolynomial.eval (c • x) h = 0 := hcx
    rw [h2, zero_smul, smul_smul] at h1
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hxU.1) hx.1 h1
  have hyU : y ∈ U := ⟨hhy, hy.2⟩
  obtain ⟨ρ₁, h_le_hyp_12318, h_step_hyp_13342⟩ := polynomial_rings_exists_of_closed_abs_lem val_fld_4704 hy.1 (Q := fun x => x ∉ U) hU.isClosed_compl
    (fun x hx c hc hQ hxU => hQ (hUs x hx c hc hxU))
    (fun c hc hQ => hQ (hUs y hy.1 c hc hyU))
  have hny : 0 < matrixNormSumDef y := polynomial_rings_lt_lem_202 hy.1.1
  set ρ := min ρ₁ (matrixNormSumDef y / 4) with h_step_hyp_49854
  have h_lt_hyp_894 : 0 < ρ := lt_min h_le_hyp_12318 (by positivity)
  have h_le_hyp_860 : ∀ x ∈ C.matrix_linear_nonempty_lem_12, 0 ≤ contNormDef ρ y x → x ∈ U := fun x hx hw =>
    not_not.1 (h_step_hyp_13342 x hx (hw.trans (polynomial_rings_le_lem_1184 (min_le_left _ _) y x)))
  have hinj : ∀ x ∈ C.matrix_linear_nonempty_lem_12, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y := by
    intro x hx hxU c hc
    have h1 := hBA x hx
    rw [hc, hBs, hBA y hy.1, smul_smul] at h1
    refine ⟨(MvPolynomial.eval x h)⁻¹ * (c ^ e * MvPolynomial.eval y h), ?_, ?_⟩
    · rintro h0
      apply hx.1
      have h3 : c ^ e * MvPolynomial.eval y h = 0 :=
        (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hxU.1)
      have h2 : MvPolynomial.eval x h • x = 0 := by
        rw [← h1, h3, zero_smul]
      exact (smul_eq_zero.1 h2).resolve_left hxU.1
    · rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hxU.1, one_smul]
  obtain ⟨δ, hδ, h_step_hyp_12180⟩ := polynomial_rings_prop_of_diff_lem_2 val_fld_4704 h_mem_hyp_4196 h_step_hyp_3106 combinatoricsGraphDef_90 hAs hU h_step_hyp_146 hy.1 hyU h_step_hyp_58184 h_lt_hyp_894 h_le_hyp_860 hinj
  obtain ⟨ε, hε0, prop_fld_734, h_step_hyp_14168⟩ := log_le_lem_150 (half_pos hδ)
  obtain ⟨K, hK⟩ := diff_on_diff_deriv_le_lem hG hy.1.1 (min_le_right _ _)
  refine ⟨K / (ε / 2) ^ 2, ?_⟩
  have hwy : 0 < contNormDef ρ y y := by
    have h1 := norm_eq_lem_274 ρ y 1
    rw [one_smul, norm_one] at h1
    rw [h1]
    positivity
  have h_eventually_hyp_10 : ∀ᶠ x in 𝓝 y, 0 < contNormDef ρ y x :=
    (cont_norm_eq_lem_2 ρ y).continuousAt.eventually (lt_mem_nhds hwy)
  have h_eq_hyp_6872 := core_arithmetic_exists_of_diff_lem val_fld_4704 h_mem_hyp_4196 combinatoricsGraphDef_90 hAs hU h_step_hyp_146 hy.1 hyU (half_pos hδ)
  rw [eventually_nhdsWithin_iff] at h_eq_hyp_6872
  filter_upwards [h_eventually_hyp_10, h_eq_hyp_6872] with x hx1 hx2
  intro X hX h_step_hyp_61424
  have h_mem_hyp_1338 : x ∈ C.matrix_linear_nonempty_lem_12 := h_step_hyp_61424 ▸ (hX.2 0 (mem_ball_self one_pos)).1
  set F : ℂ → Space2 M := fun z => A (X z) with h_step_hyp_33128
  have hF : DifferentiableOn ℂ F (ball 0 1) := combinatoricsGraphDef_90.comp_differentiableOn hX.1
  have h_mem_hyp_3848 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S := fun z hz => h_mem_hyp_3880 _ (hX.2 z hz)
  have h_mem_hyp_2856 : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → Space2 M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i := by
    intro z hz
    obtain ⟨a, haS, hrel⟩ := hloc (X z) (hX.2 z hz)
    have matrix_det_le_of_cont_lem : Differentiable ℂ fun x : Space2 N => fun i => MvPolynomial.eval x (a i) :=
      differentiable_pi.2 fun i => mvpoly_poly_eq_lem_712 (a i)
    refine ⟨fun ζ i => MvPolynomial.eval (X ζ) (a i),
      matrix_det_le_of_cont_lem.continuous.continuousAt.comp (hX.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)), haS, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    intro i j
    simpa [F, A] using hrel (X ζ) (hX.2 ζ hζ).1 i j
  have h_mem_hyp_4092 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ U → F z ≠ 0 := fun z hz h_mem_hyp_1992 h0 =>
    hS0 (h0 ▸ h_step_hyp_146 (X z) ⟨(hX.2 z hz).1, h_mem_hyp_1992⟩)
  have hxU : x ∈ U := h_le_hyp_860 x h_mem_hyp_1338 hx1.le
  have hF0 : F 0 ≠ 0 := h_mem_hyp_4092 0 (mem_ball_self one_pos) (h_step_hyp_61424 ▸ hxU)
  obtain ⟨G, h_eq_hyp_7670, h_step_hyp_45194, h_le_hyp_14450⟩ := complex_analytic_ne_zero_of_diff_on_diff_lem hS0 h_mem_hyp_4196 hF h_mem_hyp_3848 h_mem_hyp_2856 hF0 (r := 1 / 2) (by norm_num)
  have h_lt_hyp_1670 : ε / 2 < 1 / 2 := by linarith
  have core_arithmetic_prop_lem_2620 : ∀ z ∈ ball (0 : ℂ) (ε / 2), 0 < contNormDef ρ y (X z) := by
    intro z hz
    by_contra hle'
    have hle := not_lt.1 hle'
    have matrix_linear_eq_lem_13028 : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) • z) ∈ ball (0 : ℂ) (ε / 2) := by
      intro t ht
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < ε / 2 := by rw [one_mul]; exact hz
    have hsub : ball (0 : ℂ) (ε / 2) ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hcont : ContinuousOn (fun t : ℝ => contNormDef ρ y (X ((t : ℂ) • z))) (Icc 0 1) := by
      refine (cont_norm_eq_lem_2 ρ y).comp_continuousOn ?_
      refine (hX.1.continuousOn.mono hsub).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z).continuousOn
        (fun t ht => matrix_linear_eq_lem_13028 t ht)
    have h_mem_hyp_1056 : (0 : ℝ) ∈ Icc (contNormDef ρ y (X (((1 : ℝ) : ℂ) • z))) (contNormDef ρ y (X (((0 : ℝ) : ℂ) • z))) := by
      refine ⟨by simpa using hle, ?_⟩
      simpa [h_step_hyp_61424] using hx1.le
    obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' zero_le_one hcont h_mem_hyp_1056
    set w : ℂ := (t : ℂ) • z with h_step_hyp_24272
    have hw : w ∈ ball (0 : ℂ) (ε / 2) := matrix_linear_eq_lem_13028 t ht
    have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
    have h_mem_hyp_2092 : X w ∈ C.matrix_linear_nonempty_lem_12 := (hX.2 w hw1).1
    have h_mem_hyp_2694 : X w ∈ U := h_le_hyp_860 _ h_mem_hyp_2092 (le_of_eq hwt.symm)
    obtain ⟨mvpolyPolyDef_574, h_step_hyp_22396, h_eq_hyp_838⟩ := h_le_hyp_14450 w (ball_subset_ball h_lt_hyp_1670.le hw) (h_mem_hyp_4092 w hw1 h_mem_hyp_2694)
    obtain ⟨c0, hc0, h_ne_zero_hyp_1506⟩ := h_le_hyp_14450 0 (mem_ball_self (by norm_num)) hF0
    obtain ⟨L₁, hL₁, hch₁⟩ := (hx2 h_mem_hyp_1338 c0 hc0).1
    have mvpoly_poly_coeff_eq_lem_106 : ∀ z' ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * z' ∈ ball (0 : ℂ) (1 / 2) := by
      intro z' hz'
      rw [mem_ball_zero_iff] at hz' ⊢
      rw [norm_mul]
      norm_num
      linarith
    have hD : DifferentiableOn ℂ (fun z' => G ((1 / 2 : ℂ) * z')) (ball 0 1) :=
      h_eq_hyp_7670.comp (by fun_prop) mvpoly_poly_coeff_eq_lem_106
    have h_mem_hyp_3828 : ∀ z' ∈ ball (0 : ℂ) 1, G ((1 / 2 : ℂ) * z') ∈ S := fun z' hz' => h_step_hyp_45194 _ (mvpoly_poly_coeff_eq_lem_106 z' hz')
    have core_arithmetic_exists_lem_718 : ‖(2 : ℂ) * w‖ < ε := by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul]
      norm_num
      linarith
    have hch₂ := log_norm_prop_of_diff_on_diff_lem (fun z' => G ((1 / 2 : ℂ) * z')) hD h_mem_hyp_3828 (a := 2 * w) (c := 1)
      (core_arithmetic_exists_lem_718.trans prop_fld_734) one_ne_zero
    have hD0 : G ((1 / 2 : ℂ) * 0) = c0 • A x := by
      rw [mul_zero, h_ne_zero_hyp_1506]
      simp [F, h_step_hyp_61424]
    have h_eq_hyp_8248 : (1 : ℂ) • G ((1 / 2 : ℂ) * (2 * w)) = mvpolyPolyDef_574 • A (X w) := by
      rw [one_smul, show (1 / 2 : ℂ) * (2 * w) = w by ring, h_eq_hyp_838]
    rw [hD0, h_eq_hyp_8248] at hch₂
    have hch := core_arithmetic_prop_lem_2508 hch₁ hch₂
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_12180 (X w) h_mem_hyp_2092 hwt mvpolyPolyDef_574 h_step_hyp_22396 _ hch
    have diff_on_diff_exists_lem_8 := h_step_hyp_14168 ‖(2 : ℂ) * w‖ (norm_nonneg _) core_arithmetic_exists_lem_718
    linarith
  have hXs : DifferentiableOn ℂ X (ball 0 (ε / 2)) := hX.1.mono (ball_subset_ball (by linarith))
  have := hK X (ε / 2) (by positivity) hXs core_arithmetic_prop_lem_2620
  rwa [h_step_hyp_61424] at this

end Arithmetic2.Hyperbolic.Log2
