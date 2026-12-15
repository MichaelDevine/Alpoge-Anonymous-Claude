import Proofs.ComplexAnalytic.ConvexMeasureNs386LinearRecurrenceLe
import Proofs.ComplexAnalytic.MatrixLinearNs1428ProdNeZero
import Proofs.ComplexAnalytic.PPolynomialRingsNs712

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ConvexMeasureNs386
open Matrix Complex MvPolynomial Filter Topology MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open OptimalSubvarieties.MatrixLinearNs1428.P (exp_le_lem_56)

def ex (A : Set ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {F | ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ A, 0 < u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)}
  mul_mem' := fun ⟨C, a, h⟩ ⟨C', a', h'⟩ => ⟨C * C' + (C + C'), by positivity, fun u m p => by
    refine ((norm_mul_le _ _).trans (mul_le_mul (h u m p) (h' u m p) (norm_nonneg _) (by positivity))).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul]
    exact mul_le_mul (le_add_of_nonneg_right (add_nonneg a a')) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg a a')) p.le)) (Real.exp_pos _).le (by positivity)⟩
  add_mem' := fun ⟨C, a, h⟩ ⟨C', a', h'⟩ => ⟨C + C', add_nonneg a a', fun u m p => by
    refine ((norm_add_le _ _).trans (add_le_add (h u m p) (h' u m p))).trans ?_
    rw [add_mul C C' (Real.exp _)]
    gcongr
    exacts [le_add_of_nonneg_right a', le_add_of_nonneg_left a]⟩
  algebraMap_mem' := fun t => ⟨‖t‖, norm_nonneg _, fun u _ p =>
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))⟩
def matrix_linear_le_lem_32 : Set ℂ := {u | |u.re| ≤ 1 ∧ 1 ≤ u.im}
variable {A : Set ℂ} {F F' : ℂ → ℂ}
theorem norm_abs_le_of_exp_lem {C : ℝ} (h : ∀ u ∈ A, 0 < u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)) : F ∈ ex A :=
  ⟨|C|, abs_nonneg _, fun u m p => (h u m p).trans (exp_le_lem_56 (le_abs_self C) (abs_nonneg C) p.le)⟩
theorem combinatorics_graph_le_lem_722 (h : F' ∈ ex A) (e : ∀ u ∈ A, 0 < u.im → ‖F u‖ ≤ ‖F' u‖) : F ∈ ex A :=
  h.imp fun _ h => ⟨h.1, fun u m p => (e u m p).trans (h.2 u m p)⟩
theorem polynomial_rings_iff_of_norm_lem {f : ℂ → ℝ} (h : (fun u => (f u : ℂ)) ∈ ex A) (e : ∀ u ∈ A, 0 < u.im → ‖F u‖ ≤ f u) : F ∈ ex A :=
  combinatorics_graph_le_lem_722 h fun u m p => (e u m p).trans ((le_abs_self _).trans_eq (norm_real _).symm)
theorem norm_iff_lem_88 : F ∈ ex matrix_linear_le_lem_32 ↔ AbelianHeightsNs380 F :=
  ⟨fun ⟨C, _, h⟩ => ⟨C, fun u a b => h u ⟨a, b⟩ (one_pos.trans_le b)⟩, fun ⟨_, h⟩ => norm_abs_le_of_exp_lem fun u a _ => h u a.1 a.2⟩
theorem norm_iff_lem_24 {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} : (fun u => (‖f u‖ : ℂ)) ∈ ex A ↔ ∀ i, (fun u => f u i) ∈ ex A :=
  ⟨fun h i => polynomial_rings_iff_of_norm_lem h fun u _ _ => norm_le_pi_norm (f u) i, fun h => polynomial_rings_iff_of_norm_lem (f := fun u => ∑ i, ‖f u i‖) (by
    simp only [ofReal_sum, ← Finset.sum_fn]
    exact sum_mem fun i _ => combinatorics_graph_le_lem_722 (h i) fun u _ _ => by simp) fun u _ _ => by
      rw [norm_real, norm_norm]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (fun j _ => norm_nonneg (f u j)) (Finset.mem_univ i)⟩
theorem artin_galois_le_lem_42 {u : ℂ} (a : |u.re| ≤ 1) (b : 1 / 2 ≤ u.im) : ackermannBound u ≤ 13 * u.im := by
  rw [ackermannBound, div_le_iff₀ (by linarith), Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, I_re, I_im]
  nlinarith [abs_le.1 a, sq_le_one_iff_abs_le_one u.re]
theorem mvpoly_poly_le_lem_120 : (fun u => (ackermannBound u : ℂ)) ∈ ex matrix_linear_le_lem_32 := norm_abs_le_of_exp_lem (C := 13) fun u a p => by
  rw [norm_real, Real.norm_of_nonneg (show 0 ≤ ackermannBound u from div_nonneg (sq_nonneg _) p.le)]
  exact (artin_galois_le_lem_42 a.1 (by linarith [a.2])).trans (by nlinarith [Real.add_one_le_exp (13 * u.im)])
theorem core_arithmetic_iff_lem_114 {T d : Type} {R : Subalgebra ℂ (T → ℂ)} {a : T → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, eval_X]; exact R.mul_mem a (h i)
section
variable {T a b c : Type} [Fintype a] [Fintype b] {R : Subalgebra ℂ (T → ℂ)} {f f' : T → Matrix a b ℂ}
omit [Fintype a] [Fintype b] in
theorem ComplexAnalyticNs166.artinGaloisDef_934 (h : ComplexAnalyticNs166 R f) (i j) : (fun z => f z i j) ∈ R := h (entryLinearMap ℂ ℂ i j)
theorem ComplexAnalyticNs166.matrixDef (h : ∀ i j, (fun z => f z i j) ∈ R) : ComplexAnalyticNs166 R f := by classical exact .coreArithmeticDef_34 fun i => .coreArithmeticDef_34 fun j => .convexMeasureDef_16 (h i j)
theorem ComplexAnalyticNs166.mul {g : T → Matrix b c ℂ} (h : ComplexAnalyticNs166 R f) (h' : ComplexAnalyticNs166 R g) : ComplexAnalyticNs166 R fun z => f z * g z := h.matrix_linear_eq_lem_10708 h' (mulLinearMap ℂ)
theorem ComplexAnalyticNs166.mvpoly_poly_eq_lem_4 (h : ComplexAnalyticNs166 R f) : ComplexAnalyticNs166 R fun z => (f z)ᵀ := .matrixDef fun i j => h.artinGaloisDef_934 j i
variable {E : Type} [AddCommGroup E] [Module ℂ E]
theorem ComplexAnalyticNs166.smul {f : T → E} (h : ComplexAnalyticNs166 R f) (t : ℂ) : ComplexAnalyticNs166 R fun z => t • f z := h.matrix_linear_prop_of_mvpoly_poly_lem_16 (t • LinearMap.id)
theorem ComplexAnalyticNs166.core_arithmetic_prop_lem_12 {f f' : T → E} (h : ComplexAnalyticNs166 R f) (h' : ComplexAnalyticNs166 R f') : ComplexAnalyticNs166 R fun z => f z - f' z := fun φ => by
  simp only [map_sub]; exact R.sub_mem (h φ) (h' φ)
theorem ComplexAnalyticNs166.IsSumPrimeExistsPred2 {f f' : ℂ → E} (h : ComplexAnalyticNs166 (ex A) f) (e : ∀ u ∈ MatrixLinearNs4, f' u = f u) : ComplexAnalyticNs166 (ex A) f' :=
  fun φ => combinatorics_graph_le_lem_722 (h φ) fun u _ p => by rw [e u p]
end
theorem diff_on_diff_exists_lem_8 (a : DifferentiableOn ℂ F MatrixLinearNs4) (n : ∀ u ∈ MatrixLinearNs4, F u ≠ 0) :
    ∃ k, DifferentiableOn ℂ k MatrixLinearNs4 ∧ ∀ u ∈ MatrixLinearNs4, F u = exp (I * k u) := by
  have b : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 ∧ I * (1 + z) / (1 - z) ∈ MatrixLinearNs4 := fun z m => by
    rw [mem_ball_zero_iff] at m
    have e : 1 - z ≠ 0 := fun e => by simp [← sub_eq_zero.1 e] at m
    refine ⟨e, show 0 < im _ from ?_⟩
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_apply] at m
    rw [div_im, ← sub_div]
    exact div_pos (by simp; nlinarith) (normSq_pos.2 e)
  have c : ∀ u ∈ MatrixLinearNs4, u + I ≠ 0 ∧ (u - I) / (u + I) ∈ Metric.ball (0 : ℂ) 1 := fun u (m : 0 < u.im) => by
    have e : u + I ≠ 0 := fun e => by have := congrArg im e; simp at this; linarith
    refine ⟨e, ?_⟩
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 e), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, normSq_apply, normSq_apply]
    simp; nlinarith
  have d : DifferentiableOn ℂ (fun z => F (I * (1 + z) / (1 - z))) (Metric.ball 0 1) :=
    a.comp (DifferentiableOn.div (by fun_prop) (by fun_prop) fun z m => (b z m).1) fun z m => (b z m).2
  generalize e : (fun z => F (I * (1 + z) / (1 - z))) = G at d
  have n' : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z ≠ 0 := fun z m => e ▸ n _ (b z m).2
  obtain ⟨L, l⟩ := ((d.deriv Metric.isOpen_ball).div d n').isExactOn_ball
  have p : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun z => G z * exp (-L z)) 0 z := fun z m => by
    convert (d.hasDerivAt (Metric.isOpen_ball.mem_nhds m)).fun_mul (l z m).fun_neg.cexp using 1
    simp only [Pi.div_apply]
    field_simp [n' z m]
    ring
  obtain ⟨t, q⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected
    (fun z m => (p z m).differentiableAt.differentiableWithinAt) fun z m => (p z m).deriv
  refine ⟨fun u => -I * (log t + L ((u - I) / (u + I))), .const_mul (.const_add _ (DifferentiableOn.comp
    (fun z m => (l z m).differentiableAt.differentiableWithinAt) (DifferentiableOn.div (by fun_prop) (by fun_prop) fun u m => (c u m).1)
      fun u m => (c u m).2)) _, fun u m => ?_⟩
  have i := q _ (c u m).2
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, exp_add, exp_log (i ▸ mul_ne_zero (n' _ (c u m).2) (exp_ne_zero _)), ← i,
    mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, ← e]
  refine congrArg F (eq_div_of_mul_eq (b _ (c u m).2).1 ?_)
  field_simp [(c u m).1]
  ring
theorem polynomial_rings_mem_of_diff_on_diff_lem (linear_recurrence_eq_lem_320 : IsDiffOnDiffNormLePred8) (a : DifferentiableOn ℂ F MatrixLinearNs4) (n : ∀ u ∈ MatrixLinearNs4, F u ≠ 0) {C : ℝ} {c : ℕ} (h : ∀ u ∈ MatrixLinearNs4, ‖F u‖ ≤ C * ackermannBound u ^ c) :
    (fun u => (F u)⁻¹) ∈ ex matrix_linear_le_lem_32 := by
  have s : ∀ u ∈ MatrixLinearNs4, u + I / 2 ∈ MatrixLinearNs4 := fun u (m : 0 < u.im) => show 0 < (u + I / 2).im by simp; linarith
  have w : ∀ u ∈ MatrixLinearNs4, 1 ≤ ‖2 * (u + I) ^ 2‖ ^ c ∧ ‖((|C| + 1 : ℝ) : ℂ) * (2 * (u + I) ^ 2) ^ c‖ = (|C| + 1) * ‖2 * (u + I) ^ 2‖ ^ c :=
    fun u (m : 0 < u.im) => ⟨one_le_pow₀ (by
      rw [norm_mul, norm_pow, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re]), by
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity)]⟩
  have w' : ∀ u ∈ MatrixLinearNs4, 1 ≤ ‖((|C| + 1 : ℝ) : ℂ) * (2 * (u + I) ^ 2) ^ c‖ := fun u m =>
    (w u m).2 ▸ one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (abs_nonneg C)) (w u m).1
  obtain ⟨k, d, e⟩ := diff_on_diff_exists_lem_8 (F := fun u => F (u + I / 2) / (((|C| + 1 : ℝ) : ℂ) * (2 * (u + I / 2 + I) ^ 2) ^ c))
    ((a.comp (by fun_prop) s).div (by fun_prop) fun u m => norm_pos_iff.1 (one_pos.trans_le (w' _ (s u m))))
    fun u m => div_ne_zero (n _ (s u m)) (norm_pos_iff.1 (one_pos.trans_le (w' _ (s u m))))
  replace e := fun u m => (norm_div _ _).symm.trans ((congrArg norm (e u m)).trans (norm_exp _))
  simp only [I_mul_re] at e
  have p : Set.MapsTo k MatrixLinearNs4 MatrixLinearNs4 := fun u (m : 0 < u.im) => neg_lt_zero.1 (Real.exp_lt_one_iff.1 (by
    rw [← e u m, div_lt_one (one_pos.trans_le (w' _ (s u m))), (w _ (s u m)).2, add_mul, one_mul]
    refine ((h _ (s u m)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (s u m).le) ?_ c)
      (pow_nonneg (div_nonneg (sq_nonneg _) (s u m).le) c) (abs_nonneg C))).trans_lt (lt_add_of_pos_right _ (one_pos.trans_le (w _ (s u m)).1))
    rw [div_le_iff₀ (s u m), norm_mul, norm_pow]
    simp; nlinarith [sq_nonneg ‖u + I / 2 + I‖]))
  have polynomial_rings_eq_lem_4420 : 0 < (k I).im := p (show 0 < I.im by simp)
  refine norm_abs_le_of_exp_lem (C := 1 + 13 * (k I).im) fun u m m' => ?_
  have b : 1 / 2 ≤ (u - I / 2).im := by simp; linarith [m.2]
  have m₁ : u - I / 2 ∈ MatrixLinearNs4 := lt_of_lt_of_le one_half_pos b
  have i := e _ m₁
  have j := ((le_abs_self _).trans (abs_im_le_norm _)).trans (linear_recurrence_eq_lem_320 k d p _ m₁).2
  have l := artin_galois_le_lem_42 (u := u - I / 2) (by simpa using m.1) b
  rw [sub_add_cancel, div_eq_iff (one_pos.trans_le (w' u m')).ne'] at i
  rw [norm_inv, i, mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
  refine mul_le_mul ((inv_le_one_of_one_le₀ (w' u m')).trans (by linarith)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  simp at j l
  nlinarith

theorem mvpoly_poly_prod_ne_zero_lem_2 {κ κ' : Type} (j : κ' ↪ κ) {𝒰 : Finset κ} {𝒰' : Finset κ'} (h : 𝒰'.map j ⊆ 𝒰) :
    ∃ Q : Option κ' → MvPolynomial (Option κ) ℂ, ∀ (T T' : Type) (θ : T → κ → ℂ) (θ' : T' → κ' → ℂ) z z' c (s : ℂ), c ∈ 𝒰' →
      (∀ k, θ z (j k) = θ' z' k * s) → ∏ k ∈ 𝒰, θ z k ≠ 0 → cardProdDef θ' c 𝒰' z' = fun o => eval (cardProdDef θ (j c) 𝒰 z) (Q o) := by
  classical
  refine ⟨fun o => o.elim (X none * ∏ k ∈ 𝒰 \ 𝒰'.map j, X (some k)) fun k => X (some (j k)), fun T T' θ θ' z z' c s m e n => ?_⟩
  have n' := Finset.prod_ne_zero_iff.1 n _ (h (Finset.mem_map_of_mem j m))
  rw [e, mul_ne_zero_iff] at n'
  funext o
  rcases o with _ | k
  · rw [← Finset.prod_sdiff h, mul_ne_zero_iff] at n
    simp only [cardProdDef, Option.elim, map_mul, map_prod, eval_X, MatrixLinearNs2372.F.linear_recurrence_le_lem, ← Finset.prod_sdiff h, ← Finset.card_sdiff_add_card_eq_card h,
      Finset.prod_div_distrib, Finset.prod_const, Finset.prod_map, e, Finset.prod_mul_distrib, Finset.card_map, pow_add, mul_pow]
    field_simp [n.1, n'.1, n'.2]
  · simp only [cardProdDef, Option.elim, eval_X, MatrixLinearNs2372.F.linear_recurrence_le_lem, e, mul_div_mul_right _ _ n'.2]
theorem mvpoly_poly_tot_deg_le_lem_236 {σ σ' m m' : Type} [Fintype σ] [Fintype σ'] [Fintype m] [Fintype m'] {x : (σ → ℂ) → m → ℂ} {i : (σ → ℂ) → σ' → ℂ}
    {x' : (σ' → ℂ) → m' → ℂ} {Q : m' → MvPolynomial m ℂ} {v z} (a : AnalyticAt ℂ x v) (b : AnalyticAt ℂ i v) (c : AnalyticAt ℂ x' (i v))
    (e : ∀ᶠ y in 𝓝 v, x' (i y) = fun o => eval (x y) (Q o)) (j : ∃ f : σ' → m', Function.Injective (fderiv ℂ (fun y p => x' y (f p)) (i v)))
    (h : fderiv ℂ x v z = 0) : fderiv ℂ i v z = 0 := by
  obtain ⟨f, j⟩ := j
  have h1 := log_card_sum_le_lem (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 c (f p)) (log_card_sum_le_lem b (poly_eq_lem_2 v z) (by simp)) (by simp)
  have h2 := log_card_sum_le_lem (φ := fun y p => eval y (Q (f p))) (p := x v) (analyticAt_pi_iff.2 fun p => P.mvpoly_poly_eq_lem_680 analyticAt_id _)
    (log_card_sum_le_lem a (poly_eq_lem_2 v z) (by simp)) (by simp)
  rw [h, map_zero] at h2
  exact j ((h1.unique (h2.congr_of_eventuallyEq (((tendsto_has_deriv_deriv_eq_lem v z).eventually e).mono fun t e => funext fun p => congrFun e (f p)))).trans
    (map_zero _).symm)
end MixedShimura.ConvexMeasureNs386
