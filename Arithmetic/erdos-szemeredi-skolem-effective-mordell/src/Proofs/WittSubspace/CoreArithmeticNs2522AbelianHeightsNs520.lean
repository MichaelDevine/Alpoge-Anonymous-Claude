import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44
import Proofs.ComplexAnalytic.KAbsNeZero

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure AbelianHeightsNs520 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  artin_galois_prop_lem_1672 : ComplexAnalyticNs154 Ω k F
  period : ∀ l, mvpoly_poly_eq_lem_4 k ((N : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F

omit [DecidableEq ν] in
theorem core_arithmetic_eq_lem_7336 (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ artinGaloisDef_132 a.2 =
      artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • convex_measure_exists_lem_240 Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + artinGaloisDef_132 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + artinGaloisDef_132 a.1 := by funext i; simp [artinGaloisDef_132, two_mul]
  rw [e₁, e₂, convex_measure_exists_lem_240]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, matrix_linear_eq_lem_12170 h (artinGaloisDef_132 a.1) L]
  ring

omit [DecidableEq ν] in
theorem witt_subspace_ne_zero_lem_248 (h : MatrixLinearNs1282 Ω) (a : V ν) (b : MatrixLinearNs1568 ν N) : core_arithmetic_nonempty_lem N Ω a b = mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) a := by
  simp only [core_arithmetic_nonempty_lem, matrixDef_10, of_apply, mvpoly_poly_eq_lem_4, mvpoly_poly_ideal_eq_zero_lem_10, CoreArithmeticNs1748, matrixLinearDef_20, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← matrix_linear_eq_lem_4958]
  exact tsum_congr fun l => by rw [core_arithmetic_eq_lem_7336 h.1 (a + IsConvexMeasureExistsPred2 b) fun i => l i]

theorem abs_ne_zero_lem_314 (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : core_arithmetic_nonempty_lem N Ω a ≠ 0 := by
  have e : core_arithmetic_nonempty_lem N Ω a = suppCoeffDef N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [witt_subspace_ne_zero_lem_248 h, CoreArithmeticNs1168.K.suppCoeffDef, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.abelian_heights_ne_zero_lem_360 hN N₀ _

theorem witt_subspace_eq_lem_2652 (h : MatrixLinearNs1282 Ω) (hN : Even N) (b : MatrixLinearNs1568 ν N) : AbelianHeightsNs520 N Ω 1 fun a => core_arithmetic_nonempty_lem N Ω a b := by
  simp only [witt_subspace_ne_zero_lem_248 h]
  refine ⟨by simpa using h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h (IsConvexMeasureExistsPred2 b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := matrix_linear_exists_lem_1284 b
  obtain ⟨j, hj⟩ := hN
  have e := complex_analytic_eq_lem_326 h (IsConvexMeasureExistsPred2 b) a ((N : ℤ) • l)
  rw [matrix_linear_eq_zero_lem_1018, Int.cast_natCast, matrix_linear_eq_lem_7888, ← matrix_linear_eq_lem_5380 (IsConvexMeasureExistsPred2 b), hu, matrix_linear_eq_lem_4696, ← artin_galois_ne_zero_lem_124] at e
  rw [mvpoly_poly_eq_lem_4, e, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, complex_analytic_exists_lem_2 (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), torus_fourier_ne_zero_lem, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace AbelianHeightsNs520

section
omit [DecidableEq ν]

theorem const (c : ℂ) : AbelianHeightsNs520 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [torus_fourier_ne_zero_lem]⟩, fun l => funext fun a => by simp [mvpoly_poly_eq_lem_4, torus_fourier_ne_zero_lem]⟩

theorem mvpoly_poly_eq_lem_20 : AbelianHeightsNs520 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [mvpoly_poly_eq_lem_4]⟩

theorem mul (hF : AbelianHeightsNs520 N Ω k F) (hG : AbelianHeightsNs520 N Ω k' G) : AbelianHeightsNs520 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.artin_galois_prop_lem_1672
  obtain ⟨g, g₁, g₂⟩ := hG.artin_galois_prop_lem_1672
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, artin_galois_eq_lem_10166]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [mvpoly_poly_eq_lem_4, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, artin_galois_eq_lem_10166]
    ring

theorem sum_prod_mem_of_mvpoly_poly_lem {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, AbelianHeightsNs520 N Ω (d i) (F i)) :
    AbelianHeightsNs520 N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : AbelianHeightsNs520 N Ω k F) (n : ℕ) : AbelianHeightsNs520 N Ω (n * k) (F ^ n) := by
  simpa using sum_prod_mem_of_mvpoly_poly_lem (Finset.range n) fun _ _ => hF

end

theorem add (hF : AbelianHeightsNs520 N Ω k F) (hG : AbelianHeightsNs520 N Ω k G) : AbelianHeightsNs520 N Ω k (F + G) :=
  ⟨hF.artin_galois_prop_lem_1672.add hG.artin_galois_prop_lem_1672, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [mvpoly_poly_eq_lem_4, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, AbelianHeightsNs520 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : AbelianHeightsNs520 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) mvpoly_poly_eq_lem_20 fun d hd => ?_
  have := (const (Q.coeff d)).mul (sum_prod_mem_of_mvpoly_poly_lem d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem abs_prod_ne_zero_lem (h : MatrixLinearNs1282 Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, AbelianHeightsNs520 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).artin_galois_prop_lem_1672.core_arithmetic_ne_zero_lem_12 h (sum_prod_mem_of_mvpoly_poly_lem s fun j hj => hF j (by simp [hj])).artin_galois_prop_lem_1672 (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem card_le_of_matrix_lem_2 (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, AbelianHeightsNs520 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.abs_le_lem_20 (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).artin_galois_prop_lem_1672
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [mvpoly_poly_eq_lem_4, smul_add, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end AbelianHeightsNs520

theorem artin_galois_lt_lem_900 (h : MatrixLinearNs1282 Ω) (hN : Even N) {σ : Type} (f : σ → MatrixLinearNs1568 ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : AbelianHeightsNs520 N Ω k fun a => eval (core_arithmetic_nonempty_lem N Ω a ∘ f) Q :=
  AbelianHeightsNs520.eval (w := 1) (fun v => witt_subspace_eq_lem_2652 h hN (f v)) hQ

theorem mvpoly_poly_sum_exists_lem_16 (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → MatrixLinearNs1568 ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (core_arithmetic_nonempty_lem N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (AbelianHeightsNs520.card_le_of_matrix_lem_2 h hN N₀ k₀ (fun i => artin_galois_lt_lem_900 h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem witt_subspace_exists_of_mvpoly_poly_lem_12 (h : MatrixLinearNs1282 Ω) (hN : Even N) {σ : Type} (f : σ → MatrixLinearNs1568 ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (core_arithmetic_nonempty_lem N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (core_arithmetic_nonempty_lem N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (core_arithmetic_nonempty_lem N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (artin_galois_lt_lem_900 h hN f hQ).artin_galois_prop_lem_1672.core_arithmetic_ne_zero_lem_12 h (artin_galois_lt_lem_900 h hN f hQ').artin_galois_prop_lem_1672
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end CoreArithmeticNs2522
