import Proofs.ComplexAnalytic.TorusFourierNs22AbsNeZero
import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ}
    {F G : MatrixStruct42 ν → ℂ}

structure AbelianHeightsNs520 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : MatrixStruct42 ν → ℂ) : Prop where
  artin_galois_prop_lem_1672 : ComplexAnalyticNs112 Ω k F
  period : ∀ l, complex_analytic_prop_lem_48 k ((N : ℝ) • wittSubspaceDef_170 l) F = F

omit [DecidableEq ν] in
theorem core_arithmetic_eq_lem_7336 (h : Ω.IsSymm) (a : MatrixStruct42 ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i =>
      2 * L i + a.1 i) ⬝ᵥ matrixDef_856 a.2 =
      matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • matrixDef_640 Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + matrixDef_856 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + matrixDef_856 a.1 := by
    funext i; simp [matrixDef_856, two_mul]
  rw [e₁, e₂, matrixDef_640]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul,
    matrix_linear_eq_of_matrix_lem_204 h (matrixDef_856 a.1) L]
  ring

omit [DecidableEq ν] in
theorem witt_subspace_eq_lem_3402 (h : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 ν) (b : CoreArithmeticStruct10 ν N) :
    core_arithmetic_nonempty_lem N Ω a b = complex_analytic_prop_lem_48 1 (matrixDef_680 b) (matrixDef_518 Ω) a := by
  simp only [core_arithmetic_nonempty_lem, matrixDef_10, of_apply, complex_analytic_prop_lem_48, matrixSumMatrixDef_26, matrixDef_518, matrixSumMatrixDef_28, Option.elim,
    one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← matrix_linear_eq_lem_13108]
  exact tsum_congr fun l => by rw [core_arithmetic_eq_lem_7336 h.1 (a + matrixDef_680 b) fun i => l i]

theorem abs_ne_zero_lem_314 (h : ComplexAnalyticNs12 Ω) (hN : Even N) (N₀ : N ≠ 0) (a : MatrixStruct42 ν) :
    core_arithmetic_nonempty_lem N Ω a ≠ 0 := by
  have e : core_arithmetic_nonempty_lem N Ω a = combinatoricsGraphDef_348 N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [witt_subspace_eq_lem_3402 h, combinatoricsGraphDef_348, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.complex_analytic_ne_zero_lem_2 hN N₀ _

theorem witt_subspace_eq_lem_2652 (h : ComplexAnalyticNs12 Ω) (hN : Even N) (b : CoreArithmeticStruct10 ν N) :
    AbelianHeightsNs520 N Ω 1 fun a => core_arithmetic_nonempty_lem N Ω a b := by
  simp only [witt_subspace_eq_lem_3402 h]
  refine ⟨by simpa using h.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h (matrixDef_680
    b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := core_arithmetic_exists_lem_294 b
  obtain ⟨j, hj⟩ := hN
  have e := complex_analytic_eq_lem_72 h (matrixDef_680 b) a ((N : ℤ) • l)
  rw [core_arithmetic_eq_zero_lem_986, Int.cast_natCast, core_arithmetic_eq_lem_21946,
    ← core_arithmetic_eq_lem_12668 (matrixDef_680 b), hu, core_arithmetic_eq_lem_18276,
    ← core_arithmetic_eq_lem_17550] at e
  rw [complex_analytic_prop_lem_48, e, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108,
    core_arithmetic_eq_lem_5658 (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), matrix_linear_ne_zero_lem_794, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace AbelianHeightsNs520

section
omit [DecidableEq ν]

theorem const (c : ℂ) : AbelianHeightsNs520 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [matrix_linear_ne_zero_lem_794]⟩, fun l => funext fun a => by
    simp [complex_analytic_prop_lem_48, matrix_linear_ne_zero_lem_794]⟩

theorem mvpoly_poly_eq_lem_20 : AbelianHeightsNs520 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [complex_analytic_prop_lem_48]⟩

theorem mul (hF : AbelianHeightsNs520 N Ω k F) (hG : AbelianHeightsNs520 N Ω k' G) :
    AbelianHeightsNs520 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.artin_galois_prop_lem_1672
  obtain ⟨g, g₁, g₂⟩ := hG.artin_galois_prop_lem_1672
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, matrix_linear_eq_lem_13108]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [complex_analytic_prop_lem_48, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, matrix_linear_eq_lem_13108]
    ring

theorem sum_prod_mem_of_mvpoly_poly_lem {α : Type} (s : Finset α) {d : α → ℕ} {F : α → MatrixStruct42 ν → ℂ} (hF : ∀ i ∈ s,
    AbelianHeightsNs520 N Ω (d i) (F i)) :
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
    simp only [complex_analytic_prop_lem_48, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : MatrixStruct42 ν → σ → ℂ} (hx : ∀ v,
    AbelianHeightsNs520 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) :
      AbelianHeightsNs520 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) mvpoly_poly_eq_lem_20 fun d hd => ?_
  have := (const (Q.coeff d)).mul (sum_prod_mem_of_mvpoly_poly_lem d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem abs_prod_ne_zero_lem (h : ComplexAnalyticNs12 Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α →
    MatrixStruct42 ν → ℂ}
    (hF : ∀ i ∈ s, AbelianHeightsNs520 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).artin_galois_prop_lem_1672.core_arithmetic_ne_zero_lem_12 h (sum_prod_mem_of_mvpoly_poly_lem s fun j hj => hF j (by simp [hj])).artin_galois_prop_lem_1672 (F₀ i (by
      simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem card_le_of_matrix_lem_2 (h : ComplexAnalyticNs12 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type}
    [Fintype α] {F : α → MatrixStruct42 ν → ℂ}
    (hF : ∀ i, AbelianHeightsNs520 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.card_le_of_lin_indep_lem_10 (F := fun i a => F i ((N : ℝ) • a)) (by
    positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).artin_galois_prop_lem_1672
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, matrix_linear_eq_lem_10492, Prod.smul_fst, matrix_linear_eq_lem_13950, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _),
        one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [complex_analytic_prop_lem_48, smul_add, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end AbelianHeightsNs520

theorem artin_galois_lt_lem_900 (h : ComplexAnalyticNs12 Ω) (hN : Even N) {σ : Type} (f : σ →
    CoreArithmeticStruct10 ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : AbelianHeightsNs520 N Ω k fun a => eval (core_arithmetic_nonempty_lem N Ω a ∘ f) Q :=
  AbelianHeightsNs520.eval (w := 1) (fun v => witt_subspace_eq_lem_2652 h hN (f v)) hQ

theorem witt_subspace_exists_of_mvpoly_poly_lem_12 (h : ComplexAnalyticNs12 Ω) (hN : Even N) {σ : Type} (f : σ →
    CoreArithmeticStruct10 ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (core_arithmetic_nonempty_lem N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (core_arithmetic_nonempty_lem N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (core_arithmetic_nonempty_lem N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (artin_galois_lt_lem_900 h hN f hQ).artin_galois_prop_lem_1672.core_arithmetic_ne_zero_lem_12 h
    (artin_galois_lt_lem_900 h hN f hQ').artin_galois_prop_lem_1672
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ}
    {F G G' : MatrixStruct42 ν → ℂ}

structure CoreArithmeticNs2230 (m : ℕ) (Ω : Matrix ν ν ℂ) (G : MatrixStruct42 ν → ℂ) : Prop where
  artin_galois_prop_lem_1672 : ComplexAnalyticNs112 Ω 1 G
  period : ∀ l, complex_analytic_prop_lem_48 1 ((m : ℝ) • wittSubspaceDef_170 l) G = G
  prop_fld_1674 : ∀ u, complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 (u, 0)) G = G

theorem witt_subspace_eq_lem_2584 (l l' : (ν → ℤ) × (ν → ℤ)) (G : MatrixStruct42 ν → ℂ) :
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) (complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l') G) = complex_analytic_prop_lem_48 1
      (wittSubspaceDef_170 l') (complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) G) := by
  rw [complex_analytic_eq_lem_106, complex_analytic_eq_lem_106, add_comm,
    core_arithmetic_eq_zero_lem_1002 (wittSubspaceDef_170 l), core_arithmetic_eq_lem_18276,
    core_arithmetic_eq_lem_5658 (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem CoreArithmeticNs2230.core_arithmetic_eq_zero_lem_1010 [NeZero m] (hG : CoreArithmeticNs2230 m Ω G) (h : ComplexAnalyticNs12 Ω)
    (hm : Even m) {b : CoreArithmeticStruct10 ν m}
    (hb : IsSubmoduleIffPred22 b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_20392 h hm hG.artin_galois_prop_lem_1672 hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 (Pi.single i 1, 0)) (IsSubmoduleIffPred22 b G) = IsSubmoduleIffPred22 b G := by
    rw [IsSubmoduleIffPred22, sum_mem_lem_1808]
    exact Finset.sum_congr rfl fun c _ => by
      rw [coreArithmeticDef_124, core_arithmetic_eq_lem_356, core_arithmetic_eq_lem_356,
        witt_subspace_eq_lem_2584, hG.prop_fld_1674]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [complex_analytic_prop_lem_48, Pi.smul_apply, complex_analytic_eq_lem_72 h, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul] at e₁
  have e₂ : wittSubspaceDef_304 ((1 : ℝ) * wittSubspaceDef_82 (wittSubspaceDef_170 (Pi.single i 1, 0)) w) * wittSubspaceDef_304
    (-(wittSubspaceDef_82 (wittSubspaceDef_170 (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← matrix_linear_eq_lem_13108, Complex.ofReal_one, one_mul, add_neg_cancel, matrix_linear_ne_zero_lem_794]
  obtain ⟨z, hz⟩ :=
    complex_analytic_eq_lem_766 (r := wittSubspaceDef_82 (matrixDef_680 b)
    (wittSubspaceDef_170 (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - wittSubspaceDef_304 ((2 * wittSubspaceDef_82 (matrixDef_680 b)
      (wittSubspaceDef_170 (Pi.single i 1, 0)) : ℝ) :
      ℂ) * c * complex_analytic_prop_lem_48 1 (matrixDef_680 b) (matrixDef_518 Ω) w * e₂))
  rw [complex_analytic_eq_lem_194] at hz
  simp only [wittSubspaceDef_82, dotProduct_zero, dotProduct_single, mul_one, zero_sub,
    matrixDef_680] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem CoreArithmeticNs2230.core_arithmetic_eq_zero_lem_4 (hG : CoreArithmeticNs2230 m Ω G) (hG' : CoreArithmeticNs2230 m Ω G')
    (h : ComplexAnalyticNs12 Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) :
      G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (CoreArithmeticStruct10 ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((card_eq_of_sum_lem_8 (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_20392 h hm hG.artin_galois_prop_lem_1672 hG.period b
  have hP : ∀ u : ν → ℤ, IsSubmoduleIffPred22 b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [IsSubmoduleIffPred22, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : MatrixStruct42 ν) + wittSubspaceDef_170 (coreArithmeticDef_2590 d) =
        (fun i => (((u + (m : ℤ) • (coreArithmeticDef_2590 d).1) i : ℤ) : ℝ) / m, fun i =>
          ((coreArithmeticDef_2590 d).2 i : ℝ)) := by
      ext i
      · simp only [wittSubspaceDef_170, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [wittSubspaceDef_170]
    simp only [coreArithmeticDef_124, complex_analytic_prop_lem_48, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (card_eq_of_sum_lem_8 (m := m) (F := G')) 0).symm.trans
    ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := core_arithmetic_eq_lem_20392 h hm hG'.artin_galois_prop_lem_1672 hG'.period b'
  have e : ((fun i => ((coreArithmeticDef_2590 b').1 - (coreArithmeticDef_2590 b).1) i / m,
    0) : MatrixStruct42 ν) + matrixDef_680 b = 0 + matrixDef_680 b' := by
    ext i
    · simp [matrixDef_680, coreArithmeticDef_2590, sub_div]
    · simp [matrixDef_680, hG.core_arithmetic_eq_zero_lem_1010 h hm hb, hG'.core_arithmetic_eq_zero_lem_1010 h hm (Function.ne_iff.2 ⟨0,
        hb'⟩)]
  have e' := hP ((coreArithmeticDef_2590 b').1 - (coreArithmeticDef_2590 b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, complex_analytic_prop_lem_48, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb),
    mul_eq_zero_iff_left (matrix_linear_ne_zero_lem_250 _)] at e'
  rw [hc', Pi.smul_apply, complex_analytic_prop_lem_48, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem AbelianHeightsNs520.core_arithmetic_eq_lem_5744 (hF : AbelianHeightsNs520 N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    CoreArithmeticNs2230 (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a =>
      F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : MatrixStruct42 ν) l,
    ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • wittSubspaceDef_170 l →
      (complex_analytic_prop_lem_48 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a =>
        F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [complex_analytic_prop_lem_48, wittSubspaceDef_82, Prod.fst_add, Prod.snd_add, smul_add,
        Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.artin_galois_prop_lem_1672
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : matrixDef_640 Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • matrixDef_640
      ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [matrixDef_640, matrix_linear_eq_lem_13950, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, matrix_linear_eq_lem_13950, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [wittSubspaceDef_170]
    · simp only [wittSubspaceDef_170, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [wittSubspaceDef_170]

theorem AbelianHeightsNs520.polynomial_rings_exists_of_mvpoly_poly_lem_20 (hF : AbelianHeightsNs520 N Ω k F) (h : ComplexAnalyticNs12 Ω) (hN : Even N)
    (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (core_arithmetic_eq_lem_118 M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : ComplexAnalyticNs12 ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h hN N₀ 0)
  have hF' := (witt_subspace_eq_lem_2652 h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.core_arithmetic_eq_lem_5744 N₀ k₀).core_arithmetic_eq_zero_lem_4 (hF'.core_arithmetic_eq_lem_5744 N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [core_arithmetic_eq_lem_118, wittSubspaceDef_170, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem AbelianHeightsNs520.core_arithmetic_exists_lem_790 (hF : AbelianHeightsNs520 N Ω k F) (h : ComplexAnalyticNs12 Ω) (hN : Even N)
    (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (core_arithmetic_eq_lem_118 M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (abs_ne_zero_lem_314 h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := witt_subspace_eq_lem_2652 h hN b
    exact ((hF.mul hb').polynomial_rings_exists_of_mvpoly_poly_lem_20 h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.artin_galois_prop_lem_1672.core_arithmetic_ne_zero_lem_12 h hb'.artin_galois_prop_lem_1672 F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l =>
        left_ne_zero_of_mul
  · exact hF.polynomial_rings_exists_of_mvpoly_poly_lem_20 h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem witt_subspace_eq_of_mvpoly_poly_lem_486 (h : ComplexAnalyticNs12 Ω) (hN : Even N)
    {H : MvPolynomial (ρ × CoreArithmeticStruct10 ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → MatrixStruct42 ν) (i : ρ) :
    AbelianHeightsNs520 N Ω (d i) fun t => eval (fun v => core_arithmetic_nonempty_lem N Ω (Function.update a i t v.1) v.2) H := by
  refine AbelianHeightsNs520.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases core_arithmetic_eq_lem_15176 : v.1 = i
    · simpa [core_arithmetic_eq_lem_15176] using witt_subspace_eq_lem_2652 h hN v.2
    · simpa [core_arithmetic_eq_lem_15176, Ne.symm core_arithmetic_eq_lem_15176] using AbelianHeightsNs520.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem tot_deg_le_of_mvpoly_poly_lem_240 {H : MvPolynomial (ρ × CoreArithmeticStruct10 ν N) ℂ} {d : ρ →
    ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) :
      d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem witt_subspace_exists_lem_28 : AbelianHeightsNs196 := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → MatrixStruct42 (Fin g),
      (∀ i ∈ s, a i = core_arithmetic_eq_lem_118 M (l i)) ∧ eval (fun v => core_arithmetic_nonempty_lem N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => witt_subspace_eq_of_mvpoly_poly_lem_486 h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (AbelianHeightsNs520.sum_prod_mem_of_mvpoly_poly_lem S sec).core_arithmetic_exists_lem_790 h hN M₀ hM
        ((Finset.sum_le_sum fun H m => tot_deg_le_of_mvpoly_poly_lem_240 (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (AbelianHeightsNs520.abs_prod_ne_zero_lem h S sec fun H m => Function.ne_iff.2 ⟨a H i, by
          simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end CoreArithmeticNs2522

end
