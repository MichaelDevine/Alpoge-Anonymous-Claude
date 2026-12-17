import Proofs.NumberField.NumberFieldMvpolyMatrix42
import Proofs.Matrix.MatrixLinearMapComplexNeZero

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure AuxNs6166 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  aux_sym_5811 : aux_sym_8435 Ω k F
  period : ∀ l, aux_sym_79 k ((N : ℝ) • aux_sym_5846 l) F = F

omit [DecidableEq ν] in
theorem aux_lem_9443 (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ aux_sym_822 a.2 =
      aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • aux_sym_5201 Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + aux_sym_822 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + aux_sym_822 a.1 := by funext i; simp [aux_sym_822, two_mul]
  rw [e₁, e₂, aux_sym_5201]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, eq_of_complex_lem_972 h (aux_sym_822 a.1) L]
  ring

omit [DecidableEq ν] in
theorem aux_eq_lem_13289 (h : aux_sym_4990 Ω) (a : V ν) (b : aux_sym_6119 ν N) : aux_sym_296 N Ω a b = aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) a := by
  simp only [aux_sym_296, aux_sym_288, of_apply, aux_sym_79, aux_sym_3864, aux_sym_4578, aux_sym_153, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← eq_of_complex_lem_376]
  exact tsum_congr fun l => by rw [aux_lem_9443 h.1 (a + aux_sym_283 b) fun i => l i]

theorem aux_ne_zero_lem_1156 (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : aux_sym_296 N Ω a ≠ 0 := by
  have e : aux_sym_296 N Ω a = aux_sym_317 N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [aux_eq_lem_13289 h, AuxNs2092.K.aux_sym_317, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.aux_ne_zero_lem_1108 hN N₀ _

theorem aux_lem_24613 (h : aux_sym_4990 Ω) (hN : Even N) (b : aux_sym_6119 ν N) : AuxNs6166 N Ω 1 fun a => aux_sym_296 N Ω a b := by
  simp only [aux_eq_lem_13289 h]
  refine ⟨by simpa using h.aux_sym_5811.aux_sym_79 h (aux_sym_283 b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := aux_sym_9272 b
  obtain ⟨j, hj⟩ := hN
  have e := complex_eq_lem_250 h (aux_sym_283 b) a ((N : ℤ) • l)
  rw [aux_eq_lem_10001, Int.cast_natCast, aux_eq_lem_9227, ← aux_eq_lem_6377 (aux_sym_283 b), hu, aux_eq_lem_5543, ← aux_lem_5761] at e
  rw [aux_sym_79, e, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162, ← aux_lem_32162, eq_of_complex_lem_13 (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), aux_eq_lem_5043, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace AuxNs6166

section
omit [DecidableEq ν]

theorem const (c : ℂ) : AuxNs6166 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [aux_eq_lem_5043]⟩, fun l => funext fun a => by simp [aux_sym_79, aux_eq_lem_5043]⟩

theorem aux_sym_256 : AuxNs6166 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [aux_sym_79]⟩

theorem mul (hF : AuxNs6166 N Ω k F) (hG : AuxNs6166 N Ω k' G) : AuxNs6166 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.aux_sym_5811
  obtain ⟨g, g₁, g₂⟩ := hG.aux_sym_5811
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, aux_lem_32162]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [aux_sym_79, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, aux_lem_32162]
    ring

theorem aux_decl_100 {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, AuxNs6166 N Ω (d i) (F i)) :
    AuxNs6166 N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : AuxNs6166 N Ω k F) (n : ℕ) : AuxNs6166 N Ω (n * k) (F ^ n) := by
  simpa using aux_decl_100 (Finset.range n) fun _ _ => hF

end

theorem add (hF : AuxNs6166 N Ω k F) (hG : AuxNs6166 N Ω k G) : AuxNs6166 N Ω k (F + G) :=
  ⟨hF.aux_sym_5811.add hG.aux_sym_5811, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [aux_sym_79, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, AuxNs6166 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : AuxNs6166 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) aux_sym_256 fun d hd => ?_
  have := (const (Q.coeff d)).mul (aux_decl_100 d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem prod_ne_zero_lem (h : aux_sym_4990 Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, AuxNs6166 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).aux_sym_5811.aux_ne_zero_lem_26 h (aux_decl_100 s fun j hj => hF j (by simp [hj])).aux_sym_5811 (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem aux_lem_451 (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, AuxNs6166 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.aux_le_lem_110 (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).aux_sym_5811
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, complex_eq_lem_304, Prod.smul_fst, complex_eq_lem_32, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [aux_sym_79, smul_add, aux_eq_lem_6377, aux_eq_lem_9227]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end AuxNs6166

theorem aux_lem_32223 (h : aux_sym_4990 Ω) (hN : Even N) {σ : Type} (f : σ → aux_sym_6119 ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : AuxNs6166 N Ω k fun a => eval (aux_sym_296 N Ω a ∘ f) Q :=
  AuxNs6166.eval (w := 1) (fun v => aux_lem_24613 h hN (f v)) hQ

theorem aux_lem_4896 (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → aux_sym_6119 ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (aux_sym_296 N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (AuxNs6166.aux_lem_451 h hN N₀ k₀ (fun i => aux_lem_32223 h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem eval_ne_zero_of_mvpoly_complex_lem_3 (h : aux_sym_4990 Ω) (hN : Even N) {σ : Type} (f : σ → aux_sym_6119 ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (aux_sym_296 N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (aux_sym_296 N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (aux_sym_296 N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (aux_lem_32223 h hN f hQ).aux_sym_5811.aux_ne_zero_lem_26 h (aux_lem_32223 h hN f hQ').aux_sym_5811
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end AuxNs4304
