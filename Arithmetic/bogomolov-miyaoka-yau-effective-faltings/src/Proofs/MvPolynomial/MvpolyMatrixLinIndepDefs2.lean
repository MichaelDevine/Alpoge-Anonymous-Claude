import Proofs.Matrix.MatrixLinearMapComplexNeZero2
import Proofs.NumberField.NumberFieldMvpolyMatrix73

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ}
    {F G : auxDef_5114 ν → ℂ}

structure AuxNs6166 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : auxDef_5114 ν → ℂ) : Prop where
  aux_sym_5811 : AuxNs4011 Ω k F
  period : ∀ l, aux_decl_655 k ((N : ℝ) • aux_sym_1429 l) F = F

omit [DecidableEq ν] in
theorem aux_lem_9443 (h : Ω.IsSymm) (a : auxDef_5114 ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i =>
      2 * L i + a.1 i) ⬝ᵥ complexDef_592 a.2 =
      complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • matrixComplexDef_131 Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + complexDef_592 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + complexDef_592 a.1 := by
    funext i; simp [complexDef_592, two_mul]
  rw [e₁, e₂, matrixComplexDef_131]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul,
    eq_of_complex_lem_152 h (complexDef_592 a.1) L]
  ring

omit [DecidableEq ν] in
theorem aux_eq_lem_15779 (h : AuxNs628 Ω) (a : auxDef_5114 ν) (b : auxDef_246 ν N) :
    aux_sym_296 N Ω a b = aux_decl_655 1 (auxDef_9866 b) (matrixComplexDef_110 Ω) a := by
  simp only [aux_sym_296, aux_sym_288, of_apply, aux_decl_655, matrixComplexOptionDef_12, matrixComplexDef_110, matrixComplexSumDef_18, Option.elim,
    one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← eq_of_complex_lem_1045]
  exact tsum_congr fun l => by rw [aux_lem_9443 h.1 (a + auxDef_9866 b) fun i => l i]

theorem aux_ne_zero_lem_1156 (h : AuxNs628 Ω) (hN : Even N) (N₀ : N ≠ 0) (a : auxDef_5114 ν) :
    aux_sym_296 N Ω a ≠ 0 := by
  have e : aux_sym_296 N Ω a = auxDef_6720 N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [aux_eq_lem_15779 h, auxDef_6720, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.aux_ne_zero_lem_59 hN N₀ _

theorem aux_lem_24613 (h : AuxNs628 Ω) (hN : Even N) (b : auxDef_246 ν N) :
    AuxNs6166 N Ω 1 fun a => aux_sym_296 N Ω a b := by
  simp only [aux_eq_lem_15779 h]
  refine ⟨by simpa using h.aux_lem_17611.aux_decl_655 h (auxDef_9866
    b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := aux_eq_lem_3381 b
  obtain ⟨j, hj⟩ := hN
  have e := complex_eq_lem_66 h (auxDef_9866 b) a ((N : ℤ) • l)
  rw [aux_eq_lem_14980, Int.cast_natCast, aux_eq_lem_14144,
    ← aux_eq_lem_8181 (auxDef_9866 b), hu, aux_eq_lem_11825,
    ← aux_eq_lem_11303] at e
  rw [aux_decl_655, e, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045,
    eq_of_complex_lem_233 (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), aux_eq_lem_15405, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace AuxNs6166

section
omit [DecidableEq ν]

theorem const (c : ℂ) : AuxNs6166 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [aux_eq_lem_15405]⟩, fun l => funext fun a => by
    simp [aux_decl_655, aux_eq_lem_15405]⟩

theorem aux_sym_256 : AuxNs6166 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [aux_decl_655]⟩

theorem mul (hF : AuxNs6166 N Ω k F) (hG : AuxNs6166 N Ω k' G) :
    AuxNs6166 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.aux_sym_5811
  obtain ⟨g, g₁, g₂⟩ := hG.aux_sym_5811
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, eq_of_complex_lem_1045]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [aux_decl_655, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, eq_of_complex_lem_1045]
    ring

theorem aux_decl_100 {α : Type} (s : Finset α) {d : α → ℕ} {F : α → auxDef_5114 ν → ℂ} (hF : ∀ i ∈ s,
    AuxNs6166 N Ω (d i) (F i)) :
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
    simp only [aux_decl_655, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : auxDef_5114 ν → σ → ℂ} (hx : ∀ v,
    AuxNs6166 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) :
      AuxNs6166 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) aux_sym_256 fun d hd => ?_
  have := (const (Q.coeff d)).mul (aux_decl_100 d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem prod_ne_zero_lem (h : AuxNs628 Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α →
    auxDef_5114 ν → ℂ}
    (hF : ∀ i ∈ s, AuxNs6166 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).aux_sym_5811.aux_ne_zero_lem_26 h (aux_decl_100 s fun j hj => hF j (by simp [hj])).aux_sym_5811 (F₀ i (by
      simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem aux_lem_451 (h : AuxNs628 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type}
    [Fintype α] {F : α → auxDef_5114 ν → ℂ}
    (hF : ∀ i, AuxNs6166 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.card_le_of_lin_indep_complex_lem_6 (F := fun i a => F i ((N : ℝ) • a)) (by
    positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).aux_sym_5811
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, complex_eq_lem_556, Prod.smul_fst, complex_eq_lem_749, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _),
        one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [aux_decl_655, smul_add, aux_eq_lem_8181, aux_eq_lem_14144]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end AuxNs6166

theorem aux_lem_32223 (h : AuxNs628 Ω) (hN : Even N) {σ : Type} (f : σ →
    auxDef_246 ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : AuxNs6166 N Ω k fun a => eval (aux_sym_296 N Ω a ∘ f) Q :=
  AuxNs6166.eval (w := 1) (fun v => aux_lem_24613 h hN (f v)) hQ

theorem eval_ne_zero_of_mvpoly_complex_lem_3 (h : AuxNs628 Ω) (hN : Even N) {σ : Type} (f : σ →
    auxDef_246 ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (aux_sym_296 N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (aux_sym_296 N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (aux_sym_296 N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (aux_lem_32223 h hN f hQ).aux_sym_5811.aux_ne_zero_lem_26 h
    (aux_lem_32223 h hN f hQ').aux_sym_5811
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ}
    {F G G' : auxDef_5114 ν → ℂ}

structure AuxNs3815 (m : ℕ) (Ω : Matrix ν ν ℂ) (G : auxDef_5114 ν → ℂ) : Prop where
  aux_sym_5811 : AuxNs4011 Ω 1 G
  period : ∀ l, aux_decl_655 1 ((m : ℝ) • aux_sym_1429 l) G = G
  fld_2126 : ∀ u, aux_decl_655 1 (aux_sym_1429 (u, 0)) G = G

theorem eq_of_complex_lem_792 (l l' : (ν → ℤ) × (ν → ℤ)) (G : auxDef_5114 ν → ℂ) :
    aux_decl_655 1 (aux_sym_1429 l) (aux_decl_655 1 (aux_sym_1429 l') G) = aux_decl_655 1
      (aux_sym_1429 l') (aux_decl_655 1 (aux_sym_1429 l) G) := by
  rw [eq_of_complex_lem_118, eq_of_complex_lem_118, add_comm,
    aux_eq_lem_15463 (aux_sym_1429 l), aux_eq_lem_11825,
    eq_of_complex_lem_233 (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem AuxNs3815.aux_eq_zero_lem_2040 [NeZero m] (hG : AuxNs3815 m Ω G) (h : AuxNs628 Ω)
    (hm : Even m) {b : auxDef_246 ν m}
    (hb : aux_sym_4475 b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := complex_eq_lem_600 h hm hG.aux_sym_5811 hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : aux_decl_655 1 (aux_sym_1429 (Pi.single i 1, 0)) (aux_sym_4475 b G) = aux_sym_4475 b G := by
    rw [aux_sym_4475, sum_eq_of_complex_finset_lem_13]
    exact Finset.sum_congr rfl fun c _ => by
      rw [complexDef_20, eq_of_complex_lem_14, eq_of_complex_lem_14,
        eq_of_complex_lem_792, hG.fld_2126]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [aux_decl_655, Pi.smul_apply, complex_eq_lem_66 h, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul] at e₁
  have e₂ : complexExpDef_7 ((1 : ℝ) * auxDef_850 (aux_sym_1429 (Pi.single i 1, 0)) w) * complexExpDef_7
    (-(auxDef_850 (aux_sym_1429 (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← eq_of_complex_lem_1045, Complex.ofReal_one, one_mul, add_neg_cancel, aux_eq_lem_15405]
  obtain ⟨z, hz⟩ :=
    eq_of_complex_lem_823 (r := auxDef_850 (auxDef_9866 b)
    (aux_sym_1429 (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - complexExpDef_7 ((2 * auxDef_850 (auxDef_9866 b)
      (aux_sym_1429 (Pi.single i 1, 0)) : ℝ) :
      ℂ) * c * aux_decl_655 1 (auxDef_9866 b) (matrixComplexDef_110 Ω) w * e₂))
  rw [aux_eq_lem_3349] at hz
  simp only [auxDef_850, dotProduct_zero, dotProduct_single, mul_one, zero_sub,
    auxDef_9866] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem AuxNs3815.aux_eq_zero_lem_12 (hG : AuxNs3815 m Ω G) (hG' : AuxNs3815 m Ω G')
    (h : AuxNs628 Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) :
      G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (auxDef_246 ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((complex_card_eq_lem_17 (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := complex_eq_lem_600 h hm hG.aux_sym_5811 hG.period b
  have hP : ∀ u : ν → ℤ, aux_sym_4475 b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [aux_sym_4475, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : auxDef_5114 ν) + aux_sym_1429 (auxDef_12637 d) =
        (fun i => (((u + (m : ℤ) • (auxDef_12637 d).1) i : ℤ) : ℝ) / m, fun i =>
          ((auxDef_12637 d).2 i : ℝ)) := by
      ext i
      · simp only [aux_sym_1429, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [aux_sym_1429]
    simp only [complexDef_20, aux_decl_655, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (complex_card_eq_lem_17 (m := m) (F := G')) 0).symm.trans
    ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := complex_eq_lem_600 h hm hG'.aux_sym_5811 hG'.period b'
  have e : ((fun i => ((auxDef_12637 b').1 - (auxDef_12637 b).1) i / m,
    0) : auxDef_5114 ν) + auxDef_9866 b = 0 + auxDef_9866 b' := by
    ext i
    · simp [auxDef_9866, auxDef_12637, sub_div]
    · simp [auxDef_9866, hG.aux_eq_zero_lem_2040 h hm hb, hG'.aux_eq_zero_lem_2040 h hm (Function.ne_iff.2 ⟨0,
        hb'⟩)]
  have e' := hP ((auxDef_12637 b').1 - (auxDef_12637 b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, aux_decl_655, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb),
    mul_eq_zero_iff_left (ne_zero_of_complex_lem_14 _)] at e'
  rw [hc', Pi.smul_apply, aux_decl_655, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem AuxNs6166.complex_lem_83 (hF : AuxNs6166 N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    AuxNs3815 (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a =>
      F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : auxDef_5114 ν) l,
    ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • aux_sym_1429 l →
      (aux_decl_655 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a =>
        F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [aux_decl_655, auxDef_850, Prod.fst_add, Prod.snd_add, smul_add,
        Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.aux_sym_5811
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : matrixComplexDef_131 Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • matrixComplexDef_131
      ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [matrixComplexDef_131, complex_eq_lem_749, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, complex_eq_lem_749, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [aux_sym_1429]
    · simp only [aux_sym_1429, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [aux_sym_1429]

theorem AuxNs6166.aux_ne_zero_lem_225 (hF : AuxNs6166 N Ω k F) (h : AuxNs628 Ω) (hN : Even N)
    (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (aux_decl_185 M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : AuxNs628 ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h hN N₀ 0)
  have hF' := (aux_lem_24613 h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.complex_lem_83 N₀ k₀).aux_eq_zero_lem_12 (hF'.complex_lem_83 N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [aux_decl_185, aux_sym_1429, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem AuxNs6166.aux_ne_zero_lem_673 (hF : AuxNs6166 N Ω k F) (h : AuxNs628 Ω) (hN : Even N)
    (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (aux_decl_185 M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (aux_ne_zero_lem_1156 h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := aux_lem_24613 h hN b
    exact ((hF.mul hb').aux_ne_zero_lem_225 h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.aux_sym_5811.aux_ne_zero_lem_26 h hb'.aux_sym_5811 F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l =>
        left_ne_zero_of_mul
  · exact hF.aux_ne_zero_lem_225 h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem of_complex_lem_951 (h : AuxNs628 Ω) (hN : Even N)
    {H : MvPolynomial (ρ × auxDef_246 ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → auxDef_5114 ν) (i : ρ) :
    AuxNs6166 N Ω (d i) fun t => eval (fun v => aux_sym_296 N Ω (Function.update a i t v.1) v.2) H := by
  refine AuxNs6166.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases aux_sym_6589 : v.1 = i
    · simpa [aux_sym_6589] using aux_lem_24613 h hN v.2
    · simpa [aux_sym_6589, Ne.symm aux_sym_6589] using AuxNs6166.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem mvpoly_le_of_complex_lem_10 {H : MvPolynomial (ρ × auxDef_246 ν N) ℂ} {d : ρ →
    ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) :
      d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem aux_lem_4284 : AuxNs2320 := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → auxDef_5114 (Fin g),
      (∀ i ∈ s, a i = aux_decl_185 M (l i)) ∧ eval (fun v => aux_sym_296 N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => of_complex_lem_951 h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (AuxNs6166.aux_decl_100 S sec).aux_ne_zero_lem_673 h hN M₀ hM
        ((Finset.sum_le_sum fun H m => mvpoly_le_of_complex_lem_10 (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (AuxNs6166.prod_ne_zero_lem h S sec fun H m => Function.ne_iff.2 ⟨a H i, by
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

end AuxNs4304

end
