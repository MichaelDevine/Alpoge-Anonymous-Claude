module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart7

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J WittSubspaceNs754 Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv] {s s' : ℕ}
def sumDef_8 (u f : F) : ConvexMeasureNs1494 := if u = 1 then propIndicator (f = 1) else if f = 1 then -1 else 1
lemma combinatorics_graph_eq_zero_lem_90 {α : Type} {P : α → Prop} {f : α → α} {W : α → ConvexMeasureNs1494} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * propIndicator (P a) + W (f a) * propIndicator (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma sum_eq_lem_1798 {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → ConvexMeasureNs1494} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * propIndicator (p b) = propIndicator q := by
  simp only [h, ← tensor_liouville_eq_zero_lem_10, mul_left_comm (W _), sum_exists_lem_338, w, one_mul]
lemma sum_eq_lem_344 {k : ℕ} (matrix_eq_zero_lem_168 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → ConvexMeasureNs1494)
    (r : J × ((Unit ⊕ WittSubspaceNs754) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    TensorLiouvilleNs122 (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧ ∀ x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F,
      CoreArithmeticInjNs2 x = ∑ a, L (Sum.elim x a) * Deduction fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using matrix_eq_zero_lem_168)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], tensor_liouville_eq_lem_548 (TensorLiouvilleNs122.mul (card_prod_eq_lem_10 fun j => TensorLiouvilleNs122.val (.polynomialRingsDef_42 (.inr (j, .inr (false, 0))))
      (.polynomialRingsDef_42 (.inr (j, .inr (true, 0)))) (.polynomialRingsDef_42 (.inr (j, .inr (true, 0)))) fun u v _ => sumDef_8 0 (u + v)) (card_eq_lem_458 fun j => tensor_liouville_eq_lem_780 (card_eq_lem_458 fun t => tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 (.inr (j, .inl t)))
      (.polynomialRingsDef_42 (.inl (j, .inl (.inl true)))) (.polynomialRingsDef_42 (.inl (j, .inr t))) fun u a v => u = a * v) (card_eq_lem_458 fun t : Bool × _ =>
      tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 (.inr (j, .inr t))) (.polynomialRingsDef_42 (.inl (j, .inl (.inl true)))) (.polynomialRingsDef_42 (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => by unfold sumDef_8; tac_step_10).mul (TensorLiouvilleNs178.propIndicator _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, Deduction, mul_assoc, tensor_liouville_eq_zero_lem_10, CoreArithmeticInjNs2, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have convexMeasureDef_652 : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => core_arithmetic_eq_zero_lem_560 (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, IsCoreArithmeticEqPred4 c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (sum_eq_lem_1798 (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, sumDef_8]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : IsCoreArithmeticEqPred4 c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, IsCoreArithmeticEqPred4 c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (convexMeasureDef_652 _ _).1 (hμ j o).2; grind))
      · have := mt (convexMeasureDef_652 _ _).1 (hμ i o).2; have := mt (convexMeasureDef_652 _ _).1 (mt (u i j p) (Ne.symm n))
        exact (convexMeasureDef_652 _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : IsCoreArithmeticEqPred4 c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := h1 i r
      rcases core_arithmetic_le_lem_1308 j m with rfl | rfl
      · rfl
      have a1 := (core_arithmetic_le_lem_1308 _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (core_arithmetic_le_lem_1308 (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (convexMeasureDef_652 _ _).1 sqrtNormIntegralDef
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [core_arithmetic_eq_zero_lem_742 fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => propIndicator (IsCoreArithmeticEqPred4 c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have mvpoly_poly_det_exists_lem_2 : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (combinatorics_graph_eq_zero_lem_90 mvpoly_poly_det_exists_lem_2 ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, IsCoreArithmeticEqPred4, core_arithmetic_le_lem_4728] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) mvpoly_poly_det_exists_lem_2).symm
  swap
  · have u : ∀ j, IsCoreArithmeticEqPred4 c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [core_arithmetic_le_lem_2850 j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_4728, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases core_arithmetic_eq_zero_lem_560 (a (i, .inr (false, 0))) with p | p <;>
      rcases core_arithmetic_eq_zero_lem_560 (a (i, .inr (true, 0))) with q | q <;> simp [p, q, sumDef_8, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, IsCoreArithmeticEqPred4, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact core_arithmetic_eq_zero_lem_742 fun p => by have := (convexMeasureDef_652 _ _).2 (core_arithmetic_le_lem_2850 j p.1); grind
  · simp only [Pi.add_apply, δ, IsCoreArithmeticEqPred4, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma sum_eq_lem_2122 {k : ℕ} (matrix_eq_zero_lem_168 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → ConvexMeasureNs1494)
    (r : J × ((Unit ⊕ WittSubspaceNs754) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    TensorLiouvilleNs122 (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F,
      CoreArithmeticInjNs2 x = ∑ a, L (Sum.elim x a) * Deduction fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := sum_eq_lem_344 matrix_eq_zero_lem_168
  ⟨A, i, L, r, h1, h2, h3⟩

lemma combinatorics_graph_prop_lem_1394 {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    TensorLiouvilleNs122 (1000 * card J * (card WittSubspaceNs754 + card Kv + 1) * (σ + 1) ^ 2) (Deduction (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) :=
  tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_876 _ J WittSubspaceNs754 Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .polynomialRingsDef_42 _)
    fun _ _ => .polynomialRingsDef_42 _) fun x => by simp only [Deduction, funext_iff]
variable {N k τ v b : ℕ}
lemma combinatorics_graph_prop_lem_60 (matrix_eq_zero_lem_168 : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card WittSubspaceNs754 + card Kv + 2 * k + 4 ≤ b) :
    TensorLiouvilleNs122 (1002 * (N * b * (k + 1) ^ 2)) (CoreArithmeticInjNs2 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := sum_eq_lem_2122 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul matrix_eq_zero_lem_168 (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem (a2.mul (tensor_liouville_eq_lem_548 (s' := 1000 * N * b * (k + 1) ^ 2) (tensor_liouville_eq_lem_614 (combinatorics_graph_prop_lem_1394 (matrix_eq_zero_lem_168.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def CoreArithmeticNs636 {n h : ℕ} (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (z : Bool × Fin n × Kv → F) : ConvexMeasureNs1494 :=
  propIndicator (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => matrixDef_726 fun b => z (false, q, matrix_linear_eventually_of_submodule_lem_4 b)) p, i))
lemma combinatorics_graph_exists_lem_174 {n h : ℕ} (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → ConvexMeasureNs1494)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, LinearRecurrenceNs152 (r · i)) ∧
    TensorLiouvilleNs122 (n * (5 * (h + τ) + 3)) L ∧ (∀ x, TensorLiouvilleNs178 (L x)) ∧
    ∀ z, CoreArithmeticNs636 (n := n + 1) matrix_linear_eventually_of_submodule_lem_4 z = ∑ a, L (Sum.elim z a) * CoreArithmeticInjNs2 (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (normDef_18 τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, tensor_liouville_eq_lem_548 (card_eq_lem_458 fun p : Fin n => TensorLiouvilleNs122.tensor_liouville_lt_lem
    (fun b => .polynomialRingsDef_42 (.inl (true, p.castSucc, matrix_linear_eventually_of_submodule_lem_4 b))) (fun b => .polynomialRingsDef_42 (.inl (true, p.succ, matrix_linear_eventually_of_submodule_lem_4 b)))
    (fun b => .polynomialRingsDef_42 (.inr (p.castSucc, b))) fun b => .polynomialRingsDef_42 (.inr (p.succ, b))) (by simp), fun _ => TensorLiouvilleNs178.propIndicator _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .polynomialRingsDef_42 _ | exact .const _
  have h_step_hyp_20272 : ∀ p : Fin (n + 1), matrixDef_726 (normDef_18 τ p) = p := fun p => abs_le_lem_134 (p.2.trans_le hn)
  have IsIdealIffPred14 : ∀ p q : Fin (n + 1), (∀ t, normDef_18 τ p t = normDef_18 τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← h_step_hyp_20272, funext e, h_step_hyp_20272]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [CoreArithmeticNs636, CoreArithmeticInjNs2, tensor_liouville_eq_zero_lem_10, Sum.elim_inl, Sum.elim_inr, convexMeasureDef_100, IsCoreArithmeticEqPred4, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (PlaquetteModels.TensorLiouvilleNs80.sum_eq_lem_2570 (fun y => normDef_18 τ (Tuple.sort (fun q => matrixDef_726 fun b => z (false, q, matrix_linear_eventually_of_submodule_lem_4 b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = normDef_18 τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := h2 (true, p)
      exacts [⟨q, matrix_linear_le_lem_2040, fun p' e => by simpa using core_arithmetic_le_lem_1400 (true, p') e⟩, absurd rfl polynomial_rings_le_lem_1078]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, h_step_hyp_20272, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, h_step_hyp_20272] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [IsIdealIffPred14, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [IsIdealIffPred14, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [IsIdealIffPred14, h2]
lemma combinatorics_graph_exists_lem_340 {n h : ℕ} (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → ConvexMeasureNs1494)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, LinearRecurrenceNs152 (r · i)) ∧
    TensorLiouvilleNs122 (n * (5 * (h + τ) + 3)) L ∧ ∀ z, CoreArithmeticNs636 (n := n + 1) matrix_linear_eventually_of_submodule_lem_4 z = ∑ a, L (Sum.elim z a) * CoreArithmeticInjNs2 (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := combinatorics_graph_exists_lem_174 matrix_linear_eventually_of_submodule_lem_4 hn
  ⟨L, r, h1, h2, h3⟩

end
end PlacedTensorLiouville.PlaquetteModels
