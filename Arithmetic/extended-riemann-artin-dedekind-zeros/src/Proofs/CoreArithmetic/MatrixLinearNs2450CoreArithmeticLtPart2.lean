module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
import Mathlib.Algebra.Order.Floor.BigOperators

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma core_arithmetic_lt_lem_778 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (c : ℕ) :
    TensorLiouvilleNs122 (5 * w + 1) fun x => propIndicator (matrixDef_726 (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · exact tensor_liouville_eq_lem_960 (TensorLiouvilleNs80.TensorLiouvilleStruct24 w ha (fun i => LinearRecurrenceNs152.const (normDef_18 w c i)) (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 1))
      fun x => by simp [abs_le_lem_134 hc]
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => core_arithmetic_eq_zero_lem_194 (by have := sum_lt_lem_102 (a x); omega)

lemma core_arithmetic_le_lem_4312 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (c : ℕ) :
    TensorLiouvilleNs122 (5 * w + 1) fun x => propIndicator (c ≤ matrixDef_726 (a x)) := by
  by_cases hc : c < 2 ^ w
  · exact tensor_liouville_eq_lem_960 (TensorLiouvilleNs80.TensorLiouvilleStruct24 w ha (fun i => LinearRecurrenceNs152.const (normDef_18 w c i)) (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0))
      fun x => by simp [abs_le_lem_134 hc]
  · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0) fun _ _ _ => False)
      fun x => core_arithmetic_eq_lem_7614 (iff_false_intro (by have := sum_lt_lem_102 (a x); omega))) (by omega)

lemma core_arithmetic_le_lem_6292 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (h off H : ℕ) :
    TensorLiouvilleNs122 (10 * w + 2) fun x => propIndicator (off < h + matrixDef_726 (a x) ∧ h + matrixDef_726 (a x) ≤ H + off) :=
  tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_780 (core_arithmetic_le_lem_4312 ha (off + 1 - h)) (core_arithmetic_lt_lem_778 ha (H + off + 1 - h)))
    fun x => core_arithmetic_eq_lem_7614 (by omega)) (by omega)

omit [Val] in
lemma core_arithmetic_eq_zero_of_sum_prod_lem (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (propIndicator (propIndicator (k.1 < m) = (0 : F) → z k = 0) : ConvexMeasureNs1494) =
    2 ^ min n m := by
  refine (sum_prod_eq_lem_138 (X := fun _ => F)
    fun (k : Fin n) (y : F) => (propIndicator (propIndicator (k.1 < m) = (0 : F) → y = 0) : ConvexMeasureNs1494)).trans ?_
  have h (k : Fin n) :
      ∑ y : F, (propIndicator (propIndicator (k.1 < m) = (0 : F) → y = 0) : ConvexMeasureNs1494) = if k.1 < m then 2 else 1 := by
    by_cases hk : k.1 < m <;> simp [hk, propIndicator, ZMod]
  simp_rw [h, prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt]

lemma core_arithmetic_eq_lem_3172 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (n : ℕ) :
    TensorLiouvilleNs122 (1003 * (n + w + 1)) fun x => 2 ^ min n (matrixDef_726 (a x)) := by
  have h1 : TensorLiouvilleNs122 (1000 * (n + w + 1)) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      propIndicator (∀ j, y (.inr (.inl j)) = propIndicator (j.1 < matrixDef_726 fun i => a (fun k => y (.inl k)) i)) :=
    core_arithmetic_lt_lem_348 (fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl) fun j => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have h2 : TensorLiouvilleNs122 (Fintype.card (Fin n) * 1) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      propIndicator (∀ k, y (.inr (.inl k)) = 0 → y (.inr (.inr k)) = 0) :=
    card_eq_lem_458 fun k => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.const 0) fun p q _ => p = 0 → q = 0
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem (tensor_liouville_eq_lem_780 h1 h2)) fun x => ?_) (by simp; omega)
  have e (o : Fin n → F) : (propIndicator (∀ j, o j = propIndicator (j.1 < matrixDef_726 (a x))) : ConvexMeasureNs1494) =
      propIndicator (o = fun j => propIndicator (j.1 < matrixDef_726 (a x))) := core_arithmetic_eq_lem_7614 funext_iff.symm
  rw [sum_eq_lem_2580, ← core_arithmetic_eq_zero_of_sum_prod_lem (matrixDef_726 (a x))]
  simp only [Sum.elim_inl, Sum.elim_inr, ← tensor_liouville_eq_zero_lem_10, ← mul_sum]
  eta_reduce
  simp only [e, sum_exists_lem_338, prod_eq_lem_438]

omit [Val] in
lemma core_arithmetic_eq_lem_8342 (z : Fin (T + w) → F) : matrixDef_726 (fun k => z (Fin.natAdd T k)) = matrixDef_726 z / 2 ^ T := by
  have hl := sum_lt_lem_102 fun i : Fin T => z (Fin.castAdd w i)
  rw [inj_sum_eq_lem_4] at hl
  rw [inj_sum_eq_lem_4 z, Fin.sum_univ_add, inj_sum_eq_lem_4]
  simp_rw [Fin.val_natAdd, pow_add, ← mul_assoc, mul_right_comm _ (2 ^ T), ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa using hl), zero_add]

private lemma core_arithmetic_eq_lem_14184 {s s' : ℕ} {Φ Ψ : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (h' : TensorLiouvilleNs122 s' Ψ) :
    TensorLiouvilleNs122 (s + s') fun x => Φ x * Ψ x :=
  TensorLiouvilleNs122.mono (TensorLiouvilleNs122.sum_prod_eq_lem_80 (J := Bool) (s := fun t => if t then s else s')
    (Φ := fun t => if t then Φ else Ψ) fun t => by cases t <;> assumption) (by simp) fun x => by simp

lemma core_arithmetic_le_lem_3000 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (hd : ∀ i, LinearRecurrenceNs152 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs122 (1100 * (n + T + w + 1)) f ∧
      ∀ x, matrixDef_726 (a x) ≤ off → f x = 2 ^ min n ((off - matrixDef_726 (a x) + matrixDef_726 (ad x)) / 2 ^ T) := by
  let c (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (false, i))
  let q (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (true, i))
  let a' (y : ι ⊕ Bool × Fin (T + w) → F) := a fun j => y (.inl j)
  let core_arithmetic_le_lem_4580 (y : ι ⊕ Bool × Fin (T + w) → F) := ad fun j => y (.inl j)
  have hA := TensorLiouvilleStruct14 (T + w) (a := fun _ => normDef_18 (T + w) off) (b := fun y => IsWittSubspaceLtPred2 (T + w) (core_arithmetic_le_lem_4580 y))
    (c := c) (fun _ => LinearRecurrenceNs152.const _) (core_arithmetic_eq_lem_2484 fun i => (hd i).core_arithmetic_eq_lem_22754 Sum.inl) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.const 0)
  have hB := TensorLiouvilleStruct14 (T + w) (a := q) (b := fun y => IsWittSubspaceLtPred2 (T + w) (a' y)) (c := c)
    (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_2484 fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.const 0)
  have hP := core_arithmetic_eq_lem_3172 (a := fun y k => q y (Fin.natAdd T k)) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) n
  refine ⟨_, tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem (core_arithmetic_eq_lem_14184 (tensor_liouville_eq_lem_780 hA hB) hP)) (by simp; omega), fun x hx => ?_⟩
  have hT : 2 ^ w + 2 ^ T ≤ 2 ^ (T + w) + 1 := by
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := T), Nat.one_le_two_pow (n := w)]
  have hX : off + matrixDef_726 (ad x) < 2 ^ (T + w) := by have := sum_lt_lem_102 (ad x); omega
  set b₀ : Bool × Fin (T + w) → F :=
    fun p => normDef_18 (T + w) (if p.1 then off + matrixDef_726 (ad x) - matrixDef_726 (a x) else off + matrixDef_726 (ad x)) p.2
  have key (b : Bool × Fin (T + w) → F) : (matrixDef_726 (fun i => b (false, i)) = off + matrixDef_726 (ad x) ∧
      matrixDef_726 (fun i => b (false, i)) = matrixDef_726 (fun i => b (true, i)) + matrixDef_726 (a x)) ↔ b = b₀ := by
    simp only [b₀, funext_iff, Prod.forall, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => ⟨congrFun (core_arithmetic_eq_lem_9354 h1), congrFun (core_arithmetic_eq_lem_9354 (by omega))⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [funext h1, funext h2, abs_le_lem_134 hX, abs_le_lem_134 (by omega)]
    omega
  have ho : off < 2 ^ (T + w) := hoff.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  simp only [Sum.elim_inl, Sum.elim_inr, c, q, a', core_arithmetic_le_lem_4580, core_arithmetic_eq_lem_22974 (Nat.le_add_left _ _),
    core_arithmetic_eq_lem_22974 (Nat.le_add_right _ _), abs_le_lem_134 ho, ZMod.val_zero, add_zero]
  eta_reduce
  simp only [key, sum_exists_lem_338, b₀, ↓reduceIte]
  rw [core_arithmetic_eq_lem_8342, abs_le_lem_134 (by omega)]
  congr 3
  omega

omit [Val] in
lemma abs_sum_mem_lem_34 {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  exact_mod_cast Int.sum_range_add_ediv (q : ℤ) hN

omit [Val] in
lemma core_arithmetic_eq_of_sum_lem_70 {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : BitHypercube T, min n ((q + matrixDef_726 g) / 2 ^ T) = q := by
  have h2 : 0 < 2 ^ T := by positivity
  have (g : BitHypercube T) : min n ((q + matrixDef_726 g) / 2 ^ T) = (q + matrixDef_726 g) / 2 ^ T :=
    min_eq_right (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 (by have := sum_lt_lem_102 g; nlinarith)))
  simp_rw [this]
  conv_rhs => rw [← abs_sum_mem_lem_34 h2 q, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun _ => rfl

lemma core_arithmetic_le_lem_1046 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (hd : ∀ i, LinearRecurrenceNs152 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, matrixDef_726 (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, hfx⟩ := core_arithmetic_le_lem_3000 ha hd n hoff
  refine ⟨_, tensor_liouville_eq_lem_788.loc (T := T) hf, fun x S hx hS hSo h_eq_hyp_5558 => ?_⟩
  simp only [fun g => hfx (x g) ((hS g).trans_le hSo), hS, hx, prod_pow_eq_pow_sum]
  rw [core_arithmetic_eq_of_sum_lem_70 (by omega)]

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
