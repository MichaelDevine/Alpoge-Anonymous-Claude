module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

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
  · refine tensor_liouville_eq_lem_960 (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 w ha (fun i => LinearRecurrenceNs152.const (normDef_18 w c i)) (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 1)) fun x => ?_
    simp [abs_le_lem_134 hc]
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => core_arithmetic_eq_zero_lem_194 ((sum_lt_lem_102 _).trans_le (not_lt.1 hc))

lemma core_arithmetic_le_lem_4312 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (c : ℕ) :
    TensorLiouvilleNs122 (5 * w + 1) fun x => propIndicator (c ≤ matrixDef_726 (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine tensor_liouville_eq_lem_960 (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 w ha (fun i => LinearRecurrenceNs152.const (normDef_18 w c i)) (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0)) fun x => ?_
    simp [abs_le_lem_134 hc]
  · refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0) fun _ _ _ => False) (by omega))
      fun x => core_arithmetic_eq_lem_7614 (iff_false_intro fun h => hc (h.trans_lt (sum_lt_lem_102 _)))

lemma core_arithmetic_le_lem_6292 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (h off H : ℕ) :
    TensorLiouvilleNs122 (10 * w + 2) fun x => propIndicator (off < h + matrixDef_726 (a x) ∧ h + matrixDef_726 (a x) ≤ H + off) :=
  (tensor_liouville_eq_lem_780 (core_arithmetic_le_lem_4312 ha (off + 1 - h)) (core_arithmetic_lt_lem_778 ha (H + off + 1 - h))).mono (by omega)
    fun x => core_arithmetic_eq_lem_7614 (by omega)

omit [Val] in
lemma core_arithmetic_eq_zero_of_sum_prod_lem (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (propIndicator (propIndicator (k.1 < m) = (0 : F) → z k = 0) : ConvexMeasureNs1494) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (propIndicator (propIndicator (k < m) = (0 : F) → y = 0) : ConvexMeasureNs1494) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sum_prod_eq_lem_138 fun (k : Fin n) (y : F) => (propIndicator (propIndicator (k.1 < m) = (0 : F) → y = 0) : ConvexMeasureNs1494)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : ConvexMeasureNs1494) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma core_arithmetic_eq_lem_3172 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (n : ℕ) :
    TensorLiouvilleNs122 (1003 * (n + w + 1)) fun x => 2 ^ min n (matrixDef_726 (a x)) := by
  have core_arithmetic_lt_lem_242 := core_arithmetic_lt_lem_348 (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl)
    fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have free := tensor_liouville_prop_of_card_sum_lem (ι := ι ⊕ Fin n) (B := Fin n) (card_prod_eq_lem_10 fun k : Fin n =>
    tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inr k))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr k)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (tensor_liouville_prop_of_card_sum_lem (core_arithmetic_lt_lem_242.mul free)).mono (by simp; omega) fun x => ?_
  rw [← core_arithmetic_eq_zero_of_sum_prod_lem, ← sum_exists_lem_338 (fun k : Fin n => (propIndicator (k.1 < matrixDef_726 (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (propIndicator (o k = 0 → z k = 0) : ConvexMeasureNs1494)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 funext_iff.symm)

omit [Val] in
lemma core_arithmetic_eq_lem_8342 (z : Fin (T + w) → F) : matrixDef_726 (fun k => z (Fin.natAdd T k)) = matrixDef_726 z / 2 ^ T := by
  have e : matrixDef_726 z = matrixDef_726 (fun k => z (Fin.castAdd w k)) + 2 ^ T * matrixDef_726 fun k => z (Fin.natAdd T k) := by
    simp only [inj_sum_eq_lem_4, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (sum_lt_lem_102 _), zero_add]

lemma core_arithmetic_le_lem_3000 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (hd : ∀ i, LinearRecurrenceNs152 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs122 (1100 * (n + T + w + 1)) f ∧
      ∀ x, matrixDef_726 (a x) ≤ off → f x = 2 ^ min n ((off - matrixDef_726 (a x) + matrixDef_726 (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ B → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have card_abs_eq_zero_lem_10 := TensorLiouvilleStruct14 (T + w) (ι := ι ⊕ B) (a := fun _ => normDef_18 (T + w) off)
    (b := fun x => IsWittSubspaceLtPred2 (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => LinearRecurrenceNs152.const _) (core_arithmetic_eq_lem_2484 fun i => (hd i).core_arithmetic_eq_lem_22754 Sum.inl) (fun _ => v _) (LinearRecurrenceNs152.const 0)
  have core_arithmetic_le_lem_6268 := TensorLiouvilleStruct14 (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => IsWittSubspaceLtPred2 (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (core_arithmetic_eq_lem_2484 fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl) (fun _ => v _) (LinearRecurrenceNs152.const 0)
  have pow := core_arithmetic_eq_lem_3172 (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_780 card_abs_eq_zero_lem_10 core_arithmetic_le_lem_6268).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : off + matrixDef_726 (ad x) < 2 ^ (T + w) := by
    have := sum_lt_lem_102 (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => normDef_18 (T + w) (cond t.1 (off - matrixDef_726 (a x) + matrixDef_726 (ad x)) (off + matrixDef_726 (ad x))) t.2
  have h0 : matrixDef_726 (fun k => b₀ (false, k)) = off + matrixDef_726 (ad x) := abs_le_lem_134 matrix_linear_mem_of_mvpoly_poly_lem_134
  have h1 : matrixDef_726 (fun k => b₀ (true, k)) = off - matrixDef_726 (a x) + matrixDef_726 (ad x) :=
    abs_le_lem_134 (k := off - matrixDef_726 (a x) + matrixDef_726 (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_22974 (Nat.le_add_right T w), core_arithmetic_eq_lem_22974 (Nat.le_add_left w T),
    abs_le_lem_134 (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← core_arithmetic_eq_lem_8342, ← sum_exists_lem_338 b₀ fun b => (2 : ConvexMeasureNs1494) ^ min n (matrixDef_726 fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 ?_)
  change matrixDef_726 (fun k => b (false, k)) = off + matrixDef_726 (ad x) ∧
    matrixDef_726 (fun k => b (false, k)) = matrixDef_726 (fun k => b (true, k)) + matrixDef_726 (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (core_arithmetic_eq_lem_9354 h.1) k
    · exact congrFun (core_arithmetic_eq_lem_9354 (show matrixDef_726 (fun k => b (true, k)) = off - matrixDef_726 (a x) + matrixDef_726 (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma abs_sum_mem_lem_34 {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma core_arithmetic_eq_of_sum_lem_70 {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : BitHypercube T, min n ((q + matrixDef_726 g) / 2 ^ T) = q := by
  have h : ∀ g : BitHypercube T, min n ((q + matrixDef_726 g) / 2 ^ T) = (q + matrixDef_726 g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := sum_lt_lem_102 g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (abs_sum_mem_lem_34 (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma core_arithmetic_le_lem_1046 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (hd : ∀ i, LinearRecurrenceNs152 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, matrixDef_726 (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := core_arithmetic_le_lem_3000 ha hd n hoff
  refine ⟨_, matrixMatrixDef_14.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [core_arithmetic_eq_of_sum_lem_70 (by omega)]

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
