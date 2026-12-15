module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

def monoAbsDef (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def ArtinGaloisNs950 (a κ n : ℕ) : Prop := monoAbsDef a κ ≤ n ∧ n < monoAbsDef a (κ + 1)

variable {a j k n κ w : ℕ}

lemma ArtinGaloisNs950.le (h : ArtinGaloisNs950 a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma core_arithmetic_exists_lem_438 (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), ArtinGaloisNs950 a κ n := by
  have ex : ∃ κ, n < monoAbsDef a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show monoAbsDef a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma abs_le_lem_1788 (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : monoAbsDef a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma sum_eq_lem_726 (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma core_arithmetic_le_lem_1036 {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (propIndicator (ArtinGaloisNs950 a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (propIndicator (ArtinGaloisNs950 a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (propIndicator (ArtinGaloisNs950 a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [sum_eq_lem_726 S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (core_arithmetic_iff_lem_890.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma core_arithmetic_lt_lem_730 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, LinearRecurrenceNs152 (act · i)) (ho : LinearRecurrenceNs152 o)
    (matrix_eq_zero_lem_168 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    TensorLiouvilleNs122 (20 * (card J + 1) * (w + 1)) fun x => propIndicator (o x = propIndicator (wt (act x) < n)) := by
  have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hc : ∀ (p : J → Prop) t, matrixDef_726 (normDef_18 (w + 1) (matrix_linear_le_lem_368 p t)) = matrix_linear_le_lem_368 p t := fun p t =>
    abs_le_lem_134 ((card_le_univ _).trans_lt matrix_eq_zero_lem_168)
  have hw : ∀ x, wt (act x) = matrix_linear_le_lem_368 (act x · = 1) (card J) := fun x => by rw [abs_eq_lem_686, wt]; congr
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_648 (fun j => (ha j).core_arithmetic_eq_lem_22754 Sum.inl) fun t k => v (t, k))
    (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 (w + 1) (fun k => v (.last _, k)) (fun k => LinearRecurrenceNs152.const (normDef_18 (w + 1) n k))
      (LinearRecurrenceNs152.const 0) (ho.core_arithmetic_eq_lem_22754 Sum.inl))) (fun x p => normDef_18 (w + 1) (matrix_linear_le_lem_368 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, abs_le_lem_134 hn, core_arithmetic_iff_lem_458, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (inj_eq_lem_192 ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma core_arithmetic_eq_lem_14816 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, LinearRecurrenceNs152 (act · i)) (ho : LinearRecurrenceNs152 o)
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    TensorLiouvilleNs122 (50 * (card J + 1) * (j + k + 2)) fun x => propIndicator (o x = propIndicator (ArtinGaloisNs950 a κ (wt (act x)))) := by
  have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le matrix_eq_zero_lem_168) (abs_le_lem_1788 (κ := j + 1) le_rfl hk)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780
    (core_arithmetic_lt_lem_730 (fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl) (v false) hJ' (abs_le_lem_1788 (κ := κ) (by omega) hk))
    (core_arithmetic_lt_lem_730 (fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl) (v true) hJ' (abs_le_lem_1788 (κ := κ + 1) (by omega) hk)))
    (tensor_liouville_eq_lem_718 (ho.core_arithmetic_eq_lem_22754 Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => propIndicator (wt (act x) < monoAbsDef a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, core_arithmetic_iff_lem_458, ne_eq, core_arithmetic_iff_lem_890, core_arithmetic_iff_lem_890, not_lt, ArtinGaloisNs950]

end

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740
