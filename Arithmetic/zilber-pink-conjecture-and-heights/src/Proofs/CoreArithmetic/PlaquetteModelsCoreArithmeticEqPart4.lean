module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
variable [V : Val]
namespace PolynomialRingsNs10

lemma core_arithmetic_eq_lem_20342 {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (hb : ∀ i, LinearRecurrenceNs152 (b · i)) : TensorLiouvilleNs122 (m + n) fun x => propIndicator (matrixDef_726 (a x) = matrixDef_726 (b x)) := by
  refine (core_arithmetic_eq_lem_4814 (core_arithmetic_eq_lem_2484 (w := m + n) ha) (core_arithmetic_eq_lem_2484 (w := m + n) hb)).mono (by simp) fun x => core_arithmetic_eq_lem_7614 ?_
  rw [← inj_eq_lem_192.eq_iff, core_arithmetic_eq_lem_22974 (Nat.le_add_right m n), core_arithmetic_eq_lem_22974 (Nat.le_add_left n m)]

omit V in
lemma sum_lt_lem_80 {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, matrixDef_726 (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, matrixDef_726 (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (sum_lt_lem_102 _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma sum_mem_lem_1340 {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma sum_exists_lem_4 {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, LinearRecurrenceNs152 (a · j i)) → (∀ i, LinearRecurrenceNs152 (o · i)) →
      TensorLiouvilleNs122 s fun x => propIndicator (matrixDef_726 (o x) = ∑ j ∈ S, matrixDef_726 (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (core_arithmetic_eq_lem_20342 (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [inj_sum_eq_lem_4]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (core_arithmetic_eq_lem_20342 ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := sum_mem_lem_1340 (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (core_arithmetic_eq_lem_13424 (w := v + n) (v := fun x b => ∑ j ∈ H b, matrixDef_726 (a x j))
      (p := fun x c => matrixDef_726 (o x) = c true + c false) (fun x b => sum_lt_lem_80 (hH b) _)
      (card_eq_lem_458 fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).core_arithmetic_eq_lem_22754 Sum.inl) fun i => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (tensor_liouville_eq_lem_960 (TensorLiouvilleStruct14 (v + (n + 1)) (a := fun x => IsWittSubspaceLtPred2 _ fun i => x (.inr (true, i)))
        (b := fun x => IsWittSubspaceLtPred2 _ fun i => x (.inr (false, i))) (core_arithmetic_eq_lem_2484 fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_2484 fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
        (fun i => (ho i).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [core_arithmetic_eq_lem_22974 hw, ZMod.val_zero, add_zero]

omit V in
lemma convex_measure_le_lem_2056 (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma sum_eq_lem_2498 {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, LinearRecurrenceNs152 (a · j i))
    (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs122 (45 * (card J * (v + 1)) + w) fun x => propIndicator (matrixDef_726 (o x) = ∑ j, matrixDef_726 (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (core_arithmetic_eq_lem_20342 (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [inj_sum_eq_lem_4]
  obtain ⟨n, h1, h2⟩ := convex_measure_le_lem_2056 (card J)
  obtain ⟨s, hs, ht⟩ := sum_exists_lem_4 (J := J) (v := v) n
  refine (core_arithmetic_eq_lem_13424 (G := Unit) (w := v + n) (v := fun x _ => ∑ j, matrixDef_726 (a x j))
    (p := fun x c => matrixDef_726 (o x) = c ()) (fun x _ => sum_lt_lem_80 h1 _)
    (card_eq_lem_458 fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).core_arithmetic_eq_lem_22754 Sum.inl) fun i => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (core_arithmetic_eq_lem_20342 (fun i => (ho i).core_arithmetic_eq_lem_22754 Sum.inl) fun i => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma sum_eq_lem_726 (a : J → F) : wt a = ∑ j, matrixDef_726 fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases core_arithmetic_eq_zero_lem_560 (a j) with e | e <;> simp [e, inj_sum_eq_lem_4, ZMod.val_one]

omit V [Nonempty ι] in
lemma core_arithmetic_le_lem_4040 (a : J → F) : wt a ≤ card J := card_le_univ _

lemma count_2 {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j))
    (ho : ∀ i, LinearRecurrenceNs152 (o · i)) : TensorLiouvilleNs122 (90 * card J + w) fun x => propIndicator (matrixDef_726 (o x) = wt (a x)) :=
  (sum_eq_lem_2498 (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [sum_eq_lem_726]

def IsCoreArithmeticIffPred82 {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma core_arithmetic_iff_lem_464 {n N : ℕ} (o : Fin n → F) : (∀ j, o j = propIndicator (j.1 < N)) ↔
    (∀ j, o j = 1 → o (IsCoreArithmeticIffPred82 j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [core_arithmetic_iff_lem_458]
  have key : (∀ j, o j = 1 → o (IsCoreArithmeticIffPred82 j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (core_arithmetic_le_lem_4040 o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (IsCoreArithmeticIffPred82 j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma core_arithmetic_lt_lem_242 {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (ho : ∀ i, LinearRecurrenceNs152 (o · i)) : TensorLiouvilleNs122 (200 * (n + w + 1)) fun x => propIndicator (∀ j, o x j = propIndicator (j.1 < matrixDef_726 (a x))) := by
  have c : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have ho' := fun j => (ho j).core_arithmetic_eq_lem_22754 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := core_arithmetic_eq_lem_2484 (w := n + w) fun j => (ha j).core_arithmetic_eq_lem_22754 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (count_2 ho' fun i => c (some i))
    (TensorLiouvilleNs80.TensorLiouvilleStruct24 (n + w) (fun i => c (some i)) ha' (LinearRecurrenceNs152.const 0) (c none)))
    (tensor_liouville_eq_lem_780 (card_eq_lem_458 fun j => tensor_liouville_eq_lem_718 (ho' j) (ho' (IsCoreArithmeticIffPred82 j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (tensor_liouville_eq_lem_780 (TensorLiouvilleNs80.TensorLiouvilleStruct24 (n + w) (fun i => c (some i)) ha' (LinearRecurrenceNs152.const 1) (LinearRecurrenceNs152.const 1))
      (card_eq_lem_458 fun j => tensor_liouville_eq_lem_718 (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (propIndicator (wt (o x) < matrixDef_726 (a x))) (normDef_18 (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((core_arithmetic_le_lem_4040 _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_22974 (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, core_arithmetic_iff_lem_464]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [core_arithmetic_iff_lem_458.2 (h.1 ▸ h.2), congrFun (core_arithmetic_eq_lem_9354 h.1) i]
  · rintro rfl
    simp only [Option.elim, abs_le_lem_134 hlt, core_arithmetic_iff_lem_890, and_self]
  · rintro rfl
    simp only [Option.elim, abs_le_lem_134 hlt, core_arithmetic_iff_lem_890, imp_forall_iff]

end PolynomialRingsNs10
end
end PlacedTensorLiouville.PlaquetteModels
