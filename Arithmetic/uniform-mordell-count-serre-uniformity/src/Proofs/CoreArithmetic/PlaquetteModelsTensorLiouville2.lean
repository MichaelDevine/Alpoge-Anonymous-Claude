module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart4

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
namespace PolynomialRingsNs10
variable {T : ℕ}

def tensor_liouville_prop_lem_2 (T i : ℕ) : BitHypercube T := fun j => if j.1 = i then 1 else 0

lemma abs_eq_zero_lem_384 (i : ℕ) : tensor_liouville_prop_lem_2 T i + tensor_liouville_prop_lem_2 T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def IsAbsAbsLePred4 (c : BitHypercube T → ℕ) : ℕ → BitHypercube T → ℕ
  | 0, g => c g
  | i + 1, g => IsAbsAbsLePred4 c i g + IsAbsAbsLePred4 c i (g + tensor_liouville_prop_lem_2 T i)

variable {c : BitHypercube T → ℕ} {m : ℕ}

lemma abs_le_lem_1154 (h : ∀ g, c g ≤ m) : ∀ i g, IsAbsAbsLePred4 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [IsAbsAbsLePred4] using h g
  | i + 1, g => by
    have h1 := abs_le_lem_1154 h i g
    have h2 := abs_le_lem_1154 h i (g + tensor_liouville_prop_lem_2 T i)
    rw [IsAbsAbsLePred4, pow_succ, mul_right_comm]; omega

lemma sum_eq_of_abs_lem_16 : ∀ i, ∑ g, IsAbsAbsLePred4 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [IsAbsAbsLePred4]
  | i + 1 => by
    have : ∑ g, IsAbsAbsLePred4 c i (g + tensor_liouville_prop_lem_2 T i) = ∑ g, IsAbsAbsLePred4 c i g :=
      Equiv.sum_comp (Equiv.addRight (tensor_liouville_prop_lem_2 T i)) (IsAbsAbsLePred4 c i)
    simp only [IsAbsAbsLePred4, sum_add_distrib, this, sum_eq_of_abs_lem_16 i]; ring

lemma core_arithmetic_eq_of_abs_lem_28 : ∀ i j, j < i → ∀ g, IsAbsAbsLePred4 c i (g + tensor_liouville_prop_lem_2 T j) = IsAbsAbsLePred4 c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [IsAbsAbsLePred4, IsAbsAbsLePred4, add_assoc, abs_eq_zero_lem_384, add_zero, add_comm]
    · rw [IsAbsAbsLePred4, IsAbsAbsLePred4, add_right_comm, core_arithmetic_eq_of_abs_lem_28 i j l, core_arithmetic_eq_of_abs_lem_28 i j l]

lemma sum_mem_lem_1144 (h : ∀ j < T, ∀ g, c (g + tensor_liouville_prop_lem_2 T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : BitHypercube T) = tensor_liouville_prop_lem_2 T a := funext fun j => by simp [tensor_liouville_prop_lem_2, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma sum_eq_lem_482 (g) : IsAbsAbsLePred4 c T g = ∑ g, c g := by
  have k := sum_mem_lem_1144 (core_arithmetic_eq_of_abs_lem_28 (c := c) T)
  have := sum_eq_of_abs_lem_16 (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma core_arithmetic_eq_lem_10532 (r : BitHypercube T → Fin (T + 1) → ℕ) : (∀ g i, r g i = IsAbsAbsLePred4 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + tensor_liouville_prop_lem_2 T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma sum_le_lem_1450 {a : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ T) : TensorLiouvilleNs180 (100 * (card J + (T + 1) ^ 2)) fun x : BitHypercube T → ι → F =>
      propIndicator (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, LinearRecurrenceNs152 fun x : BitHypercube T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have : Nonempty (BitHypercube T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (prod_eq_lem_326 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (count_2 (fun j => (ha j).core_arithmetic_eq_lem_22754 fun i => (0, .inl i)) (v 0 0))
    (card_eq_lem_458 fun i : Fin T => TensorLiouvilleStruct14 _ (v 0 i.castSucc) (v (tensor_liouville_prop_lem_2 T i) i.castSucc) (v 0 i.succ) (LinearRecurrenceNs152.const 0)))
    (TensorLiouvilleNs80.TensorLiouvilleStruct24 _ (v 0 (.last T)) (fun k => LinearRecurrenceNs152.const (normDef_18 (2 * T + 1) σ k)) (LinearRecurrenceNs152.const 1) (LinearRecurrenceNs152.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, IsAbsAbsLePred4 (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := abs_le_lem_1154 (fun g => (core_arithmetic_le_lem_4040 _).trans matrix_eq_zero_lem_168) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prod_eq_lem_438, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, abs_le_lem_134 hσ,
    ← le_iff_lt_or_eq]
  refine (TensorLiouvilleNs80.sum_eq_lem_2570 (fun g p => normDef_18 _ (IsAbsAbsLePred4 (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← core_arithmetic_eq_lem_10532 (c := fun g => wt (a (x g))) fun g i => matrixDef_726 fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (core_arithmetic_eq_lem_9354 (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact abs_le_lem_134 (hlt i g)
  · rintro rfl
    simp only [abs_le_lem_134 (hlt _ _)]
    simp only [Fin.val_last, sum_eq_lem_482, forall_const]

lemma sum_le_lem_506 {a : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (σ : ℕ) (matrix_eq_zero_lem_168 : card J ≤ 2 ^ T) :
    TensorLiouvilleNs180 (100 * (card J + (T + 1) ^ 2)) fun x : BitHypercube T → ι → F => propIndicator (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact sum_le_lem_1450 ha h matrix_eq_zero_lem_168
  refine tensor_liouville_eq_lem_310 (matrixMatrixDef_14.loc tensor_liouville_eq_lem_76) le_rfl fun x => ?_
  rw [prod_const_one, core_arithmetic_eq_zero_lem_194]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (core_arithmetic_le_lem_4040 _).trans matrix_eq_zero_lem_168
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end PolynomialRingsNs10
end
end PlacedTensorLiouville.PlaquetteModels
