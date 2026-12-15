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

lemma abs_eq_zero_lem_384 (i : ℕ) : tensor_liouville_prop_lem_2 T i + tensor_liouville_prop_lem_2 T i = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero _

def IsAbsAbsLePred4 (c : BitHypercube T → ℕ) : ℕ → BitHypercube T → ℕ
  | 0, g => c g
  | i + 1, g => IsAbsAbsLePred4 c i g + IsAbsAbsLePred4 c i (g + tensor_liouville_prop_lem_2 T i)

variable {c : BitHypercube T → ℕ} {m : ℕ}

lemma abs_le_lem_1154 (h : ∀ g, c g ≤ m) : ∀ i g, IsAbsAbsLePred4 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [IsAbsAbsLePred4] using h g
  | i + 1, g => by
    rw [IsAbsAbsLePred4, pow_succ, mul_right_comm, mul_two]
    exact add_le_add (abs_le_lem_1154 h i g) (abs_le_lem_1154 h i _)

lemma sum_eq_of_abs_lem_16 : ∀ i, ∑ g, IsAbsAbsLePred4 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [IsAbsAbsLePred4]
  | i + 1 => by
    simp only [IsAbsAbsLePred4, sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (tensor_liouville_prop_lem_2 T i)) (fun x => IsAbsAbsLePred4 c i (x + tensor_liouville_prop_lem_2 T i)) (IsAbsAbsLePred4 c i)
      fun _ => rfl, sum_eq_of_abs_lem_16 i]
    ring

lemma core_arithmetic_eq_of_abs_lem_28 : ∀ i j, j < i → ∀ g, IsAbsAbsLePred4 c i (g + tensor_liouville_prop_lem_2 T j) = IsAbsAbsLePred4 c i g
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, h, g => by
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h
    · rw [IsAbsAbsLePred4, IsAbsAbsLePred4, add_assoc, abs_eq_zero_lem_384, add_zero, add_comm]
    · rw [IsAbsAbsLePred4, IsAbsAbsLePred4, core_arithmetic_eq_of_abs_lem_28 i j h, add_right_comm, core_arithmetic_eq_of_abs_lem_28 i j h]

lemma sum_mem_lem_1144 (h : ∀ j < T, ∀ g, c (g + tensor_liouville_prop_lem_2 T j) = c g) (g) : c g = c 0 := by
  have hu (i : Fin T) : Pi.single i 1 = tensor_liouville_prop_lem_2 T i := by
    funext j
    simp [tensor_liouville_prop_lem_2, Pi.single_apply, Fin.ext_iff, eq_comm]
  have := @sum_mem_lem_1602 Val.witt_subspace_exists_lem_2 T (fun g => propIndicator (c g = c 0)) (fun g i => by
    simp only [hu, h i i.2]) g
  simpa [propIndicator] using this

lemma sum_eq_lem_482 (g) : IsAbsAbsLePred4 c T g = ∑ g, c g := by
  have hc := sum_mem_lem_1144 (c := IsAbsAbsLePred4 c T) (fun j hj g => core_arithmetic_eq_of_abs_lem_28 T j hj g)
  have := sum_eq_of_abs_lem_16 (c := c) T
  simp only [hc, sum_const, card_univ, smul_eq_mul] at this
  rw [hc]
  simpa [BitHypercube] using this

lemma core_arithmetic_eq_lem_10532 (r : BitHypercube T → Fin (T + 1) → ℕ) : (∀ g i, r g i = IsAbsAbsLePred4 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + tensor_liouville_prop_lem_2 T i) i.castSucc := by
  refine ⟨fun h g => ⟨by simp [h, IsAbsAbsLePred4], fun i => by simp [h, IsAbsAbsLePred4]⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => simpa [IsAbsAbsLePred4] using (h g).1
  | succ i ih => rw [(h g).2 i, ih, ih]; simp [IsAbsAbsLePred4]

variable [Val] {ι J : Type} [Fintype J]

lemma sum_le_lem_1450 {a : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ T) : TensorLiouvilleNs180 (100 * (card J + (T + 1) ^ 2)) fun x : BitHypercube T → ι → F =>
      propIndicator (∑ g, wt (a (x g)) ≤ σ) := by
  set w := 2 * T + 1 with hw
  let B := Fin (T + 1) × Fin w
  let R (y : BitHypercube T × (ι ⊕ B) → F) (h : BitHypercube T) (i : Fin (T + 1)) : Fin w → F := fun k => y (h, .inr (i, k))
  have : Nonempty (BitHypercube T × (ι ⊕ B)) := ⟨(0, .inr (0, 0))⟩
  have hR (h i) : ∀ k, LinearRecurrenceNs152 fun y : BitHypercube T × (ι ⊕ B) → F => R y h i k := fun k => ⟨(h, .inr (i, k)), id, fun _ => rfl⟩
  have hK (v : F) : LinearRecurrenceNs152 fun _ : BitHypercube T × (ι ⊕ B) → F => v := ⟨(0, .inr (0, 0)), fun _ => v, fun _ => rfl⟩
  have ha' (j) : LinearRecurrenceNs152 fun y : BitHypercube T × (ι ⊕ B) → F => a (fun i => y (0, .inl i)) j := by
    obtain ⟨i, φ, e⟩ := ha j
    exact ⟨(0, .inl i), φ, fun y => e _⟩
  have h1 := count_2 (a := fun y : BitHypercube T × (ι ⊕ B) → F => a (fun i => y (0, .inl i))) ha' (hR 0 0)
  have h2 := card_eq_lem_458 (p := fun (i : Fin T) (y : BitHypercube T × (ι ⊕ B) → F) =>
      matrixDef_726 (R y 0 i.succ) = matrixDef_726 (R y 0 i.castSucc) + matrixDef_726 (R y (tensor_liouville_prop_lem_2 T i) i.castSucc) + (0 : F).val)
    fun i => TensorLiouvilleStruct14 w (hR 0 i.castSucc) (hR (tensor_liouville_prop_lem_2 T i) i.castSucc) (hR 0 i.succ) (hK 0)
  have h3 := TensorLiouvilleNs80.TensorLiouvilleStruct24 w (a := fun y => R y 0 (Fin.last T)) (b := fun _ => normDef_18 w σ)
    (hR 0 (Fin.last T)) (fun i => hK (normDef_18 w σ i)) (hK 1) (hK 1)
  have hS := tensor_liouville_eq_of_sum_lem_2 (B := B) (prod_eq_lem_326 (T := T) (tensor_liouville_eq_lem_780 h1 (tensor_liouville_eq_lem_780 h2 h3)))
  refine tensor_liouville_eq_lem_310 hS ?_ fun x => ?_
  · simp only [B, Fintype.card_prod, Fintype.card_fin, w]
    nlinarith
  · simp only [prod_eq_lem_438, R, Sum.elim_inr, Sum.elim_inl, add_zero, ZMod.val_zero, true_iff, and_true,
      abs_le_lem_134 hσ]
    set c : BitHypercube T → ℕ := fun g => wt (a (x g)) with hc
    have hf (i : Fin (T + 1)) (g) : IsAbsAbsLePred4 c i g < 2 ^ w := by
      refine (abs_le_lem_1154 (m := card J) (fun g => core_arithmetic_le_lem_4040 _) i g).trans_lt ?_
      calc 2 ^ (i : ℕ) * card J ≤ 2 ^ T * 2 ^ T :=
            Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 i.2)) matrix_eq_zero_lem_168
        _ < 2 ^ w := by rw [← pow_add, hw]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
    symm
    refine TensorLiouvilleNs80.sum_eq_lem_2570 (fun g (p : B) => normDef_18 w (IsAbsAbsLePred4 c p.1 g) p.2) fun b => ⟨fun H => ?_, ?_⟩
    · have hr := (core_arithmetic_eq_lem_10532 (c := c) fun g i => matrixDef_726 fun k => b g (i, k)).2
        fun g => ⟨(H g).1, fun i => (H g).2.1 i⟩
      refine ⟨funext fun g => funext fun p => congrFun (core_arithmetic_eq_lem_9354 (hr g p.1)) p.2, ?_⟩
      have := (H 0).2.2
      rw [hr, Fin.val_last, sum_eq_lem_482] at this
      exact le_iff_lt_or_eq.2 this
    · rintro ⟨rfl, hs⟩ g
      have hr (g) (i : Fin (T + 1)) : matrixDef_726 (normDef_18 w (IsAbsAbsLePred4 c i g)) = IsAbsAbsLePred4 c i g := abs_le_lem_134 (hf i g)
      have e := (core_arithmetic_eq_lem_10532 _).1 hr g
      have hl : matrixDef_726 (normDef_18 w (IsAbsAbsLePred4 c T g)) ≤ σ := (hr g (Fin.last T)).trans_le (by rw [Fin.val_last, sum_eq_lem_482]; exact hs)
      exact ⟨e.1, e.2, Nat.lt_or_eq_of_le hl⟩

lemma sum_le_lem_506 {a : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (σ : ℕ) (matrix_eq_zero_lem_168 : card J ≤ 2 ^ T) :
    TensorLiouvilleNs180 (100 * (card J + (T + 1) ^ 2)) fun x : BitHypercube T → ι → F => propIndicator (∑ g, wt (a (x g)) ≤ σ) := by
  by_cases hσ : σ < 2 ^ (2 * T + 1)
  · exact sum_le_lem_1450 ha hσ matrix_eq_zero_lem_168
  refine tensor_liouville_eq_lem_310 (prod_eq_lem_326 (T := T) (tensor_liouville_eq_lem_76 (ι := BitHypercube T × ι) (s := 100 * (card J + (T + 1) ^ 2))))
    le_rfl fun x => ?_
  rw [prod_const_one, core_arithmetic_eq_zero_lem_194]
  calc ∑ g, wt (a (x g)) ≤ ∑ _g : BitHypercube T, card J := sum_le_sum fun g _ => core_arithmetic_le_lem_4040 _
    _ = 2 ^ T * card J := by simp [BitHypercube]
    _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ matrix_eq_zero_lem_168
    _ ≤ σ := by rw [← pow_add]; exact (Nat.pow_le_pow_right two_pos (by omega)).trans (not_lt.1 hσ)

end PolynomialRingsNs10
end
end PlacedTensorLiouville.PlaquetteModels
