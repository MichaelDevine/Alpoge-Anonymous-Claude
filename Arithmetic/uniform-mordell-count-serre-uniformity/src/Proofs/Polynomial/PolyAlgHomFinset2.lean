module
public import Proofs.Polynomial.PolyAlgHomFinsetNeZero

@[expose] public section

namespace AuxNs3019

open scoped Polynomial

theorem aux_lem_31170 : polyDef_158 := by
  intro L _ _ A B α β hΔ
  refine ⟨(2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2) / 2,
    -(3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 2,
    Polynomial.C (2 * A * (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 3) +
      Polynomial.C ((2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2)) * Polynomial.X +
      Polynomial.C (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) *
        Polynomial.X ^ 2, ?_, ?_⟩
  · have h_step_49070 : A ^ 3 * 4 + B ^ 2 * 27 ≠ 0 := by
      rwa [mul_comm (A ^ 3), mul_comm (B ^ 2)]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one]
    field_simp
    ring_nf
  · field_simp
    ring

private lemma aux_ne_zero_lem_1028 {L : Type} [Field L] (e : L) : RatFunc.X - RatFunc.C e ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  intro h
  have h' : Polynomial.X - Polynomial.C e = 0 :=
    RatFunc.algebraMap_injective L (by rw [h, map_zero])
  exact Polynomial.X_sub_C_ne_zero e h'

private lemma aux_eq_zero_lem_211 {L : Type} [Field L] (n : ℕ) [n.AtLeastTwo] :
    polyAlgHomDef_15 (OfNat.ofNat n : RatFunc L) = 0 := by
  have h := poly_alg_hom_lem_28 (OfNat.ofNat n : L[X])
  rw [map_ofNat, Polynomial.derivative_ofNat, map_zero] at h
  exact h

theorem aux_eq_lem_13140 {L : Type} [Field L] (A B : L) :
    polyAlgHomDef_15 (auxDef_11034 A B) = 3 * RatFunc.X ^ 2 + RatFunc.C A := by
  unfold auxDef_11034
  rw [aux_eq_lem_8508, aux_eq_lem_8508, aux_eq_lem_8310, aux_eq_lem_9018, aux_eq_lem_13386,
    aux_eq_zero_lem_412, aux_eq_zero_lem_412]
  push_cast
  ring

theorem aux_eq_lem_1575 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    auxDef_1963 A B (h + k) = auxDef_1963 A B h + auxDef_1963 A B k := by
  unfold auxDef_1963
  rw [aux_eq_lem_8508]
  ring

theorem aux_eq_lem_11789 {L : Type} [Field L] (A B c : L) (h : RatFunc L) :
    auxDef_1963 A B (RatFunc.C c * h) = RatFunc.C c * auxDef_1963 A B h := by
  unfold auxDef_1963
  rw [aux_eq_lem_10515]
  ring

theorem aux_eq_lem_6783 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    auxDef_1963 A B (h - k) = auxDef_1963 A B h - auxDef_1963 A B k := by
  unfold auxDef_1963
  rw [aux_eq_lem_6037]
  ring

theorem sum_eq_of_finset_lem_12 {L : Type} [Field L] {ι : Type} (A B : L) (s : Finset ι)
    (h : ι → RatFunc L) :
    auxDef_1963 A B (∑ i ∈ s, h i) = ∑ i ∈ s, auxDef_1963 A B (h i) := by
  unfold auxDef_1963
  rw [sum_eq_of_finset_lem_3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem aux_lem_14931 : auxDef_12720 := by
  intro L _ _ A B e
  have aux_sym_8036 := aux_ne_zero_lem_1028 e
  unfold auxDef_1963
  rw [aux_eq_lem_4722 _ _ aux_sym_8036, aux_eq_lem_13041, aux_eq_zero_lem_211, aux_eq_lem_6037,
    aux_eq_lem_13386, aux_eq_zero_lem_412]
  unfold auxDef_11034
  simp only [map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

theorem aux_ne_zero_lem_844 {L : Type} [Field L] (A B : L) : auxDef_11034 A B ≠ 0 := by
  have h : auxDef_11034 A B = algebraMap L[X] (RatFunc L)
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    simp [auxDef_11034, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : L[X]) = 0 :=
    RatFunc.algebraMap_injective L (by rw [h0, map_zero])
  have h2 := congrArg (fun q : L[X] => q.coeff 3) h1
  simp at h2

theorem aux_lem_12399 : polyAevalDef_18 := by
  intro L _ _ A B A' B' I U h_step_40572 aux_sym_5952
  have hf := aux_ne_zero_lem_844 A B
  set J := polyAlgHomDef_15 I with h_step_5234
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with h_step_15761
  have hG : G ≠ 0 := by
    rw [← h_step_40572]
    exact mul_ne_zero hf (pow_ne_zero 2 aux_sym_5952)
  have h_step_30293 : polyAlgHomDef_15 G = (3 * I ^ 2 + RatFunc.C A') * J := by
    rw [h_step_15761, aux_eq_lem_8508, aux_eq_lem_8508, aux_eq_lem_8310, aux_eq_lem_10515,
      aux_eq_zero_lem_412]
    push_cast
    ring
  have hD := congrArg polyAlgHomDef_15 h_step_40572
  rw [aux_eq_lem_9018, aux_eq_lem_8310, aux_eq_lem_13140, h_step_30293] at hD
  have hJ2 : polyAlgHomDef_15 J =
      (3 * I ^ 2 + RatFunc.C A' - (3 * RatFunc.X ^ 2 + RatFunc.C A) * J) /
        (2 * auxDef_11034 A B) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hf)]
    apply mul_left_cancel₀ aux_sym_5952
    push_cast at hD
    linear_combination hD
  unfold auxDef_1963
  rw [aux_eq_lem_9018, aux_eq_lem_4722 _ _ hG, poly_aeval_lem_3, h_step_30293, hJ2]
  rw [← h_step_40572]
  field_simp
  ring

end AuxNs3019
