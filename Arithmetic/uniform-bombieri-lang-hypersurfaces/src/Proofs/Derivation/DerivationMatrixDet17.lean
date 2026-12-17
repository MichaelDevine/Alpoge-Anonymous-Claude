import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.AuxNs2872

open Matrix

noncomputable section

def derivationDef_48 : Prop :=
  ∀ (aux_sym_10288 K : Type) [Field aux_sym_10288] [CharZero aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]
    (s : K) (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K), AuxNs1802 s aux_sym_4684 l →
    ∀ r : K, 2 * l * (l - 1) * aux_sym_4684 r + aux_sym_4684 l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {aux_sym_10288 K : Type*} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]

def aux_sym_1028 (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def aux_decl_778 (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem eq_zero_of_derivation_lem_116 (aux_sym_4684 : Derivation aux_sym_10288 K K) : aux_sym_4684 (2 : K) = 0 := by
  simpa using aux_sym_4684.map_natCast 2

theorem eq_of_derivation_lem_210 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (n : Fin 3 → K) :
    aux_sym_1652 aux_sym_4684 l n 0 = aux_sym_4684 (n 0) - aux_sym_4684 l * (2 * aux_sym_8266.a l * n 1) ∧
    aux_sym_1652 aux_sym_4684 l n 1 = aux_sym_4684 (n 1) - aux_sym_4684 l * (-(1 / 2) * n 0 + aux_sym_8266.a l * n 2) ∧
    aux_sym_1652 aux_sym_4684 l n 2 = aux_sym_4684 (n 2) - aux_sym_4684 l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [aux_sym_1652, aux_sym_10372, matrixDef_123, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem eq_of_derivation_lem_110 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (n m : Fin 3 → K) :
    aux_sym_1652 aux_sym_4684 l (aux_sym_1028 n m) = aux_sym_1028 (aux_sym_1652 aux_sym_4684 l n) m + aux_sym_1028 n (aux_sym_1652 aux_sym_4684 l m) := by
  obtain ⟨a0, a1, a2⟩ := eq_of_derivation_lem_210 aux_sym_4684 l (aux_sym_1028 n m)
  obtain ⟨n0, n1, aux_sym_6544⟩ := eq_of_derivation_lem_210 aux_sym_4684 l n
  obtain ⟨m0, m1, aux_sym_1112⟩ := eq_of_derivation_lem_210 aux_sym_4684 l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [aux_sym_1028, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, eq_zero_of_derivation_lem_116]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [aux_sym_1028, Pi.add_apply, n0, n1, aux_sym_6544, m0, m1, aux_sym_1112]
    simp [Derivation.leibniz, eq_zero_of_derivation_lem_116]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [aux_sym_1028, Pi.add_apply, n1, aux_sym_6544, m1, aux_sym_1112]
    simp [Derivation.leibniz, eq_zero_of_derivation_lem_116]; ring

theorem aux_eq_zero_lem_1250 (n : Fin 3 → K) : aux_sym_1028 n n = 0 := by
  funext i; fin_cases i <;> simp [aux_sym_1028, mul_comm]

theorem aux_lem_33066 (n m p : Fin 3 → K) : aux_sym_1028 (aux_sym_1028 n m) (aux_sym_1028 n p) = (-4 * aux_decl_778 n m p) • n := by
  funext i; fin_cases i <;> simp [aux_sym_1028, aux_decl_778] <;> ring

theorem aux_eq_lem_3321 [CharZero K] {n m : Fin 3 → K} (hn : n ≠ 0) (h : aux_sym_1028 n m = 0) : ∃ β : K, m = β • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [aux_sym_1028] at h0 h1 h2
  by_cases e0 : n 0 = 0
  · by_cases e1 : n 1 = 0
    · have e2 : n 2 ≠ 0 := by
        intro e2; apply hn; funext i; fin_cases i <;> simp [e0, e1, e2]
      refine ⟨m 2 / n 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
    · refine ⟨m 1 / n 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
  · refine ⟨m 0 / n 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)

theorem det_eq_of_derivation_lem_2 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (n : Fin 3 → K) :
    (aux_sym_3295 aux_sym_4684 l n).det = aux_decl_778 n (aux_sym_1652 aux_sym_4684 l n) (aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l n)) := by
  simp [aux_sym_3295, Matrix.det_fin_three, aux_decl_778]; ring

theorem ne_zero_of_derivation_lem_5 [CharZero K] (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : aux_decl_778 n (aux_sym_1652 aux_sym_4684 l n) (aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, aux_sym_1652 aux_sym_4684 l v = β • v := by
  by_cases hc : aux_sym_1028 n (aux_sym_1652 aux_sym_4684 l n) = 0
  · obtain ⟨β, hβ⟩ := aux_eq_lem_3321 hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply aux_eq_lem_3321 hc
    rw [eq_of_derivation_lem_110, aux_eq_zero_lem_1250, zero_add, aux_lem_33066, hd]; simp

end Field

section Main

variable {aux_sym_10288 K : Type*} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K] [CharZero K]

theorem eq_of_derivation_lem_391 (aux_sym_4684 : Derivation aux_sym_10288 K K) (x y z : K) :
    aux_sym_4684 (x * y * z) = aux_sym_4684 x * y * z + x * aux_sym_4684 y * z + x * y * aux_sym_4684 z := by
  simp [Derivation.leibniz]; ring

theorem eq_zero_of_derivation_lem_8 (aux_sym_4684 : Derivation aux_sym_10288 K K) : aux_sym_4684 ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, eq_zero_of_derivation_lem_116]; simp

theorem eq_of_derivation_lem_557 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l β : K) (v : Fin 3 → K)
    (aux_sym_6589 : aux_sym_1652 aux_sym_4684 l v = β • v) :
    aux_sym_4684 (v 0) = β * v 0 + aux_sym_4684 l * (2 * aux_sym_8266.a l * v 1) ∧
    aux_sym_4684 (v 1) = β * v 1 + aux_sym_4684 l * (-(2⁻¹) * v 0 + aux_sym_8266.a l * v 2) ∧
    aux_sym_4684 (v 2) = β * v 2 - aux_sym_4684 l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := eq_of_derivation_lem_210 aux_sym_4684 l v
  have h0 := congrFun aux_sym_6589 0
  have h1 := congrFun aux_sym_6589 1
  have h2 := congrFun aux_sym_6589 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - e0
  · linear_combination h1 - e1
  · linear_combination h2 - e2

theorem aux_sym_10138 {l : K} (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) : aux_sym_8266.a l ≠ 0 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr aux_sym_2961
  simp [aux_sym_8266.a, h_step_17229, this]

theorem aux_eq_lem_16589 {l : K} (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) : 2 * l * (l - 1) * aux_sym_8266.a l = 1 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr aux_sym_2961
  simp only [aux_sym_8266.a]; field_simp

theorem ne_zero_of_derivation_lem_29 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l β : K) (v : Fin 3 → K) (hdl : aux_sym_4684 l ≠ 0)
    (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) (aux_sym_10642 : v ≠ 0) (aux_sym_6589 : aux_sym_1652 aux_sym_4684 l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := eq_of_derivation_lem_557 aux_sym_4684 l β v aux_sym_6589
  have ha := aux_sym_10138 h_step_17229 aux_sym_2961
  intro e0
  rw [e0] at h0 h1
  simp only [map_zero, mul_zero, zero_add] at h0
  have e1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  rw [e1] at h1
  simp only [map_zero, mul_zero, zero_add, neg_mul] at h1
  have e2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  apply aux_sym_10642; funext i; fin_cases i <;> simp [e0, e1, e2]

theorem eq_of_derivation_lem_321 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l β : K) (v : Fin 3 → K) (aux_sym_6589 : aux_sym_1652 aux_sym_4684 l v = β • v) :
    aux_sym_4684 (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := eq_of_derivation_lem_557 aux_sym_4684 l β v aux_sym_6589
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem of_derivation_lem_152 (hM2 : AuxNs358) (aux_sym_10288 K : Type) [Field aux_sym_10288] [CharZero aux_sym_10288] [Field K]
    [Algebra aux_sym_10288 K] (s : K) (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (hS : AuxNs1802 s aux_sym_4684 l) (β : K)
    (v : Fin 3 → K) (aux_sym_10642 : v ≠ 0) (aux_sym_6589 : aux_sym_1652 aux_sym_4684 l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_10288 K).injective
  obtain ⟨aux_sym_6778, hfin, hdl, h_step_17229, aux_sym_2961⟩ := hS
  have he := ne_zero_of_derivation_lem_29 aux_sym_4684 l β v hdl h_step_17229 aux_sym_2961 aux_sym_10642 aux_sym_6589
  obtain ⟨h0, h1, h2⟩ := eq_of_derivation_lem_557 aux_sym_4684 l β v aux_sym_6589
  set aux_sym_2212 := (v 1 * v 1 - v 0 * v 2)⁻¹ with h_step_42409
  have h_step_41225 : aux_sym_4684 aux_sym_2212 = -2 * β * aux_sym_2212 := by
    rw [h_step_42409, Derivation.leibniz_inv, eq_of_derivation_lem_321 aux_sym_4684 l β v aux_sym_6589, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * aux_sym_2212
  have hΨ : Ψ.map aux_sym_4684 = aux_sym_4684 l • (aux_sym_10372 l * Ψ) - aux_sym_4684 l • (Ψ * aux_sym_10372 l) := by
    have h_step_10428 : ∀ i j, Ψ i j = v i * w j * aux_sym_2212 := fun _ _ => rfl
    have hw0 : w 0 = -(v 2) * 2⁻¹ := rfl
    have hw1 : w 1 = v 1 := rfl
    have aux_sym_5848 : w 2 = -(v 0) * 2⁻¹ := rfl
    ext i j
    rw [Matrix.map_apply, h_step_10428]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, h_step_10428,
      smul_eq_mul, eq_of_derivation_lem_391]
    fin_cases i <;> fin_cases j <;>
      simp [aux_sym_10372, matrixDef_123, hw0, hw1, aux_sym_5848, Derivation.leibniz, eq_zero_of_derivation_lem_8, h0, h1, h2, h_step_41225] <;> ring
  have := hM2 aux_sym_10288 K s aux_sym_4684 l l ⟨aux_sym_6778, hfin, hdl, h_step_17229, aux_sym_2961⟩ h_step_17229 aux_sym_2961 Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * aux_sym_2212 := rfl
  rw [e] at this
  have h_step_52529 : aux_sym_2212 ≠ 0 := inv_ne_zero hq
  simp [he, h_step_52529] at this

theorem eq_zero_of_derivation_lem_35 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l β : K) (v : Fin 3 → K)
    (hdl : aux_sym_4684 l ≠ 0) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) (aux_sym_10642 : v ≠ 0) (aux_sym_6589 : aux_sym_1652 aux_sym_4684 l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * aux_sym_4684 (v 1 / v 0) + aux_sym_4684 l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := ne_zero_of_derivation_lem_29 aux_sym_4684 l β v hdl h_step_17229 aux_sym_2961 aux_sym_10642 aux_sym_6589
  obtain ⟨h0, h1, _⟩ := eq_of_derivation_lem_557 aux_sym_4684 l β v aux_sym_6589
  have aux_sym_4153 := aux_eq_lem_16589 (K := K) h_step_17229 aux_sym_2961
  set r := v 1 / v 0 with hr0
  have aux_sym_4352 : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : aux_sym_4684 r * v 0 ^ 2 = v 0 * aux_sym_4684 (v 1) - v 1 * aux_sym_4684 (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * aux_sym_4684 r + aux_sym_4684 l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + aux_sym_4684 l * (r * v 0 + v 1) * aux_sym_4352
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - aux_sym_4684 l * hq
      + aux_sym_4684 l * (v 0 * v 2 - 2 * v 1 ^ 2) * aux_sym_4153
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem aux_lem_11002 (hM2 : AuxNs358) (hR : derivationDef_48) : aux_sym_7414 := by
  intro aux_sym_10288 K _ _ _ _ s aux_sym_4684 l hS n hn aux_sym_6395
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_10288 K).injective
  rw [det_eq_of_derivation_lem_2] at aux_sym_6395
  obtain ⟨v, aux_sym_10642, β, aux_sym_6589⟩ := ne_zero_of_derivation_lem_5 aux_sym_4684 l n hn aux_sym_6395
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨aux_sym_6778, hfin, hdl, h_step_17229, aux_sym_2961⟩ := hS
    exact hR aux_sym_10288 K s aux_sym_4684 l ⟨aux_sym_6778, hfin, hdl, h_step_17229, aux_sym_2961⟩ (v 1 / v 0)
      (eq_zero_of_derivation_lem_35 aux_sym_4684 l β v hdl h_step_17229 aux_sym_2961 aux_sym_10642 aux_sym_6589 hq)
  · exact of_derivation_lem_152 hM2 aux_sym_10288 K s aux_sym_4684 l hS β v aux_sym_10642 aux_sym_6589 hq

end Main

end

end aux_sym_8266.M.AuxNs2872
