import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs3053

def F {K : Type} [Field K] (a b c e : K) : K := aux_sym_3862 ((a - b) ^ 2 - 4 * (c * e)) (a * b) (c * e)

theorem aux_eq_lem_1023 {K : Type} [Field K] (v : Fin 4 → K) : auxDef_523 v = F (v 0) (v 1) (v 2) (v 3) := rfl

theorem aux_eq_lem_7303 {K : Type} [Field K] (u : Fin 4 → K) :
    auxDef_523 (u ∘ aux_sym_71 0) = F (u 0) (u 1) (u 2) (u 3) := by
  simp [aux_eq_lem_1023, aux_sym_71, Function.comp_apply, Equiv.swap_apply_def]

theorem aux_eq_lem_5651 {K : Type} [Field K] (u : Fin 4 → K) :
    auxDef_523 (u ∘ aux_sym_71 1) = F (u 0) (u 2) (u 1) (u 3) := by
  simp [aux_eq_lem_1023, aux_sym_71, Function.comp_apply, Equiv.swap_apply_def]

theorem aux_eq_lem_15116 {K : Type} [Field K] (u : Fin 4 → K) :
    auxDef_523 (u ∘ aux_sym_71 2) = F (u 0) (u 3) (u 2) (u 1) := by
  simp [aux_eq_lem_1023, aux_sym_71, Function.comp_apply, Equiv.swap_apply_def]

theorem aux_decl_327 {K : Type} [Field K] (a b c e : K) (hs : a + b + c + e = 0) (h : F a b c e = 0) :
    F a b c e = 0 ∧ F b a c e = 0 ∧ F a b e c = 0 ∧ F b a e c = 0 ∧
      F c e a b = 0 ∧ F e c a b = 0 ∧ F c e b a = 0 ∧ F e c b a = 0 := by
  have hm : (c - e) ^ 2 - 4 * (a * b) = (a - b) ^ 2 - 4 * (c * e) := by
    linear_combination (c + e - a - b) * hs
  have h_step_12413 : F c e a b = F a b c e := by
    unfold F; rw [hm]; unfold aux_sym_3862; ring
  have h1 : ∀ x y z w : K, F y x z w = F x y z w := by intro x y z w; unfold F; ring_nf
  have h2 : ∀ x y z w : K, F x y w z = F x y z w := by intro x y z w; unfold F; ring_nf
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact h
  · rw [h2]; exact h
  · rw [h1, h2]; exact h
  · rw [h_step_12413]; exact h
  · rw [h1, h_step_12413]; exact h
  · rw [h2, h_step_12413]; exact h
  · rw [h1, h2, h_step_12413]; exact h

theorem aux_sym_110 {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    A ^ 8 + B ^ 8 + -C ^ 8 + -E ^ 8 = 0 ∧ F (A ^ 8) (B ^ 8) (-C ^ 8) (-E ^ 8) = 0 := by
  set β := α ^ 2 with h_step_28129
  set P := A * B with hP
  set Q := C * E with hQ
  have hβ : β ^ 2 = 2 := by rw [h_step_28129, ← pow_mul]; exact hα
  have s1 : (A ^ 2 + B ^ 2) ^ 2 = β * Q ^ 2 := by rw [h1, h_step_28129, hQ]; ring
  have s2 : (C ^ 2 + E ^ 2) ^ 2 = β * P ^ 2 := by rw [h2, h_step_28129, hP]; ring
  have hAB : A ^ 8 + B ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((A ^ 2 + B ^ 2) ^ 2 + β * Q ^ 2 - 4 * P ^ 2) * s1 + Q ^ 4 * hβ
  have hCE : C ^ 8 + E ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((C ^ 2 + E ^ 2) ^ 2 + β * P ^ 2 - 4 * Q ^ 2) * s2 + P ^ 4 * hβ
  refine ⟨by linear_combination hAB - hCE, ?_⟩
  have hm : (A ^ 8 - B ^ 8) ^ 2 - 4 * (-C ^ 8 * -E ^ 8)
      = 8 * P ^ 2 * Q ^ 2 * (5 * P ^ 2 * Q ^ 2 - 2 * β * (P ^ 4 + Q ^ 4)) := by
    linear_combination (A ^ 8 + B ^ 8 + (2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2)) * hAB
      + 16 * P ^ 4 * Q ^ 4 * hβ
  have hp : A ^ 8 * B ^ 8 = P ^ 8 := by rw [hP]; ring
  have ht : -C ^ 8 * -E ^ 8 = Q ^ 8 := by rw [hQ]; ring
  unfold F
  rw [hm, hp, ht]
  unfold aux_sym_3862
  linear_combination 65536 * P ^ 8 * Q ^ 8 * (P ^ 4 + Q ^ 4) ^ 2 * (P ^ 8 * β ^ 2 + 2 * P ^ 8
    - 10 * P ^ 6 * Q ^ 2 * β + 2 * P ^ 4 * Q ^ 4 * β ^ 2 + 21 * P ^ 4 * Q ^ 4
    - 10 * P ^ 2 * Q ^ 6 * β + Q ^ 8 * β ^ 2 + 2 * Q ^ 8) * hβ

theorem aux_sym_113 {K : Type} [Field K] (u : Fin 4 → K) (i0 aux_sym_7635 aux_sym_4725 aux_sym_5959 : Fin 4) (aux_sym_3145 : i0 ≠ aux_sym_7635)
    (h_step_32407 : i0 ≠ aux_sym_4725) (h_step_12017 : i0 ≠ aux_sym_5959) (h12 : aux_sym_7635 ≠ aux_sym_4725) (h13 : aux_sym_7635 ≠ aux_sym_5959) (h23 : aux_sym_4725 ≠ aux_sym_5959)
    (hs : u i0 + u aux_sym_7635 + u aux_sym_4725 + u aux_sym_5959 = 0) (hF : F (u i0) (u aux_sym_7635) (u aux_sym_4725) (u aux_sym_5959) = 0) :
    auxDef_13978 u := by
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799, aux_sym_10425, aux_sym_6012, aux_sym_7354⟩ := aux_decl_327 _ _ _ _ hs hF
  fin_cases i0 <;> fin_cases aux_sym_7635 <;> fin_cases aux_sym_4725 <;> fin_cases aux_sym_5959 <;>
    simp only [ne_eq, not_true_eq_false] at aux_sym_3145 h_step_32407 h_step_12017 h12 h13 h23 <;>
    first
    | (refine ⟨0, ?_⟩; rw [aux_eq_lem_7303]; assumption)
    | (refine ⟨1, ?_⟩; rw [aux_eq_lem_5651]; assumption)
    | (refine ⟨2, ?_⟩; rw [aux_eq_lem_15116]; assumption)

end AuxNs3053

theorem AuxNs3053 : auxDef_484 := by
  intro K _ u h
  obtain ⟨σ, α, A, B, C, E, hα, h_step_45589, h_step_48128, h_step_3777, h_step_53876, h1, h2⟩ := h
  obtain ⟨hs, hF⟩ := AuxNs3053.aux_sym_110 α A B C E hα h1 h2
  have hC : -C ^ 8 = u (σ 2) := by rw [h_step_3777]; ring
  have hE : -E ^ 8 = u (σ 3) := by rw [h_step_53876]; ring
  rw [h_step_45589, h_step_48128, hC, hE] at hs hF
  exact AuxNs3053.aux_sym_113 u _ _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hs hF

end aux_sym_5167.AuxNs2095
