import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace CoreArithmeticNs1768

def F {K : Type} [Field K] (a b c e : K) : K := sum_eq_lem_856 ((a - b) ^ 2 - 4 * (c * e)) (a * b) (c * e)

theorem core_arithmetic_eq_lem_1436 {K : Type} [Field K] (v : Fin 4 → K) : abelianHeightsDef_30 v = F (v 0) (v 1) (v 2) (v 3) := rfl

theorem core_arithmetic_eq_lem_11382 {K : Type} [Field K] (u : Fin 4 → K) :
    abelianHeightsDef_30 (u ∘ derivDef_2 0) = F (u 0) (u 1) (u 2) (u 3) := by
  simp [core_arithmetic_eq_lem_1436, derivDef_2, Function.comp_apply, Equiv.swap_apply_def]

theorem core_arithmetic_eq_lem_8786 {K : Type} [Field K] (u : Fin 4 → K) :
    abelianHeightsDef_30 (u ∘ derivDef_2 1) = F (u 0) (u 2) (u 1) (u 3) := by
  simp [core_arithmetic_eq_lem_1436, derivDef_2, Function.comp_apply, Equiv.swap_apply_def]

theorem core_arithmetic_eq_lem_23372 {K : Type} [Field K] (u : Fin 4 → K) :
    abelianHeightsDef_30 (u ∘ derivDef_2 2) = F (u 0) (u 3) (u 2) (u 1) := by
  simp [core_arithmetic_eq_lem_1436, derivDef_2, Function.comp_apply, Equiv.swap_apply_def]

theorem zmodZmodDef_10 {K : Type} [Field K] (a b c e : K) (hs : a + b + c + e = 0) (h : F a b c e = 0) :
    F a b c e = 0 ∧ F b a c e = 0 ∧ F a b e c = 0 ∧ F b a e c = 0 ∧
      F c e a b = 0 ∧ F e c a b = 0 ∧ F c e b a = 0 ∧ F e c b a = 0 := by
  have hm : (c - e) ^ 2 - 4 * (a * b) = (a - b) ^ 2 - 4 * (c * e) := by
    linear_combination (c + e - a - b) * hs
  have h_step_hyp_14074 : F c e a b = F a b c e := by
    unfold F; rw [hm]; unfold sum_eq_lem_856; ring
  have h1 : ∀ x y z w : K, F y x z w = F x y z w := by intro x y z w; unfold F; ring_nf
  have h2 : ∀ x y z w : K, F x y w z = F x y z w := by intro x y z w; unfold F; ring_nf
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact h
  · rw [h2]; exact h
  · rw [h1, h2]; exact h
  · rw [h_step_hyp_14074]; exact h
  · rw [h1, h_step_hyp_14074]; exact h
  · rw [h2, h_step_hyp_14074]; exact h
  · rw [h1, h2, h_step_hyp_14074]; exact h

theorem sum_eq_lem_20 {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    A ^ 8 + B ^ 8 + -C ^ 8 + -E ^ 8 = 0 ∧ F (A ^ 8) (B ^ 8) (-C ^ 8) (-E ^ 8) = 0 := by
  set β := α ^ 2 with h_step_hyp_31898
  set P := A * B with hP
  set Q := C * E with hQ
  have hβ : β ^ 2 = 2 := by rw [h_step_hyp_31898, ← pow_mul]; exact hα
  have s1 : (A ^ 2 + B ^ 2) ^ 2 = β * Q ^ 2 := by rw [h1, h_step_hyp_31898, hQ]; ring
  have s2 : (C ^ 2 + E ^ 2) ^ 2 = β * P ^ 2 := by rw [h2, h_step_hyp_31898, hP]; ring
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
  unfold sum_eq_lem_856
  linear_combination 65536 * P ^ 8 * Q ^ 8 * (P ^ 4 + Q ^ 4) ^ 2 * (P ^ 8 * β ^ 2 + 2 * P ^ 8
    - 10 * P ^ 6 * Q ^ 2 * β + 2 * P ^ 4 * Q ^ 4 * β ^ 2 + 21 * P ^ 4 * Q ^ 4
    - 10 * P ^ 2 * Q ^ 6 * β + Q ^ 8 * β ^ 2 + 2 * Q ^ 8) * hβ

theorem polynomial_rings_mem_lem_2 {K : Type} [Field K] (u : Fin 4 → K) (i0 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 : Fin 4) (matrix_linear_le_lem_662 : i0 ≠ core_arithmetic_le_lem_4728)
    (h_ne_hyp_266 : i0 ≠ core_arithmetic_le_lem_2850) (h_ne_zero_hyp_410 : i0 ≠ core_arithmetic_le_lem_3670) (h12 : core_arithmetic_le_lem_4728 ≠ core_arithmetic_le_lem_2850) (h13 : core_arithmetic_le_lem_4728 ≠ core_arithmetic_le_lem_3670) (h23 : core_arithmetic_le_lem_2850 ≠ core_arithmetic_le_lem_3670)
    (hs : u i0 + u core_arithmetic_le_lem_4728 + u core_arithmetic_le_lem_2850 + u core_arithmetic_le_lem_3670 = 0) (hF : F (u i0) (u core_arithmetic_le_lem_4728) (u core_arithmetic_le_lem_2850) (u core_arithmetic_le_lem_3670) = 0) :
    IsAbelianHeightsExistsPred284 u := by
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704, core_arithmetic_le_lem_6436, core_arithmetic_le_lem_3714, core_arithmetic_le_lem_4550⟩ := zmodZmodDef_10 _ _ _ _ hs hF
  fin_cases i0 <;> fin_cases core_arithmetic_le_lem_4728 <;> fin_cases core_arithmetic_le_lem_2850 <;> fin_cases core_arithmetic_le_lem_3670 <;>
    simp only [ne_eq, not_true_eq_false] at matrix_linear_le_lem_662 h_ne_hyp_266 h_ne_zero_hyp_410 h12 h13 h23 <;>
    first
    | (refine ⟨0, ?_⟩; rw [core_arithmetic_eq_lem_11382]; assumption)
    | (refine ⟨1, ?_⟩; rw [core_arithmetic_eq_lem_8786]; assumption)
    | (refine ⟨2, ?_⟩; rw [core_arithmetic_eq_lem_23372]; assumption)

end CoreArithmeticNs1768

theorem CoreArithmeticNs1768 : AbelianHeightsStruct4 := by
  intro K _ u h
  obtain ⟨σ, α, A, B, C, E, hα, h_step_hyp_51472, h_step_hyp_54350, h_step_hyp_4288, h_exp_hyp_182, h1, h2⟩ := h
  obtain ⟨hs, hF⟩ := CoreArithmeticNs1768.sum_eq_lem_20 α A B C E hα h1 h2
  have hC : -C ^ 8 = u (σ 2) := by rw [h_step_hyp_4288]; ring
  have hE : -E ^ 8 = u (σ 3) := by rw [h_exp_hyp_182]; ring
  rw [h_step_hyp_51472, h_step_hyp_54350, hC, hE] at hs hF
  exact CoreArithmeticNs1768.polynomial_rings_mem_lem_2 u _ _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hs hF

end Arithmetic2.PlaneOctic
