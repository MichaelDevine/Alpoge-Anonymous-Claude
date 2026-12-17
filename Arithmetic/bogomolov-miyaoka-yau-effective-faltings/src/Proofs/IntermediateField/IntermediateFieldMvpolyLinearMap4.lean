import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_12033 : auxDef_2967 := by
  intro aux_sym_9179 aux_sym_9862 L Ω K _ _ _ _ _ t x ht hx B hB D hD
  obtain ⟨hff, -, hfH, -, -⟩ := aux_sym_9179 L Ω K t x ht hx B hB
  have s1 : B D (aux_sym_347 K t) = 0 := by rw [hB.symm]; exact hD
  have s2 : B (aux_decl_224 K ({1, x} : Finset K)) (aux_sym_347 K t) = 1 := by rw [hB.symm]; exact hfH
  have aux_sym_7098 : B D (aux_decl_224 K ({1, x} : Finset K)) = B (aux_decl_224 K ({1, x} : Finset K)) D := hB.symm _ _
  by_contra hn
  push Not at hn
  have hc1 : (0 : ℝ) < min 1 (B D D / (|B (aux_decl_224 K ({1, x} : Finset K)) (aux_decl_224 K ({1, x} : Finset K))| + 1)) :=
    lt_min one_pos (div_pos hn (by positivity))
  obtain ⟨de, h_step_27393, h_step_50280⟩ := exists_rat_btwn hc1
  have aux_sym_6653 : (0 : ℝ) < de := h_step_27393
  have aux_sym_1538 : (de : ℝ) ≤ 1 := (h_step_50280.trans_le (min_le_left _ _)).le
  have aux_sym_5488 : (de : ℝ) < B D D / (|B (aux_decl_224 K ({1, x} : Finset K)) (aux_decl_224 K ({1, x} : Finset K))| + 1) :=
    h_step_50280.trans_le (min_le_right _ _)
  set a := B D D with ha
  set b := B (aux_decl_224 K ({1, x} : Finset K)) D with hb
  set c := B (aux_decl_224 K ({1, x} : Finset K)) (aux_decl_224 K ({1, x} : Finset K)) with hc
  have h_step_56180 : (de : ℝ) * (|c| + 1) < a := by rwa [lt_div_iff₀ (by positivity)] at aux_sym_5488
  have key : (de : ℝ) ^ 2 * c < a := by
    have h1 : (de : ℝ) ^ 2 * c ≤ de ^ 2 * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
    have h2 : (de : ℝ) ^ 2 * |c| ≤ de * |c| := by
      have : (de : ℝ) ^ 2 ≤ de := by nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
    nlinarith [abs_nonneg c]
  have hint : b + de * c < a / (2 * de) + b + de * c / 2 := by
    have : de * c / 2 < a / (2 * de) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨T, aux_sym_9572, aux_sym_10464⟩ := exists_rat_btwn hint
  have aux_sym_2418 : ∀ E, B (D + de • aux_decl_224 K ({1, x} : Finset K) - T • aux_sym_347 K t) E =
      B D E + de * B (aux_decl_224 K ({1, x} : Finset K)) E - T * B (aux_sym_347 K t) E := fun E => by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Rat.smul_def]
  have h_step_27128 : ∀ E, B E (D + de • aux_decl_224 K ({1, x} : Finset K) - T • aux_sym_347 K t) =
      B E D + de * B E (aux_decl_224 K ({1, x} : Finset K)) - T * B E (aux_sym_347 K t) := fun E => by
    simp only [map_add, map_sub, map_smul, Rat.smul_def]
  have hfP : B (aux_sym_347 K t) (D + de • aux_decl_224 K ({1, x} : Finset K) - T • aux_sym_347 K t) = de := by
    rw [h_step_27128, hD, hfH, hff]; ring
  have h_step_43303 : B (aux_decl_224 K ({1, x} : Finset K)) (D + de • aux_decl_224 K ({1, x} : Finset K) - T • aux_sym_347 K t) = b + de * c - T := by
    rw [h_step_27128, s2]; ring
  have h_step_40482 : B (D + de • aux_decl_224 K ({1, x} : Finset K) - T • aux_sym_347 K t) (D + de • aux_decl_224 K ({1, x} : Finset K) - T • aux_sym_347 K t) =
      a + 2 * de * b + de ^ 2 * c - 2 * de * T := by
    rw [aux_sym_2418, h_step_27128, h_step_27128, h_step_27128, hff, hfH, s1, s2, aux_sym_7098, hD]; ring
  have e2 : 2 * (de : ℝ) * (a / (2 * de) + b + de * c / 2) = a + 2 * de * b + de ^ 2 * c := by
    field_simp
  have hE := aux_sym_9862 L Ω K t x ht hx B hB _ (by rw [h_step_40482]; nlinarith) (by rw [hfP]; exact aux_sym_6653)
  have := le_of_finset_lem_93 hB (finset_lem_56 x) hE
  rw [h_step_43303] at this
  linarith

end aux_sym_5167.AuxNs6225.AuxNs4727
