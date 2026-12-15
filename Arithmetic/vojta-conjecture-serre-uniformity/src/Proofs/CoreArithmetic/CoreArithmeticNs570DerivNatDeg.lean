module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs570CombinatoricsGraphEq

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

variable {k : Type} [Field k]

theorem deriv_nat_deg_ne_zero_lem_2 (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem nat_deg_le_lem_48 {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * natDegDef_16 f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := nat_deg_le_lem_150 f g
  have hg := coeff_nat_deg_le_lem_52 f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← deriv_nat_deg_ne_zero_lem_2 f g c] at hW ⊢
  have coeff_ne_zero_of_val_lem : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have IsPolyCoeffNatDegLePred6 : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree core_arithmetic_eq_zero_lem_46, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree coeff_ne_zero_of_val_lem IsPolyCoeffNatDegLePred6
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem core_arithmetic_le_lem_1824 {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) ≤ valPrimeSpectrumDef_6 v (2 * natDegDef_16 f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := coeff_nat_deg_le_lem_52 f g
    have hf := nat_deg_le_lem_150 f g
    simp only [nat_deg_eq_lem_32, combinatorics_graph_eq_lem_6290]
    omega
  | coe v =>
    simp only [nat_deg_le_lem_122, nat_deg_eq_lem_40]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← deriv_nat_deg_ne_zero_lem_2 f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem card_sum_le_lem_130 {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) + 2 ≤ 2 * natDegDef_16 f g + N.card := by
  have IsPolyCoeffNatDegLePred6 := nat_deg_le_lem_48 hW
  have h₁ := sum_le_of_nat_deg_lem hW (D := 2 * natDegDef_16 f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => core_arithmetic_le_lem_1824 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem core_arithmetic_eq_of_card_lem_12 {f g : k[X]} (hD : natDegDef_16 f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, valPrimeSpectrumDef_6 v 1 (convexMeasureDef_430 v f g) ≠ 0) : g = f * X := by
  by_contra coeff_ne_zero_of_val_lem
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
  have hf := nat_deg_le_lem_150 f g
  have hg := coeff_nat_deg_le_lem_52 f g
  have IsPolyCoeffNatDegLePred6 : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := sum_le_of_nat_deg_lem hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ valPrimeSpectrumDef_6 v 2 (g - f * X) := by
    intro v core_arithmetic_eq_lem_15176
    have hv' := hfix v core_arithmetic_eq_lem_15176
    induction v using OnePoint.rec with
    | infty =>
      simp only [nat_deg_eq_lem_32, combinatorics_graph_eq_lem_6290] at hv' ⊢
      omega
    | coe v =>
      simp only [nat_deg_le_lem_122, nat_deg_eq_lem_40] at hv' ⊢
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using witt_subspace_prop_of_mvpoly_poly_lem_138
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
