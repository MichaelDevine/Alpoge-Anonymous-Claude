module

public import Proofs.Polynomial.PolyFinsetCardEq2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1091

variable {k : Type} [Field k]

theorem eq_of_poly_lem_94 (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem poly_le_lem_37 {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * aux_sym_6382 f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := poly_le_lem_100 f g
  have hg := poly_le_lem_95 f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have aux_sym_706 : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 aux_sym_706
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← eq_of_poly_lem_94 f g c] at hW ⊢
  have aux_sym_8036 : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have aux_sym_8921 : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree aux_sym_706, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree aux_sym_8036 aux_sym_8921
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem le_of_poly_lem_33 {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) ≤ aux_sym_7900 v (2 * aux_sym_6382 f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := poly_le_lem_95 f g
    have hf := poly_le_lem_100 f g
    simp only [poly_eq_lem_39, eq_of_poly_lem_307]
    omega
  | coe v =>
    simp only [aux_eq_lem_7340, eq_of_poly_lem_56]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← eq_of_poly_lem_94 f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem card_sum_le_of_poly_lem {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) + 2 ≤ 2 * aux_sym_6382 f g + N.card := by
  have aux_sym_8921 := poly_le_lem_37 hW
  have h₁ := sum_le_of_poly_finset_lem_4 hW (D := 2 * aux_sym_6382 f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => le_of_poly_lem_33 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem eq_of_poly_finset_lem_3 {f g : k[X]} (hD : aux_sym_6382 f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, aux_sym_7900 v 1 (aux_sym_5435 v f g) ≠ 0) : g = f * X := by
  by_contra aux_sym_8036
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 aux_sym_8036
  have hf := poly_le_lem_100 f g
  have hg := poly_le_lem_95 f g
  have aux_sym_8921 : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := sum_le_of_poly_finset_lem_4 hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ aux_sym_7900 v 2 (g - f * X) := by
    intro v aux_sym_6589
    have hv' := hfix v aux_sym_6589
    induction v using OnePoint.rec with
    | infty =>
      simp only [poly_eq_lem_39, eq_of_poly_lem_307] at hv' ⊢
      omega
    | coe v =>
      simp only [aux_eq_lem_7340, eq_of_poly_lem_56] at hv' ⊢
      have aux_sym_5102 : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using aux_sym_5102
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end aux_sym_4249.aux_sym_1256.AuxNs1091
