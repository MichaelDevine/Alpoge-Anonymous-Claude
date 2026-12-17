module
public import Proofs.Polynomial.PolyFinsetCardEq4

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1091

variable {k : Type} [Field k]

theorem eq_of_poly_lem_94 (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_C_mul]
  ring

theorem poly_le_lem_37 {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * aux_sym_6382 f g := by
  have hf := poly_le_lem_100 f g
  have hg := poly_le_lem_95 f g
  rcases hf.lt_or_eq with hlt | heq
  · have := natDegree_wronskian_lt_add hW
    omega
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hW (wronskian_zero_left g)
  have hlc : f.coeff (aux_sym_6382 f g) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr aux_sym_706
  obtain ⟨c, hc⟩ : ∃ c, c * f.coeff (aux_sym_6382 f g) = g.coeff (aux_sym_6382 f g) := ⟨_, div_mul_cancel₀ _ hlc⟩
  have hh : (g - C c * f).natDegree ≤ aux_sym_6382 f g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    obtain rfl | hn' : n = aux_sym_6382 f g ∨ aux_sym_6382 f g < n := by omega
    · rw [coeff_sub, coeff_C_mul, hc, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn'),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hW' : wronskian f (g - C c * f) ≠ 0 := by rwa [eq_of_poly_lem_94]
  have := natDegree_wronskian_lt_add hW'
  rw [eq_of_poly_lem_94] at this
  omega

theorem le_of_poly_lem_33 {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) ≤ aux_sym_7900 v (2 * aux_sym_6382 f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    rw [eq_of_poly_lem_307, poly_eq_lem_39, poly_eq_lem_39]
    have h1 := poly_le_lem_37 hW
    have h2 := natDegree_wronskian_lt_add hW
    have h3 := poly_le_lem_95 f g
    omega
  | coe c =>
    rw [eq_of_poly_lem_56, aux_eq_lem_7340, aux_eq_lem_7340]
    have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
    have hd : (X - C c) ^ (rootMultiplicity c (g - C c * f) - 1) ∣ wronskian f g := by
      rw [← eq_of_poly_lem_94 f g c, wronskian]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _)
    have := (le_rootMultiplicity_iff hW).mpr hd
    omega

theorem card_sum_le_of_poly_lem {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) + 2 ≤ 2 * aux_sym_6382 f g + N.card := by
  have aux_sym_8921 := poly_le_lem_37 hW
  have hsum := sum_le_of_poly_finset_lem_4 hW (show (wronskian f g).natDegree ≤ 2 * aux_sym_6382 f g - 2 by omega) N
  have hle : ∑ v ∈ N, aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) ≤
      ∑ v ∈ N, (aux_sym_7900 v (2 * aux_sym_6382 f g - 2) (wronskian f g) + 1) :=
    Finset.sum_le_sum fun v _ => le_of_poly_lem_33 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

theorem eq_of_poly_finset_lem_3 {f g : k[X]} (hD : aux_sym_6382 f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, aux_sym_7900 v 1 (aux_sym_5435 v f g) ≠ 0) : g = f * X := by
  have hf := poly_le_lem_100 f g
  have hg := poly_le_lem_95 f g
  rw [hD] at hf hg
  by_contra aux_sym_8036
  have hP : g - f * X ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  have hfX : (f * X).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
  have h_step_39703 : ∀ n, g.natDegree ≤ n → f.natDegree + 1 ≤ n → (g - f * X).natDegree ≤ n :=
    fun n h1 h2 => (natDegree_sub_le _ _).trans (max_le h1 (hfX.trans h2))
  have key : ∀ v ∈ N, 1 ≤ aux_sym_7900 v 2 (g - f * X) := by
    intro v aux_sym_6589
    have hv' := hfix v aux_sym_6589
    induction v using OnePoint.rec with
    | infty =>
      rw [eq_of_poly_lem_307, poly_eq_lem_39] at hv'
      rw [poly_eq_lem_39]
      have := h_step_39703 1 (by omega) (by omega)
      omega
    | coe c =>
      rw [eq_of_poly_lem_56, aux_eq_lem_7340] at hv'
      rw [aux_eq_lem_7340]
      have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hv')).2
      apply (rootMultiplicity_pos hP).mpr
      simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X] at hr ⊢
      linear_combination hr
  have hsum := sum_le_of_poly_finset_lem_4 hP (h_step_39703 2 (by omega) (by omega)) N
  have hcard := Finset.card_nsmul_le_sum N _ 1 key
  rw [smul_eq_mul, mul_one] at hcard
  omega

end aux_sym_4249.aux_sym_1256.AuxNs1091
