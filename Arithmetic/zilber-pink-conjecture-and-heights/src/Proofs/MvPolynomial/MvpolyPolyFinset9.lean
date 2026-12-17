module
public import Proofs.MvPolynomial.MvpolyPolyCard2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32

section AuxNs6858
open MvPolynomial

private def coeffSumDef_11 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_12 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffSumDef_11 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold coeffSumDef_11
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem aux_le_lem_4107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_11 (P + Q) ≤ coeffSumDef_11 P + coeffSumDef_11 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 (P + Q) (S := P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_finset_lem_12 P Finset.subset_union_left, coeff_sum_eq_of_finset_lem_12 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem eq_of_mvpoly_lem_291 {σ : Type} (P : MvPolynomial σ ℤ) : coeffSumDef_11 (-P) = coeffSumDef_11 P := by
  simp [coeffSumDef_11, support_neg]

private theorem aux_lem_20747 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : coeffSumDef_11 (monomial s c) = c.natAbs := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 _ (S := {s}) support_monomial_subset]
  simp

private theorem aux_le_lem_8748 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_11 (P * Q) ≤ coeffSumDef_11 P * coeffSumDef_11 Q := by
  have hz : coeffSumDef_11 (0 : MvPolynomial σ ℤ) = 0 := by simp [coeffSumDef_11]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive coeffSumDef_11 hz.le aux_le_lem_4107 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive coeffSumDef_11 hz.le aux_le_lem_4107 _ _).trans ?_
  simp only [monomial_mul_monomial, aux_lem_20747, Int.natAbs_mul]
  rw [coeffSumDef_11, coeffSumDef_11, Finset.sum_mul_sum]

private theorem mvpoly_lem_83 {σ : Type} (b : ℕ) : aux_sym_388 b (0 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388]

private theorem of_mvpoly_lem_230 {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : aux_sym_388 b P)
    (hc : aux_sym_388 b c) (hw : aux_sym_388 g w) : aux_sym_388 (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : coeffSumDef_11 (P - c * w) ≤ coeffSumDef_11 P + coeffSumDef_11 c * coeffSumDef_11 w := by
      rw [sub_eq_add_neg]
      exact (aux_le_lem_4107 _ _).trans (by rw [eq_of_mvpoly_lem_291]; exact Nat.add_le_add_left (aux_le_lem_8748 _ _) _)
    have h2 : coeffSumDef_11 c * coeffSumDef_11 w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : coeffSumDef_11 P ≤ 2 ^ b := hP.2
    show coeffSumDef_11 (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith

end AuxNs6858

open Polynomial

private theorem poly_coeff_eq_of_mvpoly_lem_7 {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    X ^ (k + 1) %ₘ W = X * (X ^ k %ₘ W) - C ((X ^ k %ₘ W).coeff (W.natDegree - 1)) * W := by
  set r := X ^ k %ₘ W with hr
  set c := r.coeff (W.natDegree - 1)
  have h_step_30850 : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree h_step_30850]; exact degree_modByMonic_lt _ hW
  have aux_sym_8921 : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree h_step_30850, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by exact_mod_cast (by omega : W.natDegree ≤ m))),
        coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · have h1 : m = W.natDegree - 1 := by omega
      rw [← heq, ← Polynomial.leadingCoeff, hW.leadingCoeff, h1]
      simp [c]
  rw [← (modByMonic_eq_self_iff hW).mpr aux_sym_8921]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h

theorem aux_lem_19629 : mvpolyPolyCoeffDef_9 := by
  intro σ g k W hW h_step_39649
  by_cases aux_sym_6200 : W = 1
  · subst aux_sym_6200
    intro j
    simpa [modByMonic_one] using mvpoly_lem_83 _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact aux_sym_6200 (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : (1 : Polynomial (MvPolynomial σ ℤ)) %ₘ W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [aux_sym_388]
    · exact mvpoly_lem_83 _
  | succ k ih =>
    intro j
    rw [poly_coeff_eq_of_mvpoly_lem_7 hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine of_mvpoly_lem_230 ?_ (ih _) (h_step_39649 j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact mvpoly_lem_83 _
    · rw [coeff_X_mul]; exact ih j

end aux_sym_5167.V.aux_sym_7037.AuxNs32
