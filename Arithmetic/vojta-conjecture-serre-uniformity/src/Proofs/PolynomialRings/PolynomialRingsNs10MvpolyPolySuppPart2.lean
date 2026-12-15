module
public import Proofs.PolynomialRings.PolynomialRingsNs10PolynomialRings50

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10

section ConvexMeasureNs2232
open MvPolynomial

private def mvpolyPolySuppDef_64 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyPolySuppDef_64 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold mvpolyPolySuppDef_64
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (P + Q) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (P + Q) (S := P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_74 P Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_74 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem mvpoly_poly_supp_eq_lem_42 {σ : Type} (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (-P) = mvpolyPolySuppDef_64 P := by
  simp [mvpolyPolySuppDef_64, support_neg]

private theorem mvpoly_poly_supp_eq_zero_lem_20 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_64 (monomial s c) = c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 _ (S := {s}) support_monomial_subset]
  simp

private theorem polynomial_rings_le_of_mvpoly_poly_lem_154 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (P * Q) ≤ mvpolyPolySuppDef_64 P * mvpolyPolySuppDef_64 Q := by
  have hz : mvpolyPolySuppDef_64 (0 : MvPolynomial σ ℤ) = 0 := by simp [mvpolyPolySuppDef_64]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive mvpolyPolySuppDef_64 hz.le abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive mvpolyPolySuppDef_64 hz.le abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans ?_
  simp only [monomial_mul_monomial, mvpoly_poly_supp_eq_zero_lem_20, Int.natAbs_mul]
  rw [mvpolyPolySuppDef_64, mvpolyPolySuppDef_64, Finset.sum_mul_sum]

private theorem mvpoly_poly_le_lem_90 {σ : Type} (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_618 {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : Bounded2 b P)
    (hc : Bounded2 b c) (hw : Bounded2 g w) : Bounded2 (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : mvpolyPolySuppDef_64 (P - c * w) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 c * mvpolyPolySuppDef_64 w := by
      rw [sub_eq_add_neg]
      exact (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans (by rw [mvpoly_poly_supp_eq_lem_42]; exact Nat.add_le_add_left (polynomial_rings_le_of_mvpoly_poly_lem_154 _ _) _)
    have h2 : mvpolyPolySuppDef_64 c * mvpolyPolySuppDef_64 w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : mvpolyPolySuppDef_64 P ≤ 2 ^ b := hP.2
    show mvpolyPolySuppDef_64 (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith

end ConvexMeasureNs2232

open Polynomial

private theorem coeff_nat_deg_eq_of_mvpoly_poly_lem {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    X ^ (k + 1) %ₘ W = X * (X ^ k %ₘ W) - C ((X ^ k %ₘ W).coeff (W.natDegree - 1)) * W := by
  set r := X ^ k %ₘ W with hr
  set c := r.coeff (W.natDegree - 1)
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree h_prod_ne_zero_hyp_6]; exact degree_modByMonic_lt _ hW
  have IsPolyCoeffNatDegLePred6 : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree h_prod_ne_zero_hyp_6, degree_lt_iff_coeff_zero]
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
  rw [← (modByMonic_eq_self_iff hW).mpr IsPolyCoeffNatDegLePred6]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h

theorem nat_deg_le_lem_166 : MvpolyPolyCoeffStruct32 := by
  intro σ g k W hW h_step_hyp_44912
  by_cases val_fld_3716 : W = 1
  · subst val_fld_3716
    intro j
    simpa [modByMonic_one] using mvpoly_poly_le_lem_90 _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact val_fld_3716 (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : (1 : Polynomial (MvPolynomial σ ℤ)) %ₘ W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [Bounded2]
    · exact mvpoly_poly_le_lem_90 _
  | succ k ih =>
    intro j
    rw [coeff_nat_deg_eq_of_mvpoly_poly_lem hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine polynomial_rings_prop_of_mvpoly_poly_lem_618 ?_ (ih _) (h_step_hyp_44912 j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact mvpoly_poly_le_lem_90 _
    · rw [coeff_X_mul]; exact ih j

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
