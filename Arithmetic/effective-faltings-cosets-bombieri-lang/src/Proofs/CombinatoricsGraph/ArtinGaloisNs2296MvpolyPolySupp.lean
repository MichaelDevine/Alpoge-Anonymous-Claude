module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

private def mvpolyPolySuppDef_70 (g : ℤ[X]) : ℤ := ∑ i ∈ g.support, |g.coeff i|

private lemma coeff_abs_mem_of_supp_lem (g : ℤ[X]) {s : Finset ℕ} (h : g.support ⊆ s) :
    mvpolyPolySuppDef_70 g = ∑ i ∈ s, |g.coeff i| := by
  unfold mvpolyPolySuppDef_70
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

private lemma abs_le_lem_2246 (g : ℤ[X]) : 0 ≤ mvpolyPolySuppDef_70 g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma mvpoly_poly_supp_eq_zero_lem_16 (n : ℕ) (a : ℤ) : mvpolyPolySuppDef_70 (monomial n a) = |a| := by
  rw [coeff_abs_mem_of_supp_lem _ (support_monomial_subset n a), Finset.sum_singleton,
    coeff_monomial_same]

private lemma artin_galois_le_of_mvpoly_poly_lem_70 (g h : ℤ[X]) :
    mvpolyPolySuppDef_70 (g + h) ≤ mvpolyPolySuppDef_70 g + mvpolyPolySuppDef_70 h := by
  classical
  rw [coeff_abs_mem_of_supp_lem _ (support_add (p := g) (q := h)),
    coeff_abs_mem_of_supp_lem g Finset.subset_union_left,
    coeff_abs_mem_of_supp_lem h Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

private lemma sum_le_of_mvpoly_poly_lem_16 {ι : Type*} (t : Finset ι) (F : ι → ℤ[X]) :
    mvpolyPolySuppDef_70 (∑ k ∈ t, F k) ≤ ∑ k ∈ t, mvpolyPolySuppDef_70 (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_70]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (artin_galois_le_of_mvpoly_poly_lem_70 _ _).trans (by linarith)

private lemma artin_galois_le_of_mvpoly_poly_lem_16 (g h : ℤ[X]) :
    mvpolyPolySuppDef_70 (g * h) ≤ mvpolyPolySuppDef_70 g * mvpolyPolySuppDef_70 h := by
  rw [mul_eq_sum_sum]
  refine (sum_le_of_mvpoly_poly_lem_16 _ _).trans ?_
  rw [mvpolyPolySuppDef_70, mvpolyPolySuppDef_70, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.sum_def]
  refine (sum_le_of_mvpoly_poly_lem_16 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mvpoly_poly_supp_eq_zero_lem_16, abs_mul]

private lemma combinatorics_graph_le_lem_3062 (g : ℤ[X]) (n : ℕ) :
    mvpolyPolySuppDef_70 (g ^ n) ≤ mvpolyPolySuppDef_70 g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, ← monomial_zero_left, mvpoly_poly_supp_eq_zero_lem_16, abs_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (artin_galois_le_of_mvpoly_poly_lem_16 _ _).trans
      (mul_le_mul_of_nonneg_right ih (abs_le_lem_2246 g))

private lemma prod_le_of_mvpoly_poly_lem_4 (J : ℕ) (F : ℕ → ℤ[X]) :
    mvpolyPolySuppDef_70 (∏ i ∈ range J, F i) ≤ ∏ i ∈ range J, mvpolyPolySuppDef_70 (F i) := by
  induction J with
  | zero => rw [prod_range_zero, prod_range_zero, ← C_1, ← monomial_zero_left,
      mvpoly_poly_supp_eq_zero_lem_16, abs_one]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (artin_galois_le_of_mvpoly_poly_lem_16 _ _).trans
      (mul_le_mul_of_nonneg_right ih (abs_le_lem_2246 _))

private lemma nat_deg_le_of_coeff_abs_lem (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {c : ℤ} (hc : 0 ≤ c) :
    mvpolyPolySuppDef_70 (f.comp (X + C c)) ≤ (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by
  have hXC : mvpolyPolySuppDef_70 (X + C c) ≤ 1 + c := by
    refine (artin_galois_le_of_mvpoly_poly_lem_70 _ _).trans (le_of_eq ?_)
    rw [← monomial_one_one_eq_X, ← monomial_zero_left, mvpoly_poly_supp_eq_zero_lem_16,
      mvpoly_poly_supp_eq_zero_lem_16, abs_one, abs_of_nonneg hc]
  have h1 : (1 : ℤ) ≤ 1 + c := by linarith
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine (sum_le_of_mvpoly_poly_lem_16 _ _).trans ?_
  calc ∑ j ∈ f.support, mvpolyPolySuppDef_70 (C (f.coeff j) * (X + C c) ^ j)
      ≤ ∑ j ∈ f.support, (H : ℤ) * (1 + c) ^ f.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine (artin_galois_le_of_mvpoly_poly_lem_16 _ _).trans ?_
        rw [← monomial_zero_left, mvpoly_poly_supp_eq_zero_lem_16]
        refine mul_le_mul (hf j) ?_ (abs_le_lem_2246 _) (Nat.cast_nonneg _)
        exact ((combinatorics_graph_le_lem_3062 _ _).trans
          (pow_le_pow_left₀ (abs_le_lem_2246 _) hXC j)).trans
          (pow_le_pow_right₀ h1 (le_natDegree_of_mem_supp j hj))
    _ = (f.support.card : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (f.natDegree + 1 : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        have := Finset.card_le_card (supp_subset_range_natDegree_succ (p := f))
        rw [card_range] at this
        exact_mod_cast this
    _ = (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by ring

private lemma nat_deg_ne_zero_lem_28 (f : ℤ[X]) (hf : f ≠ 0) (c : ℤ) :
    f.comp (X + C c) ≠ 0 ∧ (f.comp (X + C c)).natDegree = f.natDegree := by
  refine ⟨fun h => ?_, by rw [natDegree_comp, natDegree_X_add_C, mul_one]⟩
  have hlc := leadingCoeff_comp (p := f) (q := X + C c) (by rw [natDegree_X_add_C]; omega)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hlc
  exact leadingCoeff_ne_zero.mpr hf hlc.symm

theorem nat_deg_eq_lem_184 : IsCoeffNatDegAbsNeZeroPred := by
  intro f H J l hf hH
  have IsPolyCoeffNatDegLePred6 : (prodDef_42 f J l).natDegree = J * f.natDegree := by
    unfold prodDef_42
    rw [natDegree_prod _ _ fun i _ => (nat_deg_ne_zero_lem_28 f hf _).1]
    simp_rw [(nat_deg_ne_zero_lem_28 f hf _).2]
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨IsPolyCoeffNatDegLePred6, ?_⟩
  have hsum : ∑ i ∈ range (J * f.natDegree + 1), |((prodDef_42 f J l).coeff i : ℝ)| =
      ((mvpolyPolySuppDef_70 (prodDef_42 f J l) : ℤ) : ℝ) := by
    rw [coeff_abs_mem_of_supp_lem _ (IsPolyCoeffNatDegLePred6 ▸ supp_subset_range_natDegree_succ), Int.cast_sum]
    simp_rw [Int.cast_abs]
  rw [hsum]
  have hbound :
      mvpolyPolySuppDef_70 (prodDef_42 f J l) ≤ (coreArithmeticDef_274 f.natDegree H J l : ℤ) := by
    unfold prodDef_42 coreArithmeticDef_274
    refine (prod_le_of_mvpoly_poly_lem_4 _ _).trans ?_
    calc ∏ i ∈ range J, mvpolyPolySuppDef_70 (f.comp (X + C ((i * l : ℕ) : ℤ)))
        ≤ ∏ _i ∈ range J,
            ((f.natDegree + 1) * H * ((J * l : ℕ) + 1) ^ f.natDegree : ℤ) := by
          refine Finset.prod_le_prod₀ (fun i _ => abs_le_lem_2246 _) fun i hi => ?_
          refine (nat_deg_le_of_coeff_abs_lem f H hH (Nat.cast_nonneg _)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_comm (1 : ℤ)]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : i * l ≤ J * l := Nat.mul_le_mul_right _ (mem_range.mp hi).le
          have : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by exact_mod_cast this
          linarith
      _ = _ := by rw [prod_const, card_range]; push_cast; ring
  exact_mod_cast hbound

end Corollaries.ArtinGaloisNs2296
