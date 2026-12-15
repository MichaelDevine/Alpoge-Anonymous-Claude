import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
open MvPolynomial

namespace PolynomialRingsNs466

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}

theorem log_card_sum_le_lem_2 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {ι : Type} (s : Finset ι) (g : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (g i) ≤ c) : v (∑ i ∈ s, g i) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem coeff_le_lem_34 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {σ : Type} {p q : MvPolynomial σ F} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : ∀ γ, v (p.coeff γ) ≤ a) (hq : ∀ γ, v (q.coeff γ) ≤ b) (γ : σ →₀ ℕ) :
    v ((p * q).coeff γ) ≤ a * b := by
  classical
  rw [coeff_mul]
  refine log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 _ _ (mul_nonneg ha hb) fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul (hp _) (hq _) (v.nonneg _) ha

theorem coeff_le_lem_128 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {σ : Type} {p : MvPolynomial σ F} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ γ, v (p.coeff γ) ≤ a) (k : ℕ) (γ : σ →₀ ℕ) : v ((p ^ k).coeff γ) ≤ a ^ k := by
  induction k generalizing γ with
  | zero =>
    classical
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_le_lem_34 core_arithmetic_eq_lem_15176 (pow_nonneg ha k) ha ih hp γ

theorem coeff_sum_le_of_mvpoly_poly_lem_4 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {σ ι : Type} (f : ι → MvPolynomial σ F) (α : ι → ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ i γ, v ((f i).coeff γ) ≤ A) (s : Finset ι) (γ : σ →₀ ℕ) :
    v ((∏ i ∈ s, f i ^ α i).coeff γ) ≤ A ^ (∑ i ∈ s, α i) := by
  induction s using Finset.cons_induction generalizing γ with
  | empty =>
    classical
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact coeff_le_lem_34 core_arithmetic_eq_lem_15176 (pow_nonneg hA _) (pow_nonneg hA _) (coeff_le_lem_128 core_arithmetic_eq_lem_15176 hA (hf a) (α a)) ih γ

theorem mvpoly_poly_coeff_le_lem_162 {σ : Type} (j : σ) (γ : σ →₀ ℕ) : v ((X j : MvPolynomial σ F).coeff γ) ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

end PolynomialRingsNs466

open PolynomialRingsNs466 in
theorem polynomial_rings_le_lem_1694 : PolynomialRingsNs466 := by
  intro F _ v r n f j A core_arithmetic_eq_lem_15176 hA hf γ col
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := zero_le_one.trans hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * abelianHeightsDef_194 r n := by
    calc ∑ i, (col.1 i : ℕ) ≤ ∑ _i : Fin r, abelianHeightsDef_194 r n :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (col.1 i).isLt
      _ = r * abelianHeightsDef_194 r n := by simp
  have hentry := coeff_le_lem_34 core_arithmetic_eq_lem_15176 (pow_nonneg h_ne_zero_hyp_1368 _) (pow_nonneg zero_le_one _)
    (coeff_sum_le_of_mvpoly_poly_lem_4 core_arithmetic_eq_lem_15176 f (fun i => (col.1 i : ℕ)) h_ne_zero_hyp_1368 hf Finset.univ)
    (coeff_le_lem_128 core_arithmetic_eq_lem_15176 zero_le_one (mvpoly_poly_coeff_le_lem_162 j) (col.2 : ℕ))
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))
  rw [one_pow, mul_one] at hentry
  exact hentry.trans (pow_le_pow_right₀ hA hsum)

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
