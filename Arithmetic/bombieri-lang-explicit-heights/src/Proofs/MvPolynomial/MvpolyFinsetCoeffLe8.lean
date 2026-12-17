import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open MvPolynomial

namespace AuxNs1454

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}

theorem aux_lem_504 (aux_sym_6589 : IsNonarchimedean v) {ι : Type} (s : Finset ι) (g : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (g i) ≤ c) : v (∑ i ∈ s, g i) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (aux_sym_6589 _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem coeff_le_lem_9 (aux_sym_6589 : IsNonarchimedean v) {σ : Type} {p q : MvPolynomial σ F} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : ∀ γ, v (p.coeff γ) ≤ a) (hq : ∀ γ, v (q.coeff γ) ≤ b) (γ : σ →₀ ℕ) :
    v ((p * q).coeff γ) ≤ a * b := by
  classical
  rw [coeff_mul]
  refine aux_lem_504 aux_sym_6589 _ _ (mul_nonneg ha hb) fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul (hp _) (hq _) (v.nonneg _) ha

theorem coeff_le_lem_36 (aux_sym_6589 : IsNonarchimedean v) {σ : Type} {p : MvPolynomial σ F} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ γ, v (p.coeff γ) ≤ a) (k : ℕ) (γ : σ →₀ ℕ) : v ((p ^ k).coeff γ) ≤ a ^ k := by
  induction k generalizing γ with
  | zero =>
    classical
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_le_lem_9 aux_sym_6589 (pow_nonneg ha k) ha ih hp γ

theorem coeff_sum_le_of_mvpoly_lem_10 (aux_sym_6589 : IsNonarchimedean v) {σ ι : Type} (f : ι → MvPolynomial σ F) (α : ι → ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ i γ, v ((f i).coeff γ) ≤ A) (s : Finset ι) (γ : σ →₀ ℕ) :
    v ((∏ i ∈ s, f i ^ α i).coeff γ) ≤ A ^ (∑ i ∈ s, α i) := by
  induction s using Finset.cons_induction generalizing γ with
  | empty =>
    classical
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact coeff_le_lem_9 aux_sym_6589 (pow_nonneg hA _) (pow_nonneg hA _) (coeff_le_lem_36 aux_sym_6589 hA (hf a) (α a)) ih γ

theorem mvpoly_coeff_le_lem_50 {σ : Type} (j : σ) (γ : σ →₀ ℕ) : v ((X j : MvPolynomial σ F).coeff γ) ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

end AuxNs1454

open AuxNs1454 in
theorem aux_lem_28925 : AuxNs1454 := by
  intro F _ v r n f j A aux_sym_6589 hA hf γ col
  have h_step_37854 : (0 : ℝ) ≤ A := zero_le_one.trans hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * auxDef_2815 r n := by
    calc ∑ i, (col.1 i : ℕ) ≤ ∑ _i : Fin r, auxDef_2815 r n :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (col.1 i).isLt
      _ = r * auxDef_2815 r n := by simp
  have hentry := coeff_le_lem_9 aux_sym_6589 (pow_nonneg h_step_37854 _) (pow_nonneg zero_le_one _)
    (coeff_sum_le_of_mvpoly_lem_10 aux_sym_6589 f (fun i => (col.1 i : ℕ)) h_step_37854 hf Finset.univ)
    (coeff_le_lem_36 aux_sym_6589 zero_le_one (mvpoly_coeff_le_lem_50 j) (col.2 : ℕ))
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))
  rw [one_pow, mul_one] at hentry
  exact hentry.trans (pow_le_pow_right₀ hA hsum)

end aux_sym_5167.AuxNs409.AuxNs3282
