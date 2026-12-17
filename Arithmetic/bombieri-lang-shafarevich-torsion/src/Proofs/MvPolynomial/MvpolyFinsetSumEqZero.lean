module
public import Proofs.NumberField.NumberFieldMvpolyComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302

open MvPolynomial

namespace AuxNs4289

theorem mvpoly_eq_zero_lem_65 {σ : Type} : mvpolyCoeffSumDef_22 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvpolyCoeffSumDef_22]

theorem mvpoly_eq_lem_47 {σ : Type} (c : ℤ) : mvpolyCoeffSumDef_22 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [mvpolyCoeffSumDef_22]
  · unfold mvpolyCoeffSumDef_22
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]

theorem sum_le_of_mvpoly_finset_lem_10 (hA : mvpolyDef_262) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_zero_lem_65]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

theorem le_of_mvpoly_lem_65 (hM : AuxNs4723) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    mvpolyCoeffSumDef_22 (P ^ n) ≤ mvpolyCoeffSumDef_22 P ^ n := by
  induction n with
  | zero => simpa using (mvpoly_eq_lem_47 (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_finset_lem_11 (hM : AuxNs4723) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mvpoly_eq_lem_47 (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)

theorem le_of_mvpoly_sum_lem_2 (hM : AuxNs4723) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, mvpolyCoeffSumDef_22 (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    mvpolyCoeffSumDef_22 (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [mvpoly_eq_lem_47]
  refine Nat.mul_le_mul_left _ ?_
  refine (prod_le_of_mvpoly_finset_lem_11 hM _ _).trans ?_
  calc ∏ v ∈ m.support, mvpolyCoeffSumDef_22 (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (le_of_mvpoly_lem_65 hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD

end AuxNs4289

open AuxNs4289 in
theorem aux_lem_20691 : mvpolyDef_262 → AuxNs4723 → mvpolyDef_17 := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 hA _ _).trans ?_
  unfold mvpolyCoeffSumDef_22
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    le_of_mvpoly_sum_lem_2 hM f L hL hf m _ _ (le_totalDegree hm)

end aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302
