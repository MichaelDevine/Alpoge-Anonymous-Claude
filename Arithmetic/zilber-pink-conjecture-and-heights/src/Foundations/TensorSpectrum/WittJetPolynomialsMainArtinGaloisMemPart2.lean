module
public import Foundations.TensorSpectrum.WittJetPolynomialsThetaMatrixLinear20Part2

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace PolynomialRingsThetaNs2

theorem artin_galois_mem_lem_154 {σ : Type*} {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s : Set σ} (h : ∀ u ∈ s, δ (X u) ∈ supported k s) {f : MvPolynomial σ k}
    (hf : f ∈ supported k s) : δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
def core_arithmetic_eq_of_matrix_lem_476 (i : Fin n) (j : ℕ) : Set (V n) := {v | v.1 ≠ i ∨ v.2 < j}

def IsDerivSuppMvpolyEqZeroPred (i : Fin n) (f : MvPolynomial (V n) k) : Prop := ∀ l, pderiv (i, l) f = 0

theorem supp_le_lem_24 {i : Fin n} {j j' : ℕ} (h : j ≤ j') :
    supported k (core_arithmetic_eq_of_matrix_lem_476 i j) ≤ supported k (core_arithmetic_eq_of_matrix_lem_476 i j') := by
  exact supported_mono fun v (core_arithmetic_eq_lem_15176 : v.1 ≠ i ∨ v.2 < j) =>
    (core_arithmetic_eq_lem_15176.imp id fun h' => lt_of_lt_of_le h' h : v.1 ≠ i ∨ v.2 < j')
theorem mvpoly_poly_supp_mem_lem_2 {i : Fin n} {l j : ℕ} (h : l < j) :
    (X (i, l) : MvPolynomial (V n) k) ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j) := by
  exact X_mem_supported.mpr (Or.inr h)
theorem artin_galois_eq_of_mvpoly_poly_lem_4 {i : Fin n} {j l : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j))
    (hl : j ≤ l) : pderiv (i, l) f = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun core_arithmetic_eq_lem_15176 => ?_
  rcases (mem_supported.mp hf) (Finset.mem_coe.mpr core_arithmetic_eq_lem_15176) with h1 | h1
  · exact h1 rfl
  · exact absurd h1 (not_lt.mpr hl)
theorem deriv_supp_mem_of_mvpoly_poly_lem {i : Fin n} {j : ℕ} (l : ℕ) {f : MvPolynomial (V n) k}
    (hf : f ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j)) : pderiv (i, l) f ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j) := by
  refine artin_galois_mem_lem_154 (fun u _ => ?_) hf
  rcases eq_or_ne u (i, l) with rfl | hu
  · rw [pderiv_X_self]; exact one_mem _
  · rw [pderiv_X_of_ne hu]; exact zero_mem _

private theorem mvpoly_poly_coeff_eq_zero_lem_76 (i : Fin n) (j : ℕ) : core_arithmetic_eq_of_matrix_lem_476 i (j + 1) \ {(i, j)} = core_arithmetic_eq_of_matrix_lem_476 i j := by
  ext ⟨a, b⟩
  simp only [core_arithmetic_eq_of_matrix_lem_476, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  by_cases ha : a = i <;> simp [ha] <;> omega

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_66 (δ : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (P : (MvPolynomial (V n) k)[X]) (h : ∀ r, δ (P.coeff r) = 0) : supp_coeff_eq_lem_16 δ P = 0 :=
  Polynomial.ext fun r => by rw [poly_deriv_coeff_eq_lem_2, h, Polynomial.coeff_zero]

section Main
variable (i : Fin n) (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))

theorem mvpoly_poly_sum_mem_lem_30 (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) (hj : 1 ≤ j) : D (X (i, j)) =
      -∑ l ∈ Finset.range j,
        (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) := by
  have h := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h
theorem matrix_linear_mem_lem_932 (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : D (X (i, j)) ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact one_mem _
    · rw [mvpoly_poly_sum_mem_lem_30 i D hrec j hj]
      refine neg_mem (sum_mem fun l hl => mul_mem (pow_mem (mvpoly_poly_supp_mem_lem_2
        (Finset.mem_range.mp hl)) _) ?_)
      exact supp_le_lem_24 (Finset.mem_range.mp hl).le (ih l (Finset.mem_range.mp hl))
theorem mvpoly_poly_supp_exists_lem_12 (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : ∃ abelianHeightsDef_526 ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j),
      D (X (i, j + 1)) = -((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * D (X (i, j))) + abelianHeightsDef_526 := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j + 1 - l) - 1) * D (X (i, l)), ?_, ?_⟩
  · refine neg_mem (sum_mem fun l hl => mul_mem (pow_mem (mvpoly_poly_supp_mem_lem_2
      (Finset.mem_range.mp hl)) _) ?_)
    exact supp_le_lem_24 (Finset.mem_range.mp hl).le (matrix_linear_mem_lem_932 i D h0 hrec l)
  · rw [mvpoly_poly_sum_mem_lem_30 i D hrec (j + 1) (by omega), Finset.sum_range_succ, Nat.add_sub_cancel_left,
      pow_one]
    ring
theorem ideal_prime_eq_zero_lem_2 (coeff_ne_zero_of_val_lem : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {j : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j)) :
    D f ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j) := by
  refine artin_galois_mem_lem_154 (fun u hu => ?_) hf
  obtain ⟨a, b⟩ := u
  by_cases ha : a = i
  · rcases (hu : a ≠ i ∨ b < j) with hu | hu
    · exact absurd ha hu
    · rw [ha]; exact supp_le_lem_24 hu.le (matrix_linear_mem_lem_932 i D h0 hrec b)
  · rw [coeff_ne_zero_of_val_lem _ ha]; exact zero_mem _
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_116 {x : MvPolynomial (V n) k} {m : ℕ} (hm : ¬ p ∣ m)
    (h : x * (m : MvPolynomial (V n) k) = 0) : x = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd ((CharP.cast_eq_zero_iff (MvPolynomial (V n) k) p m).mp h) hm
theorem card_le_lem_1152 (coeff_ne_zero_of_val_lem : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0) :
    ∀ j, ∀ f b : MvPolynomial (V n) k, f ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j) → b ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j) →
      IsDerivSuppMvpolyEqZeroPred i b → D f = b * D (X (i, j)) → b = 0 ∧ IsDerivSuppMvpolyEqZeroPred i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf _ _ hfb
    have h1 : Set.EqOn D (0 : Derivation k _ _) (X '' core_arithmetic_eq_of_matrix_lem_476 i 0) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases (hu : u.1 ≠ i ∨ u.2 < 0) with hu | hu
      · simpa using coeff_ne_zero_of_val_lem u hu
      · exact absurd hu (Nat.not_lt_zero _)
    have hD : D f = 0 := by simpa using Derivation.eqOn_adjoin h1 hf
    rw [h0, mul_one] at hfb
    exact ⟨hfb.symm.trans hD, fun l => artin_galois_eq_of_mvpoly_poly_lem_4 hf (Nat.zero_le l)⟩
  | succ j ih =>
    have core_arithmetic_eq_lem_15176 : ((i, j) : V n) ∉ core_arithmetic_eq_of_matrix_lem_476 i j := fun h => h.elim (fun h => h rfl) (lt_irrefl j)
    have h_step_hyp_40776 : ∀ g ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i (j + 1)),
        PolynomialRingsThetaNs (supported k (core_arithmetic_eq_of_matrix_lem_476 i j)) (matrixLinearDef_20 (i, j) g) := by
      intro g hg
      have := supp_prop_of_mvpoly_poly_lem (v := ((i, j) : V n)) hg
      rwa [mvpoly_poly_coeff_eq_zero_lem_76] at this
    have hpd : ∀ g : MvPolynomial (V n) k, ∀ l, pderiv (i, l) g =
        (supp_coeff_eq_lem_16 (pderiv (i, l)) (matrixLinearDef_20 (i, j) g)).eval (X (i, j)) +
          (Polynomial.derivative (matrixLinearDef_20 (i, j) g)).eval (X (i, j)) * pderiv (i, l) (X (i, j)) := by
      intro g l
      conv_lhs => rw [← mvpoly_poly_supp_lt_lem_8 ((i, j) : V n) g]
      exact poly_deriv_eq_lem_130 _ _ _
    have hE : ∀ g ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i (j + 1)), IsDerivSuppMvpolyEqZeroPred i g → ∀ r,
        IsDerivSuppMvpolyEqZeroPred i ((matrixLinearDef_20 (i, j) g).coeff r) ∧
          (matrixLinearDef_20 (i, j) g).coeff (r + 1) * ((r + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
      intro g hg hc
      have hG := h_step_hyp_40776 g hg
      have diff_deriv_eq_lem_12 : Polynomial.derivative (matrixLinearDef_20 (i, j) g) = 0 := by
        apply polynomial_rings_eq_zero_of_supp_lem core_arithmetic_eq_lem_15176 hG.mvpoly_poly_deriv_mem_lem
        have h1 := hpd g j
        rw [hc j, polynomial_rings_eq_zero_of_mvpoly_poly_lem_66 _ _ (fun r => artin_galois_eq_of_mvpoly_poly_lem_4 (hG r) le_rfl), pderiv_X_self,
          Polynomial.eval_zero, zero_add, mul_one] at h1
        exact h1.symm
      intro r
      refine ⟨fun l => ?_, ?_⟩
      · rcases lt_or_ge l j with hl | hl
        · have h1 := hpd g l
          rw [hc l, pderiv_X_of_ne (by simp; omega), mul_zero, add_zero] at h1
          have h2 := polynomial_rings_eq_zero_of_supp_lem core_arithmetic_eq_lem_15176 (fun r => by rw [poly_deriv_coeff_eq_lem_2]; exact deriv_supp_mem_of_mvpoly_poly_lem l (hG r))
            h1.symm
          simpa [poly_deriv_coeff_eq_lem_2] using congrArg (Polynomial.coeff · r) h2
        · exact artin_galois_eq_of_mvpoly_poly_lem_4 (hG r) hl
      · simpa [Polynomial.coeff_derivative] using congrArg (Polynomial.coeff · r) diff_deriv_eq_lem_12
    have hF : ∀ g : MvPolynomial (V n) k, (∀ r, IsDerivSuppMvpolyEqZeroPred i ((matrixLinearDef_20 (i, j) g).coeff r)) →
        Polynomial.derivative (matrixLinearDef_20 (i, j) g) = 0 → IsDerivSuppMvpolyEqZeroPred i g := by
      intro g hc hd l
      rw [hpd g l, polynomial_rings_eq_zero_of_mvpoly_poly_lem_66 _ _ (fun r => hc r l), hd]
      simp
    intro f b hf hb hbc hfb
    have hS := h_step_hyp_40776 f hf
    have hB := h_step_hyp_40776 b hb
    have hc : D (X (i, j)) ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i j) := matrix_linear_mem_lem_932 i D h0 hrec j
    obtain ⟨abelianHeightsDef_526, hr0, hc1⟩ := mvpoly_poly_supp_exists_lem_12 i D h0 hrec j
    have h_eq_hyp_7458 : PolynomialRingsThetaNs (supported k (core_arithmetic_eq_of_matrix_lem_476 i j)) (supp_coeff_eq_lem_16 D (matrixLinearDef_20 (i, j) f)) := fun r => by
      rw [poly_deriv_coeff_eq_lem_2]; exact ideal_prime_eq_zero_lem_2 i D coeff_ne_zero_of_val_lem h0 hrec (hS r)
    have coreArithmeticDef_570 := poly_deriv_eq_lem_130 D (matrixLinearDef_20 (i, j) f) (X (i, j))
    rw [mvpoly_poly_supp_lt_lem_8] at coreArithmeticDef_570
    have h_eq_hyp_6258 := hE b hb hbc
    have hp2 := (Fact.out : p.Prime).two_le
    have polynomial_rings_eq_lem_496 : b = 0 := by
      have hQ := polynomial_rings_eq_zero_of_supp_lem core_arithmetic_eq_lem_15176 (((h_eq_hyp_7458.add (hS.mvpoly_poly_deriv_mem_lem.mul (PolynomialRingsThetaNs.C hc))).core_arithmetic_prop_lem_12
        (hB.mul (PolynomialRingsThetaNs.C hr0))).add ((hB.mul (PolynomialRingsThetaNs.mvpoly_poly_coeff_exists_lem (p - 1))).mul (PolynomialRingsThetaNs.C hc))) (by
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mvpoly_poly_supp_lt_lem_8]
          rw [hfb, hc1] at coreArithmeticDef_570
          linear_combination -coreArithmeticDef_570)
      have h_step_hyp_42790 : matrixLinearDef_20 (i, j) b = 0 := by
        refine Polynomial.ext fun r => ?_
        rw [Polynomial.coeff_zero]
        by_cases hr : p ∣ r
        · have hm : ¬ p ∣ r + (p - 1) := fun h => by
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hr).mp h)
            omega
          have val_fld_3706 : (matrixLinearDef_20 (i, j) b).coeff (r + (p - 1)) = 0 := by
            obtain ⟨m', hm'⟩ : ∃ m', r + (p - 1) = m' + 1 := ⟨r + (p - 2), by omega⟩
            have := (h_eq_hyp_6258 m').2
            rw [← hm'] at this
            exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_116 hm this
          have hcast : ((r + (p - 1) + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
            rw [CharP.cast_eq_zero_iff _ p, add_assoc, Nat.sub_add_cancel (by omega)]
            exact dvd_add hr dvd_rfl
          have h1 := congrArg (Polynomial.coeff · (r + (p - 1))) hQ
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_C, poly_deriv_coeff_eq_lem_2,
            Polynomial.coeff_derivative, Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero,
            val_fld_3706] at h1
          rw [← Nat.cast_succ, hcast] at h1
          have := ih _ _ (hS _) (neg_mem (hB r))
            (fun l => by rw [map_neg, (h_eq_hyp_6258 r).1 l, neg_zero]) (by linear_combination h1)
          exact neg_eq_zero.mp this.1
        · obtain ⟨m', rfl⟩ : ∃ m', r = m' + 1 :=
            ⟨r - 1, by have : r ≠ 0 := fun h => hr (h ▸ dvd_zero p); omega⟩
          exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_116 hr (h_eq_hyp_6258 m').2
      rw [← mvpoly_poly_supp_lt_lem_8 ((i, j) : V n) b, h_step_hyp_42790, Polynomial.eval_zero]
    subst polynomial_rings_eq_lem_496
    rw [zero_mul] at hfb
    rw [hfb] at coreArithmeticDef_570
    have h_le_hyp_5894 := polynomial_rings_eq_zero_of_supp_lem core_arithmetic_eq_lem_15176 (h_eq_hyp_7458.add (hS.mvpoly_poly_deriv_mem_lem.mul (PolynomialRingsThetaNs.C hc))) (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      exact coreArithmeticDef_570.symm)
    have key : ∀ m, IsDerivSuppMvpolyEqZeroPred i ((matrixLinearDef_20 (i, j) f).coeff (m + 1)) →
        IsDerivSuppMvpolyEqZeroPred i ((matrixLinearDef_20 (i, j) f).coeff m) ∧
          (matrixLinearDef_20 (i, j) f).coeff (m + 1) * ((m + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
      intro m hm
      have h1 := congrArg (Polynomial.coeff · m) h_le_hyp_5894
      simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, poly_deriv_coeff_eq_lem_2,
        Polynomial.coeff_derivative, Polynomial.coeff_zero] at h1
      rw [← Nat.cast_succ] at h1
      have := ih _ (-((matrixLinearDef_20 (i, j) f).coeff (m + 1) * ((m + 1 : ℕ) : MvPolynomial (V n) k)))
        (hS m) (neg_mem (mul_mem (hS _) (natCast_mem _ _)))
        (fun l => by rw [map_neg, Derivation.leibniz, Derivation.map_natCast, hm l]; simp)
        (by linear_combination h1)
      exact ⟨this.2, neg_eq_zero.mp this.1⟩
    have core_arithmetic_eq_lem_7230 : ∀ t m, (matrixLinearDef_20 (i, j) f).natDegree < m + t →
        IsDerivSuppMvpolyEqZeroPred i ((matrixLinearDef_20 (i, j) f).coeff m) := by
      intro t
      induction t with
      | zero =>
        intro m hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact fun l => map_zero _
      | succ t h_eq_hyp_3366 => intro m hm; exact (key m (h_eq_hyp_3366 (m + 1) (by omega))).1
    have h_step_hyp_41196 : ∀ m, IsDerivSuppMvpolyEqZeroPred i ((matrixLinearDef_20 (i, j) f).coeff m) := fun m =>
      core_arithmetic_eq_lem_7230 ((matrixLinearDef_20 (i, j) f).natDegree + 1) m (by omega)
    refine ⟨rfl, hF f h_step_hyp_41196 ?_⟩
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ]
    exact (key m (h_step_hyp_41196 (m + 1))).2
end Main
end PolynomialRingsThetaNs2

open PolynomialRingsThetaNs2 in
theorem deriv_eq_zero_of_mvpoly_poly_lem_28 (i : Fin n)
    (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (coeff_ne_zero_of_val_lem : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {F : MvPolynomial (V n) k} (hF : D F = 0) (j : ℕ) : pderiv (i, j) F = 0 := by
  have hmem : F ∈ supported k (core_arithmetic_eq_of_matrix_lem_476 i (F.vars.sup (fun v => v.2) + 1)) := by
    rw [mem_supported]
    intro v core_arithmetic_eq_lem_15176
    show v.1 ≠ i ∨ v.2 < _
    exact Or.inr (Nat.lt_succ_of_le (Finset.le_sup (f := fun v : V n => v.2)
      (Finset.mem_coe.mp core_arithmetic_eq_lem_15176)))
  exact (card_le_lem_1152 i D coeff_ne_zero_of_val_lem h0 hrec _ F 0 hmem (zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])).2 j
theorem irred_not_of_mvpoly_poly_lem {σ : Type*} [PerfectRing k p] {F : MvPolynomial σ k}
    (h : ∀ v, pderiv v F = 0) : ¬ Irreducible F := by
  classical
  have hdvd : ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    · have h1 := coeff_pderiv (i := v) F (m - Finsupp.single v 1)
      rw [h v, coeff_eq_of_mvpoly_poly_lem_16, Finsupp.sub_add_single_one_cancel hpos.ne', Finsupp.tsub_apply,
        Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel hpos] at h1
      exact (CharP.cast_eq_zero_iff k p _).mp
        ((mul_eq_zero.mp h1.symm).resolve_left (mem_support_iff.mp hm))
  have hG : (∑ m ∈ F.support, monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (F.coeff m))) ^ p = F := by
    rw [sum_pow_char]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hs : p • Finsupp.mapRange (· / p) (Nat.zero_div p) m = m :=
      Finsupp.ext fun v => by simp [Nat.mul_div_cancel' (hdvd m hm v)]
    rw [monomial_pow, frobeniusEquiv_symm_pow_p, hs]
  rw [← hG]
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne'
end WittJetPolynomials
