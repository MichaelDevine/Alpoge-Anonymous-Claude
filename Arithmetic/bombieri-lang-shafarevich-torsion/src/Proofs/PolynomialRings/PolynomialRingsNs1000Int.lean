import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.PolynomialRings.MatrixLinearNs352Mono
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs1000
open SmoothHypersurfaces.MatrixLinearNs352 Module
variable {L : Type} [Field L] {A : ℝ}
theorem int (z : ℤ) (a : 1 ≤ A) (h : (z.natAbs : ℝ) ≤ A) : PolynomialRingsNs10 A (z : L) := by
  refine ⟨⟨1, one_pos, by rwa [Nat.cast_one], (polynomial_rings_eq_of_mvpoly_poly_lem_4 1).mul (isIntegral_algebraMap (R := ℤ) (A := L) (x := z))⟩, fun ι => ?_⟩
  rwa [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
theorem polynomial_rings_eq_lem_776 (a : 1 ≤ A) : PolynomialRingsNs10 A (0 : L) := by
  have h := int (L := L) 0 a (by simpa using zero_le_one.trans a)
  rwa [Int.cast_zero] at h
theorem polynomial_rings_eq_lem_6610 (a : 1 ≤ A) : PolynomialRingsNs10 A (1 : L) := by
  have h := int (L := L) 1 a (by simpa using a)
  rwa [Int.cast_one] at h
theorem matrix_linear_le_lem_2338 {κ : Type} (x : κ → L) (h : ∀ i, PolynomialRingsNs10 A (x i)) (s : Finset κ) : PolynomialRingsNs10 ((A * 2) ^ s.card) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact polynomial_rings_eq_lem_776 (pow_zero _).ge
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ, ← mul_assoc, add_comm (x a)]
    exact add ih (h a)
theorem card_abs_prod_le_lem {κ : Type} (x : κ → L) (h : ∀ i, PolynomialRingsNs10 A (x i)) (s : Finset κ) : PolynomialRingsNs10 (A ^ s.card) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact polynomial_rings_eq_lem_6610 (pow_zero _).ge
  | cons a s m ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    exact mul (h a) ih
theorem polynomial_rings_eq_lem_1228 {p b σ : ℕ} (hb : b ≤ σ) (hp : p ≤ σ) (A2 : 2 ≤ A) {y : Fin p → L} (h : ∀ i, PolynomialRingsNs10 A (y i)) {t : L} (v : Val b y t) : PolynomialRingsNs10 (A ^ ((σ + (σ + 1)) * (σ + 1) ^ σ)) t := by
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := v
  have A1 : 1 ≤ A := one_le_two.trans A2
  have q : ∀ w : Fin b → Option (Fin p), PolynomialRingsNs10 (A ^ b * A ^ b) (MvPolynomial.aeval y (MvPolynomial.C (a w) * ∏ j, (w j).elim 1 MvPolynomial.X : MvPolynomial (Fin p) ℤ)) := fun w => by
    rw [map_mul, map_prod, MvPolynomial.aeval_C, eq_intCast]
    have l : ((a w).natAbs : ℝ) ≤ 2 ^ b := by exact_mod_cast (ha w).trans b.lt_two_pow_self.le
    refine mul (int _ (one_le_pow₀ A1) (l.trans (pow_le_pow_left₀ zero_le_two A2 b))) (mono (card_abs_prod_le_lem (A := A) _ (fun j => ?_) _) (by rw [Finset.card_univ, Fintype.card_fin]))
    cases w j with
    | none => simpa using polynomial_rings_eq_lem_6610 A1
    | some i => simpa using h i
  rw [deriv_coeff_abs_mem_lem, map_sum]
  refine mono (matrix_linear_le_lem_2338 _ q _) ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left A2 (by positivity)) _).trans ?_
  rw [← pow_add, ← pow_succ, ← pow_mul]
  exact pow_le_pow_right₀ A1 (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.succ_le_succ hp) b).trans (Nat.pow_le_pow_right σ.succ_pos hb)))
end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs1000
namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs1000
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 {L : Type} [Field L] {b : ℕ} (a : Fin b → L) (a0 : a ≠ 0) : ∃ f : Polynomial L, f ≠ 0 ∧ f.natDegree ≤ b ∧ (∀ i, f.coeff i = 0 ∨ ∃ k, f.coeff i = a k) ∧
    ∀ t, f.eval t = ∑ k, a k * t ^ (k : ℕ) := by
  have c : ∀ k : Fin b, (∑ k : Fin b, Polynomial.monomial k (a k)).coeff k = a k := fun k => by
    simp [Polynomial.coeff_monomial, Fin.val_inj]
  refine ⟨∑ k : Fin b, Polynomial.monomial k (a k), fun z => a0 (funext fun k => by rw [← c, z]; rfl),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => (Polynomial.natDegree_monomial_le _).trans k.2.le, fun i => ?_, fun t => by simp [Polynomial.eval_finsetSum]⟩
  by_cases h : i < b
  · exact .inr ⟨⟨i, h⟩, c ⟨i, h⟩⟩
  · have n : ∀ k : Fin b, (k : ℕ) ≠ i := fun k q => h (q ▸ k.2)
    exact .inl (by simp [Polynomial.coeff_monomial, n])
theorem abelian_heights_le_lem_14 (s σ r : ℕ) (abelianHeightsDef_526 : 0 < r) : s * (σ + 1 + (2 * r + 1) + 1) ≤ (2 * r) ^ (s + (σ + 5)) := by
  have u : 1 < 2 * r := by omega
  have a := (Nat.lt_pow_self (n := σ + 4) u).le
  rw [pow_add, pow_succ]
  exact Nat.mul_le_mul (Nat.lt_pow_self u).le (le_trans (by nlinarith) (Nat.mul_le_mul_right _ a))
end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs1000
open SmoothHypersurfaces.MatrixLinearNs352 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs1000 in
theorem SmoothHypersurfaces.EffectiveForm.polynomial_rings_eq_lem_1146 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14 → SmoothHypersurfaces.EffectiveForm.IsLogExpLePred10 → SmoothHypersurfaces.EffectiveForm.MvpolyPolyCardStruct76 → SmoothHypersurfaces.EffectiveForm.IsFinrankLePred30 := by
  intro matrix_linear_eq_lem_7804 _ _
  refine ⟨fun σ => (σ + (σ + 1)) * (σ + 1) ^ σ + (σ + 5), ((matrix_linear_eq_lem_7804 _ _).1 ((matrix_linear_eq_lem_7804 _ _).1 ((matrix_linear_eq_lem_7804 _ _).1 Primrec.id Primrec.succ).1 ((matrix_linear_eq_lem_7804 _ _).1 Primrec.succ Primrec.id).2.2.1).2.1
    ((matrix_linear_eq_lem_7804 _ _).1 Primrec.id (Primrec.const 5)).1).1.to_comp, fun σ b hb p hp L _ _ a y H H1 ha al => ?_⟩
  obtain ⟨c, c0, hc, e⟩ := al
  obtain ⟨f, linear_recurrence_eq_lem_96, dg, co, ev⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 c c0
  have G2 : 2 ≤ 2 * H := by linarith
  have CoreArithmeticNs3954 : 1 ≤ 2 * H := by linarith
  refine mono (matrix_linear_exists_of_poly_lem (A := (2 * H) ^ ((σ + (σ + 1)) * (σ + 1) ^ σ)) (m := σ) le_rfl (G2.trans (le_self_pow₀ CoreArithmeticNs3954 (by positivity))) linear_recurrence_eq_lem_96 (dg.trans hb) (fun i _ => ?_) ((ev y).trans e)) ?_
  · rcases co i with q | ⟨k, q⟩
    · rw [q]
      exact polynomial_rings_eq_lem_776 (one_le_pow₀ CoreArithmeticNs3954)
    · rw [q]
      exact polynomial_rings_eq_lem_1228 hb hp G2 (fun j => mono (ha j) (by linarith)) (hc k)
  · rw [← pow_mul]
    exact pow_le_pow_right₀ CoreArithmeticNs3954 (abelian_heights_le_lem_14 _ σ _ Module.finrank_pos)
