import Proofs.PolynomialRings.PolynomialRingsNs10PolynomialRingsNs266

section

noncomputable section
namespace ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs54.PolynomialRingsNs10
open MvPolynomial

namespace PolynomialRingsNs266

variable {S N : Type} [CommRing S] [DecidableEq N]

def mvpolyPolyDef_2 (f : S →+ S) (P : MvPolynomial N S) : MvPolynomial N S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.coeff)

omit [DecidableEq N] in
theorem coeff_eq_of_mvpoly_poly_lem (f : S →+ S) (P : MvPolynomial N S) (m : N →₀ ℕ) :
    (mvpolyPolyDef_2 f P).coeff m = f (P.coeff m) := rfl

theorem deriv_eq_of_mvpoly_poly_lem_176 (D : Derivation ℤ S S) (z : N → S) (d : S) (k : N)
    (hD : ∀ j, D (z j) = if k = j then d else 0) (P : MvPolynomial N S) :
    D (eval z P) = eval z (mvpolyPolyDef_2 D.toLinearMap.toAddMonoidHom P + C d * pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : mvpolyPolyDef_2 D.toLinearMap.toAddMonoidHom (C c : MvPolynomial N S) = C (D c) := by
      ext m
      simp only [coeff_eq_of_mvpoly_poly_lem, coeff_C]
      split_ifs <;> simp
    simp [h]
  | add p q hp hq =>
    have h : mvpolyPolyDef_2 D.toLinearMap.toAddMonoidHom (p + q) =
        mvpolyPolyDef_2 D.toLinearMap.toAddMonoidHom p + mvpolyPolyDef_2 D.toLinearMap.toAddMonoidHom q := by
      ext m
      simp [coeff_eq_of_mvpoly_poly_lem]
    rw [h]
    simp only [map_add, eval_mul, mul_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    have h : mvpolyPolyDef_2 D.toLinearMap.toAddMonoidHom (p * X j) =
        mvpolyPolyDef_2 D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      simp only [coeff_eq_of_mvpoly_poly_lem, coeff_mul_X']
      split_ifs <;> simp
    rw [eval_mul, eval_X, Derivation.leibniz, hp, hD, h, Derivation.leibniz, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_eq_same, ite_true,
          map_one]
      ring
    · simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_apply, hkj, Ne.symm hkj,
        ite_false, map_zero]
      ring

theorem coeff_eq_of_mvpoly_poly_lem_392 {F : Type} [CommRing F] (φ : S →+* F) (z : N → S) (hz : ∀ j, φ (z j) = 0)
    (P : MvPolynomial N S) : φ (eval z P) = φ (P.coeff 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j _ => simp [coeff_mul_X', hz]

theorem mvpoly_poly_coeff_eq_zero_lem_22 {F : Type} [Field F] [CharZero F] (φ : S →+* F) (z : N → S) (d : S)
    (D : N → Derivation ℤ S S) (hz : ∀ j, φ (z j) = 0) (hd : φ d ≠ 0)
    (hD : ∀ k j, D k (z j) = if k = j then d else 0) :
    ∀ (n : ℕ) (P : MvPolynomial N S) (β : N →₀ ℕ), β.degree = n → eval z P = 0 →
      (∀ α : N →₀ ℕ, α.degree < n → P.coeff α = 0) → φ (P.coeff β) = 0
  | 0, P, β, hβ, hP, _ => by
    rw [(Finsupp.degree_eq_zero_iff β).1 hβ, ← coeff_eq_of_mvpoly_poly_lem_392 φ z hz P, hP, map_zero]
  | n + 1, P, β, hβ, hP, polynomial_rings_le_of_mvpoly_poly_lem_152 => by
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
      by_contra h
      have : β = 0 := Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩
      simp [this] at hβ
    have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    have hβ' : β - Finsupp.single k 1 + Finsupp.single k 1 = β := tsub_add_cancel_of_le hle
    have IsPolyCoeffNatDegLePred6 : (β - Finsupp.single k 1).degree = n := by
      have := congrArg Finsupp.degree hβ'
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    set Q := mvpolyPolyDef_2 (D k).toLinearMap.toAddMonoidHom P + C d * pderiv k P with hQ
    have hQz : eval z Q = 0 := by rw [← deriv_eq_of_mvpoly_poly_lem_176 (D k) z d k (hD k), hP, map_zero]
    have h_step_hyp_61370 : ∀ α : N →₀ ℕ, α.degree < n → Q.coeff α = 0 := by
      intro α hα
      have h₁ : P.coeff α = 0 := polynomial_rings_le_of_mvpoly_poly_lem_152 α (by omega)
      have h₂ : P.coeff (α + Finsupp.single k 1) = 0 :=
        polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by rw [map_add, Finsupp.degree_single]; omega)
      simp [hQ, coeff_eq_of_mvpoly_poly_lem, coeff_C_mul, coeff_pderiv, h₁, h₂]
    have key := mvpoly_poly_coeff_eq_zero_lem_22 φ z d D hz hd hD n Q (β - Finsupp.single k 1) IsPolyCoeffNatDegLePred6 hQz h_step_hyp_61370
    have h₀ : P.coeff (β - Finsupp.single k 1) = 0 := polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by omega)
    rw [hQ] at key
    simp [coeff_eq_of_mvpoly_poly_lem, coeff_C_mul, coeff_pderiv, hβ', h₀, hd] at key
    exact key.resolve_right (Nat.cast_add_one_ne_zero _)

end PolynomialRingsNs266

theorem supp_eq_lem_20 : PolynomialRingsNs266 := by
  intro S F N _ _ _ _ _ φ z d D P β hz hd hD hP artin_galois_exists_of_submodule_matrix_lem
  refine PolynomialRingsNs266.mvpoly_poly_coeff_eq_zero_lem_22 φ z d D hz hd hD _ P β rfl hP fun α hα => ?_
  by_contra h
  exact absurd (artin_galois_exists_of_submodule_matrix_lem α (mem_support_iff.2 h)) (not_le.2 hα)

end ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs54.PolynomialRingsNs10
