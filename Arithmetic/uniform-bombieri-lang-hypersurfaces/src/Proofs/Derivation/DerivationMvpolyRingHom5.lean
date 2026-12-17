module
public import Proofs.Derivation.DerivationMvpolyMatrixMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial

namespace AuxNs905

variable {S N : Type} [CommRing S] [DecidableEq N]

def mvpolyDef (f : S →+ S) (P : MvPolynomial N S) : MvPolynomial N S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.coeff)

omit [DecidableEq N] in
theorem aux_sym_9 (f : S →+ S) (P : MvPolynomial N S) (m : N →₀ ℕ) :
    (mvpolyDef f P).coeff m = f (P.coeff m) := rfl

theorem eval_eq_of_derivation_lem (D : Derivation ℤ S S) (z : N → S) (d : S) (k : N)
    (hD : ∀ j, D (z j) = if k = j then d else 0) (P : MvPolynomial N S) :
    D (eval z P) = eval z (mvpolyDef D.toLinearMap.toAddMonoidHom P + C d * pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : mvpolyDef D.toLinearMap.toAddMonoidHom (C c : MvPolynomial N S) = C (D c) := by
      ext m
      simp only [aux_sym_9, coeff_C]
      split_ifs <;> simp
    simp [h]
  | add p q hp hq =>
    have h : mvpolyDef D.toLinearMap.toAddMonoidHom (p + q) =
        mvpolyDef D.toLinearMap.toAddMonoidHom p + mvpolyDef D.toLinearMap.toAddMonoidHom q := by
      ext m
      simp [aux_sym_9]
    rw [h]
    simp only [map_add, eval_mul, mul_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    have h : mvpolyDef D.toLinearMap.toAddMonoidHom (p * X j) =
        mvpolyDef D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      simp only [aux_sym_9, coeff_mul_X']
      split_ifs <;> simp
    rw [eval_mul, eval_X, Derivation.leibniz, hp, hD, h, Derivation.leibniz, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_eq_same, ite_true, map_one]
      ring
    · simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_apply, hkj, Ne.symm hkj, ite_false,
        map_zero]
      ring

theorem coeff_eval_eq_of_mvpoly_lem_12 {F : Type} [CommRing F] (φ : S →+* F) (z : N → S) (hz : ∀ j, φ (z j) = 0)
    (P : MvPolynomial N S) : φ (eval z P) = φ (P.coeff 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j _ => simp [coeff_mul_X', hz]

theorem mvpoly_coeff_ne_zero_of_derivation_lem {F : Type} [Field F] [CharZero F] (φ : S →+* F) (z : N → S) (d : S)
    (D : N → Derivation ℤ S S) (hz : ∀ j, φ (z j) = 0) (hd : φ d ≠ 0)
    (hD : ∀ k j, D k (z j) = if k = j then d else 0) :
    ∀ (n : ℕ) (P : MvPolynomial N S) (β : N →₀ ℕ), β.degree = n → eval z P = 0 →
      (∀ α : N →₀ ℕ, α.degree < n → P.coeff α = 0) → φ (P.coeff β) = 0
  | 0, P, β, hβ, hP, _ => by
    rw [(Finsupp.degree_eq_zero_iff β).1 hβ, ← coeff_eval_eq_of_mvpoly_lem_12 φ z hz P, hP, map_zero]
  | n + 1, P, β, hβ, hP, aux_sym_8976 => by
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
      by_contra h
      have : β = 0 := Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩
      simp [this] at hβ
    have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    have hβ' : β - Finsupp.single k 1 + Finsupp.single k 1 = β := tsub_add_cancel_of_le hle
    have aux_sym_8921 : (β - Finsupp.single k 1).degree = n := by
      have := congrArg Finsupp.degree hβ'
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    set Q := mvpolyDef (D k).toLinearMap.toAddMonoidHom P + C d * pderiv k P with hQ
    have hQz : eval z Q = 0 := by rw [← eval_eq_of_derivation_lem (D k) z d k (hD k), hP, map_zero]
    have h_step_54300 : ∀ α : N →₀ ℕ, α.degree < n → Q.coeff α = 0 := by
      intro α hα
      have h₁ : P.coeff α = 0 := aux_sym_8976 α (by omega)
      have h₂ : P.coeff (α + Finsupp.single k 1) = 0 :=
        aux_sym_8976 _ (by rw [map_add, Finsupp.degree_single]; omega)
      simp [hQ, aux_sym_9, coeff_C_mul, coeff_pderiv, h₁, h₂]
    have key := mvpoly_coeff_ne_zero_of_derivation_lem φ z d D hz hd hD n Q (β - Finsupp.single k 1) aux_sym_8921 hQz h_step_54300
    have h₀ : P.coeff (β - Finsupp.single k 1) = 0 := aux_sym_8976 _ (by omega)
    rw [hQ] at key
    simp [aux_sym_9, coeff_C_mul, coeff_pderiv, hβ', h₀, hd] at key
    exact key.resolve_right (Nat.cast_add_one_ne_zero _)

end AuxNs905

theorem aux_lem_6784 : AuxNs905 := by
  intro S F N _ _ _ _ _ φ z d D P β hz hd hD hP aux_sym_2099
  refine AuxNs905.mvpoly_coeff_ne_zero_of_derivation_lem φ z d D hz hd hD _ P β rfl hP fun α hα => ?_
  by_contra h
  exact absurd (aux_sym_2099 α (mem_support_iff.2 h)) (not_le.2 hα)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
