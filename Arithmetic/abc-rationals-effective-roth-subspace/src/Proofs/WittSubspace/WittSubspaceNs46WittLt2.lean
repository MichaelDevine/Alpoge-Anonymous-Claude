import Mathlib

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs46

open Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_lt_lem_2 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem witt_coeff_eq_lem_74 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem witt_eq_lem_196 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

theorem witt_coeff_eq_lem_120 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def polynomialRingsDef_204 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def submodule_le_lem_30 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem witt_coeff_lt_lem (a : WittVector p S) (j : ℕ) : polynomialRingsDef_204 a j + submodule_le_lem_30 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [polynomialRingsDef_204, submodule_le_lem_30, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [polynomialRingsDef_204, submodule_le_lem_30, WittVector.coeff_mk]; split_ifs <;> simp

theorem witt_eq_lem_14 (a : WittVector p S) (j : ℕ) :
    submodule_le_lem_30 a j = (⇑WittVector.verschiebung)^[j] ((submodule_le_lem_30 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [submodule_le_lem_30, WittVector.coeff_mk, hi]

theorem witt_coeff_lt_of_prime_lem (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      polynomialRingsDef_204 y j + (⇑WittVector.verschiebung)^[j] ((submodule_le_lem_30 y j).shift j + e) := by
    rw [iterate_map_add, ← witt_eq_lem_14, ← add_assoc, witt_coeff_lt_lem]
  rw [hsum, WittVector.coeff_add_of_disjoint, witt_coeff_eq_lem_74,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [polynomialRingsDef_204, submodule_le_lem_30, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (witt_lt_lem_2 _ hi)
    · exact Or.inl (by simp [polynomialRingsDef_204, WittVector.coeff_mk, hi])

theorem witt_coeff_eq_of_poly_lem (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

theorem coeff_eq_of_witt_poly_lem (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [witt_coeff_eq_of_poly_lem, witt_coeff_eq_of_poly_lem, h]

theorem deriv_coeff_eq_of_witt_lem [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (polynomialRingsDef_204 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (polynomialRingsDef_204 θ j) (submodule_le_lem_30 θ j)
  have key : g.eval θ = g.eval (polynomialRingsDef_204 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (polynomialRingsDef_204 θ j) + k * submodule_le_lem_30 θ j) *
        (submodule_le_lem_30 θ j).shift j) := by
    rw [← witt_eq_lem_196, ← witt_eq_lem_14]
    conv_lhs => rw [← witt_coeff_lt_lem θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (polynomialRingsDef_204 θ j) + k * submodule_le_lem_30 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (submodule_le_lem_30 θ j).coeff 0 = 0 := by simp [submodule_le_lem_30, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact coeff_eq_of_witt_poly_lem _ (by simp [polynomialRingsDef_204, WittVector.coeff_mk, hj])
  rw [key, witt_coeff_lt_of_prime_lem, WittVector.mul_coeff_zero, witt_coeff_eq_lem_120,
    hw, WittVector.shift_coeff]
  simp [submodule_le_lem_30, WittVector.coeff_mk]

end ExplicitBounds.WittSubspaceNs46
