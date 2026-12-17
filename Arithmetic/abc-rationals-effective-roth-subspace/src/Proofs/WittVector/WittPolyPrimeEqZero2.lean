import Mathlib

section

noncomputable section

namespace aux_sym_4781.AuxNs265

open Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_coeff_eq_zero_lem_8 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem witt_coeff_eq_lem_19 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem witt_lem_54 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

theorem witt_coeff_eq_lem_44 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def aux_sym_1769 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def aux_sym_1342 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem eq_of_witt_lem_17 (a : WittVector p S) (j : ℕ) : aux_sym_1769 a j + aux_sym_1342 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [aux_sym_1769, aux_sym_1342, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [aux_sym_1769, aux_sym_1342, WittVector.coeff_mk]; split_ifs <;> simp

theorem witt_eq_lem (a : WittVector p S) (j : ℕ) :
    aux_sym_1342 a j = (⇑WittVector.verschiebung)^[j] ((aux_sym_1342 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [aux_sym_1342, WittVector.coeff_mk, hi]

theorem witt_coeff_lem_2 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      aux_sym_1769 y j + (⇑WittVector.verschiebung)^[j] ((aux_sym_1342 y j).shift j + e) := by
    rw [iterate_map_add, ← witt_eq_lem, ← add_assoc, eq_of_witt_lem_17]
  rw [hsum, WittVector.coeff_add_of_disjoint, witt_coeff_eq_lem_19,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [aux_sym_1769, aux_sym_1342, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (witt_coeff_eq_zero_lem_8 _ hi)
    · exact Or.inl (by simp [aux_sym_1769, WittVector.coeff_mk, hi])

theorem coeff_eval_lem_4 (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

theorem coeff_eval_eq_of_witt_lem_6 (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [coeff_eval_lem_4, coeff_eval_lem_4, h]

theorem coeff_eval_of_witt_lem_2 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (aux_sym_1769 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (aux_sym_1769 θ j) (aux_sym_1342 θ j)
  have key : g.eval θ = g.eval (aux_sym_1769 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (aux_sym_1769 θ j) + k * aux_sym_1342 θ j) *
        (aux_sym_1342 θ j).shift j) := by
    rw [← witt_lem_54, ← witt_eq_lem]
    conv_lhs => rw [← eq_of_witt_lem_17 θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (aux_sym_1769 θ j) + k * aux_sym_1342 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (aux_sym_1342 θ j).coeff 0 = 0 := by simp [aux_sym_1342, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact coeff_eval_eq_of_witt_lem_6 _ (by simp [aux_sym_1769, WittVector.coeff_mk, hj])
  rw [key, witt_coeff_lem_2, WittVector.mul_coeff_zero, witt_coeff_eq_lem_44,
    hw, WittVector.shift_coeff]
  simp [aux_sym_1342, WittVector.coeff_mk]

end aux_sym_4781.AuxNs265
