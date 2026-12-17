module
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq3

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_eq_zero_lem_1584 (p : ℕ) [CharP F p] (d : Derivation k F F) (c : F) :
    d (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem le_of_exp_lem_44 (P : aux_sym_360 k F) {f : F} (aux_sym_706 : f ≠ 0) {n : ℤ}
    (hf : P.1 f ≤ WithZero.exp n) : -P.aux_sym_61 f ≤ n := by
  rwa [aux_sym_360.aux_eq_lem_12141 P aux_sym_706, WithZero.exp_le_exp] at hf

variable {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F)
include hx

theorem aux_eq_lem_6146 (f : F) :
    P.1 (aux_sym_1376 k x f) = P.1 (aux_sym_1376 k P.u f) * WithZero.exp (aux_sym_10661 k x P) := by
  have hu := aux_lem_28459 P
  have aux_sym_8036 : aux_sym_1376 k P.u x ≠ 0 := (aux_iff_lem_1412 hu).1 hx
  rw [aux_eq_lem_9095 hu hx f, map_mul, aux_sym_360.aux_eq_lem_12141 P aux_sym_8036, aux_eq_lem_946 hx, auxDef_1521, mul_right_comm,
    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]

theorem exp_le_lem_329 {f : F} (hf : P.1 f ≤ 1) :
    P.1 (aux_sym_1376 k x f) ≤ WithZero.exp (aux_sym_10661 k x P) := by
  rw [aux_eq_lem_6146 hx P]
  simpa using mul_le_mul_left (aux_le_lem_2068 P hf) (WithZero.exp (aux_sym_10661 k x P))

theorem exp_le_lem_73 {f : F} {n : ℤ} (hf : P.1 f ≤ WithZero.exp n) :
    P.1 (aux_sym_1376 k x f) ≤ WithZero.exp (n + 1 + aux_sym_10661 k x P) := by
  rcases eq_or_ne f 0 with rfl | aux_sym_706
  · simp
  have h1 := le_of_exp_lem_44 P aux_sym_706 hf
  rw [aux_eq_lem_6146 hx P, WithZero.exp_add]
  gcongr
  exact (exp_le_lem_306 P aux_sym_706).trans (WithZero.exp_le_exp.2 (by omega))

theorem exp_eq_lem_5 {f : F} (hf : ((P.aux_sym_61 f : ℤ) : k) ≠ 0) :
    P.1 (aux_sym_1376 k x f) = P.1 f * WithZero.exp (1 + aux_sym_10661 k x P) := by
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp [aux_sym_360.aux_sym_61] at hf
  obtain ⟨hd, h_step_26621⟩ := aux_ne_zero_lem_743 P aux_sym_706 hf
  rw [aux_eq_lem_6146 hx P, aux_sym_360.aux_eq_lem_12141 P hd, aux_sym_360.aux_eq_lem_12141 P aux_sym_706, h_step_26621, ← WithZero.exp_add,
    ← WithZero.exp_add]
  congr 1
  ring

theorem exp_le_of_prime_lem_4 (p : ℕ) [Fact p.Prime] [CharP F p] {f : F} {a : ℤ}
    (hf : P.1 f ≤ WithZero.exp ((p : ℤ) * a)) :
    P.1 (aux_sym_1376 k x f) ≤ WithZero.exp ((p : ℤ) * a + aux_sym_10661 k x P) := by
  rcases eq_or_ne f 0 with rfl | aux_sym_706
  · simp
  have h1 := le_of_exp_lem_44 P aux_sym_706 hf
  obtain ⟨-, hu1, hu0⟩ := aux_sym_360.exp_ne_zero_lem_2 P
  set v := f * P.u ^ ((p : ℤ) * a) with h_step_50439
  have aux_sym_10642 : v ≠ 0 := mul_ne_zero aux_sym_706 (zpow_ne_zero _ hu0)
  have hcp : (P.u ^ (-a)) ^ p = P.u ^ (-((p : ℤ) * a)) := by
    rw [← zpow_natCast, ← zpow_mul]
    ring_nf
  have hfv : f = (P.u ^ (-a)) ^ p * v := by
    rw [hcp, h_step_50439, mul_left_comm, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
  have hv1 : P.1 v ≤ 1 := by
    rw [← aux_sym_360.aux_lem_29087, h_step_50439, aux_sym_360.aux_lem_136 P aux_sym_706 (zpow_ne_zero _ hu0), aux_sym_360.aux_eq_lem_11419, hu1]
    omega
  have hD : aux_sym_1376 k P.u f = (P.u ^ (-a)) ^ p * aux_sym_1376 k P.u v := by
    conv_lhs => rw [hfv]
    rw [Derivation.leibniz, aux_eq_zero_lem_1584 p, smul_zero, add_zero, smul_eq_mul]
  rw [aux_eq_lem_6146 hx P, hD, map_mul, hcp, aux_sym_360.aux_eq_lem_12141 P (zpow_ne_zero _ hu0), aux_sym_360.aux_eq_lem_11419,
    hu1, WithZero.exp_add]
  simp only [mul_one, neg_neg]
  gcongr
  simpa using mul_le_mul_left (aux_le_lem_2068 P hv1) (WithZero.exp ((p : ℤ) * a))

end aux_sym_5167.aux_sym_3096
