module
public import Proofs.Computability.CoprimeComputableFinset

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157

namespace AuxNs2559

theorem aux_le_lem_1095 {m : ℕ} (hm : m ≠ 0) : aux_sym_9553 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by unfold aux_sym_9553; exact Nat.prod_primeFactors_dvd m)

theorem aux_eq_lem_4463 (m : ℕ) {N : ℕ} (hN : N ≠ 0) : aux_sym_9553 (m ^ N) = aux_sym_9553 m := by
  unfold aux_sym_9553
  rw [Nat.primeFactors_pow m hN]

theorem aux_le_lem_120 {x z N : ℕ} (hN : N ≠ 0) (h : x ^ N ≤ z ^ N) : x ≤ z :=
  (Nat.pow_le_pow_iff_left hN).1 h

theorem aux_le_lem_8512 {N X Y Z : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : X ^ N + Y ^ N = Z ^ N) : 2 ≤ Z := by
  by_contra aux_sym_5944
  have aux_sym_1266 : Z ^ N ≤ 1 := pow_le_one₀ (Nat.zero_le Z) (by omega)
  have hX1 : 1 ≤ X ^ N := Nat.one_le_pow _ _ hX
  have h_step_40752 : 1 ≤ Y ^ N := Nat.one_le_pow _ _ hY
  omega

theorem aux_lt_lem_214 {k N Z : ℕ} (aux_sym_5944 : 2 ≤ Z) (h : Z ^ N ≤ k * Z ^ 6) : N < k + 7 := by
  by_contra hN
  replace hN : k + 7 ≤ N := Nat.le_of_not_lt hN
  have h_step_45699 : 0 < Z ^ 6 := by positivity
  have hsplit : Z ^ N = Z ^ (N - 6) * Z ^ 6 := by
    rw [← pow_add]; congr 1; omega
  have h1 : Z ^ (N - 6) ≤ k := by
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_right h h_step_45699
  have h2 : 2 ^ (N - 6) ≤ Z ^ (N - 6) := Nat.pow_le_pow_left aux_sym_5944 _
  have h3 : 2 ^ (k + 1) ≤ 2 ^ (N - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end AuxNs2559

open AuxNs2559 in
theorem aux_lem_32549 : AuxNs2559 := by
  intro K hK N X Y Z hX hY hXY hsum hN
  have aux_sym_6804 : N ≠ 0 := by omega
  have hZ2 : 2 ≤ Z := aux_le_lem_8512 hX hY hsum
  have hXZ : X ≤ Z := aux_le_lem_120 aux_sym_6804 (by omega)
  have h_step_4428 : Y ≤ Z := aux_le_lem_120 aux_sym_6804 (by omega)
  have h := hK 0 (X ^ N) (Y ^ N) (Z ^ N) (by positivity) (by positivity)
    (Nat.Coprime.pow N N hXY) hsum
  have aux_sym_4200 : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [aux_sym_4200, Real.rpow_natCast] at h
  have h_step_3470 : aux_sym_9553 (X ^ N * Y ^ N * Z ^ N) ≤ Z ^ 3 := by
    rw [← mul_pow, ← mul_pow, aux_eq_lem_4463 _ aux_sym_6804]
    calc aux_sym_9553 (X * Y * Z) ≤ X * Y * Z := aux_le_lem_1095 (by positivity)
      _ ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hXZ h_step_4428) le_rfl
      _ = Z ^ 3 := by ring
  have aux_sym_1276 : Z ^ N ≤ K 0 * aux_sym_9553 (X ^ N * Y ^ N * Z ^ N) ^ 2 := by exact_mod_cast h
  have hbound : Z ^ N ≤ K 0 * Z ^ 6 := by
    calc Z ^ N ≤ K 0 * aux_sym_9553 (X ^ N * Y ^ N * Z ^ N) ^ 2 := aux_sym_1276
      _ ≤ K 0 * (Z ^ 3) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h_step_3470 2)
      _ = K 0 * Z ^ 6 := by ring
  have := aux_lt_lem_214 hZ2 hbound
  omega

end aux_sym_5167.AuxNs3164.AuxNs3439
