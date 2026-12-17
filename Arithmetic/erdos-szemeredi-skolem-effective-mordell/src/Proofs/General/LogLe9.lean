import Proofs.NumberField.NumberFieldDerivationMvpoly8

namespace aux_sym_5167.V.AuxNs1303.AuxNs4190
open aux_sym_4157 (aux_sym_8097)

private theorem aux_le_lem_1316 (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem aux_le_lem_7453 {N : ℕ+} {n S W : ℕ} (hN : (N : ℕ) ≤ 2 ^ n) (hS : S ≤ W) :
    (aux_sym_7170 N S : ℕ) ≤ 2 ^ (W * (n + W * 2 ^ W)) := by
  have h1 : (2 ^ S).factorial ≤ 2 ^ (W * 2 ^ W) :=
    calc (2 ^ S).factorial ≤ (2 ^ S) ^ 2 ^ S := Nat.factorial_le_pow _
      _ = 2 ^ (S * 2 ^ S) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hS (Nat.pow_le_pow_right two_pos hS))
  have h2 : (aux_sym_7170 N S : ℕ) = (N * (2 ^ S).factorial) ^ S := by
    rw [aux_sym_7170, PNat.pow_coe, PNat.mul_coe]
    rfl
  rw [h2, mul_comm W, pow_mul, pow_add]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) _).trans (Nat.pow_le_pow_right (by positivity) hS)

private theorem aux_sym_1586 {x n : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.log x ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  calc Real.log x ≤ Real.log (2 ^ n) := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h2

private theorem log_le_lem_832 {n S S' W y : ℕ} (hn : n ≤ W) (hS : S ≤ W) (hS' : S' ≤ W) (hW : 1 ≤ W) (hy : 4 * W + 4 ≤ y) :
    2 * Real.log ((aux_sym_7170 1 S ^ n * aux_sym_7170 (aux_sym_7170 1 S) S' : ℕ+) : ℕ) + (1 + 2 * Real.log (aux_sym_7170 (aux_sym_7170 1 S) S : ℕ)) ≤
      (2 ^ y : ℕ) := by
  have h1 := aux_le_lem_7453 (N := 1) (n := 0) le_rfl hS
  have h2 := aux_le_lem_7453 h1 hS
  have h3 := aux_le_lem_7453 h1 hS'
  generalize aux_sym_7170 (aux_sym_7170 1 S) S' = N₃ at h3
  generalize aux_sym_7170 (aux_sym_7170 1 S) S = N₂ at h2
  generalize aux_sym_7170 1 S = N₁ at h1
  have aux_sym_6589 := aux_le_lem_1316 W
  have hy' : (2 ^ W) ^ 4 * 16 ≤ 2 ^ y := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ W = v at h1 h2 h3 aux_sym_6589 hy'
  have hv1 : 1 ≤ v := hW.trans aux_sym_6589
  have e1 : W * (0 + W * v) ≤ v ^ 3 := by
    calc W * (0 + W * v) ≤ v * (0 + v * v) := by gcongr
      _ = v ^ 3 := by ring
  have e2 : W * (W * (0 + W * v) + W * v) ≤ 2 * v ^ 4 := by
    calc _ ≤ v * (v ^ 3 + v * v) := by gcongr
      _ = v ^ 4 + v ^ 3 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right hv1 (show 3 ≤ 4 by norm_num); omega
  have h4 : ((N₁ ^ n * N₃ : ℕ+) : ℕ) ≤ 2 ^ (3 * v ^ 4) := by
    rw [PNat.mul_coe, PNat.pow_coe, show 3 * v ^ 4 = v ^ 3 * v + 2 * v ^ 4 by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_right two_pos e1)) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans aux_sym_6589))) (h3.trans (Nat.pow_le_pow_right two_pos e2))
  have l1 := aux_sym_1586 (N₁ ^ n * N₃).pos h4
  have aux_sym_1247 := aux_sym_1586 N₂.pos (h2.trans (Nat.pow_le_pow_right two_pos e2))
  have aux_sym_2187 : 2 * (3 * v ^ 4) + (1 + 2 * (2 * v ^ 4)) ≤ 2 ^ y := by
    have := Nat.one_le_pow 4 v hv1
    omega
  generalize 3 * v ^ 4 = p at l1 aux_sym_2187
  generalize 2 * v ^ 4 = p' at aux_sym_1247 aux_sym_2187
  generalize 2 ^ y = Y at aux_sym_2187
  have aux_sym_3490 : (2 * p + (1 + 2 * p') : ℝ) ≤ Y := by exact_mod_cast aux_sym_2187
  linarith

private theorem aux_le_lem_8615 (g : ℕ) : 4 * aux_sym_4185 (g + 1) 4 ≤ aux_sym_4185 g 5 := by
  have : aux_sym_4185 (g + 1) 4 ≤ (2 * (1000 * (g + 1))) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at this
  rw [aux_eq_lem_7540 g 4, aux_sym_4185, aux_sym_4185] at *
  nlinarith [Nat.zero_le ((1000 * (g + 1)) ^ 4 * g)]

private theorem aux_sym_10940 {g a : ℕ} (ha : a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g) : 4 * aux_sym_4185 a 5 ≤ 2 ^ aux_sym_4185 g 3 := by
  have h1 : ((g + 2) ^ (2 * g + 3)) ^ g ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (aux_le_lem_1316 _) _) _
  have h2 : 1000 * (a + 1) ≤ 2 ^ ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) := by
    have aux_sym_8407 := aux_le_lem_1316 (g + 2)
    have aux_sym_6691 : 1 ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := Nat.one_le_two_pow
    rw [pow_add, pow_add, ha]
    generalize ((g + 2) ^ (2 * g + 3)) ^ g = M at h1
    generalize 2 ^ ((g + 2) * (2 * g + 3) * g) = u at h1 aux_sym_6691
    generalize 2 ^ (g + 2) = v at aux_sym_8407
    nlinarith [Nat.mul_le_mul aux_sym_6691 aux_sym_8407, Nat.mul_le_mul h1 (show 1 ≤ v by omega)]
  have h3 : 2 + ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) * 5 ≤ aux_sym_4185 g 3 := by
    rw [aux_sym_4185, mul_pow]
    nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h3)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 5)

private theorem aux_le_lem_100 {g q s c : ℕ} (h : q + s ≤ g) (hc : (g + 2) * (2 * g + 5) ≤ c) :
    (q + 1) * (s + s + size c * (g + 2) ^ (2 * g + 3)) ≤ size (c + 2) := by
  have h1 : (g + 2) ^ (2 * g + 5) ≤ size c :=
    (Nat.pow_le_pow_left (aux_le_lem_1316 _) _).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (hc.trans (aux_le_lem_1316 c))))
  have h2 : size (c + 2) = size c ^ 4 := by rw [size, size, ← pow_mul, pow_add, show 2 ^ 2 = 4 by norm_num]
  have h3 : (g + 2) ^ (2 * g + 3) ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  have h4 : (g + 2) ^ 2 ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  rw [h2]
  generalize (g + 2) ^ (2 * g + 3) = M at h3
  generalize size c = S at h3 h4
  have h5 : 2 * (g + 2) ≤ S := by nlinarith
  calc (q + 1) * (s + s + S * M) ≤ S * (S + S * S) := Nat.mul_le_mul (by omega) (by gcongr; omega)
    _ = S ^ 2 * (1 + S) := by ring
    _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul le_rfl (by nlinarith)
    _ = S ^ 4 := by ring

theorem aux_exists_lem_580 {g j x : ℕ} (hx : j + 1 ≤ (g + 1) * 2 ^ x) :
    ∃ a L N, AuxNs4519 g j (2 ^ aux_sym_4185 g 5 + x) (aux_sym_8097 3 (aux_sym_4185 g 3)) (aux_sym_8097 4 (aux_sym_4185 g 4)) a L N := by
  obtain ⟨a, ha⟩ : ∃ a, a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g := ⟨_, rfl⟩
  have hga : g + 1 ≤ a := ha ▸ Nat.le_add_right _ _
  have hl := aux_sym_10940 ha
  have c1 := aux_le_lem_8615 g
  have c2 := aux_lt_lem_245 (a := a) (show 0 < 5 by norm_num)
  have aux_sym_10146 : aux_sym_4185 (g + 1) 5 ≤ aux_sym_4185 a 5 := aux_le_lem_9842 5 hga
  have aux_sym_10046 : aux_sym_4185 (g + 1) 4 ≤ aux_sym_4185 (g + 1) 5 := aux_le_lem_2441 _ (by norm_num)
  have aux_sym_4544 : aux_sym_4185 (g + 1) 3 ≤ aux_sym_4185 (g + 1) 4 := aux_le_lem_2441 _ (by norm_num)
  have aux_sym_6327 : aux_sym_4185 (g + 1) 2 ≤ aux_sym_4185 (g + 1) 3 := aux_le_lem_2441 _ (by norm_num)
  have aux_sym_6317 := aux_lt_lem_245 (a := g + 1) (show 0 < 2 by norm_num)
  have aux_sym_4986 : aux_sym_4185 a 3 ≤ aux_sym_4185 a 5 := aux_le_lem_2441 _ (by norm_num)
  have aux_sym_9575 : aux_sym_4185 g 2 ≤ aux_sym_4185 (g + 1) 2 := aux_le_lem_9842 2 (Nat.le_succ g)
  have aux_sym_6475 : 2 * aux_sym_4185 g 3 ≤ aux_sym_4185 g 4 := aux_le_lem_4508 g 3
  have aux_sym_7589 := aux_lt_lem_245 (a := g) (show 0 < 3 by norm_num)
  have h_step_50904 : (g + 2) * (2 * g + 5) ≤ aux_sym_4185 g 2 := by
    rw [aux_sym_4185, mul_pow]
    nlinarith [Nat.zero_le (g ^ 2)]
  have aux_sym_9222 : ∀ c, aux_sym_8097 3 c = size (2 ^ c) := fun _ => rfl
  have aux_sym_8421 : ∀ c, aux_sym_8097 4 c = 2 ^ size (2 ^ c) := fun _ => rfl
  have hβ : size (aux_sym_4185 g 5) ≤ 2 ^ (2 ^ aux_sym_4185 g 5 + x) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hsq : ∀ c, size (c + 1) = size c * size c := fun c => by rw [size, size, ← pow_add, pow_succ, mul_two]
  have aux_sym_4030 : 2 ^ aux_sym_4185 g 3 + 1 ≤ 2 ^ aux_sym_4185 g 4 := Nat.pow_lt_pow_right one_lt_two (show aux_sym_4185 g 3 < aux_sym_4185 g 4 by omega)
  rw [aux_sym_9222, aux_sym_8421]
  generalize 2 ^ aux_sym_4185 g 3 = p at hl aux_sym_4030
  generalize 2 ^ aux_sym_4185 g 4 = p' at aux_sym_4030
  refine ⟨a, _, _, rfl, hga, rfl, aux_sym_7553 (by omega), fun q s h => ?_, ?_, fun s n y hs hn hy => ?_, ?_, fun n hn => ?_⟩
  · exact (aux_le_lem_100 h h_step_50904).trans ((aux_sym_7553 (by omega)).trans hβ)
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _)
  · have hM : g + 2 ≤ (g + 2) ^ (2 * g + 3) := Nat.le_self_pow (by omega) _
    generalize (g + 2) ^ (2 * g + 3) = M at ha hy hM
    have aux_sym_8407 := (Nat.pow_le_pow_left hy n).trans (Nat.pow_le_pow_right (by omega) hn)
    have aux_sym_6691 := (Nat.pow_le_pow_left (show s ≤ M by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  · have aux_sym_8407 : g + 1 ≤ size (g + 1 + aux_sym_4185 (g + 1) 3) := (Nat.le_add_right _ _).trans (aux_le_lem_131 _)
    have aux_sym_6691 : size (g + 1 + aux_sym_4185 (g + 1) 3 + 1) ≤ size (aux_sym_4185 g 5) := aux_sym_7553 (by omega)
    rw [hsq] at aux_sym_6691
    rw [pow_add]
    change _ ≤ size (aux_sym_4185 g 5) * 2 ^ x
    generalize size (g + 1 + aux_sym_4185 (g + 1) 3) = S at aux_sym_8407 aux_sym_6691
    calc (j + 1) * S ≤ S * 2 ^ x * S := Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ aux_sym_8407))
      _ = S * S * 2 ^ x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ aux_sym_6691
  · have aux_sym_8407 := aux_le_lem_131 p
    have aux_sym_6691 : size (p + 1) ≤ size p' := aux_sym_7553 aux_sym_4030
    rw [hsq] at aux_sym_6691
    exact log_le_lem_832 (W := size p) (by omega) (aux_sym_7553 (by omega)) (aux_sym_7553 (by omega)) (by omega)
      (by nlinarith [show 5 ≤ size p by omega])

end aux_sym_5167.V.AuxNs1303.AuxNs4190
