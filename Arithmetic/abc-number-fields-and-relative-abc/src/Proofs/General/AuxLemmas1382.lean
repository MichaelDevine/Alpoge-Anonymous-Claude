import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.WittVector.WittMvpolyLocalization3
import Proofs.General.AuxLeLemmas155

namespace aux_sym_5167.AuxNs1036.AuxNs6199.AuxNs4519

def AuxStruct14 (z x : ℕ) : Prop := x + 2 ≤ 2 ^ 2 ^ z

theorem aux_eq_lem_8819 (z : ℕ) : 2 ^ 2 ^ z * 2 ^ 2 ^ z = 2 ^ 2 ^ (z + 1) := by
  rw [pow_succ 2 z, mul_two, pow_add]

theorem AuxStruct14.mono {z z' x : ℕ} (h : AuxStruct14 z x) (hz : z ≤ z') : AuxStruct14 z' x :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hz))

theorem AuxStruct14.aux_sym_224 {z x y : ℕ} (h : AuxStruct14 z x) (hy : y ≤ x) : AuxStruct14 z y :=
  (Nat.add_le_add_right hy 2).trans h

theorem AuxStruct14.add {z a b : ℕ} (ha : AuxStruct14 z a) (hb : AuxStruct14 z b) : AuxStruct14 (z + 1) (a + b) := by
  unfold AuxStruct14 at *
  calc a + b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := aux_eq_lem_8819          z

theorem AuxStruct14.mul {z a b : ℕ} (ha : AuxStruct14 z a) (hb : AuxStruct14 z b) : AuxStruct14 (z + 1) (a * b) := by
  unfold AuxStruct14 at *
  calc a * b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := aux_eq_lem_8819          z

theorem AuxStruct14.pow {z a e w : ℕ} (ha : AuxStruct14 z a) (he : e + 2 ≤ 2 ^ w) : AuxStruct14 (z + w) (a ^ e) := by
  unfold AuxStruct14 at *
  have h1 : a ^ e ≤ (a + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : 1 ≤ (a + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ (a + 2) ^ 2 := by nlinarith
  calc a ^ e + 2 ≤ (a + 2) ^ e * 4 := by omega
    _ ≤ (a + 2) ^ e * (a + 2) ^ 2 := Nat.mul_le_mul_left _ h3
    _ = (a + 2) ^ (e + 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ 2 ^ z) ^ (e + 2) := Nat.pow_le_pow_left ha _
    _ ≤ (2 ^ 2 ^ z) ^ 2 ^ w := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (z + w) := by rw [← pow_mul, ← pow_add]

theorem AuxStruct14.aux_lem_28509 {z a X : ℕ} (ha : a ≤ 2 ^ X) (hX : 1 ≤ X) (hz : X + 1 ≤ 2 ^ z) :
    AuxStruct14 z a := by
  unfold AuxStruct14
  have h2 : 2 ≤ 2 ^ X := by simpa using Nat.pow_le_pow_right two_pos hX
  calc a + 2 ≤ 2 ^ X + 2 ^ X := by omega
    _ = 2 ^ (X + 1) := by rw [pow_succ, mul_two]
    _ ≤ 2 ^ 2 ^ z := Nat.pow_le_pow_right two_pos hz

theorem aux_le_lem_286 (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem aux_lt_lem_522 {n : ℕ} (hn : 20 ≤ n) : 4 * n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 20 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ n 2]; nlinarith
    have h2 : 20 * n ≤ n ^ 2 := by nlinarith
    calc 4 * (n + 1) ^ 3 ≤ 2 * (4 * n ^ 3) := by nlinarith
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem aux_le_lem_3588 {s K : ℕ} (hs : s ≤ K) :
    2 ^ s * (s + 2).factorial ≤ 2 ^ (K + (K + 1) * (K + 2)) := by
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) ?_
  calc (s + 2).factorial ≤ (K + 2).factorial := Nat.factorial_le (by omega)
    _ ≤ (K + 2) ^ (K + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (K + 1)) ^ (K + 2) := Nat.pow_le_pow_left (aux_le_lem_286 _) _
    _ = 2 ^ ((K + 1) * (K + 2)) := (pow_mul _ _ _).symm

theorem aux_le_lem_1266 {s : ℕ} (hs : 0 < s) : 12 ≤ 2 ^ s * (s + 2).factorial := by
  have h1 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right two_pos hs
  have h2 : Nat.factorial 3 ≤ (s + 2).factorial := Nat.factorial_le (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  nlinarith

theorem aux_le_lem_8634 {K k L s r aux_sym_10926 l : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hK : s + r ≤ K)
    (hyA : aux_sym_10926 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * aux_sym_10926) :
    12 ≤ 2 ^ s * (s + 2).factorial ∧ 2 ≤ K ∧ 40 * (K + 1) ^ 2 ≤ aux_sym_10926 ∧ 80 * (K + 1) ^ 4 * aux_sym_10926 ≤ l ∧
      K * (10 * K + 15 + aux_sym_10926) + 1 ≤ l ∧ aux_sym_10926 + 4 ≤ l ∧ K * K ≤ l ∧ 20 ≤ l := by
  have h_step_50387 := aux_le_lem_1266 hs
  have h_step_51824 : 40 * (K + 1) ^ 2 ≤ aux_sym_10926 := by omega
  have aux_sym_2065 : K + 1 ≤ (K + 1) ^ 4 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have h_step_15381 : 80 * (K + 1) ^ 4 * aux_sym_10926 ≤ l := by
    rw [hl]
    calc 80 * (K + 1) ^ 4 * aux_sym_10926 = 80 * 1 * (K + 1) ^ 4 * 1 * aux_sym_10926 := by ring
      _ ≤ 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * aux_sym_10926 := by    gcongr; all_goals omega
  clear hl
  have h_step_15471 : 10 * K + 15 ≤ aux_sym_10926 := by nlinarith
  have h1 : K * (10 * K + 15 + aux_sym_10926) ≤ K * (2 * aux_sym_10926) := Nat.mul_le_mul_left _ (by omega)
  have h2 : K * (2 * aux_sym_10926) + 1 ≤ 80 * (K + 1) ^ 4 * aux_sym_10926 := by nlinarith
  have h3 : aux_sym_10926 ≤ (K + 1) ^ 4 * aux_sym_10926 := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : K * K ≤ aux_sym_10926 := by nlinarith
  refine ⟨h_step_50387, by omega, h_step_51824, h_step_15381, by omega, by linarith, by linarith, by linarith⟩

theorem aux_le_lem_6115 (l : ℕ) : (l + 1) ^ 2 ≤ 2 ^ (2 * l) :=
  calc (l + 1) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (aux_le_lem_286 l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm]

theorem aux_le_lem_1874 {K l W : ℕ} (h_step_2991 : K ≤ l) (h_step_42554 : 10 * K + 10 ≤ l)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    W + 2 ≤ 2 ^ (3 * l + 1) := by
  have h1 : K * (l + 10 * K + 10) + 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
  have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 : W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := by
    have e : W = 2 ^ l * (K * (l + 10 * K + 10)) := by rw [hW]; ring
    generalize K * (l + 10 * K + 10) = X at e ⊢
    generalize 2 ^ l = P at e hp ⊢
    subst e
    nlinarith only [hp]
  calc W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := h2
    _ ≤ 2 ^ l * (2 * 2 ^ (2 * l)) := Nat.mul_le_mul_left _
        (h1.trans (by have := aux_le_lem_6115 l; omega))
    _ = 2 ^ (3 * l + 1) := by ring

theorem aux_le_lem_5641 {K l W : ℕ} (hK : 1 ≤ K) (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    2 ^ l * l ≤ W := by
  rw [hW]
  calc 2 ^ l * l = 1 * 2 ^ l * l := by ring
    _ ≤ K * 2 ^ l * (l + 10 * K + 10) := by gcongr; all_goals omega

theorem aux_le_lem_3479 {K k L s aux_sym_10926 l : ℕ} (h_step_22207 : k ≤ 2 ^ L) (hsK : s ≤ K) (hK : 2 ≤ K)
    (hF : 12 ≤ 2 ^ s * (s + 2).factorial)
    (hyA : aux_sym_10926 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * aux_sym_10926) :
    (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ aux_sym_10926 := by
  generalize hF' : 2 ^ s * (s + 2).factorial = F at hF hl
  have h_step_25088 : F ≤ 2 ^ (K + (K + 1) * (K + 2)) := hF' ▸ aux_le_lem_3588 hsK
  generalize hP : 2 ^ L = P at h_step_22207
  have aux_sym_9303 : L + 1 ≤ P := hP ▸ aux_le_lem_286 L
  have hsq : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h_step_30091 : aux_sym_10926 ≤ 42 * (K + 1) ^ 2 * P := by rw [hyA]; nlinarith
  have hlb : l ≤ 3360 * ((K + 1) ^ 6 * F) * (P * P) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * aux_sym_10926 ≤
          80 * P * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * P) := by gcongr
      _ = 3360 * ((K + 1) ^ 6 * F) * (P * P) := by ring
  have aux_sym_10106 : K + 1 ≤ (K + 1) ^ 6 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hG : (K + 1) ^ 6 * F = G at hlb
  have aux_sym_4939 : 41 * (K + 1) + 1 ≤ 41 * G := by rw [← hG]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hA : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hA1 : 1 ≤ P * P := by nlinarith
  have hsum : 3 * l + P + 10 * K + 30 ≤ 10121 * G * (P * P) := by nlinarith
  have aux_sym_5406 : 10121 * (K + 1) ^ 7 * F ≤ 2 ^ (40 * (K + 1) ^ 2) := by
    have h1 : (K + 1) ^ 7 ≤ 2 ^ (7 * K) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (aux_le_lem_286 K) 7
    calc 10121 * (K + 1) ^ 7 * F ≤ 2 ^ 14 * 2 ^ (7 * K) * 2 ^ (K + (K + 1) * (K + 2)) := by
          gcongr; norm_num
      _ = 2 ^ (14 + 7 * K + (K + (K + 1) * (K + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (40 * (K + 1) ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (K + 1) * (3 * l + P + 10 * K + 30) ≤ (K + 1) * (10121 * G * (P * P)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 10121 * (K + 1) ^ 7 * F * (P * P) := by rw [← hG]; ring
    _ ≤ 2 ^ (40 * (K + 1) ^ 2) * (P * P) := Nat.mul_le_mul_right _ aux_sym_5406
    _ = 2 ^ aux_sym_10926 := by rw [hyA, ← hP, ← pow_add, ← pow_add]; ring_nf

theorem aux_sym_9480 {K k L s r aux_sym_10926 l D W T aux_sym_10172 : ℕ} (hk : 0 < k) (h_step_22207 : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : aux_sym_10926 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * aux_sym_10926) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) (hT : T = l + K * (10 * K + 15 + aux_sym_10926) + 1)
    (h_step_49800 : aux_sym_10172 = K * (K * (10 * K + 15 + aux_sym_10926) + aux_sym_10926 + 5) + 3) :
    1 ≤ K ∧ aux_sym_10926 + 4 ≤ l ∧ D + 1 ≤ T ∧ T ≤ W ∧ (K + 1) ^ K ≤ W ∧ r * T + 3 ≤ r * (l - aux_sym_10926 - 4) + aux_sym_10172 ∧
      20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (aux_sym_10172 + 12 * (K + 1))) ≤ T ∧
      2 * (s + r) ^ 2 * (D + 1) < 2 ^ l ∧ (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ aux_sym_10926 := by
  obtain ⟨h_step_50387, hK2, h_step_51824, h_step_15381, h_step_9499, h_step_8918, h_step_48209, h_step_42120⟩ := aux_le_lem_8634 (L := L) hk hs hr hK hyA hl
  have h_step_2991 : K ≤ l := by nlinarith only [h_step_48209, hK2]
  have hp2 : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ l by omega)
  have hWl := aux_le_lem_5641 (by omega) hW
  refine ⟨by omega, h_step_8918, ?_, ?_, ?_, ?_, ?_, ?_,
    aux_le_lem_3479 h_step_22207 (by omega) hK2 h_step_50387 hyA hl⟩
  · rw [hD, hT]; nlinarith only [hK2, Nat.zero_le (K * aux_sym_10926), Nat.zero_le (K * K)]
  · calc T ≤ 2 * l := by rw [hT]; linarith only [h_step_9499]
      _ ≤ 2 ^ l * l := Nat.mul_le_mul_right _ hp2
      _ ≤ W := hWl
  · calc (K + 1) ^ K ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (aux_le_lem_286 K) K
      _ = 2 ^ (K * K) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos h_step_48209
      _ ≤ 2 ^ l * l := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ W := hWl
  · obtain ⟨l', hl'⟩ : ∃ l', l = l' + (aux_sym_10926 + 4) := ⟨l - (aux_sym_10926 + 4), by omega⟩
    have hθ : l - aux_sym_10926 - 4 = l' := by omega
    have h_step_51941 : r ≤ K := by omega
    have := Nat.mul_le_mul_right (K * (10 * K + 15 + aux_sym_10926) + aux_sym_10926 + 5) h_step_51941
    rw [hT, hθ, h_step_49800, hl']
    nlinarith only [this]
  · have h1 : aux_sym_10172 + 12 * (K + 1) ≤ 4 * (K + 1) ^ 2 * aux_sym_10926 := by rw [h_step_49800]; nlinarith
    calc 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (aux_sym_10172   + 12 * (K + 1)))
        ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial *           (4 * (K + 1) ^ 2 * aux_sym_10926)) := by gcongr
      _ = l := by rw [hl]; ring
      _ ≤ T := by omega
  · calc 2 * (s + r) ^ 2 * (D + 1) ≤ 2 * l ^ 2 * (2 * l) := by
          have h_step_42554 : 10 * K + 15 ≤ l := by
            nlinarith only [h_step_9499, hK2, Nat.zero_le (K * K), Nat.zero_le (K * aux_sym_10926)]
          gcongr
          · omega
          · omega
      _ = 4 * l ^ 3 := by ring
      _ < 2 ^ l := aux_lt_lem_522 h_step_42120

theorem AuxStruct14.aux_sym_266 {z z' a b : ℕ} (ha : AuxStruct14 z a) (hb : AuxStruct14 z' b) (hz : z' ≤ z) :
    AuxStruct14 (z + 1) (a + b) :=
  ha.add (hb.mono hz)

theorem aux_le_lem_3036 {X a z : ℕ} (h : X + 1 ≤ 2 ^ a) (ha : a ≤ z) : X + 1 ≤ 2 ^ z :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem aux_le_lem_9669 {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (aux_sym_2090 : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    a + b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  nlinarith

theorem aux_le_lem_1319 {K l D W Y : ℕ} (hK : 1 ≤ K) (aux_sym_1621 : D + 5 ≤ 2 ^ l)
    (aux_sym_4620 : W + 2 ≤ 2 ^ (3 * l + 1))
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1)) :
    Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := by
  have hK1 : K + 1 ≤ 2 ^ K := aux_le_lem_286 K
  have hK2 : K + 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have aux_sym_4735 : (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : (K + 1) * (D + 2) ≤ 2 ^ (K + l) := by
      rw [pow_add]; exact Nat.mul_le_mul hK1 (by omega)
    calc (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤
          2 ^ (l + 1) * (2 ^ 4 * (2 ^ (K + l)) ^ 3) := by
          gcongr; norm_num
      _ = 2 ^ (4 * l + 3 * K + 5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have aux_sym_2947 : ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) ≤
      2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : (W + 2) ^ (4 * K) + 1 ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) := by
      have : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
        calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left aux_sym_4620 _
          _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
      have h' := Nat.one_le_two_pow (n := (3 * l + 1) * (4 * K))
      rw [pow_succ]; omega
    have h2 : (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ (3 * K + 6) := by
      have h3 : (K + 2) ^ 3 ≤ 2 ^ (3 * K + 3) := by
        rw [show 3 * K + 3 = (K + 1) * 3 by ring, pow_mul]; exact Nat.pow_le_pow_left hK2 3
      have h4 : (K + 2) * (5 * (K + 1) ^ 2) ≤ 5 * (K + 2) ^ 3 := by nlinarith
      calc (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ 3 * 2 ^ (3 * K + 3) := by omega
        _ = 2 ^ (3 * K + 6) := by rw [← pow_add]; ring_nf
    calc ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2))
        ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) * 2 ^ (3 * K + 6) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (12 * K * l + 7 * K + 7) := by rw [← pow_add]; ring_nf
  have aux_sym_3652 : K * (K + 1) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    calc K * (K + 1) ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul (by omega) hK1
      _ = 2 ^ (2 * K) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by omega)
  have hE : 2 ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ 12 * K * l + 7 * K + 7 by omega)
  calc Y + 2 ≤ 4 * 2 ^ (12 * K * l + 7 * K + 7) := by omega
    _ = 2 ^ (12 * K * l + 7 * K + 9) := by
      rw [show 12 * K * l + 7 * K + 9 = (12 * K * l + 7 * K + 7) + 2 from (by ring),
        pow_add 2 (12 * K * l + 7 * K + 7) 2]
      ring

theorem aux_le_lem_881 {K k L s aux_sym_10926 l : ℕ} (hk : 0 < k) (hyA : aux_sym_10926 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * aux_sym_10926) :
    163 * l + L + 826 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ auxDef_4299 K k L s := by
  unfold auxDef_4299
  have hF : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize 2 ^ s * (s + 2).factorial = F at hl hF ⊢
  have aux_sym_10106 : 1 ≤ (K + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hQ : L + 1 ≤ k * (K + 1) ^ 6 * F * (L + 1) :=
    calc L + 1 = 1 * 1 * 1 * (L + 1) := by ring
      _ ≤ k * (K + 1) ^ 6 * F * (L + 1) := by gcongr; omega
  have h_step_30091 : aux_sym_10926 ≤ 42 * (K + 1) ^ 2 * (L + 1) := by
    rw [hyA]; nlinarith only [h2, Nat.mul_le_mul_right L h2]
  have h_step_28002 : l ≤ 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * aux_sym_10926 ≤
          80 * k * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * (L + 1)) := by gcongr
      _ = 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by ring
  have hR : 10 ^ 25 * k * (K + 1) ^ 7 * F * (L + 1) =
      10 ^ 25 * ((K + 1) * (k * (K + 1) ^ 6 * F * (L + 1))) := by
    ring
  rw [hR]
  generalize k * (K + 1) ^ 6 * F * (L + 1) = Q at hQ h_step_28002 ⊢
  have h_step_2991 : K * l ≤ 3360 * ((K + 1) * Q) :=
    calc K * l ≤ (K + 1) * (3360 * Q) := Nat.mul_le_mul (by omega) h_step_28002
      _ = 3360 * ((K + 1) * Q) := by ring
  have hQR : Q ≤ (K + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
  have h_step_11496 : K + 1 ≤ (K + 1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (K + 1) * Q = R at h_step_2991 hQR h_step_11496 ⊢
  nlinarith only [h_step_2991, hQR, h_step_11496, hQ, h_step_28002]

theorem AuxStruct14.aux_sym_351 {z z' a b : ℕ} (ha : AuxStruct14 z a) (hb : AuxStruct14 z' b) (hz : z' ≤ z) :
    AuxStruct14 (z + 1) (a * b) :=
  ha.mul (hb.mono hz)

theorem aux_le_lem_9586 (l : ℕ) : 32 * (l + 1) ^ 2 ≤ 2 ^ (2 * l + 5) := by
  rw [pow_add]; have := aux_le_lem_6115 l; norm_num; omega

theorem aux_sym_8097 {K k L s r aux_sym_10926 l D W aux_sym_1905 G2 aux_sym_3776 aux_sym_2037 Y aux_sym_10862 : ℕ} (hk : 0 < k) (h_step_22207 : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : aux_sym_10926 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * aux_sym_10926) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10))
    (h_step_40784 : aux_sym_1905 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2))
    (aux_sym_7803 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2))
    (h_step_40088 : aux_sym_3776 = s + r + D + W + (l + K * (10 * K + 15 + aux_sym_10926) + 1) + aux_sym_1905 + G2 +
        (W + 2) ^ (4 * K) + 2 ^ 2 ^ L)
    (h_step_46364 : aux_sym_2037 = (aux_sym_3776 + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (aux_sym_3576 : aux_sym_10862 = (aux_sym_2037 + 2) ^ 100 + Y) :
    (aux_sym_10862 + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ 2 ^ 2 ^ auxDef_4299 K k L s ∧ (Y + 2) ^ 10 ^ 20 ≤
             2 ^ auxDef_4299 K k L s := by
  obtain ⟨-, hK2, -, -, h_step_9499, -, h_step_48209, h_step_42120⟩ := aux_le_lem_8634 (L := L) hk hs hr hK hyA hl
  have h_step_2991 : K ≤ l := by nlinarith only [h_step_48209, hK2]
  have h_step_42554 : 10 * K + 15 ≤ l := by nlinarith
                                              only [h_step_9499, hK2, Nat.zero_le (K * K), Nat.zero_le (K * aux_sym_10926)]
  have aux_sym_4620 := aux_le_lem_1874 h_step_2991 (by omega) hW
  have hWl := aux_le_lem_5641 (by omega) hW
  have h_step_7046 : 2 * l ≤ 2 ^ l := by
    have := aux_lt_lem_522 h_step_42120
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2 : 2 ≤ 2 ^ l := by omega
  have aux_sym_1621 : D + 5 ≤ 2 ^ l := by omega
  have h_step_55837 : 2 * l ≤ W := by
    have : 2 * l ≤ 2 ^ l * l := Nat.mul_le_mul_right l hp2
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = 163 * l + L + 800 := ⟨_, rfl⟩
  have aux_sym_10234 : ∀ a, a ≤ z → a + 1 ≤ 2 ^ z :=
      fun a ha => (Nat.succ_le_succ ha).trans (aux_le_lem_286 z)
  have aux_sym_8043 : AuxStruct14 z W := AuxStruct14.aux_lem_28509 (X := 3 * l + 1) (by omega) (by omega) (aux_sym_10234 _ (by omega))
  have aux_sym_8329 : ∀ a, a ≤ W → AuxStruct14 z a := fun a ha => aux_sym_8043.aux_sym_224 ha
  have t2 : AuxStruct14 z 2 := AuxStruct14.aux_lem_28509 (X := 1) (by norm_num) le_rfl (aux_sym_10234 1 (by omega))
  have h_step_46492 : AuxStruct14 z aux_sym_1905 := by
    have hb : 2 ^ l + 2 + (D + 1) + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
    have he : (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ (162 * (l + 1)) := by
      have : 2 ^ l + 2 + 11 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      calc (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ (2 ^ (l + 1)) ^ (2 * 9 ^ 2) :=
            Nat.pow_le_pow_left this _
        _ = 2 ^ (162 * (l + 1)) := by rw [← pow_mul]; ring_nf
    have h_step_17195 : aux_sym_1905 ≤ 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) :=
      calc aux_sym_1905 ≤ (2 ^ (l + 1)) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
            h_step_40784.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (l + 1)) ^ 2 ^ (162 * (l + 1)) := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) := (pow_mul _ _ _).symm
    have h_step_40752 : 1 ≤ 2 ^ (162 * (l + 1)) := Nat.one_le_two_pow
    have aux_sym_7560 : l + 2 ≤ 2 ^ (l + 1) := aux_le_lem_286 (l + 1)
    refine AuxStruct14.aux_lem_28509 h_step_17195 (Nat.mul_pos (by omega) h_step_40752)
        (aux_le_lem_3036 (a := 163 * (l + 1)) ?_ (by omega))
    have e : 2 ^ (163 * (l + 1)) = 2 ^ (l + 1) * 2 ^ (162 * (l + 1)) := by rw [← pow_add]; ring_nf
    rw [e]
    generalize 2 ^ (162 * (l + 1)) = V at h_step_40752 ⊢
    calc (l + 1) * V + 1 ≤ (l + 2) * V := by nlinarith only [h_step_40752]
      _ ≤ 2 ^ (l + 1) * V := Nat.mul_le_mul_right _ aux_sym_7560
  have h_step_9952 : AuxStruct14 z G2 := by
    have h_step_36067 : 2 ≤ 2 ^ 2 ^ L := by simpa using Nat.pow_le_pow_right two_pos
                                              (Nat.one_le_two_pow (n := L))
    have hb : 0 + (W + 2 ^ 2 ^ L) + 2 ≤ 2 ^ (3 * l + 1 + 2 ^ L) := by
      have := aux_le_lem_9669 (a := W + 2) (b := 2 ^ 2 ^ L) aux_sym_4620 le_rfl (by omega) h_step_36067
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = 648 := ⟨_, rfl⟩
    have he : (0 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ c :=
      calc (0 + 11) ^ (2 * 9 ^ 2) ≤ 16 ^ (2 * 9 ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ c := by
          rw [hc, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; exact congrArg (fun e => 2 ^ e)
              (by norm_num)
    have h_step_7246 : G2 ≤ 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) :=
      calc G2 ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
            aux_sym_7803.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ 2 ^ c := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) := (pow_mul _ _ _).symm
    refine AuxStruct14.aux_lem_28509 h_step_7246 (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      (aux_le_lem_3036 (a := 3 * l + L + 3 + c) ?_ (by omega))
    have h1 : 3 * l + 2 ≤ 2 ^ (3 * l + L + 2) :=
      (aux_le_lem_286 (3 * l + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : 2 ^ L ≤ 2 ^ (3 * l + L + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 3 * l + 2 + 2 ^ L ≤ 2 ^ (3 * l + L + 3) := by rw [pow_succ]; omega
    have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [pow_add]
    generalize (2 : ℕ) ^ c = V at h4 ⊢
    calc (3 * l + 1 + 2 ^ L) * V + 1 ≤ (3 * l + 2 + 2 ^ L) * V := by nlinarith only [h4]
      _ ≤ 2 ^ (3 * l + L + 3) * V := Nat.mul_le_mul_right _ h3
  have h_step_17196 : AuxStruct14 z ((W + 2) ^ (4 * K)) := by
    have hb : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
      calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left aux_sym_4620 _
        _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
    refine AuxStruct14.aux_lem_28509 hb (Nat.mul_pos (by omega) (by omega))
        (aux_le_lem_3036 (a := 2 * l + 5) ?_ (by omega))
    have h1 : (3 * l + 1) * (4 * K) ≤ (3 * l + 1) * (4 * l) := Nat.mul_le_mul_left _ (by omega)
    have h2 := aux_le_lem_9586 l
    nlinarith only [h1, h2]
  have h_step_20155 : AuxStruct14 z (2 ^ 2 ^ L) :=
    AuxStruct14.aux_lem_28509 le_rfl Nat.one_le_two_pow (aux_le_lem_3036 (a := L + 1)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega) (by omega))
  have tX : AuxStruct14 (z + 8) aux_sym_3776 := by
    rw [h_step_40088]
    have := (((((((aux_sym_8329 s (by omega)).aux_sym_266 (aux_sym_8329 r (by omega)) le_rfl).aux_sym_266 (aux_sym_8329 D (by omega))
        (by omega)).aux_sym_266
      aux_sym_8043 (by omega)).aux_sym_266 (aux_sym_8329 (l + K * (10 * K + 15 + aux_sym_10926) + 1) (by omega)) (by omega)).aux_sym_266 h_step_46492
               (by omega)).aux_sym_266 h_step_9952 (by omega)).aux_sym_266 h_step_17196
      (by omega)
    exact (this.aux_sym_266 h_step_20155 (by omega)).mono (by omega)
  have h_step_41474 : AuxStruct14 (z + 9) (aux_sym_3776 + 2) := tX.aux_sym_266 t2 (by omega)
  have h_step_39574 : AuxStruct14 (z + 9 + 5) ((aux_sym_3776 + 2) ^ 20) := h_step_41474.pow (by norm_num)
  have t10 : AuxStruct14 z 10 := AuxStruct14.aux_lem_28509 (X := 4) (by norm_num) (by norm_num) (aux_sym_10234 4 (by omega))
  have h_step_23723 : AuxStruct14 z (2 ^ 2 ^ L + 1) := by
    refine AuxStruct14.aux_lem_28509 (X := 2 ^ L + 1) ?_ (by omega)
        (aux_le_lem_3036 (a := L + 2) ?_ (by omega))
    · rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ L); omega
    · rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
  have aux_sym_4070 : AuxStruct14 z (2 ^ l) := AuxStruct14.aux_lem_28509 le_rfl (by omega) (aux_sym_10234 l (by omega))
  have aux_sym_1948 : AuxStruct14 (z + 3) (10 * (K + 1) * (2 ^ 2 ^ L + 1) * W) :=
    ((t10.mul (aux_sym_8329 _ (by omega))).aux_sym_351 h_step_23723 (by omega)).aux_sym_351 aux_sym_8043 (by omega)
  have aux_sym_2812 : AuxStruct14 (z + 17) aux_sym_2037 := by
    rw [h_step_46364]
    exact (((h_step_39574.aux_sym_266 aux_sym_1948 (by omega)).aux_sym_266 aux_sym_4070 (by omega)).aux_sym_266 aux_sym_4070 (by omega)).mono (by omega)
  have h_step_43786 : AuxStruct14 (z + 18 + 7) ((aux_sym_2037 + 2) ^ 100) := (aux_sym_2812.aux_sym_266 t2 (by omega)).pow (by norm_num)
  have h_step_5484 : Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := aux_le_lem_1319 (by omega) aux_sym_1621 aux_sym_4620 hY
  have aux_sym_4655 : AuxStruct14 z Y := by
    refine AuxStruct14.aux_lem_28509 (X := 12 * K * l + 7 * K + 9) (by omega) (by omega)
      (aux_le_lem_3036 (a := 2 * l + 5) ?_ (by omega))
    have h1 : 12 * K * l ≤ 12 * l * l := by nlinarith only [h_step_2991]
    have h2 := aux_le_lem_9586 l
    nlinarith only [h1, h2, h_step_2991]
  have aux_sym_410 : AuxStruct14 (z + 26) aux_sym_10862 := by
    rw [aux_sym_3576]; exact (h_step_43786.aux_sym_266 aux_sym_4655 (by omega)).mono (by omega)
  have hA : (Y + 2) ^ 10 ^ 20 ≤ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h_step_5484 _
  have hM := aux_le_lem_881 hk hyA hl
  have h_step_52167 : z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ auxDef_4299 K k L s := by rw [hz]; linarith
  refine ⟨?_, hA.trans (Nat.pow_le_pow_right two_pos (by linarith))⟩
  calc (aux_sym_10862 + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ (2 ^ 2 ^ (z + 26)) ^ (Y + 2) ^ 10 ^ 20 :=
        Nat.pow_le_pow_left aux_sym_410 _
    _ ≤ (2 ^ 2 ^ (z + 26)) ^ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) :=
      Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ 2 ^ (z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ auxDef_4299 K k L s := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h_step_52167)

end aux_sym_5167.AuxNs1036.AuxNs6199.AuxNs4519
