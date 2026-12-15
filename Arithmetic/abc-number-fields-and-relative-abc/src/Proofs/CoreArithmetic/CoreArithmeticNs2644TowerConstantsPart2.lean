import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.WittSubspace.WittSubspaceNs42WittCoeffStruct
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe

namespace Arithmetic2.FixedDegree.WittSubspaceSpanNs.CoreArithmeticNs2644

def TowerConstants (z x : ℕ) : Prop := x + 2 ≤ 2 ^ 2 ^ z

theorem core_arithmetic_le_lem_3694 (z : ℕ) : 2 ^ 2 ^ z * 2 ^ 2 ^ z = 2 ^ 2 ^ (z + 1) := by
  rw [pow_succ 2 z, mul_two, pow_add]

theorem TowerConstants.mono {z z' x : ℕ} (h : TowerConstants z x) (hz : z ≤ z') : TowerConstants z' x :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hz))

theorem TowerConstants.core_arithmetic_le_lem_78 {z x y : ℕ} (h : TowerConstants z x) (hy : y ≤ x) : TowerConstants z y :=
  (Nat.add_le_add_right hy 2).trans h

theorem TowerConstants.add {z a b : ℕ} (ha : TowerConstants z a) (hb : TowerConstants z b) : TowerConstants (z + 1) (a + b) := by
  unfold TowerConstants at *
  calc a + b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := core_arithmetic_le_lem_3694          z

theorem TowerConstants.mul {z a b : ℕ} (ha : TowerConstants z a) (hb : TowerConstants z b) : TowerConstants (z + 1) (a * b) := by
  unfold TowerConstants at *
  calc a * b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := core_arithmetic_le_lem_3694          z

theorem TowerConstants.pow {z a e w : ℕ} (ha : TowerConstants z a) (he : e + 2 ≤ 2 ^ w) : TowerConstants (z + w) (a ^ e) := by
  unfold TowerConstants at *
  have h1 : a ^ e ≤ (a + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : 1 ≤ (a + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ (a + 2) ^ 2 := by nlinarith
  calc a ^ e + 2 ≤ (a + 2) ^ e * 4 := by omega
    _ ≤ (a + 2) ^ e * (a + 2) ^ 2 := Nat.mul_le_mul_left _ h3
    _ = (a + 2) ^ (e + 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ 2 ^ z) ^ (e + 2) := Nat.pow_le_pow_left ha _
    _ ≤ (2 ^ 2 ^ z) ^ 2 ^ w := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (z + w) := by rw [← pow_mul, ← pow_add]

theorem TowerConstants.core_arithmetic_le_lem_5826 {z a X : ℕ} (ha : a ≤ 2 ^ X) (hX : 1 ≤ X) (hz : X + 1 ≤ 2 ^ z) :
    TowerConstants z a := by
  unfold TowerConstants
  have h2 : 2 ≤ 2 ^ X := by simpa using Nat.pow_le_pow_right two_pos hX
  calc a + 2 ≤ 2 ^ X + 2 ^ X := by omega
    _ = 2 ^ (X + 1) := by rw [pow_succ, mul_two]
    _ ≤ 2 ^ 2 ^ z := Nat.pow_le_pow_right two_pos hz

theorem core_arithmetic_le_lem_244 (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem abs_le_lem_884 {n : ℕ} (hn : 20 ≤ n) : 4 * n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 20 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ n 2]; nlinarith
    have h2 : 20 * n ≤ n ^ 2 := by nlinarith
    calc 4 * (n + 1) ^ 3 ≤ 2 * (4 * n ^ 3) := by nlinarith
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem core_arithmetic_le_lem_2378 {s K : ℕ} (hs : s ≤ K) :
    2 ^ s * (s + 2).factorial ≤ 2 ^ (K + (K + 1) * (K + 2)) := by
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) ?_
  calc (s + 2).factorial ≤ (K + 2).factorial := Nat.factorial_le (by omega)
    _ ≤ (K + 2) ^ (K + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (K + 1)) ^ (K + 2) := Nat.pow_le_pow_left (core_arithmetic_le_lem_244 _) _
    _ = 2 ^ ((K + 1) * (K + 2)) := (pow_mul _ _ _).symm

theorem core_arithmetic_le_lem_902 {s : ℕ} (hs : 0 < s) : 12 ≤ 2 ^ s * (s + 2).factorial := by
  have h1 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right two_pos hs
  have h2 : Nat.factorial 3 ≤ (s + 2).factorial := Nat.factorial_le (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  nlinarith

theorem core_arithmetic_le_lem_5508 {K k L s r mvpolyPolyDef_1426 l : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hK : s + r ≤ K)
    (hyA : mvpolyPolyDef_1426 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * mvpolyPolyDef_1426) :
    12 ≤ 2 ^ s * (s + 2).factorial ∧ 2 ≤ K ∧ 40 * (K + 1) ^ 2 ≤ mvpolyPolyDef_1426 ∧ 80 * (K + 1) ^ 4 * mvpolyPolyDef_1426 ≤ l ∧
      K * (10 * K + 15 + mvpolyPolyDef_1426) + 1 ≤ l ∧ mvpolyPolyDef_1426 + 4 ≤ l ∧ K * K ≤ l ∧ 20 ≤ l := by
  have h_eq_hyp_8814 := core_arithmetic_le_lem_902 hs
  have h_step_hyp_58542 : 40 * (K + 1) ^ 2 ≤ mvpolyPolyDef_1426 := by omega
  have val_fld_1100 : K + 1 ≤ (K + 1) ^ 4 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have h_step_hyp_17432 : 80 * (K + 1) ^ 4 * mvpolyPolyDef_1426 ≤ l := by
    rw [hl]
    calc 80 * (K + 1) ^ 4 * mvpolyPolyDef_1426 = 80 * 1 * (K + 1) ^ 4 * 1 * mvpolyPolyDef_1426 := by ring
      _ ≤ 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * mvpolyPolyDef_1426 := by    gcongr; all_goals omega
  clear hl
  have h_step_hyp_17542 : 10 * K + 15 ≤ mvpolyPolyDef_1426 := by nlinarith
  have h1 : K * (10 * K + 15 + mvpolyPolyDef_1426) ≤ K * (2 * mvpolyPolyDef_1426) := Nat.mul_le_mul_left _ (by omega)
  have h2 : K * (2 * mvpolyPolyDef_1426) + 1 ≤ 80 * (K + 1) ^ 4 * mvpolyPolyDef_1426 := by nlinarith
  have h3 : mvpolyPolyDef_1426 ≤ (K + 1) ^ 4 * mvpolyPolyDef_1426 := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : K * K ≤ mvpolyPolyDef_1426 := by nlinarith
  refine ⟨h_eq_hyp_8814, by omega, h_step_hyp_58542, h_step_hyp_17432, by omega, by linarith, by linarith, by linarith⟩

theorem core_arithmetic_le_lem_4002 (l : ℕ) : (l + 1) ^ 2 ≤ 2 ^ (2 * l) :=
  calc (l + 1) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (core_arithmetic_le_lem_244 l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm]

theorem core_arithmetic_le_lem_1292 {K l W : ℕ} (h_le_hyp_832 : K ≤ l) (h_step_hyp_48100 : 10 * K + 10 ≤ l)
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
        (h1.trans (by have := core_arithmetic_le_lem_4002 l; omega))
    _ = 2 ^ (3 * l + 1) := by ring

theorem core_arithmetic_le_lem_3696 {K l W : ℕ} (hK : 1 ≤ K) (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    2 ^ l * l ≤ W := by
  rw [hW]
  calc 2 ^ l * l = 1 * 2 ^ l * l := by ring
    _ ≤ K * 2 ^ l * (l + 10 * K + 10) := by gcongr; all_goals omega

theorem core_arithmetic_le_lem_2300 {K k L s mvpolyPolyDef_1426 l : ℕ} (h_lt_hyp_880 : k ≤ 2 ^ L) (hsK : s ≤ K) (hK : 2 ≤ K)
    (hF : 12 ≤ 2 ^ s * (s + 2).factorial)
    (hyA : mvpolyPolyDef_1426 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * mvpolyPolyDef_1426) :
    (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ mvpolyPolyDef_1426 := by
  generalize hF' : 2 ^ s * (s + 2).factorial = F at hF hl
  have h_le_hyp_6994 : F ≤ 2 ^ (K + (K + 1) * (K + 2)) := hF' ▸ core_arithmetic_le_lem_2378 hsK
  generalize hP : 2 ^ L = P at h_lt_hyp_880
  have val_fld_5668 : L + 1 ≤ P := hP ▸ core_arithmetic_le_lem_244 L
  have hsq : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_8402 : mvpolyPolyDef_1426 ≤ 42 * (K + 1) ^ 2 * P := by rw [hyA]; nlinarith
  have hlb : l ≤ 3360 * ((K + 1) ^ 6 * F) * (P * P) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * mvpolyPolyDef_1426 ≤
          80 * P * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * P) := by gcongr
      _ = 3360 * ((K + 1) ^ 6 * F) * (P * P) := by ring
  have core_arithmetic_eq_lem_23628 : K + 1 ≤ (K + 1) ^ 6 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hG : (K + 1) ^ 6 * F = G at hlb
  have val_fld_2938 : 41 * (K + 1) + 1 ≤ 41 * G := by rw [← hG]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hA : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hA1 : 1 ≤ P * P := by nlinarith
  have hsum : 3 * l + P + 10 * K + 30 ≤ 10121 * G * (P * P) := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : 10121 * (K + 1) ^ 7 * F ≤ 2 ^ (40 * (K + 1) ^ 2) := by
    have h1 : (K + 1) ^ 7 ≤ 2 ^ (7 * K) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (core_arithmetic_le_lem_244 K) 7
    calc 10121 * (K + 1) ^ 7 * F ≤ 2 ^ 14 * 2 ^ (7 * K) * 2 ^ (K + (K + 1) * (K + 2)) := by
          gcongr; norm_num
      _ = 2 ^ (14 + 7 * K + (K + (K + 1) * (K + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (40 * (K + 1) ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (K + 1) * (3 * l + P + 10 * K + 30) ≤ (K + 1) * (10121 * G * (P * P)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 10121 * (K + 1) ^ 7 * F * (P * P) := by rw [← hG]; ring
    _ ≤ 2 ^ (40 * (K + 1) ^ 2) * (P * P) := Nat.mul_le_mul_right _ deriv_coeff_nat_deg_le_lem_6
    _ = 2 ^ mvpolyPolyDef_1426 := by rw [hyA, ← hP, ← pow_add, ← pow_add]; ring_nf

theorem matrix_linear_le_lem_2140 {K k L s r mvpolyPolyDef_1426 l D W T mvpolyPolyIdealDef_200 : ℕ} (hk : 0 < k) (h_lt_hyp_880 : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : mvpolyPolyDef_1426 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * mvpolyPolyDef_1426) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) (hT : T = l + K * (10 * K + 15 + mvpolyPolyDef_1426) + 1)
    (h_step_hyp_56252 : mvpolyPolyIdealDef_200 = K * (K * (10 * K + 15 + mvpolyPolyDef_1426) + mvpolyPolyDef_1426 + 5) + 3) :
    1 ≤ K ∧ mvpolyPolyDef_1426 + 4 ≤ l ∧ D + 1 ≤ T ∧ T ≤ W ∧ (K + 1) ^ K ≤ W ∧ r * T + 3 ≤ r * (l - mvpolyPolyDef_1426 - 4) + mvpolyPolyIdealDef_200 ∧
      20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (mvpolyPolyIdealDef_200 + 12 * (K + 1))) ≤ T ∧
      2 * (s + r) ^ 2 * (D + 1) < 2 ^ l ∧ (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ mvpolyPolyDef_1426 := by
  obtain ⟨h_eq_hyp_8814, hK2, h_step_hyp_58542, h_step_hyp_17432, h_step_hyp_10820, h_norm_le_hyp_32, h_subset_hyp_216, h_log_le_hyp_884⟩ := core_arithmetic_le_lem_5508 (L := L) hk hs hr hK hyA hl
  have h_le_hyp_832 : K ≤ l := by nlinarith only [h_subset_hyp_216, hK2]
  have hp2 : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ l by omega)
  have hWl := core_arithmetic_le_lem_3696 (by omega) hW
  refine ⟨by omega, h_norm_le_hyp_32, ?_, ?_, ?_, ?_, ?_, ?_,
    core_arithmetic_le_lem_2300 h_lt_hyp_880 (by omega) hK2 h_eq_hyp_8814 hyA hl⟩
  · rw [hD, hT]; nlinarith only [hK2, Nat.zero_le (K * mvpolyPolyDef_1426), Nat.zero_le (K * K)]
  · calc T ≤ 2 * l := by rw [hT]; linarith only [h_step_hyp_10820]
      _ ≤ 2 ^ l * l := Nat.mul_le_mul_right _ hp2
      _ ≤ W := hWl
  · calc (K + 1) ^ K ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (core_arithmetic_le_lem_244 K) K
      _ = 2 ^ (K * K) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos h_subset_hyp_216
      _ ≤ 2 ^ l * l := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ W := hWl
  · obtain ⟨l', hl'⟩ : ∃ l', l = l' + (mvpolyPolyDef_1426 + 4) := ⟨l - (mvpolyPolyDef_1426 + 4), by omega⟩
    have hθ : l - mvpolyPolyDef_1426 - 4 = l' := by omega
    have h_norm_le_hyp_162 : r ≤ K := by omega
    have := Nat.mul_le_mul_right (K * (10 * K + 15 + mvpolyPolyDef_1426) + mvpolyPolyDef_1426 + 5) h_norm_le_hyp_162
    rw [hT, hθ, h_step_hyp_56252, hl']
    nlinarith only [this]
  · have h1 : mvpolyPolyIdealDef_200 + 12 * (K + 1) ≤ 4 * (K + 1) ^ 2 * mvpolyPolyDef_1426 := by rw [h_step_hyp_56252]; nlinarith
    calc 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (mvpolyPolyIdealDef_200   + 12 * (K + 1)))
        ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial *           (4 * (K + 1) ^ 2 * mvpolyPolyDef_1426)) := by gcongr
      _ = l := by rw [hl]; ring
      _ ≤ T := by omega
  · calc 2 * (s + r) ^ 2 * (D + 1) ≤ 2 * l ^ 2 * (2 * l) := by
          have h_step_hyp_48100 : 10 * K + 15 ≤ l := by
            nlinarith only [h_step_hyp_10820, hK2, Nat.zero_le (K * K), Nat.zero_le (K * mvpolyPolyDef_1426)]
          gcongr
          · omega
          · omega
      _ = 4 * l ^ 3 := by ring
      _ < 2 ^ l := abs_le_lem_884 h_log_le_hyp_884

theorem TowerConstants.log_le_lem_14 {z z' a b : ℕ} (ha : TowerConstants z a) (hb : TowerConstants z' b) (hz : z' ≤ z) :
    TowerConstants (z + 1) (a + b) :=
  ha.add (hb.mono hz)

theorem core_arithmetic_le_lem_2028 {X a z : ℕ} (h : X + 1 ≤ 2 ^ a) (ha : a ≤ z) : X + 1 ≤ 2 ^ z :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem core_arithmetic_le_lem_6134 {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (matrix_linear_eq_lem_2406 : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    a + b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  nlinarith

theorem core_arithmetic_le_lem_944 {K l D W Y : ℕ} (hK : 1 ≤ K) (val_fld_802 : D + 5 ≤ 2 ^ l)
    (val_fld_2744 : W + 2 ≤ 2 ^ (3 * l + 1))
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1)) :
    Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := by
  have hK1 : K + 1 ≤ 2 ^ K := core_arithmetic_le_lem_244 K
  have hK2 : K + 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have val_fld_2826 : (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : (K + 1) * (D + 2) ≤ 2 ^ (K + l) := by
      rw [pow_add]; exact Nat.mul_le_mul hK1 (by omega)
    calc (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤
          2 ^ (l + 1) * (2 ^ 4 * (2 ^ (K + l)) ^ 3) := by
          gcongr; norm_num
      _ = 2 ^ (4 * l + 3 * K + 5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have val_fld_1674 : ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) ≤
      2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : (W + 2) ^ (4 * K) + 1 ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) := by
      have : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
        calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left val_fld_2744 _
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
  have val_fld_2138 : K * (K + 1) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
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

theorem core_arithmetic_le_lem_634 {K k L s mvpolyPolyDef_1426 l : ℕ} (hk : 0 < k) (hyA : mvpolyPolyDef_1426 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * mvpolyPolyDef_1426) :
    163 * l + L + 826 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ wittSubspaceDef_362 K k L s := by
  unfold wittSubspaceDef_362
  have hF : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize 2 ^ s * (s + 2).factorial = F at hl hF ⊢
  have core_arithmetic_eq_lem_23628 : 1 ≤ (K + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hQ : L + 1 ≤ k * (K + 1) ^ 6 * F * (L + 1) :=
    calc L + 1 = 1 * 1 * 1 * (L + 1) := by ring
      _ ≤ k * (K + 1) ^ 6 * F * (L + 1) := by gcongr; omega
  have h_le_hyp_8402 : mvpolyPolyDef_1426 ≤ 42 * (K + 1) ^ 2 * (L + 1) := by
    rw [hyA]; nlinarith only [h2, Nat.mul_le_mul_right L h2]
  have h_le_hyp_7830 : l ≤ 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * mvpolyPolyDef_1426 ≤
          80 * k * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * (L + 1)) := by gcongr
      _ = 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by ring
  have hR : 10 ^ 25 * k * (K + 1) ^ 7 * F * (L + 1) =
      10 ^ 25 * ((K + 1) * (k * (K + 1) ^ 6 * F * (L + 1))) := by
    ring
  rw [hR]
  generalize k * (K + 1) ^ 6 * F * (L + 1) = Q at hQ h_le_hyp_7830 ⊢
  have h_le_hyp_832 : K * l ≤ 3360 * ((K + 1) * Q) :=
    calc K * l ≤ (K + 1) * (3360 * Q) := Nat.mul_le_mul (by omega) h_le_hyp_7830
      _ = 3360 * ((K + 1) * Q) := by ring
  have hQR : Q ≤ (K + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
  have h_le_hyp_3118 : K + 1 ≤ (K + 1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (K + 1) * Q = R at h_le_hyp_832 hQR h_le_hyp_3118 ⊢
  nlinarith only [h_le_hyp_832, hQR, h_le_hyp_3118, hQ, h_le_hyp_7830]

theorem TowerConstants.tensor_liouville_le_lem_8 {z z' a b : ℕ} (ha : TowerConstants z a) (hb : TowerConstants z' b) (hz : z' ≤ z) :
    TowerConstants (z + 1) (a * b) :=
  ha.mul (hb.mono hz)

theorem core_arithmetic_le_lem_6082 (l : ℕ) : 32 * (l + 1) ^ 2 ≤ 2 ^ (2 * l + 5) := by
  rw [pow_add]; have := core_arithmetic_le_lem_4002 l; norm_num; omega

theorem tower {K k L s r mvpolyPolyDef_1426 l D W MatrixLinearNs556 G2 mvpolyPolyDef_502 polynomialRingsDef_228 Y diffOnDiffProdDef : ℕ} (hk : 0 < k) (h_lt_hyp_880 : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : mvpolyPolyDef_1426 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * mvpolyPolyDef_1426) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10))
    (h_measurable_hyp_90 : MatrixLinearNs556 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2))
    (val_fld_4718 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2))
    (h_le_hyp_11190 : mvpolyPolyDef_502 = s + r + D + W + (l + K * (10 * K + 15 + mvpolyPolyDef_1426) + 1) + MatrixLinearNs556 + G2 +
        (W + 2) ^ (4 * K) + 2 ^ 2 ^ L)
    (h_poly_hyp_80 : polynomialRingsDef_228 = (mvpolyPolyDef_502 + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (constantH : diffOnDiffProdDef = (polynomialRingsDef_228 + 2) ^ 100 + Y) :
    (diffOnDiffProdDef + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ 2 ^ 2 ^ wittSubspaceDef_362 K k L s ∧ (Y + 2) ^ 10 ^ 20 ≤
             2 ^ wittSubspaceDef_362 K k L s := by
  obtain ⟨-, hK2, -, -, h_step_hyp_10820, -, h_subset_hyp_216, h_log_le_hyp_884⟩ := core_arithmetic_le_lem_5508 (L := L) hk hs hr hK hyA hl
  have h_le_hyp_832 : K ≤ l := by nlinarith only [h_subset_hyp_216, hK2]
  have h_step_hyp_48100 : 10 * K + 15 ≤ l := by nlinarith
                                                  only [h_step_hyp_10820, hK2, Nat.zero_le (K * K), Nat.zero_le (K * mvpolyPolyDef_1426)]
  have val_fld_2744 := core_arithmetic_le_lem_1292 h_le_hyp_832 (by omega) hW
  have hWl := core_arithmetic_le_lem_3696 (by omega) hW
  have h_ne_zero_hyp_236 : 2 * l ≤ 2 ^ l := by
    have := abs_le_lem_884 h_log_le_hyp_884
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2 : 2 ≤ 2 ^ l := by omega
  have val_fld_802 : D + 5 ≤ 2 ^ l := by omega
  have h_le_hyp_15380 : 2 * l ≤ W := by
    have : 2 * l ≤ 2 ^ l * l := Nat.mul_le_mul_right l hp2
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = 163 * l + L + 800 := ⟨_, rfl⟩
  have matrix_linear_eq_lem_13028 : ∀ a, a ≤ z → a + 1 ≤ 2 ^ z :=
      fun a ha => (Nat.succ_le_succ ha).trans (core_arithmetic_le_lem_244 z)
  have convexMeasureDef_648 : TowerConstants z W := TowerConstants.core_arithmetic_le_lem_5826 (X := 3 * l + 1) (by omega) (by omega) (matrix_linear_eq_lem_13028 _ (by omega))
  have core_arithmetic_eq_lem_19298 : ∀ a, a ≤ W → TowerConstants z a := fun a ha => convexMeasureDef_648.core_arithmetic_le_lem_78 ha
  have t2 : TowerConstants z 2 := TowerConstants.core_arithmetic_le_lem_5826 (X := 1) (by norm_num) le_rfl (matrix_linear_eq_lem_13028 1 (by omega))
  have h_step_hyp_52520 : TowerConstants z MatrixLinearNs556 := by
    have hb : 2 ^ l + 2 + (D + 1) + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
    have he : (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ (162 * (l + 1)) := by
      have : 2 ^ l + 2 + 11 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      calc (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ (2 ^ (l + 1)) ^ (2 * 9 ^ 2) :=
            Nat.pow_le_pow_left this _
        _ = 2 ^ (162 * (l + 1)) := by rw [← pow_mul]; ring_nf
    have h_le_hyp_4750 : MatrixLinearNs556 ≤ 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) :=
      calc MatrixLinearNs556 ≤ (2 ^ (l + 1)) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
            h_measurable_hyp_90.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (l + 1)) ^ 2 ^ (162 * (l + 1)) := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) := (pow_mul _ _ _).symm
    have h_le_hyp_11368 : 1 ≤ 2 ^ (162 * (l + 1)) := Nat.one_le_two_pow
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : l + 2 ≤ 2 ^ (l + 1) := core_arithmetic_le_lem_244 (l + 1)
    refine TowerConstants.core_arithmetic_le_lem_5826 h_le_hyp_4750 (Nat.mul_pos (by omega) h_le_hyp_11368)
        (core_arithmetic_le_lem_2028 (a := 163 * (l + 1)) ?_ (by omega))
    have e : 2 ^ (163 * (l + 1)) = 2 ^ (l + 1) * 2 ^ (162 * (l + 1)) := by rw [← pow_add]; ring_nf
    rw [e]
    generalize 2 ^ (162 * (l + 1)) = V at h_le_hyp_11368 ⊢
    calc (l + 1) * V + 1 ≤ (l + 2) * V := by nlinarith only [h_le_hyp_11368]
      _ ≤ 2 ^ (l + 1) * V := Nat.mul_le_mul_right _ polynomial_rings_mem_of_mvpoly_poly_lem_170
  have h_step_hyp_11328 : TowerConstants z G2 := by
    have h_ne_zero_hyp_1294 : 2 ≤ 2 ^ 2 ^ L := by simpa using Nat.pow_le_pow_right two_pos
                                                    (Nat.one_le_two_pow (n := L))
    have hb : 0 + (W + 2 ^ 2 ^ L) + 2 ≤ 2 ^ (3 * l + 1 + 2 ^ L) := by
      have := core_arithmetic_le_lem_6134 (a := W + 2) (b := 2 ^ 2 ^ L) val_fld_2744 le_rfl (by omega) h_ne_zero_hyp_1294
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = 648 := ⟨_, rfl⟩
    have he : (0 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ c :=
      calc (0 + 11) ^ (2 * 9 ^ 2) ≤ 16 ^ (2 * 9 ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ c := by
          rw [hc, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; exact congrArg (fun e => 2 ^ e)
              (by norm_num)
    have h_le_hyp_1966 : G2 ≤ 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) :=
      calc G2 ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
            val_fld_4718.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ 2 ^ c := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) := (pow_mul _ _ _).symm
    refine TowerConstants.core_arithmetic_le_lem_5826 h_le_hyp_1966 (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      (core_arithmetic_le_lem_2028 (a := 3 * l + L + 3 + c) ?_ (by omega))
    have h1 : 3 * l + 2 ≤ 2 ^ (3 * l + L + 2) :=
      (core_arithmetic_le_lem_244 (3 * l + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : 2 ^ L ≤ 2 ^ (3 * l + L + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 3 * l + 2 + 2 ^ L ≤ 2 ^ (3 * l + L + 3) := by rw [pow_succ]; omega
    have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [pow_add]
    generalize (2 : ℕ) ^ c = V at h4 ⊢
    calc (3 * l + 1 + 2 ^ L) * V + 1 ≤ (3 * l + 2 + 2 ^ L) * V := by nlinarith only [h4]
      _ ≤ 2 ^ (3 * l + L + 3) * V := Nat.mul_le_mul_right _ h3
  have h_step_hyp_19432 : TowerConstants z ((W + 2) ^ (4 * K)) := by
    have hb : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
      calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left val_fld_2744 _
        _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
    refine TowerConstants.core_arithmetic_le_lem_5826 hb (Nat.mul_pos (by omega) (by omega))
        (core_arithmetic_le_lem_2028 (a := 2 * l + 5) ?_ (by omega))
    have h1 : (3 * l + 1) * (4 * K) ≤ (3 * l + 1) * (4 * l) := Nat.mul_le_mul_left _ (by omega)
    have h2 := core_arithmetic_le_lem_6082 l
    nlinarith only [h1, h2]
  have h_step_hyp_22782 : TowerConstants z (2 ^ 2 ^ L) :=
    TowerConstants.core_arithmetic_le_lem_5826 le_rfl Nat.one_le_two_pow (core_arithmetic_le_lem_2028 (a := L + 1)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega) (by omega))
  have tX : TowerConstants (z + 8) mvpolyPolyDef_502 := by
    rw [h_le_hyp_11190]
    have := (((((((core_arithmetic_eq_lem_19298 s (by omega)).log_le_lem_14 (core_arithmetic_eq_lem_19298 r (by omega)) le_rfl).log_le_lem_14 (core_arithmetic_eq_lem_19298 D (by omega))
        (by omega)).log_le_lem_14
      convexMeasureDef_648 (by omega)).log_le_lem_14 (core_arithmetic_eq_lem_19298 (l + K * (10 * K + 15 + mvpolyPolyDef_1426) + 1) (by omega)) (by omega)).log_le_lem_14 h_step_hyp_52520
               (by omega)).log_le_lem_14 h_step_hyp_11328 (by omega)).log_le_lem_14 h_step_hyp_19432
      (by omega)
    exact (this.log_le_lem_14 h_step_hyp_22782 (by omega)).mono (by omega)
  have h_step_hyp_46942 : TowerConstants (z + 9) (mvpolyPolyDef_502 + 2) := tX.log_le_lem_14 t2 (by omega)
  have h_step_hyp_44830 : TowerConstants (z + 9 + 5) ((mvpolyPolyDef_502 + 2) ^ 20) := h_step_hyp_46942.pow (by norm_num)
  have t10 : TowerConstants z 10 := TowerConstants.core_arithmetic_le_lem_5826 (X := 4) (by norm_num) (by norm_num) (matrix_linear_eq_lem_13028 4 (by omega))
  have h_step_hyp_26832 : TowerConstants z (2 ^ 2 ^ L + 1) := by
    refine TowerConstants.core_arithmetic_le_lem_5826 (X := 2 ^ L + 1) ?_ (by omega)
        (core_arithmetic_le_lem_2028 (a := L + 2) ?_ (by omega))
    · rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ L); omega
    · rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
  have IsMatrixLinearExistsPred212 : TowerConstants z (2 ^ l) := TowerConstants.core_arithmetic_le_lem_5826 le_rfl (by omega) (matrix_linear_eq_lem_13028 l (by omega))
  have matrix_linear_le_lem_412 : TowerConstants (z + 3) (10 * (K + 1) * (2 ^ 2 ^ L + 1) * W) :=
    ((t10.mul (core_arithmetic_eq_lem_19298 _ (by omega))).tensor_liouville_le_lem_8 h_step_hyp_26832 (by omega)).tensor_liouville_le_lem_8 convexMeasureDef_648 (by omega)
  have core_arithmetic_mem_lem_348 : TowerConstants (z + 17) polynomialRingsDef_228 := by
    rw [h_poly_hyp_80]
    exact (((h_step_hyp_44830.log_le_lem_14 matrix_linear_le_lem_412 (by omega)).log_le_lem_14 IsMatrixLinearExistsPred212 (by omega)).log_le_lem_14 IsMatrixLinearExistsPred212 (by omega)).mono (by omega)
  have h_step_hyp_49460 : TowerConstants (z + 18 + 7) ((polynomialRingsDef_228 + 2) ^ 100) := (core_arithmetic_mem_lem_348.log_le_lem_14 t2 (by omega)).pow (by norm_num)
  have h_le_hyp_1480 : Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := core_arithmetic_le_lem_944 (by omega) val_fld_802 val_fld_2744 hY
  have artinGaloisDef_682 : TowerConstants z Y := by
    refine TowerConstants.core_arithmetic_le_lem_5826 (X := 12 * K * l + 7 * K + 9) (by omega) (by omega)
      (core_arithmetic_le_lem_2028 (a := 2 * l + 5) ?_ (by omega))
    have h1 : 12 * K * l ≤ 12 * l * l := by nlinarith only [h_le_hyp_832]
    have h2 := core_arithmetic_le_lem_6082 l
    nlinarith only [h1, h2, h_le_hyp_832]
  have artinGaloisDef_74 : TowerConstants (z + 26) diffOnDiffProdDef := by
    rw [constantH]; exact (h_step_hyp_49460.log_le_lem_14 artinGaloisDef_682 (by omega)).mono (by omega)
  have hA : (Y + 2) ^ 10 ^ 20 ≤ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h_le_hyp_1480 _
  have hM := core_arithmetic_le_lem_634 hk hyA hl
  have h_step_hyp_58938 : z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ wittSubspaceDef_362 K k L s := by rw [hz]; linarith
  refine ⟨?_, hA.trans (Nat.pow_le_pow_right two_pos (by linarith))⟩
  calc (diffOnDiffProdDef + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ (2 ^ 2 ^ (z + 26)) ^ (Y + 2) ^ 10 ^ 20 :=
        Nat.pow_le_pow_left artinGaloisDef_74 _
    _ ≤ (2 ^ 2 ^ (z + 26)) ^ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) :=
      Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ 2 ^ (z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ wittSubspaceDef_362 K k L s := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h_step_hyp_58938)

end Arithmetic2.FixedDegree.WittSubspaceSpanNs.CoreArithmeticNs2644
