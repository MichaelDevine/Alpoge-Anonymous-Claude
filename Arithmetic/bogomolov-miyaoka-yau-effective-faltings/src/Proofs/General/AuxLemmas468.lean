import Proofs.Finset.LogFinsetCard3
import Proofs.General.AuxLemmas608

namespace aux_sym_5167.AuxNs258
open E aux_sym_349 E.AuxNs6786 aux_sym_9444
open AuxStruct14 (aux_lem_6451)

theorem aux_lem_22129 {y c y' a : ℕ} (h : AuxNs1162 0 y c a) (le : y + c ≤ y') : AuxNs1162 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem aux_lem_26680 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : AuxNs1162 0 y 0 a :=
  aux_lem_13695 (h.trans (Nat.pow_le_pow_right two_pos le))

theorem aux_lem_29463 {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : AuxNs1162 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : AuxNs1162 0 y 0 K) : AuxNs1162 0 (y + 3 * i + 100) 0 (aux_sym_5792.aux_decl_712 (a ^ 2) a K) := by
  have n := @aux_lem_2205 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : AuxNs1162 0 y 0 (a ^ 2) := aux_lem_26680 ha hi
  have A : AuxNs1162 0 y 0 a := b.aux_sym_224 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := aux_lem_6451
    (((aux_lem_6451 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (aux_lem_6451 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, AuxNs1162 0 y c z → c ≤ 30 → AuxNs1162 0 (y + 2 * i + 30) 0 z := fun h hc => aux_lem_22129 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (aux_lem_22129 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := aux_lem_6451 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact aux_lem_22129 ((((aux_lem_22129 X (show _ ≤ y + 3 * i + 60 by omega)).mul (aux_lem_22129 Z (by omega))).add
    (aux_lem_22129 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

theorem aux_le_lem_6689 {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * AuxNs6906.auxDef_13677 a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : AuxNs6906.auxDef_12698 a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) :=
      (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold AuxNs6906.auxDef_12698 aux_sym_5687
    omega
  have hh : AuxNs6906.auxDef_12698 a * AuxNs6906.auxDef_1777 a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold AuxNs6906.auxDef_1777; omega)).trans_eq (by ring)
  rw [AuxNs6906.auxDef_13677, show P ^ 3 = P * P * P by ring]
  omega

theorem aux_lem_26115 {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : AuxNs1162 0 y 0 k) : AuxNs1162 0 (y + 10 * j + 200) 0 (auxDef_10039 a k) := by
  have n := @aux_lem_2205 0 y hy
  have aux_sym_2090 : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : AuxNs1162 0 u 0 (2 * a ^ 2) :=
    le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := aux_lem_29463 (y := y + 6) (by omega) aux_sym_2090 (by omega) (aux_lem_22129 (aux_lem_6451 h2 aux_sym_2090) (by omega))
    K.aux_sym_4025
  have m := ((aux_lem_22129 (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((aux_lem_22129 (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact aux_lem_22129 (aux_lem_6451 Q (aux_le_lem_6689 ha)) (by omega)

theorem aux_lem_3605 {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : AuxNs1162 0 (2 * x + 100) 0 k) :
    AuxNs1162 0 (50 * x + 500) 0 (auxDef_10945 a k) := by
  have n := @aux_lem_2205 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : AuxNs1162 0 (10 * x + 140) 0 (auxDef_11267 (6 * a ^ 2) (1000 * k ^ 8)) :=
    aux_lem_22129 (aux_lem_6451
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := aux_lem_22129 (aux_lem_26115 (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @aux_lem_2205 0 (50 * x + 450) (by omega) 1
  have A := aux_lem_22129 (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact aux_lem_22129 (((A.mul (((M.add one).mul (aux_lem_22129 T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)

theorem aux_lem_715 {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : AuxNs306.auxDef_1065 l + 1 ≤ 2 ^ x) :
    AuxNs1162 0 (2 * x + 100) 0 (aux_sym_10515 (aux_sym_5822 d r AuxNs306.aux_decl_149 l (AuxNs306.auxDef_1065 l) (auxDef_9187 l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → AuxNs1162 0 x 0 a := fun h => aux_lem_13695 (h.trans Nat.lt_two_pow_self.le)
  have n := @aux_lem_2205 0 x hx
  have M : AuxNs1162 0 x 0 (AuxNs306.auxDef_1065 l + 1) := aux_lem_13695 hm
  have aux_sym_1112 : 2 * AuxNs306.auxDef_1065 l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (AuxNs306.aux_sym_10311 + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, AuxNs1162 0 x c z → c ≤ 20 → AuxNs1162 0 (x + (x + 1)) 0 z := fun h hc => aux_lem_22129 h (by omega)
  have fac : AuxNs1162 0 (x + (x + 1)) 1 (2 * AuxNs306.auxDef_1065 l).factorial :=
    (aux_lem_6451 (aux_lem_13695 aux_sym_1112) aux_sym_1112).aux_sym_224 (Nat.factorial_le_pow _)
  have κ : AuxNs1162 0 (x + (x + 1)) 20 (auxDef_9187 l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (aux_lem_6451 (N.add (n 1)) aux_sym_1112)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : AuxNs1162 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) :=
    aux_lem_6451 ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : AuxNs1162 0 (x + (x + 1)) 40 (aux_sym_5822 d r AuxNs306.aux_decl_149 l (AuxNs306.auxDef_1065 l) (auxDef_9187 l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n AuxNs306.aux_decl_149 (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact aux_lem_22129 (aux_lem_13562 (by omega) K.aux_sym_4025) (by omega)

theorem aux_sym_8732 : AuxNs258.AuxNs6786 := by
  intro d t
  have hs := (AuxStruct14.aux_lem_1034 d t).2.1
  have el : aux_sym_9989 AuxNs306.aux_decl_149 d t = 8800 * (2 ^ d * (t + 2)) := by rw [aux_sym_9989, AuxNs306.aux_eq_lem_6356]; ring
  have aux_sym_5656 : aux_sym_9056 d t = 88 * (2 ^ d * (t + 2)) := by rw [aux_sym_9056]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = aux_sym_9989 AuxNs306.aux_decl_149 d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : AuxNs1162 0 (2 * x + 100) 0 (size d t) :=
    aux_lem_715 (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := aux_lem_3605 (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → AuxNs1162 0 (50 * x + 500) 0 a := fun h =>
    aux_lem_26680 (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := aux_sym_9056 d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @aux_lem_2205 0 (50 * x + 500) (by omega)
  have C : AuxNs1162 0 (50 * x + 500) 20 (aux_sym_9056 d t * F.auxDef_4394 d (aux_sym_9056 d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : auxDef_4400 auxDef_10945 d t + 1 ≤ aux_sym_4157.aux_sym_8097 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (aux_lem_22129 Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have aux_sym_6595 : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (aux_lem_28060 2 (by rw [aux_sym_6595]; omega)))

end aux_sym_5167.AuxNs258
