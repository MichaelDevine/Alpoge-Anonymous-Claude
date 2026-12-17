module
public import Proofs.Weierstrass.WeierstrassDetPrime

@[expose] public section

namespace AuxNs3019

private theorem aux_le_lem_617 {a b x z H M : ℝ} (c : ℝ) (i j k l : ℕ) (hij : i + j ≤ 5)
    (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H) (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |c * a ^ i * b ^ j * x ^ k * z ^ l| ≤ |c| * (H ^ 5 * M ^ (k + l)) := by
  have hab : |a| ^ i * |b| ^ j ≤ H ^ 5 :=
    calc |a| ^ i * |b| ^ j ≤ H ^ i * H ^ j := by gcongr
      _ = H ^ (i + j) := (pow_add H i j).symm
      _ ≤ H ^ 5 := pow_le_pow_right₀ hH hij
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have hxz : |x| ^ k * |z| ^ l ≤ M ^ (k + l) := by
    rw [pow_add]
    gcongr
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
  calc |c| * |a| ^ i * |b| ^ j * |x| ^ k * |z| ^ l =
        |c| * ((|a| ^ i * |b| ^ j) * (|x| ^ k * |z| ^ l)) := by ring
    _ ≤ |c| * (H ^ 5 * M ^ (k + l)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hab hxz (by positivity) (by positivity)) (abs_nonneg c)

private theorem aux_le_lem_8648 {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤
      12 * (H ^ 5 * M ^ 4) := by
  rw [show x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4 =
      1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2 +
      (-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3 +
      1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4 by ring]
  have h0 : |1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0| ≤ 1 * (H ^ 5 * M ^ 4) :=
    (aux_le_lem_617 (1) 0 0 4 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |(-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2| ≤ 2 * (H ^ 5 * M ^ 4) :=
    (aux_le_lem_617 (-2) 1 0 2 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3| ≤ 8 * (H ^ 5 * M ^ 4) :=
    (aux_le_lem_617 (-8) 0 1 1 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4| ≤ 1 * (H ^ 5 * M ^ 4) :=
    (aux_le_lem_617 (1) 2 0 0 4 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0)
    ((-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2)
  have s2 := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2)
    ((-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3)
  have aux_sym_7098 := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2 +
      (-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3)
    (1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4)
  linarith

private theorem aux_le_lem_772 {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤
      12 * (H ^ 5 * M ^ 4) := by
  rw [show 4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3) =
      4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1 +
      4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3 +
      4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4 by ring]
  have h0 : |4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (aux_le_lem_617 (4) 0 0 3 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (aux_le_lem_617 (4) 1 0 1 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (aux_le_lem_617 (4) 0 1 0 4 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1)
    (4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3)
  have s2 := abs_add_le
    (4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1 +
      4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3)
    (4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4)
  linarith

private theorem aux_le_lem_4583 {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |12 * x ^ 2 * z + 16 * a * z ^ 3| ≤
      28 * (H ^ 5 * M ^ 3) := by
  rw [show 12 * x ^ 2 * z + 16 * a * z ^ 3 =
      12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1 +
      16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3 by ring]
  have h0 : |12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (12) 0 0 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3| ≤ 16 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (16) 1 0 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1)
    (16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3)
  linarith

private theorem aux_le_lem_3228 {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3| ≤
      35 * (H ^ 5 * M ^ 3) := by
  rw [show 3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3 =
      3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0 +
      (-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2 +
      (-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3 by ring]
  have h0 : |3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0| ≤ 3 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (3) 0 0 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |(-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2| ≤ 5 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (-5) 1 0 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3| ≤ 27 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (-27) 0 1 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0)
    ((-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2)
  have s2 := abs_add_le
    (3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0 +
      (-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2)
    ((-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3)
  linarith

private theorem aux_le_lem_7093 {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
      4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3| ≤
      336 * (H ^ 5 * M ^ 3) := by
  rw [show 4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
      4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3 =
      16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2 +
      12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3 +
      96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3 by ring]
  have h0 : |16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0| ≤ 16 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (16) 3 0 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0| ≤ 108 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (108) 0 2 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1| ≤ 4 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (-4) 2 1 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (12) 4 0 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h4 : |88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2| ≤ 88 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (88) 1 2 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h5 : |12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (12) 3 1 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have aux_sym_10106 : |96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3| ≤ 96 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (96) 0 3 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0)
    (108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0)
  have s2 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0)
    ((-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1)
  have aux_sym_7098 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1)
    (12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2)
  have aux_sym_9858 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2)
    (88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2)
  have aux_sym_4813 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2)
    (12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3)
  have aux_sym_2697 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2 +
      12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3)
    (96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3)
  linarith

private theorem aux_le_lem_4839 {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
      2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3| ≤
      283 * (H ^ 5 * M ^ 3) := by
  rw [show a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
      2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3 =
      1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2 +
      (-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3 +
      (-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3 by ring]
  have h0 : |1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0| ≤ 1 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (1) 2 1 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1| ≤ 5 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (5) 4 0 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1| ≤ 32 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (32) 1 2 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2| ≤ 26 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (26) 3 1 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h4 : |192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2| ≤ 192 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (192) 0 3 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h5 : |(-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3| ≤ 3 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (-3) 5 0 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have aux_sym_10106 : |(-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3| ≤ 24 * (H ^ 5 * M ^ 3) :=
    (aux_le_lem_617 (-24) 2 2 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0)
    (5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1)
  have s2 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1)
    (32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1)
  have aux_sym_7098 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1)
    (26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2)
  have aux_sym_9858 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2)
    (192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2)
  have aux_sym_4813 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2)
    ((-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3)
  have aux_sym_2697 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2 +
      (-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3)
    ((-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3)
  linarith

private theorem aux_le_lem_10211 {a b x z H M N : ℝ} (hd : 1 ≤ |4 * a ^ 3 + 27 * b ^ 2|)
    (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) (hM : 0 < M) (hmax : M ≤ max |x| |z|)
    (hU : |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤ N)
    (hV : |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤ N) :
    M ^ 4 ≤ 619 * (H ^ 5 * N) := by
  have hN : 0 ≤ N := (abs_nonneg _).trans hU
  have h0 : 0 ≤ H ^ 5 * M ^ 3 :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hH) 5) (pow_pos hM 3).le
  have key : ∀ w f g : ℝ, |f| ≤ 619 * (H ^ 5 * M ^ 3) → |g| ≤ 619 * (H ^ 5 * M ^ 3) →
      (4 * (4 * a ^ 3 + 27 * b ^ 2) * w ^ 7 =
        f * (x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4) +
          g * (4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3))) →
      4 * |w| ^ 7 ≤ 1238 * (H ^ 5 * M ^ 3) * N := by
    intro w f g hf hg hw
    have h1 : 4 * |w| ^ 7 ≤ |4 * (4 * a ^ 3 + 27 * b ^ 2) * w ^ 7| := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := pow_nonneg (abs_nonneg w) 7
      nlinarith
    rw [hw] at h1
    have h2 := abs_add_le (f * (x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4))
      (g * (4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)))
    rw [abs_mul, abs_mul] at h2
    have h3 : |f| * |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤
        619 * (H ^ 5 * M ^ 3) * N :=
      mul_le_mul hf hU (abs_nonneg _) (by positivity)
    have h4 : |g| * |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤ 619 * (H ^ 5 * M ^ 3) * N :=
      mul_le_mul hg hV (abs_nonneg _) (by positivity)
    linarith
  have h_step_43238 := key z (12 * x ^ 2 * z + 16 * a * z ^ 3)
    (-(3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3))
    ((aux_le_lem_4583 hH ha hb hx hz).trans (by linarith))
    ((abs_neg _).trans_le ((aux_le_lem_3228 hH ha hb hx hz).trans (by linarith)))
    (by ring)
  have h_step_55260 := key x
    (4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
        4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3)
    (a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
        2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3)
    ((aux_le_lem_7093 hH ha hb hx hz).trans (by linarith))
    ((aux_le_lem_4839 hH ha hb hx hz).trans (by linarith))
    (by ring)
  have h_step_8633 : M ^ 7 ≤ |x| ^ 7 + |z| ^ 7 := by
    rcases le_total |x| |z| with h | h
    · rw [max_eq_right h] at hmax
      have := pow_le_pow_left₀ hM.le hmax 7
      have := pow_nonneg (abs_nonneg x) 7
      linarith
    · rw [max_eq_left h] at hmax
      have := pow_le_pow_left₀ hM.le hmax 7
      have := pow_nonneg (abs_nonneg z) 7
      linarith
  have h7 : M ^ 3 * (4 * M ^ 4) ≤ M ^ 3 * (2476 * (H ^ 5 * N)) := by
    have : 4 * M ^ 7 ≤ 2476 * (H ^ 5 * M ^ 3) * N := by linarith
    calc M ^ 3 * (4 * M ^ 4) = 4 * M ^ 7 := by ring
      _ ≤ 2476 * (H ^ 5 * M ^ 3) * N := this
      _ = M ^ 3 * (2476 * (H ^ 5 * N)) := by ring
  have := le_of_mul_le_mul_left h7 (pow_pos hM 3)
  linarith

private theorem aux_eq_lem_12429 (A B : ℤ) (v : Fin 2 → ℝ) :
    aux_sym_689 A B v 0 = v 0 ^ 4 - 2 * (A : ℝ) * v 0 ^ 2 * v 1 ^ 2 - 8 * (B : ℝ) * v 0 * v 1 ^ 3 +
      (A : ℝ) ^ 2 * v 1 ^ 4 := rfl

private theorem aux_eq_lem_9943 (A B : ℤ) (v : Fin 2 → ℝ) :
    aux_sym_689 A B v 1 = 4 * v 1 * (v 0 ^ 3 + (A : ℝ) * v 0 * v 1 ^ 2 + (B : ℝ) * v 1 ^ 3) := rfl

private theorem norm_le_lem_186 {A B : ℤ} {H : ℝ} (hH : 1 ≤ H) (ha : |(A : ℝ)| ≤ H)
    (hb : |(B : ℝ)| ≤ H) (v : Fin 2 → ℝ) : ‖aux_sym_689 A B v‖ ≤ 12 * (H ^ 5 * ‖v‖ ^ 4) := by
  have hx : |v 0| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 0)
  have hz : |v 1| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 1)
  have h0 : 0 ≤ H := zero_le_one.trans hH
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [Real.norm_eq_abs, aux_eq_lem_12429]
    exact aux_le_lem_8648 hH ha hb hx hz
  · rw [Real.norm_eq_abs, aux_eq_lem_9943]
    exact aux_le_lem_772 hH ha hb hx hz

private theorem norm_le_lem_296 {A B : ℤ} {H : ℝ} (hD : aux_sym_2112 A B ≠ 0) (hH : 1 ≤ H)
    (ha : |(A : ℝ)| ≤ H) (hb : |(B : ℝ)| ≤ H) {v : Fin 2 → ℝ} (aux_sym_6589 : v ≠ 0) :
    ‖v‖ ^ 4 ≤ 619 * (H ^ 5 * ‖aux_sym_689 A B v‖) := by
  have hx : |v 0| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 0)
  have hz : |v 1| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 1)
  have hmax : ‖v‖ ≤ max |v 0| |v 1| :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2
      ⟨by rw [Real.norm_eq_abs]; exact le_max_left _ _,
        by rw [Real.norm_eq_abs]; exact le_max_right _ _⟩)
  have hd : 1 ≤ |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| := by
    have h1 : (1 : ℤ) ≤ |aux_sym_2112 A B| := Int.one_le_abs hD
    have h2 : ((aux_sym_2112 A B : ℤ) : ℝ) = 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
      push_cast [aux_sym_2112]
      ring
    rw [← h2]
    exact_mod_cast h1
  have hU : |v 0 ^ 4 - 2 * (A : ℝ) * v 0 ^ 2 * v 1 ^ 2 - 8 * (B : ℝ) * v 0 * v 1 ^ 3 +
      (A : ℝ) ^ 2 * v 1 ^ 4| ≤ ‖aux_sym_689 A B v‖ := by
    rw [← aux_eq_lem_12429]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ 0)
  have hV : |4 * v 1 * (v 0 ^ 3 + (A : ℝ) * v 0 * v 1 ^ 2 + (B : ℝ) * v 1 ^ 3)| ≤
      ‖aux_sym_689 A B v‖ := by
    rw [← aux_eq_lem_9943]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ 1)
  exact aux_le_lem_10211 hd hH ha hb hx hz (norm_pos_iff.2 aux_sym_6589) hmax hU hV

theorem aux_lem_33243 : auxDef_5400 := by
  unfold auxDef_5400 normLogDef_2
  intro A B hD v aux_sym_6589
  rw [show ((auxDef_3730 : ℕ) : ℝ) = 15 by norm_num [auxDef_3730]]
  have hM : 0 < ‖v‖ := norm_pos_iff.2 aux_sym_6589
  have h_step_6701 : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h
      exact le_self_pow₀ h1 (by norm_num)
  have h_step_31046 : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [← sq_abs]
      exact le_self_pow₀ h1 (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (max (|(A : ℝ)| ^ 3) ((B : ℝ) ^ 2)) 2 := ⟨_, rfl⟩
  have hS : logDef_64 A B = Real.log E := by rw [hE]; rfl
  have aux_sym_2947 : 2 ≤ E := hE ▸ le_max_right _ _
  have h_step_4308 : 0 < E := by linarith
  obtain ⟨H, h_step_46829⟩ : ∃ H : ℝ, H = max (max |(A : ℝ)| |(B : ℝ)|) 1 := ⟨_, rfl⟩
  have hH : 1 ≤ H := h_step_46829 ▸ le_max_right _ _
  have ha : |(A : ℝ)| ≤ H := h_step_46829 ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hb : |(B : ℝ)| ≤ H := h_step_46829 ▸ (le_max_right _ _).trans (le_max_left _ _)
  have h_step_45991 : H ≤ E := by
    rw [h_step_46829, hE]
    exact max_le (max_le (h_step_6701.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (h_step_31046.trans ((le_max_right _ _).trans (le_max_left _ _)))) (by norm_num)
  have h_step_14371 : H ^ 5 ≤ E ^ 5 := pow_le_pow_left₀ (by linarith) h_step_45991 5
  have h_step_50205 : (1024 : ℝ) ≤ E ^ 10 :=
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ E ^ 10 := pow_le_pow_left₀ (by norm_num) aux_sym_2947 10
  have aux_sym_10764 := norm_le_lem_186 hH ha hb v
  have aux_sym_8976 := norm_le_lem_296 hD hH ha hb aux_sym_6589
  have aux_sym_6804 : 0 ≤ ‖aux_sym_689 A B v‖ := norm_nonneg _
  have h_step_35330 : 0 < ‖v‖ ^ 4 := pow_pos hM 4
  have aux_sym_6491 : 0 < E ^ 5 := pow_pos h_step_4308 5
  have h_step_19183 : E ^ 15 = E ^ 10 * E ^ 5 := by ring
  have h_step_46294 : ‖aux_sym_689 A B v‖ ≤ E ^ 15 * ‖v‖ ^ 4 := by
    have : 12 * (H ^ 5 * ‖v‖ ^ 4) ≤ E ^ 10 * (E ^ 5 * ‖v‖ ^ 4) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h_step_14371 h_step_35330.le) (by positivity)
        (by linarith)
    rw [h_step_19183, mul_assoc]
    linarith
  have h_step_7295 : ‖v‖ ^ 4 ≤ E ^ 15 * ‖aux_sym_689 A B v‖ := by
    have : 619 * (H ^ 5 * ‖aux_sym_689 A B v‖) ≤ E ^ 10 * (E ^ 5 * ‖aux_sym_689 A B v‖) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h_step_14371 aux_sym_6804) (by positivity)
        (by linarith)
    rw [h_step_19183, mul_assoc]
    linarith
  have h_step_7190 : 0 < ‖aux_sym_689 A B v‖ :=
    pos_of_mul_pos_right (h_step_35330.trans_le h_step_7295) (pow_pos h_step_4308 15).le
  have l1 := Real.log_le_log h_step_7190 h_step_46294
  have aux_sym_1247 := Real.log_le_log h_step_35330 h_step_7295
  rw [Real.log_mul (pow_pos h_step_4308 15).ne' h_step_35330.ne', Real.log_pow, Real.log_pow] at l1
  rw [Real.log_mul (pow_pos h_step_4308 15).ne' h_step_7190.ne', Real.log_pow, Real.log_pow] at aux_sym_1247
  push_cast at l1 aux_sym_1247
  rw [hS, abs_le]
  constructor <;> linarith

end AuxNs3019
