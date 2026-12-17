import Proofs.Computability.ExpComputableProd
import Proofs.Computability.Computable73
import Proofs.NumberField.NumberFieldExpComputable
import Proofs.NumberField.NumberFieldPlaceLogLe4

namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_5167.E

def auxDef_4095 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := aux_decl_882 (aux_decl_534 (aux_decl_962 aux_sym_319.auxDef_26 aux_sym_10515) aux_decl_933)

theorem aux_lem_14816 : numberFieldPlaceMatrixDef_2 auxDef_4095 :=
  aux_lem_21883 aux_sym_319.aux_lem_16770 aux_lem_2367 aux_lem_18151 aux_lem_22372 aux_lem_5722
    aux_lem_17355 aux_lem_25980 aux_lem_30675 aux_lem_9949

theorem aux_lem_19873 :
    auxDef_9189
      (aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523) :=
  aux_lem_14679 aux_lem_14816 aux_lem_29856 aux_lem_8481 aux_lem_25581 aux_lem_21566
    aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137
    aux_lem_13854 aux_lem_1164

theorem aux_lem_4456 :
    auxDef_13679 (auxDef_10265 (aux_decl_815 (aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475)
      aux_decl_523)) auxDef_4992) :=
  aux_lem_31923 aux_lem_19873

theorem aux_lem_27840 {n e d A A' : ℕ} (h : numberFieldPolyFinrankDef_19 n e d A) (hA : A ≤ A') : numberFieldPolyFinrankDef_19 n e d A' := by
  intro K _ _ hK α P hα hP k hk aux_sym_8036
  refine (h K hK α P hα hP k hk aux_sym_8036).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) ?_)
  have h₁ := aux_le_lem_3861 α
  have h₂ : 0 ≤ ∑ i, aux_sym_9179 (fun j : Fin (e + 1) => (P i).coeff j) := Finset.sum_nonneg fun i _ => aux_le_lem_3861 _
  have h₃ := log_le_lem_384 (K := K)
  simp only [aux_sym_6448]
  linarith

def auxDef_6289 (n e d : ℕ) : ℕ := 2 ^ 2 ^ aux_sym_4157.aux_sym_8097 4 (n + e + d + 440)

namespace AuxNs2861
open AuxNs6786

variable {y n N q d t s u : ℕ}

theorem aux_le_lem_2924 (hy : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

theorem aux_lem_26680 {h a : ℕ} (ha : a ≤ 2 ^ y) : AuxNs1162 h y 0 a := aux_lem_13695 ha

theorem aux_lem_24409 {h a : ℕ} (ha : a ≤ y) : AuxNs1162 h y 0 a :=
  aux_lem_26680 (ha.trans Nat.lt_two_pow_self.le)

theorem aux_lem_12288 {h a b : ℕ} (hy : 4 ≤ y) (ha : a ≤ y + 1) (hb : b ≤ y) : AuxNs1162 h y 0 (a ^ b) :=
  calc a ^ b ≤ (2 ^ y) ^ y :=
        (Nat.pow_le_pow_left (ha.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) b).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos y) hb)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ 2 ^ aux_sym_4157.aux_sym_8097 h y :=
        Nat.pow_le_pow_right two_pos ((aux_le_lem_2924 hy).trans (Nat.pow_le_pow_right two_pos (aux_le_lem_8039 h y)))

theorem aux_le_lem_1641 (m : ℕ) : 4 ^ m ≤ 2 ^ (2 * m) := by rw [pow_mul]; norm_num

theorem aux_le_lem_2891 (m : ℕ) : 4 ^ (m / 2) - 1 ≤ 2 ^ (2 * m) :=
  (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (aux_le_lem_1641 m))

theorem aux_lem_7919 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) : AuxNs1162 0 y 10 (aux_sym_949 N q) := by
  have c := @aux_lem_2205 0 y hy
  exact ((((c 8).mul (hq.add (c 1))).mul hN |>.aux_sym_224 (Nat.log_le_self 2 _)).add (c 1)).mono (by decide)

theorem aux_lem_6804 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) : AuxNs1162 0 y 20 (aux_decl_749 N q) := by
  have c := @aux_lem_2205 0 y hy
  have hb := aux_lem_7919 hy hN hq
  exact ((hN.add ((hb.add (c 1)).mul hN)).add hb).mono (by decide)

theorem aux_lem_10417 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) : AuxNs1162 0 y 30 (aux_decl_901 N q) := by
  have c := @aux_lem_2205 0 y hy
  exact (((aux_lem_7919 hy hN hq).add ((c 2).mul (aux_lem_6804 hy hN hq))).add (c 4)).mono (by decide)

theorem aux_lem_4551 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (ht : AuxNs1162 0 y 0 t) :
    AuxNs1162 0 y 40 (aux_sym_9521 N q t) := by
  have c := @aux_lem_2205 0 y hy
  exact ((((c 16).mul hN).mul (aux_lem_10417 hy hN hq)).mul (ht.add (c 1))).mono (by decide)

theorem aux_lem_19323 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (ht : AuxNs1162 0 y 0 t) : AuxNs1162 0 y 15 (aux_decl_916 N t) := by
  have c := @aux_lem_2205 0 y hy
  exact (((((c 24).mul hN).mul (hN.add (c 1))).mul (ht.add (c 1))).pow 2).mono (by decide)

theorem aux_lem_7459 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (ht : AuxNs1162 0 y 0 t) :
    AuxNs1162 1 y 50 (aux_sym_10064 N q t) := by
  have c := @aux_lem_2205 0 y hy
  exact (((c 2).mul ((((aux_lem_4551 hy hN hq ht).add (c 3)).add (aux_lem_7919 hy hN hq)).add (c 1))).exp.aux_sym_224
    (aux_le_lem_2891 _)).mono (by decide)

theorem aux_lem_12797 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) : AuxNs1162 0 y 50 (aux_sym_5748 N q d t) := by
  have c := @aux_lem_2205 0 y hy
  exact (((((c 2).mul hd).mul (hN.pow 2)).mul ((aux_lem_4551 hy hN hq ht).add (aux_lem_10417 hy hN hq))).add
    (c 1)).mono (by decide)

theorem aux_lem_21677 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) : AuxNs1162 1 y 70 (aux_decl_672 N q d t) := by
  have c := @aux_lem_2205 1 y hy
  have hm := aux_lem_7459 hy hN hq ht
  exact ((((((c 4).mul hm).add (c 1)).mul (hm.add (c 1))).mul ((aux_lem_19323 hy hN ht).up.add (c 1))).add
    ((c 8).mul (aux_lem_12797 hy hN hq hd ht).up) |>.add (c 5)).mono (by decide)

theorem aux_lem_32243 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) : AuxNs1162 1 y 70 (aux_sym_9509 N q d t) := by
  have c := @aux_lem_2205 1 y hy
  exact (hd.up.mul (((((aux_lem_7459 hy hN hq ht).add (c 1)).mul hN.up).mul
    ((aux_lem_4551 hy hN hq ht).add (aux_lem_10417 hy hN hq)).up).add (c 1))).mono (by decide)

theorem aux_lem_3021 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) : AuxNs1162 1 y 80 (aux_decl_663 N q d t) :=
  ((hN.mul ((aux_lem_4551 hy hN hq ht).add (aux_lem_10417 hy hN hq))).up.mul (aux_lem_21677 hy hN hq hd ht)).mono
    (by decide)

theorem aux_lem_31983 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (ht : AuxNs1162 0 y 0 t) :
    AuxNs1162 0 y 50 (aux_decl_847 N q t) :=
  (((aux_lem_4551 hy hN hq ht).mul hN).mul (aux_lem_19323 hy hN ht)).mono (by decide)

theorem aux_lem_32084 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) : AuxNs1162 3 y 90 (aux_decl_701 N q d t) := by
  have c := @aux_lem_2205 1 y hy
  have hm := aux_lem_7459 hy hN hq ht
  have hds := aux_lem_3021 hy hN hq hd ht
  have four : AuxNs1162 2 y 52 (4 ^ aux_sym_10064 N q t) := (((c 2).mul hm).exp.aux_sym_224 (aux_le_lem_1641 _)).mono (by decide)
  have base : AuxNs1162 3 y 84 (2 * aux_decl_663 N q d t + 2) := (((c 2).mul hds).add (c 2)).up.up.mono (by decide)
  exact ((base.aux_lem_612 four).add ((hm.add (c 1)).mul hds).up.up).mono (by decide)

theorem aux_lem_31085 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) (hu : AuxNs1162 0 y 0 u) : AuxNs1162 3 y 100 (aux_decl_753 N q d t u) := by
  have c := @aux_lem_2205 3 y hy
  have a3 := (aux_lem_12797 hy hN hq hd ht).up.up.up
  have aux_sym_6445 := (aux_lem_21677 hy hN hq hd ht).up.up
  have aux_sym_7858 := (aux_lem_32243 hy hN hq hd ht).up.up
  have aux_sym_5246 := hN.up.up.up
  have x := ((((c 2).mul aux_sym_6445).mul ((((c 2).mul a3).mul aux_sym_7858).add ((c 2).mul a3))).add aux_sym_6445).add
    (((c 2).mul (aux_lem_32084 hy hN hq hd ht)).mul aux_sym_5246)
  exact (((hd.up.up.up.mul aux_sym_5246).mul (hu.up.up.up.add (c 1))).mul x).mono (by decide)

def auxDef_3409 (N q d t u : ℕ) : ℕ := d * aux_decl_701 N q d t + aux_decl_701 N q d t + aux_decl_753 N q d t u + 2

theorem aux_le_lem_7084 (N q d t u j : ℕ) :
    aux_decl_731 N q d t u (j + 1) + auxDef_3409 N q d t u ≤ (5 * d + 5) * (aux_decl_731 N q d t u j + auxDef_3409 N q d t u) := by
  have hk : aux_decl_701 N q d t + 2 + aux_decl_753 N q d t u ≤ auxDef_3409 N q d t u := by unfold auxDef_3409; omega
  have hk' : d * aux_decl_701 N q d t ≤ auxDef_3409 N q d t u := by unfold auxDef_3409; omega
  cases j with
  | zero =>
    show d * aux_decl_701 N q d t + auxDef_3409 N q d t u ≤ (5 * d + 5) * (0 + auxDef_3409 N q d t u)
    nlinarith
  | succ j =>
    show aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t +
        (d - 1) * (4 * (aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t) + 2 + aux_decl_753 N q d t u) + auxDef_3409 N q d t u ≤
      (5 * d + 5) * (aux_decl_731 N q d t u (j + 1) + auxDef_3409 N q d t u)
    have h₁ : (d - 1) * (4 * (aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t) + 2 + aux_decl_753 N q d t u) ≤
        d * (4 * (aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t) + 2 + aux_decl_753 N q d t u) :=
      Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    have h₂ := Nat.mul_le_mul_left d hk
    have h₃ : aux_decl_701 N q d t ≤ auxDef_3409 N q d t u := by omega
    have h₄ := Nat.mul_le_mul_left d h₃
    nlinarith

theorem aux_le_lem_1184 (N q d t u j : ℕ) :
    aux_decl_731 N q d t u j + auxDef_3409 N q d t u ≤ (5 * d + 5) ^ j * auxDef_3409 N q d t u := by
  induction j with
  | zero => simp [aux_decl_731]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (aux_le_lem_7084 N q d t u j).trans (Nat.mul_le_mul_left _ ih)

theorem aux_le_lem_7665 (N q d t u : ℕ) {j : ℕ} (hj : j ≤ d + 1) :
    aux_decl_731 N q d t u j ≤ (5 * d + 5) ^ (d + 1) * auxDef_3409 N q d t u :=
  (Nat.le_add_right _ _).trans ((aux_le_lem_1184 N q d t u j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)))

theorem aux_lem_28990 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) (hu : AuxNs1162 0 y 0 u) {j : ℕ} (hj : j ≤ d + 1) : AuxNs1162 3 y 120 (aux_decl_731 N q d t u j) := by
  have c := @aux_lem_2205 0 y hy
  have hk := aux_lem_32084 hy hN hq hd ht
  have hS : AuxNs1162 3 y 110 (auxDef_3409 N q d t u) :=
    ((((hd.up.up.up.mul hk).add hk).add (aux_lem_31085 hy hN hq hd ht hu)).add (aux_lem_2205 (h := 3) hy 2)).mono
      (by decide)
  have hP : AuxNs1162 3 y 6 ((5 * d + 5) ^ (d + 1)) :=
    ((((c 5).mul hd).add (c 5)).up.aux_lem_612 (hd.add (c 1))).up.up.mono (by decide)
  exact ((hP.mul hS).aux_sym_224 (aux_le_lem_7665 N q d t u hj)).mono (by decide)

theorem aux_lem_32663 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) (hu : AuxNs1162 0 y 0 u) : AuxNs1162 3 y 130 (aux_decl_1010 N q d t u (d + 1)) := by
  have c := @aux_lem_2205 3 y hy
  exact ((((c 4).mul ((aux_lem_28990 hy hN hq hd ht hu (j := d + 1 - 1) (by omega)).add
    (aux_lem_32084 hy hN hq hd ht))).add (c 2)).add (aux_lem_31085 hy hN hq hd ht hu)).mono (by decide)

theorem aux_lem_5171 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (ht : AuxNs1162 0 y 0 t) :
    AuxNs1162 1 y 25 (aux_decl_917 N q t) := by
  have c := @aux_lem_2205 0 y hy
  exact (hq.up.mul (((aux_lem_19323 hy hN ht).add (c 1)).up.aux_lem_612 hN)).mono (by decide)

theorem aux_lem_29038 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) : AuxNs1162 1 y 90 (aux_sym_10538 N q d t) := by
  have c := @aux_lem_2205 0 y hy
  have c1 := @aux_lem_2205 1 y hy
  have a1 := (aux_lem_12797 hy hN hq hd ht).up
  exact (((((((c1 4).mul a1).mul (aux_lem_32243 hy hN hq hd ht)).add ((c1 4).mul a1)).add
    (((aux_lem_31983 hy hN hq ht).up.mul (aux_lem_5171 hy hN hq ht)).mul ((((c 8).mul hd).mul hN).add (c 8)).up)).add
    ((c1 4).mul hN.up)).add (c1 4)).mono (by decide)

theorem aux_lem_7862 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) (hu : AuxNs1162 0 y 0 u) : AuxNs1162 3 y 150 (aux_decl_965 N q d t u) := by
  have c := @aux_lem_2205 3 y hy
  have hm := (aux_lem_7459 hy hN hq ht).up.up
  have hr := (aux_lem_19323 hy hN ht).up.up.up
  have ha := (aux_lem_12797 hy hN hq hd ht).up.up.up
  have hT := (aux_lem_21677 hy hN hq hd ht).up.up
  have he := (aux_lem_32243 hy hN hq hd ht).up.up
  have hg := (aux_lem_31983 hy hN hq ht).up.up.up
  have hds := (aux_lem_3021 hy hN hq hd ht).up.up
  have hw := (aux_lem_29038 hy hN hq hd ht).up.up
  have hn := (aux_lem_5171 hy hN hq ht).up.up
  exact (((((((((((((((((((hN.up.up.up.add hq.up.up.up).add hd.up.up.up).add ht.up.up.up).add hu.up.up.up).add
    hm).add hr).add ha).add hT).add he).add hg).add hds).add (aux_lem_32084 hy hN hq hd ht)).add
    (aux_lem_31085 hy hN hq hd ht hu)).add (aux_lem_28990 hy hN hq hd ht hu le_rfl)).add
    (aux_lem_32663 hy hN hq hd ht hu)).add hw).add hn).add (c 10)).pow 8).mono (by decide)

theorem aux_lem_25529 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) (hu : AuxNs1162 0 y 0 u) : AuxNs1162 1 y 90 (aux_decl_933 N q d t u) := by
  have c := @aux_lem_2205 0 y hy
  have c1 := @aux_lem_2205 1 y hy
  have he := aux_lem_32243 hy hN hq hd ht
  have hg := (aux_lem_31983 hy hN hq ht).up
  have hr := (aux_lem_19323 hy hN ht).up
  have hn := aux_lem_5171 hy hN hq ht
  have hW : AuxNs1162 0 y 20 (aux_decl_636 N d) :=
    (((((((c 16).mul ((hd.add (c 1)).pow 2)).add ((hd.add (c 1)).mul (hN.pow 2))).add ((hd.add (c 1)).mul hN)).add
      ((c 2).mul hN)).add hd).add (c 3)).mono (by decide)
  have hI : AuxNs1162 1 y 80 (aux_decl_705 N q d t u) :=
    (((((c 8).mul (hN.add (c 1))).up.mul (he.add (c1 1))).mul hW.up)).mono (by decide)
  have hF : AuxNs1162 1 y 80 (aux_decl_594 N q d t u) :=
    (((((c 16).mul ((hd.add (c 1)).pow 2)).up.mul (((((((c1 2).add (hn.mul hd.up)).add
      (((hd.add (c 2)).up.mul hg).mul hn)).add ((hg.mul hn).mul hd.up)).add hn).add ((hr.mul hn).mul hd.up)).add
      (hr.mul hd.up))).add hN.up).add (c1 1)).mono (by decide)
  have hP : AuxNs1162 1 y 20 (aux_decl_693 N q d t u) :=
    (((c1 2).mul ((hN.up.aux_lem_612 hN).aux_sym_224 (Nat.factorial_le_pow N))).add
      ((((c1 64).mul ((hd.add (c 1)).pow 3).up).mul (hu.add (c 1)).up).mul hN.up)).mono (by decide)
  exact (((((hg.add hr).add (he.mul hd.up)).add hd.up).add (c1 4)).mul (((hI.add hF).add hP).add (c1 1))).mono
    (by decide)

theorem aux_lem_24125 (hy : 20 ≤ y) (hN : AuxNs1162 0 y 0 N) (hq : AuxNs1162 0 y 0 q) (hd : AuxNs1162 0 y 0 d)
    (ht : AuxNs1162 0 y 0 t) (hu : AuxNs1162 0 y 0 u) : AuxNs1162 4 y 340 (auxDef_4095 N q d t u) := by
  have aux_sym_10046 := @aux_lem_2205 4 y hy
  have hk : AuxNs1162 3 y 160 (5 * aux_decl_965 N q d t u ^ 2) :=
    ((aux_lem_2205 (h := 3) hy 5).mul ((aux_lem_7862 hy hN hq hd ht hu).pow 2)).mono (by decide)
  have hs : AuxNs1162 3 y 190 (aux_sym_10515 (5 * aux_decl_965 N q d t u ^ 2)) := (aux_lem_13562 (by omega) hk.aux_sym_4025).aux_lem_17334.mono (by decide)
  have hB : AuxNs1162 4 y 320 (aux_sym_319.auxDef_26 (aux_sym_10515 (5 * aux_decl_965 N q d t u ^ 2))) :=
    (aux_sym_319.aux_lem_18441 (by omega) hs.aux_sym_4025).aux_lem_17334.mono (by decide)
  exact ((((((hB.add (aux_sym_10046 1)).mul (hs.up.add (aux_sym_10046 1))).add (aux_sym_10046 1)).mul
    ((aux_lem_25529 hy hN hq hd ht hu).up.up.up.add (aux_sym_10046 1))).add (hu.up.up.up.up.add (aux_sym_10046 1))).add
    (((aux_sym_10046 6).mul (hd.up.up.up.up.pow 2)).mul (hN.up.up.up.up.pow 2))).mono (by decide)

theorem aux_lem_23136 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (hs : AuxNs1162 0 y 10 s) (hu : AuxNs1162 0 y 20 u) :
    AuxNs1162 4 y 370 (aux_decl_586 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) n (n + 1) d s u) := by
  have c := @aux_lem_2205 0 y hy
  have aux_sym_10046 := @aux_lem_2205 4 y hy
  have aux_sym_1930 : AuxNs1162 0 y 0 n := aux_lem_24409 hn
  have aux_sym_6653 : AuxNs1162 0 y 0 d := aux_lem_24409 hd
  have hR : AuxNs1162 0 y 0 ((n + 1) ^ n) := aux_lem_12288 (by omega) (by omega) hn
  have hnR : AuxNs1162 0 y 10 (n + (n + 1) + 1) := ((aux_sym_1930.add (aux_sym_1930.add (c 1))).add (c 1)).mono (by decide)
  have aux_sym_1270 : AuxNs1162 0 y 20 (2 * (n + (n + 1) + 1) * (s + 1) - 1) :=
    ((((c 2).mul hnR).mul (hs.add (c 1))).aux_sym_224 (Nat.sub_le _ _)).mono (by decide)
  have h_step_10372 := fun k =>
    (aux_lem_24125 (y := y + 20) (by omega)
      ((aux_lem_26680 ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos hn)) :
        AuxNs1162 0 y 0 (n.choose k)).mono (by decide)).aux_sym_4025
      (hR.mono (by decide)).aux_sym_4025 (aux_sym_6653.mono (by decide)).aux_sym_4025 aux_sym_1270.aux_sym_4025 hu.aux_sym_4025).aux_lem_17334
  have hsum := Finset.sum_le_card_nsmul (Finset.range n)
    (fun k => auxDef_4095 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) _
    fun k _ => h_step_10372 k
  have h_step_41642 : AuxNs1162 4 y 362 (∑ k ∈ Finset.range n,
      auxDef_4095 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) :=
    (((aux_lem_24409 hn : AuxNs1162 4 y 0 n).mul (le_rfl : AuxNs1162 4 y (20 + 340) _)).aux_sym_224
      (hsum.trans_eq (by rw [Finset.card_range, smul_eq_mul]))).mono (by decide)
  have aux_sym_2909 : AuxNs1162 0 y 12 (aux_decl_475 n (n + 1) d) :=
    ((c 6).mul ((((aux_sym_1930.add (c 1)).pow 2).mul ((aux_sym_6653.add (c 1)).pow 2)).mul ((hR.add aux_sym_6653).add (c 2)))).mono
      (by decide)
  have hCe : AuxNs1162 0 y 10 (aux_decl_637 aux_decl_688 n (n + 1) d) :=
    ((((aux_lem_12288 (by omega) (by omega) hn : AuxNs1162 0 y 0 (2 ^ n)).mul aux_sym_1930).add (aux_sym_1930.pow 2)).add
      (aux_sym_1930.mul (((c 2).mul aux_sym_6653).mul (aux_sym_6653.add (c 1))))).mono (by decide)
  have h_step_34820 : AuxNs1162 0 y 0 n.factorial :=
    (aux_lem_12288 (by omega) (by omega) hn : AuxNs1162 0 y 0 (n ^ n)).aux_sym_224 (Nat.factorial_le_pow n)
  have hsq := ((aux_sym_1930.add (aux_sym_1930.add (c 1))).add (c 2)).pow 2
  have hpre := ((((((aux_sym_2909.add hCe).add (c 1)).mul hsq).mul (aux_sym_6653.add (c 1))).mul (h_step_34820.add (c 1))).mul (hs.add (c 1)))
  exact (hpre.up.up.up.up.mul ((aux_sym_10046 1).add h_step_41642)).mono (by decide)

theorem aux_lem_14023 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (ht : AuxNs1162 0 y 0 t) :
    AuxNs1162 4 y 380
      (aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523 n d t) := by
  have c := @aux_lem_2205 0 y hy
  have aux_sym_10046 := @aux_lem_2205 4 y hy
  have aux_sym_1930 : AuxNs1162 0 y 0 n := aux_lem_24409 hn
  have aux_sym_6653 : AuxNs1162 0 y 0 d := aux_lem_24409 hd
  have hR : AuxNs1162 0 y 0 ((n + 1) ^ n) := aux_lem_12288 (by omega) (by omega) hn
  have hnR : AuxNs1162 0 y 10 (n + (n + 1) + 1) := ((aux_sym_1930.add (aux_sym_1930.add (c 1))).add (c 1)).mono (by decide)
  have hs : AuxNs1162 0 y 10 (n ^ 2 * (t + 1) - 1) :=
    (((aux_sym_1930.pow 2).mul (ht.add (c 1))).aux_sym_224 (Nat.sub_le _ _)).mono (by decide)
  have hu : AuxNs1162 0 y 20 (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1) :=
    ((((((c 2).mul hR).mul (aux_sym_1930.pow 2)).mul hnR).mul (ht.add (c 1))).aux_sym_224 (Nat.sub_le _ _)).mono (by decide)
  have aux_sym_2909 : AuxNs1162 0 y 12 (aux_decl_475 n (n + 1) d) :=
    ((c 6).mul ((((aux_sym_1930.add (c 1)).pow 2).mul ((aux_sym_6653.add (c 1)).pow 2)).mul ((hR.add aux_sym_6653).add (c 2)))).mono
      (by decide)
  have h_step_48365 : AuxNs1162 0 y 20 (aux_decl_465 aux_decl_475 n (n + 1) d) :=
    ((aux_sym_1930.mul aux_sym_2909).add ((((c 16).mul (hR.add (c 1))).mul (aux_lem_12288 (by omega) (by omega) hn :
      AuxNs1162 0 y 0 (2 ^ n))).mul ((aux_sym_1930.add (c 1)).pow 3))).mono (by decide)
  have hB : AuxNs1162 0 y 40 ((aux_decl_475 n (n + 1) d + aux_decl_465 aux_decl_475 n (n + 1) d + aux_decl_523 d + 1) *
      (0 + 1) * (n + (n + 1) + 1) * (d + 1) * ((n + 1) ^ n + 1)) :=
    (((((((aux_sym_2909.add h_step_48365).add ((c 2).mul aux_sym_6653 |>.add (c 2))).add (c 1)).mul ((c 0).add (c 1))).mul hnR).mul
      (aux_sym_6653.add (c 1))).mul (hR.add (c 1))).mono (by decide)
  have hG := aux_lem_23136 hy hn hd hs hu
  exact ((((((c 8).mul (aux_sym_1930.pow 2)).mul (ht.add (c 1))).mul hB).up.up.up.up.mul (hG.add (aux_sym_10046 1))).add
    (((aux_lem_12288 (by omega) (by omega) hn : AuxNs1162 0 y 0 (4 ^ n)).mul aux_sym_1930).mul
      ((((c 2).mul (c 0)).add aux_sym_1930).add (c 1))).up.up.up.up).mono (by decide)

theorem aux_lem_22000 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    AuxNs1162 4 y 400 (aux_decl_815 (aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475)
      aux_decl_523) n d 0) := by
  have c := @aux_lem_2205 0 y hy
  have ht : AuxNs1162 0 y 10 ((0 + 1) * (n.choose 2 + 1)) :=
    (((c 0).add (c 1)).mul ((aux_lem_26680 ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos hn)) : AuxNs1162 0 y 0 (n.choose 2)).add (c 1))).mono (by decide)
  have hA := (aux_lem_14023 (y := y + 10) (n := n) (d := d) (by omega) (by omega) (by omega) ht.aux_sym_4025).aux_lem_17334
  exact ((hA.add (((aux_lem_2205 (h := 4) hy 2).mul (aux_lem_24409 hn)).mul (aux_lem_24409 hn)))).mono
    (by decide)

theorem aux_lem_26449 {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    AuxNs1162 4 y 420 (auxDef_10265 (aux_decl_815 (aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475)
      aux_decl_523)) auxDef_4992 n e d) := by
  have c := @aux_lem_2205 0 y hy
  have c1 := @aux_lem_2205 1 y hy
  have aux_sym_10046 := @aux_lem_2205 4 y hy
  have aux_sym_6653 : AuxNs1162 0 y 0 d := aux_lem_24409 hd
  have hK : AuxNs1162 1 y 20 (auxDef_4992 d) :=
    (((c1 2).mul aux_sym_6653.up).mul ((aux_sym_6653.up.mul ((((c 2).mul (aux_lem_12288 (by omega) (by omega) hd :
      AuxNs1162 0 y 0 (6 ^ d))).add (c 1)).up.aux_lem_612 (aux_sym_6653.add (c 1)))).add (c1 1))).mono (by decide)
  have hM : AuxNs1162 4 y 400 (finsetDef_100 (aux_decl_815 (aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688)
      (aux_decl_465 aux_decl_475) aux_decl_523)) n d) := by
    unfold finsetDef_100
    exact Finset.sup_le fun m hm => aux_lem_22000 hy ((Finset.mem_range.1 hm).le.trans hn) hd
  have aux_sym_9071 : AuxNs1162 4 y 0 n := aux_lem_24409 hn
  have aux_sym_755 : AuxNs1162 4 y 0 e := aux_lem_24409 he
  have aux_sym_10644 := hK.up.up.up
  have p := (aux_sym_10046 2).mul ((aux_sym_9071.pow 2).add (aux_sym_10046 2))
  exact ((((aux_sym_10046 2).mul aux_sym_10644).mul ((p.mul ((aux_sym_9071.add (aux_sym_10046 1)).add (aux_sym_9071.mul aux_sym_755))).add hM)).add
    ((aux_sym_10644.mul ((p.mul aux_sym_9071).mul aux_sym_755)).pow 2)).mono (by decide)

theorem aux_le_lem_3168 (n e d : ℕ) :
    auxDef_10265 (aux_decl_815 (aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475)
      aux_decl_523)) auxDef_4992 n e d ≤ auxDef_6289 n e d := by
  have key := aux_lem_26449 (n := n) (e := e) (d := d) (y := n + e + d + 20) (by omega) (by omega) (by omega) (by omega)
  unfold auxDef_6289
  rw [show n + e + d + 440 = n + e + d + 20 + 420 by omega]
  exact key

end AuxNs2861

theorem aux_lem_15960 : auxDef_13679 auxDef_6289 := fun n e d =>
  aux_lem_27840 (aux_lem_4456 n e d) (AuxNs2861.aux_le_lem_3168 n e d)

end aux_sym_5167.AuxNs191.AuxNs380
