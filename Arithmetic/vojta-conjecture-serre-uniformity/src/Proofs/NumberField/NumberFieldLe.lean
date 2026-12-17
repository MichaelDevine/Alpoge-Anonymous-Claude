import Proofs.NumberField.NumberFieldMvpolyFinrank20
import Proofs.General.AuxLemmas468
import Proofs.General.ExpLogLe5

namespace aux_sym_5167.aux_sym_10058.AuxNs21
open E E.AuxNs6786 aux_sym_349 AuxNs477 AuxNs477.AuxNs306 NumberField
open aux_sym_4157 (aux_sym_8097)

open AuxNs258 (aux_lem_22129 aux_lem_26680)
open AuxStruct14 (aux_lem_6451)

theorem aux_le_lem_8012 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : auxDef_5922 n ≤ 2 ^ (3 * x + 56) :=
  calc auxDef_5922 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((AuxNs6095.aux_le_lem_8880 h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem aux_lem_31531 {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (ha : a ≤ 2 ^ x)
    (hk : AuxNs1162 0 (2 * x + 100) 0 k) : AuxNs1162 0 (36 * x + 460) 0 (auxDef_8577 n a k) := by
  have c := @aux_lem_2205 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold auxDef_8577 auxDef_1681 AuxStruct14.auxDef_13421 auxDef_427 auxDef_3501 auxDef_10138
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : AuxNs1162 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : AuxNs1162 0 (9 * x + 145) 0 (aux_sym_6479.auxDef_11267 b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    aux_lem_22129 (aux_lem_6451
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize aux_sym_6479.auxDef_11267 b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @aux_lem_2205 0 (9 * x + 145) (by omega)
  have h2 : AuxNs1162 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := AuxNs258.aux_lem_29463 (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (aux_lem_22129 (aux_lem_6451 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).aux_sym_4025
  have m := ((aux_lem_22129 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((aux_lem_22129 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := aux_lem_22129 (aux_lem_6451 Q (aux_le_lem_8012 h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @aux_lem_2205 0 (36 * x + 420) (by omega) 1
  have A := aux_lem_22129 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  have A' := aux_lem_22129 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  exact aux_lem_22129 ((A'.mul (((A.mul (((M.add u).mul (aux_lem_22129 T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem aux_le_lem_7378 {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    auxDef_14140 t ≤ 2 ^ (3 * l + 83) ∧ AuxNs1162 0 (36 * l + 784) 10 (auxDef_4887 t) := by
  have aux_sym_4847 : auxDef_10092 3 = 61 := rfl
  have el : auxDef_3824 61 3 (t + 1) = l := by rw [auxDef_3824, ← hl]; ring
  have hr₂ : 2 * auxDef_4097 3 (t + 1) ≤ l := by rw [auxDef_4097]; omega
  have hy : 20 ≤ l := by omega
  rw [auxDef_14140, auxDef_4887, auxDef_795, auxDef_3782, aux_sym_10907, AuxNs781.auxDef_10060, AuxNs781.auxDef_3758, AuxNs781.auxDef_2130, auxDef_2581, aux_sym_4847, el]
  clear hl el
  generalize auxDef_4097 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @aux_lem_2205 0 l hy
  have n₁ := @aux_lem_2205 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, AuxNs1162 0 l c x → c ≤ 60 → AuxNs1162 0 (2 * l + 60) 0 x := fun h hc => aux_lem_22129 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : AuxNs1162 0 l 0 l := aux_lem_13695 Nat.lt_two_pow_self.le
  have R : AuxNs1162 0 l 0 r := L.aux_sym_224 hr
  have m0 : 2 * auxDef_9730 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [auxDef_9730, auxDef_716, pow_succ]
    omega
  have M : AuxNs1162 0 l 11 (auxDef_9730 3 l + 1) := (aux_lem_13695 (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * auxDef_9730 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : AuxNs1162 0 (2 * l + 60) 0 (auxDef_9187 3 l) := aux_lem_22129 (aux_lem_6451
    ((((n₀ 2).mul (T.mul (L.add (n₀ (auxDef_8804 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have P : AuxNs1162 0 l 13 (auxDef_2895 3 (auxDef_9730 3 l)) := (n₀ (4 * 3)).mul M
  have A : AuxNs1162 0 l 20 (auxDef_10147 3 61 l (auxDef_9730 3 l)) := (P.mul (T.mul (L.aux_sym_224 (Nat.sub_le _ _)))).mono (by decide)
  have C : AuxNs1162 0 l 22 (auxDef_12073 61 l (auxDef_9730 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : AuxNs1162 0 (2 * l + 60) 20 (aux_decl_644 1 3 r 61 l (auxDef_9730 3 l) (auxDef_9187 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : auxDef_9730 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (auxDef_9730 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, AuxNs1162 0 l c x → c ≤ 60 → AuxNs1162 0 (36 * l + 784) 0 x := fun h hc => aux_lem_22129 h (by omega)
  have B := aux_lem_22129 (aux_lem_31531 (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (aux_lem_22129 Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(aux_le_lem_8012 (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem aux_le_lem_5352 (t : ℕ) : auxDef_14140 t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (aux_le_lem_7378 rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem aux_le_lem_8726 (t : ℕ) : auxDef_4887 t ≤ aux_sym_8097 2 (2 ^ 16 * (t + 2)) :=
  le_trans (aux_le_lem_7378 rfl).2 (aux_lem_28060 2 (by omega))

theorem aux_le_lem_9877 (t : ℕ) : auxDef_10831 t ≤ aux_sym_8097 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := aux_le_lem_7378 (t := t) rfl
  have E' : AuxNs1162 0 (36 * (1488 * (t + 2)) + 784) 0 (auxDef_14140 t).factorial := aux_lem_22129
    ((aux_lem_6451 (aux_lem_26680 E le_rfl) E).aux_sym_224 (Nat.factorial_le_pow _)) (by omega)
  exact le_trans ((((aux_lem_2205 (by omega) 9).mul C).mul E').mono (c' := 20) (by decide)) (aux_lem_28060 2 (by omega))

theorem aux_lem_7324 (slope : AuxNs1676) (t : ℕ) :
    numberFieldDef_47 (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (aux_sym_8097 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (aux_lem_19353 slope t F x h0 h1).trans (add_le_add le_rfl
    (((aux_sym_6226 _ F).2.1 _ _ (aux_le_lem_8726 t)).trans ?_))
  exact (aux_sym_6226 _ F).2.2.2.1 _ _ (aux_le_lem_5352 t)

theorem aux_lem_787 (slope : AuxNs1676) :
    auxDef_3366 fun t => aux_sym_8097 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (aux_lem_28891 slope t d F hd x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (aux_le_lem_9877 t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end aux_sym_5167.aux_sym_10058.AuxNs21
