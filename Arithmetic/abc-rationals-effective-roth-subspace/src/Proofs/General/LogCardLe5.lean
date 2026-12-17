import Proofs.Norm.TraceNorm2
import Proofs.General.LogSqrtLe
import Proofs.NumberField.NumberFieldLog13

namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167

section auxDef_2810
variable {X x z a b : ℕ}

private theorem aux_le_lem_9205 (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm

private theorem aux_le_lem_183 (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm

private theorem aux_le_lem_2470 (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)

private theorem aux_le_lem_2591 (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := aux_le_lem_2470 hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

private theorem aux_le_lem_3740 (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  aux_le_lem_2591 hX h (b := 0) (by simp) (Nat.zero_le a)

private theorem aux_le_lem_3248 (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)

end auxDef_2810

private theorem aux_le_lem_10074 (k : ℕ) : AuxNs4956.auxDef_10304 k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : AuxNs4956.auxDef_4141 k k ≤ (k + 2) ^ 14 := by
    unfold AuxNs4956.auxDef_4141
    exact aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_9205
      (aux_le_lem_3248 hX (show 128 ≤ 2 ^ 7 by norm_num)) (aux_le_lem_183 h₂ 2))
      (aux_le_lem_183 h₂ 5))
      (by norm_num)
  have hN : AuxNs4956.auxDef_13275 k ≤ (k + 2) ^ 9 := by
    unfold AuxNs4956.auxDef_13275
    exact aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_3248 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (aux_le_lem_183 h₂ 5)) (by norm_num)
  have hT : AuxNs4956.auxDef_2466 k ≤ (k + 2) ^ 7 := by
    unfold AuxNs4956.auxDef_2466
    exact aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_3248 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (aux_le_lem_183 h₁ 3)) (by norm_num)
  have hS : AuxNs4956.auxDef_4141 k k + AuxNs4956.auxDef_13275 k +
      AuxNs4956.auxDef_2466 k ≤ (k + 2) ^ 16 :=
    aux_le_lem_2591 hX (aux_le_lem_2591 hX hR hN (by norm_num)) hT (by norm_num)
  unfold AuxNs4956.auxDef_10304
  exact aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_9205
    (aux_le_lem_3248 hX (show 32 ≤ 2 ^ 5 by norm_num)) (aux_le_lem_183 h₁ 2)) hS) (by norm_num)

private theorem aux_le_lem_9581 {b v : ℕ} (aux_sym_6589 : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    AuxNs6095.logSqrtDef_11 b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := AuxNs6095.aux_le_lem_588 h₂
  omega

private theorem aux_le_lem_10395 {X v c n E : ℕ} (aux_sym_6589 : 2 ≤ v) (h_step_55785 : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    AuxNs6095.logDef_136 c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := aux_sym_6589.trans h_step_55785
  have aux_sym_7077 : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := aux_le_lem_9581 aux_sym_6589 aux_sym_7077
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * AuxNs6095.logSqrtDef_11 (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have h_step_38655 : v ≤ X ^ 1 := by simpa using h_step_55785
  have h_step_42654 : n ≤ X ^ 1 := by simpa using hn.trans h_step_55785
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * AuxNs6095.logSqrtDef_11 (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    aux_le_lem_9205 (aux_le_lem_3248 hX (show 4 ≤ 2 ^ 2 by norm_num))
      (aux_le_lem_3248 hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : AuxNs6095.logSqrtDef_11 (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (aux_le_lem_9205 (aux_le_lem_3248 hX (show 85 ≤ 2 ^ 7 by norm_num)) h_step_38655)
  have h_step_27962 : v ^ 5 ≤ X ^ (1 * 5) := aux_le_lem_183 h_step_38655 5
  have h_step_18983 : c * n ≤ X ^ (5 + 1 * 5) :=
    aux_sym_7077.trans (aux_le_lem_9205 (aux_le_lem_3248 hX (show 30 ≤ 2 ^ 5 by norm_num)) h_step_27962)
  have h₂ : 128 * n ^ 3 * AuxNs6095.logSqrtDef_11 (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_9205 (aux_le_lem_9205 (aux_le_lem_9205
      (aux_le_lem_3248 hX (show 128 ≤ 2 ^ 7 by norm_num)) (aux_le_lem_183 h_step_42654 3)) hd')
      (aux_le_lem_183 h_step_18983 4)) (aux_le_lem_183 hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ aux_sym_7077).trans_eq (by ring)
  have h₃ := aux_le_lem_2470 hX (aux_le_lem_183 h₂ (c * n)) e₂
  have h_step_51100 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_28378 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold AuxNs6095.logDef_136
  exact aux_le_lem_2470 hX (aux_le_lem_9205 h₁ h₃) (by omega)

private theorem aux_le_lem_8040 {X v n m : ℕ} (aux_sym_6589 : 2 ≤ v) (h_step_55785 : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    AuxNs6095.auxDef_3990 n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := aux_sym_6589.trans h_step_55785
  have h_step_34615 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_28378 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_183 (aux_le_lem_9205
      (aux_le_lem_3248 hX (show 100 ≤ 2 ^ 7 by norm_num)) (aux_le_lem_183 hm 3)) 200)
      (aux_le_lem_183 (aux_le_lem_3248 hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.AuxNs6720.auxDef_154 n * 530 ≤ 1166000 * v := by
    unfold E.AuxNs6720.auxDef_154 auxDef_12177
    omega
  have e : 700000000 * v ^ 8 * (E.AuxNs6720.auxDef_154 n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold AuxNs6095.auxDef_3990
  exact aux_le_lem_2470 hX (aux_le_lem_183 h₁ _) e

private theorem aux_le_lem_8063 {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (AuxNs6095.auxDef_10945 AuxNs6095.auxDef_3990 (y ^ 2 + 1) s n (AuxNs4956.auxDef_10304
        k) + 1) * AuxNs4956.auxDef_10304 k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with h_step_47152
  set v := y + 2 with h_step_46596
  have hX : 2 ≤ X := by omega
  have aux_sym_6589 : 2 ≤ v := by omega
  have h_step_55785 : v ≤ X := by omega
  have hK := aux_le_lem_10074 k
  rw [← h_step_47152] at hK
  have h_step_35262 : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have h_step_17623 : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_51100 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_28378 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h_step_13741 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_8954 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * AuxNs4956.auxDef_10304 k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    aux_le_lem_9205 (aux_le_lem_3248 hX (show 1000 ≤ 2 ^ 10 by norm_num)) (aux_le_lem_183 hK 8)
  have hY : 2 * (1000 * AuxNs4956.auxDef_10304 k ^ 8) + 2 ≤ X ^ 196 :=
    aux_le_lem_2470 hX (aux_le_lem_2591 hX (aux_le_lem_9205 (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * AuxNs4956.auxDef_10304 k ^ 8 with h_step_16754
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with h_step_39527
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : aux_sym_6479.auxDef_11267 a₁ s n k₁ ≤ X ^ (109760 * v ^
      6) := by
    unfold aux_sym_6479.auxDef_11267
    exact aux_le_lem_2470 hX (aux_le_lem_183 hY _) eT
  have hE : AuxNs6095.auxDef_9770 s k₁ ≤ X ^ (3136 * v) := by
    unfold AuxNs6095.auxDef_9770
    exact aux_le_lem_2470 hX (aux_le_lem_183 hY _) (by omega)
  have hD := aux_le_lem_10395 (n := n) aux_sym_6589 h_step_55785 hc (by omega) hE
  have hm : (aux_sym_6479.auxDef_11267 a₁ s n k₁ + 1) *
      AuxNs6095.logDef_136 ((2 * s + 3) * a₁) n (AuxNs6095.auxDef_9770 s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_3740 hX hT) (aux_le_lem_183 hD 2)) (by omega)
  have hL := aux_le_lem_8040 (n := n) aux_sym_6589 h_step_55785 (by omega) hm
  have hloc : AuxNs6095.aux_sym_3224 (AuxNs6095.auxDef_10039 AuxNs6095.auxDef_3990) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold AuxNs6095.aux_sym_3224 AuxNs6095.auxDef_10039
    exact aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_3740 hX hL) hT) (by omega)
  have hB : AuxNs6095.auxDef_10945 AuxNs6095.auxDef_3990 (y ^ 2 + 1) s n
      (AuxNs4956.auxDef_10304 k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * AuxNs4956.auxDef_10304 k ^ 8 *
      (AuxNs6095.aux_sym_3224 (AuxNs6095.auxDef_10039 AuxNs6095.auxDef_3990) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact aux_le_lem_2470 hX (aux_le_lem_183 (aux_le_lem_9205 (aux_le_lem_9205
      (aux_le_lem_3248 hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (aux_le_lem_183 hK 8))
      (aux_le_lem_3740 hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left aux_sym_6589 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact aux_le_lem_2470 hX (aux_le_lem_9205 (aux_le_lem_3740 hX hB) hK) (by omega)

private theorem aux_le_lem_2346 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ aux_sym_6031 a b := by
    unfold aux_sym_6031
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)

private theorem aux_le_lem_2180 {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (aux_le_lem_2180 h m b).trans (h _)

private theorem aux_le_lem_7779 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ aux_sym_6031 a y := by
    unfold aux_sym_6031
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact aux_le_lem_2180 (aux_le_lem_2346 h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))

private theorem aux_le_lem_3967 {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤
    AuxNs4956.auxDef_10304 k := by
  have hS : 1 ≤ AuxNs4956.auxDef_4141 k k + AuxNs4956.auxDef_13275 k +
      AuxNs4956.auxDef_2466 k := by
    have : 0 < AuxNs4956.auxDef_2466 k :=
        by unfold AuxNs4956.auxDef_2466; positivity
    omega
  have h : (k + 1) ^ 2 ≤ AuxNs4956.auxDef_10304 k := by
    unfold AuxNs4956.auxDef_10304
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (AuxNs4956.auxDef_4141     k k +
          AuxNs4956.auxDef_13275 k + AuxNs4956.auxDef_2466     k) := by
            gcongr; omega
  exact le_trans (by nlinarith) h

theorem aux_lem_12454 : auxDef_1277 := by
  unfold auxDef_1277 AuxNs3273 cardDef_79
  intro aux_sym_3035 pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have h_step_54400 : k ≤ AuxNs4956.auxDef_10304 k := (Nat.le_self_pow
      (by norm_num) k).trans (AuxNs4956.aux_le_lem_1225 k)
  have hA := aux_le_lem_3967 hyk
  have aux_sym_8200 : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := aux_sym_3035 (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1)
      (AuxNs4956.auxDef_10304 k) (aux_sym_8200 hι) (aux_sym_8200 hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans h_step_54400))
    (hs.trans (hyk.trans h_step_54400))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (aux_le_lem_8063 hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (aux_le_lem_7779 step y))
  have pos : 0 < AuxNs4956.auxDef_10304 k := by
    unfold AuxNs4956.auxDef_10304 AuxNs4956.auxDef_13275
    positivity
  exact AuxNs4098.aux_lem_31600 hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans hB)) hB

end aux_sym_4781.aux_sym_9190.AuxNs896
