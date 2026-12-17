module

public import Proofs.MvPolynomial.MvpolyExpLog

public section

namespace aux_sym_5167.V.AuxNs1303.AuxNs47

namespace AuxNs5227

theorem aux_le_lem_10521 {M z D e t : ℕ} (hM : 2 ≤ M) (hz : z ≤ M ^ 2 ^ e) (hD : D ≤ 2 ^ 2 ^ t) :
    4 * z ^ D ≤ M ^ 2 ^ (e + 2 ^ t + 1) := by
  have hM1 : 1 ≤ M := by omega
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have h_step_11302 : z ^ D ≤ M ^ 2 ^ (e + 2 ^ t) :=
    calc z ^ D ≤ (M ^ 2 ^ e) ^ D := Nat.pow_le_pow_left hz D
      _ = M ^ (2 ^ e * D) := (pow_mul M _ _).symm
      _ ≤ M ^ (2 ^ e * 2 ^ 2 ^ t) := Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_left _ hD)
      _ = M ^ 2 ^ (e + 2 ^ t) := by rw [pow_add]
  have htwo : 2 ≤ 2 ^ (e + 2 ^ t) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (e + 2 ^ t) := Nat.pow_le_pow_right two_pos (by have := Nat.two_pow_pos t; omega)
  have aux_sym_4200 : 2 + 2 ^ (e + 2 ^ t) ≤ 2 ^ (e + 2 ^ t + 1) := by rw [pow_succ]; omega
  calc 4 * z ^ D ≤ M ^ 2 * M ^ 2 ^ (e + 2 ^ t) := Nat.mul_le_mul h4 h_step_11302
    _ = M ^ (2 + 2 ^ (e + 2 ^ t)) := (pow_add M _ _).symm
    _ ≤ M ^ 2 ^ (e + 2 ^ t + 1) := Nat.pow_le_pow_right hM1 aux_sym_4200

theorem aux_lem_7427 (aux_sym_4697 : AuxNs4506) {a A L : ℕ} (hA : aux_sym_4185 a 3 ≤ A) (hL : 0 < L) {i j : ℕ} (hij : i ≤ j) :
    aux_sym_217 a A L i ≤ aux_sym_217 a A L j :=
  monotone_nat_of_le_succ (fun k => (aux_sym_4697 a A L k hA hL).2.1) hij

theorem aux_le_lem_5351 (a A L m n : ℕ) : ∀ k, m + 1 ≤ auxDef_10465 a A L m n k
  | 0 => le_rfl
  | k + 1 => by
    have ih := aux_le_lem_5351 a A L m n k
    have hs : size (A * (aux_sym_217 a A L (n - k) + aux_sym_4185 a 1)) ≠ 0 := by unfold size; positivity
    rw [auxDef_10465]
    calc m + 1 ≤ auxDef_10465 a A L m n k + 2 := by omega
      _ ≤ (auxDef_10465 a A L m n k + 2) ^ size (A * (aux_sym_217 a A L (n - k) + aux_sym_4185 a 1)) := Nat.le_self_pow hs _
      _ ≤ 2 * (auxDef_10465 a A L m n k + 2) ^ size (A * (aux_sym_217 a A L (n - k) + aux_sym_4185 a 1)) :=
        Nat.le_mul_of_pos_left _ two_pos

theorem aux_le_lem_697 {a A L m n t : ℕ}
    (hD : ∀ k ≤ n, size (A * (aux_sym_217 a A L k + aux_sym_4185 a 1)) ≤ 2 ^ 2 ^ t) :
    ∀ k ≤ n, auxDef_10465 a A L m n k + 2 ≤ (m + 2) ^ 2 ^ (1 + k * (2 ^ t + 1))
  | 0, _ => by
    simp only [auxDef_10465, zero_mul, add_zero, pow_one]
    nlinarith
  | k + 1, hk => by
    have ih := aux_le_lem_697 (m := m) hD k (by omega)
    have key := aux_le_lem_10521 (M := m + 2) (by omega) ih (hD (n - k) (by omega))
    have hpos : 1 ≤ (auxDef_10465 a A L m n k + 2) ^ size (A * (aux_sym_217 a A L (n - k) + aux_sym_4185 a 1)) :=
      Nat.one_le_pow _ _ (by omega)
    have hsum : 1 + k * (2 ^ t + 1) + 2 ^ t + 1 = 1 + (k + 1) * (2 ^ t + 1) := by ring
    rw [auxDef_10465, ← hsum]
    calc 2 * (auxDef_10465 a A L m n k + 2) ^ size (A * (aux_sym_217 a A L (n - k) + aux_sym_4185 a 1)) + 2
        ≤ 4 * (auxDef_10465 a A L m n k + 2) ^ size (A * (aux_sym_217 a A L (n - k) + aux_sym_4185 a 1)) := by linarith
      _ ≤ _ := key

end AuxNs5227

open AuxNs5227 in
theorem aux_lem_2353 : AuxNs5227 := by
  intro aux_sym_4697 h_step_3341 a A L m n X J hA hL hX hn aux_sym_5952 i hi
  have aux_sym_3898 := h_step_3341 a A L n hA hL hn
  have hsize : ∀ k ≤ n, size (A * (aux_sym_217 a A L k + aux_sym_4185 a 1)) ≤ 2 ^ 2 ^ (A * (aux_sym_217 a A L n + aux_sym_4185 a 1)) :=
    fun k hk => by
      unfold size
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (aux_lem_7427 aux_sym_4697 hA hL hk) _)))
  have hc : 0 < aux_sym_4185 a 1 := by unfold aux_sym_4185; positivity
  have h_step_7159 : a + 2 ≤ aux_sym_4185 a 3 := by
    have : 1000 * (a + 1) ≤ aux_sym_4185 a 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h_step_37702 : A ≤ A * (aux_sym_217 a A L n + aux_sym_4185 a 1) := Nat.le_mul_of_pos_right A (by omega)
  have hℓ : n + 2 ≤ 2 ^ (A * (aux_sym_217 a A L n + aux_sym_4185 a 1)) := by
    have := Nat.lt_two_pow_self (n := A * (aux_sym_217 a A L n + aux_sym_4185 a 1))
    omega
  have aux_sym_4200 : 1 + (n - i + 1) * (2 ^ (A * (aux_sym_217 a A L n + aux_sym_4185 a 1)) + 1) ≤ 2 ^ (A ^ (2 * n + 2) * L) := by
    have h1 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self (n := n + 1)
    have h2 : n - i + 1 ≤ n + 1 := by omega
    calc 1 + (n - i + 1) * (2 ^ (A * (aux_sym_217 a A L n + aux_sym_4185 a 1)) + 1)
        ≤ 1 + (n + 1) * (2 ^ (A * (aux_sym_217 a A L n + aux_sym_4185 a 1)) + 1) := by gcongr
      _ ≤ (n + 2) * 2 ^ (A * (aux_sym_217 a A L n + aux_sym_4185 a 1)) := by nlinarith
      _ ≤ 2 ^ (n + 1) * 2 ^ (A * (aux_sym_217 a A L n + aux_sym_4185 a 1)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (A * (aux_sym_217 a A L n + aux_sym_4185 a 1) + n + 1) := by ring
      _ ≤ 2 ^ (A ^ (2 * n + 2) * L) := Nat.pow_le_pow_right two_pos aux_sym_3898
  have aux_sym_8976 := aux_le_lem_5351 a A L m n (n - i)
  refine ⟨by unfold aux_sym_177; omega, by unfold aux_sym_177; omega, ?_, ?_⟩
  · have hr := aux_le_lem_697 (m := m) hsize (n - i) (by omega)
    have key := aux_le_lem_10521 (M := m + 2) (by omega) hr (hsize i hi)
    have hN : 4 * (aux_sym_177 a A L m n i + 2) ^ size (A * (aux_sym_217 a A L i + aux_sym_4185 a 1)) ≤
        (m + 2) ^ size (A ^ (2 * n + 2) * L) := by
      refine key.trans (Nat.pow_le_pow_right (by omega) ?_)
      unfold size
      refine Nat.pow_le_pow_right two_pos (le_trans (le_of_eq ?_) aux_sym_4200)
      ring
    have aux_sym_5417 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc _ ≤ ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) aux_sym_5417
      _ ≤ J := aux_sym_5952
  · intro aux_sym_7472
    have hk : n - i = n - (i + 1) + 1 := by omega
    have aux_sym_969 : n - (n - (i + 1)) = i + 1 := by omega
    unfold aux_sym_177
    rw [hk, auxDef_10465, aux_sym_969]

end aux_sym_5167.V.AuxNs1303.AuxNs47
