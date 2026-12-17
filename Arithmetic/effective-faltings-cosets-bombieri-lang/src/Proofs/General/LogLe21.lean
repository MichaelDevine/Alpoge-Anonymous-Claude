module
public import Proofs.Computability.Computable111
public import Proofs.Finset.LogSqrtFinsetLe3

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164 aux_sym_5167.AuxNs3164.AuxNs2180

namespace AuxNs5812

theorem aux_le_lem_9769 (h_step_30895 : AuxNs5453) (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : NaturalInequalityAtInternal δ K)
    (x a b c d : ℕ) (hn1 : 1 ≤ a ^ 2 * b ^ 3) (hnx : a ^ 2 * b ^ 3 ≤ x)
    (hcd : a ^ 2 * b ^ 3 + 1 = c ^ 2 * d ^ 3) (hb : b ≠ 0) (hd : d ≠ 0) :
    ((b * d : ℕ) : ℝ) ≤ (K * ((2 : ℝ) * x) ^ δ) ^ 2 := by
  have hab := h_step_30895 δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
  have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
    have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
    exact_mod_cast this
  have h_step_38113 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
    have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
    exact_mod_cast this
  have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
    hab.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
  exact aux_le_lem_5628 δ _ _ hδ.le h_step_38113 hB

theorem aux_le_lem_4912 (h_step_36126 : AuxNs5353) (hP : logDef_28) (h_step_30895 : AuxNs5453)
    (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : NaturalInequalityAtInternal δ K) (x : ℕ) (hx : 1 ≤ x) :
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ primeDef_187 n ∧ primeDef_187 (n + 1)}.ncard : ℝ) ≤
      K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have aux_sym_7333 : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le aux_sym_7333
  have h_step_40890 := log_le_lem_86 hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ primeDef_187 n ∧ primeDef_187 (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, h_step_43923⟩
      obtain ⟨a, b, rfl⟩ := h_step_36126 _ hpn
      obtain ⟨c, d, hcd⟩ := h_step_36126 _ h_step_43923
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have h_step_31019 := aux_le_lem_9769 h_step_30895 δ K hδ hK0 hK x a b c d hn1 hnx hcd hb hd
      have h_step_20824 : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans h_step_31019
      have h_step_27621 : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans h_step_31019
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, h_step_20824, Nat.pos_of_ne_zero hd, h_step_27621⟩)
  have h_step_55063 : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ primeDef_187 n ∧ primeDef_187 (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast h_step_40890
  have aux_sym_5417 := log_le_lem_327 δ hδ x hx
  have h_step_43725 : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_14704 : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := h_step_55063
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM aux_sym_6804 aux_sym_7333) aux_sym_5417 h_step_14704 (mul_nonneg aux_sym_7333 aux_sym_7333)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [h_step_43725]; ring

theorem aux_le_lem_15 (j : ℕ) (K : ℝ) :
    K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1) ≤
      16 * K ^ 4 * (10 * j + 11) := by
  have hδ1 : 1 / (5 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have h_step_41701 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) := by positivity
  have h_step_43846 : ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 16 := by
    calc ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h_step_41701 h2 4
      _ = 16 := by norm_num
  have aux_sym_7560 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hinv : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 ≤ 10 * j + 11 := by
    have h_step_17229 : 0 < Real.log 2 := by linarith
    have heq : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) = 5 * ((j : ℝ) + 1) / Real.log 2 := by
      field_simp
    have : 5 * ((j : ℝ) + 1) / Real.log 2 ≤ 10 * ((j : ℝ) + 1) := by
      rw [div_le_iff₀ h_step_17229]
      nlinarith
    rw [heq]
    linarith
  have aux_sym_2065 : 0 ≤ K ^ 4 := by positivity
  have hI0 : 0 ≤ 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  calc K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1)
      ≤ K ^ 4 * 16 * (10 * j + 11) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_step_43846 aux_sym_2065) hinv hI0 (by positivity)
    _ = 16 * K ^ 4 * (10 * j + 11) := by ring

end AuxNs5812

open AuxNs5812 in
theorem aux_lem_28732 : AuxNs5812 := by
  intro h_step_36126 hP h_step_30895 j K x hK hx
  set δ : ℝ := 1 / (5 * ((j : ℝ) + 1)) with h_step_52427
  have hδ : 0 < δ := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hc := aux_le_lem_4912 h_step_36126 hP h_step_30895 δ K hδ hK0 hK x hx
  have h_step_13333 : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [h_step_52427]
    field_simp
    push_cast
    ring
  have hxe : (0 : ℝ) ≤ (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by positivity
  rw [h_step_13333] at hc
  refine hc.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (aux_le_lem_15 j K) hxe

end aux_sym_5167.AuxNs3164.AuxNs3439
