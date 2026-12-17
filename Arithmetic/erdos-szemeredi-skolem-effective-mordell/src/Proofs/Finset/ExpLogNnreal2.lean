import Proofs.ZMod.ZmodLogFinset
import Proofs.Prime.PrimeLogFinsetLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs1686
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

theorem aux_lem_33444 : finsetDef_195 := by
  intro A d n W j z hz hz'
  have hB := W.aux_sym_9862
  have e : W.t = Real.log W.J := rfl
  rw [e] at hz
  have h_step_41701 : (20 : ℝ) ≤ Real.log W.J := by
    have := hB.fld_360.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : Real.log W.J ^ 2 = Real.log W.J * Real.log W.J := sq _
  have h_step_2179 := mul_le_mul_of_nonneg_right hB.fld_360.1 (by linarith : (0 : ℝ) ≤ Real.log W.J)
  have hC : (W.C : ℝ) * Real.log W.J ≤ z := by linarith
  have h_step_35628 : (0 : ℝ) ≤ W.J := by linarith [hB.aux_sym_1946]
  have h_step_18726 : 0 ≤ z := by nlinarith
  exact W.aux_sym_7346.aux_exists_lem_80 W.hA j hC hz' (aux_sym_1256.aux_lem_12322 h_step_35628 h_step_18726 0)

theorem aux_le_lem_4429 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have h_step_17156 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right h_step_17156 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem le_of_finset_card_lem_9 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < aux_sym_36 J ∧ aux_sym_36 J < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ aux_sym_1256.aux_sym_231 (aux_sym_36 J) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ aux_sym_10288 J Λ ∧ aux_sym_10288 J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨h_step_25833, h_step_21851⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ aux_sym_1256.lo (aux_sym_36 J) l ∧ aux_sym_1256.lo (aux_sym_36 J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold aux_sym_1256.aux_sym_231 at h1
    unfold aux_sym_1256.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h_step_40688 : 0 ≤ aux_sym_1256.aux_sym_197 (aux_sym_36 J) ∧ aux_sym_1256.aux_sym_197 (aux_sym_36 J) ≤ 1 := by
    unfold aux_sym_1256.aux_sym_197
    have hpos : 0 < 1 - aux_sym_36 J / 4 := by linarith
    have hr1 : 1 ≤ (1 + aux_sym_36 J / 2) / (1 - aux_sym_36 J / 4) := by
      rw [one_le_div hpos]; linarith
    have aux_sym_4352 : (1 + aux_sym_36 J / 2) / (1 - aux_sym_36 J / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + aux_sym_36 J / 2) / (1 - aux_sym_36 J / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_step_40688.1, ?_⟩
  calc aux_sym_10288 J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_step_40688.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem aux_le_lem_10156 {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (aux_sym_5952 : 20 ≤ J) (h_step_18726 : 0 ≤ z)
    (hz : z ≤ 2 * J) (h_step_18868 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (h_step_20161 : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h_step_256 : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h_step_256
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ h_step_18868 (by positivity)
  have aux_sym_7858 := mul_le_mul e2 hz h_step_18726 (by positivity)
  have aux_sym_755 : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left h_step_20161 (by positivity)
  have aux_sym_6595 : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have aux_sym_8197 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add aux_sym_755 aux_sym_6595) (by positivity)
  have aux_sym_7635 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have aux_sym_4725 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have aux_sym_5336 := mul_le_mul_of_nonneg_right (aux_le_lem_4429 ht hpb (2 * b + 3) (by omega)) h_step_35628
  have aux_sym_5555 := mul_le_mul_of_nonneg_right (aux_le_lem_4429 ht hpb (b + 2) (by omega)) h_step_35628
  have aux_sym_3657 := aux_le_lem_4429 ht hpb (2 * b + 14) (by omega)
  have h_step_16957 : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem aux_le_lem_3493 {c J : ℝ} (aux_sym_5952 : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem exp_le_of_log_lem_18 {J z : ℝ} {n p : ℕ} (aux_sym_5952 : 20 ≤ J) (ht : 11 * (n : ℝ) + 20 ≤ Real.log J)
    (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have h_step_35628 : 0 < J := by linarith
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_52890 : Real.exp (Real.log J) = J := Real.exp_log h_step_35628
  have h_step_43576 : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have h_step_36780 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) h_step_36780 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, h_step_52890]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ Real.log J * Real.log J :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem aux_le_lem_8397 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have aux_sym_9449 : 0 < t := by linarith
  have h_step_53896 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have aux_sym_9236 := aux_le_lem_4429 ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have aux_sym_5952 : 1 ≤ J := by linarith
  have h_step_16957 : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have h_step_50534 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [h_step_53896]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem aux_lem_17485 : auxDef_6594 := by
  intro aux_sym_7648 A d n W j z hz hz'
  obtain ⟨y, aux_sym_8494, err, ⟨fin, aux_sym_5829⟩, sl⟩ := aux_sym_7648 W j z hz hz'
  have hB := W.aux_sym_9862
  have e : W.t = Real.log W.J := rfl
  simp only [AuxNs1686.aux_sym_7648, AuxNs1686.auxDef_7543, AuxNs1686.auxDef_4589, AuxNs1686.auxDef_10000, e] at hz hz' ⊢
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_32704 : (20 : ℝ) ≤ Real.log W.J := by linarith [hB.fld_360.2.1]
  have h_step_35628 : 0 < W.J := by linarith [hB.aux_sym_1946]
  have h_step_18726 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ aux_sym_10288 W.J W.Λ ∧ aux_sym_10288 W.J W.Λ ≤ 2 * Real.log W.J ^ 2 * Real.log W.J ^ (2 * W.b) :=
    le_of_finset_card_lem_9 (by linarith) (aux_lem_23256 W.aux_sym_7346.aux_sym_9646) W.aux_sym_7346.mem W.aux_sym_7346.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.J := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.fld_360.2.1]
  have hH := aux_le_lem_10156 h_step_32704 hB.fld_723 hB.aux_sym_1946 h_step_18726 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.fld_360.2.2
    hB.fld_1602 hB.fld_24
  have hD := d.aux_sym_3481 fin
  have hsum : ∑ P ∈ primeFinsetDef_13 W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (primeFinsetDef_13 W.J)]
  have hM2 := aux_le_lem_3493 h_step_35628 (card_le_of_log_finset_lem_4 (primeFinsetDef_13 W.J) err sl.aux_sym_4207 (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((primeFinsetDef_13 W.J).filter fun P : Nat.Primes => P.1 ∈ aux_sym_8494).card : ℝ) ≤ aux_sym_8494.card := by
    have hsub : ((primeFinsetDef_13 W.J).filter fun P : Nat.Primes => P.1 ∈ aux_sym_8494).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        aux_sym_8494 := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (primeFinsetDef_13 W.J).filter fun P => P.1 ∈ aux_sym_8494 ∨ W.J⁻¹ ^ 2 < err P, fin, aux_sym_5829, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have aux_sym_1323 : Real.log W.J ^ W.b * Real.log W.J ^ W.C = Real.log W.J ^ (W.b + W.C) := by ring
    have aux_sym_1492 : (Real.log W.J ^ (W.b + 5)) ^ 2 = Real.log W.J ^ (2 * W.b + 10) := by ring
    rw [aux_sym_1323, aux_sym_1492] at h0
    exact h0
  · have hsub : ((primeFinsetDef_13 W.J).filter fun P => P.1 ∈ aux_sym_8494 ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((primeFinsetDef_13 W.J).filter fun P : Nat.Primes => P.1 ∈ aux_sym_8494) ∪ ((primeFinsetDef_13 W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((primeFinsetDef_13 W.J).filter fun P => P.1 ∈ aux_sym_8494 ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((primeFinsetDef_13 W.J).filter fun P : Nat.Primes => P.1 ∈ aux_sym_8494).card : ℝ) +
          (((primeFinsetDef_13 W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.card_fld_2]
  · intro P hP h_step_55255
    have hnot : ¬ (P.1 ∈ aux_sym_8494 ∨ W.J⁻¹ ^ 2 < err P) := fun h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    obtain ⟨-, h1, h2⟩ := aux_le_lem_4185 h_step_35628.le hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, h_step_50981, h_step_36968⟩ := zmod_exp_le_lem_7 z ((P : ℕ) ^ n)
    have h_step_24901 := (h_step_36968 h_step_18726).trans (exp_le_of_log_lem_18 hB.aux_sym_1946 hB.fld_360.2.1 hz h2)
    refine ⟨E, by unfold zmodDef_125; exact ⟨h_step_50981, h_step_24901⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E h_step_50981 h_step_24901).trans
      (aux_le_lem_8397 h_step_32704 hB.fld_723 hB.fld_24 (sl.aux_sym_4207 P) hnot.2)

end aux_sym_5167.E.AuxNs1686
