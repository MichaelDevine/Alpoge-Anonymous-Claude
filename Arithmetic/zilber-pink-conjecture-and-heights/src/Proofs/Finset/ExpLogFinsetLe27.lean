module
public import Proofs.Measure.MeasureExpLogDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_35 (κ : ℕ) (hκ : 10 ≤ κ) :
    ∃ c c' : ℕ, 3 * κ ≤ c ∧ ∀ (m : ℕ) (ℓ : ℝ) (sc : AuxStruct286) (g : aux_sym_6503) (L : ℕ),
      c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc.Y ≤ 4 * sc.lo → AuxNs1240 c' sc g →
      Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
      (m : ℝ) ^ c' ≤ Real.exp (L * g.η) →
      4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η) →
      (m : ℝ) ^ c' ≤ sc.T →
      ∃ (h k : ℕ) (S G : ℝ),
        AuxNs2226 κ sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) ∧
        S ^ 3 ≤ (m : ℝ) ^ c' ∧ sc.τ ≤ aux_sym_358 S ∧ sc.e ≤ ((m : ℝ) ^ 30)⁻¹ ∧
        (∀ aux_sym_9753 : ℕ, sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ aux_sym_9753 → Real.log aux_sym_9753 ≤ m * ℓ ^ 2 →
          AuxNs5372 κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) (2 * m) aux_sym_9753) ∧
        (∀ q : ℕ, sc.Y * (g.β * sc.T) ^ c' ≤ q → Real.log q ≤ m * ℓ ^ 2 →
          AuxNs5372 κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) 1 q) := by
  refine ⟨40 * κ + 2, 10 ^ 7 * κ ^ 3, by omega, ?_⟩
  intro m ℓ sc g L aux_sym_7610 h_step_44469 hn h_step_54713 hR h_step_8188 h_step_20545 h_step_1867 hη h_step_12244 htop hT
  obtain ⟨⟨he, h_step_37521⟩, hK, h_step_27655, h_step_49283, hlo, hΛ, hfl, h_step_12496, h_step_33477⟩ := hR
  set c' := 10 ^ 7 * κ ^ 3 with hc'
  set a := 40 * κ * κ + 40 * κ + 4 with ha
  have aux_sym_969 : 100 ≤ κ * κ := by nlinarith
  have aux_sym_9068 : 1000 ≤ κ * κ * κ := by nlinarith
  have h_step_44016 : c' = 10 ^ 7 * (κ * κ * κ) := by rw [hc']; ring
  have aux_sym_1386 : (40 * κ + 1) * κ ≤ c' := by rw [h_step_44016]; nlinarith
  have aux_sym_5010 : a + (a + 40 * κ) * κ ≤ c' := by rw [h_step_44016, ha]; nlinarith
  have hq3 : 2000 * κ * 1000 ≤ c' := by rw [h_step_44016]; nlinarith
  have hq4 : 40 * κ * 20 ≤ c' := by rw [h_step_44016]; nlinarith
  have h_step_3077 : a + 3 ≤ c' := by nlinarith
  have h_step_1656 : 40 * κ * 3 ≤ c' := by nlinarith
  have h_step_8426 : 40 * κ + 2 + 3 ≤ c' := by nlinarith
  have h_step_40633 : 10 ^ 6 ≤ c' := by rw [h_step_44016]; nlinarith
  have h_step_23666 : 40 * κ * κ ≤ c' := by rw [h_step_44016]; nlinarith
  have h_step_3763 : 40 * κ + 4 ≤ a := by rw [ha]; nlinarith
  have h_step_25517 : 40 * κ * κ ≤ a := by rw [ha]; nlinarith
  have hmN : 10 ^ 6 ≤ m := le_trans h_step_40633 aux_sym_7610
  have hm : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hmN
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_43007 : (m : ℝ) ≤ (m : ℝ) ^ c' := le_self_pow₀ hm1 (by omega)
  have h_step_25893 : (m : ℝ) ≤ sc.T := h_step_43007.trans hT
  have h_step_5798 : ∀ p q : ℕ, p ≤ q → (m : ℝ) ^ p ≤ sc.T ^ q := fun p q hpq =>
    (pow_le_pow_left₀ hm0.le h_step_25893 p).trans (pow_le_pow_right₀ aux_sym_9572 hpq)
  have h_step_18917 : ∀ p : ℕ, p ≤ c' → sc.T ^ p ≤ g.β := fun p hp => (pow_le_pow_right₀ aux_sym_9572 hp).trans h_step_49283
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45916 : (0 : ℝ) < g.β := g.fld_2271
  set B := g.β * sc.T with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have hB0 : (0 : ℝ) < B := by linarith
  have h_step_39657 : sc.T ≤ B := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_9677 : (m : ℝ) ≤ B := h_step_25893.trans h_step_39657
  have h_step_44554 : ∀ p : ℕ, p ≤ c' → B ^ p ≤ B ^ c' := fun p hp => pow_le_pow_right₀ hB1 hp
  have aux_sym_8036 : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.aux_sym_7409
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := aux_sym_8036
  have h_step_40926 : sc.lo ≤ sc.Y := ((sc.aux_sym_7862 P₀ hP₀).1).trans (sc.aux_sym_7862 P₀ hP₀).2
  have h_step_54627 : 0 < sc.lo := lt_of_lt_of_le (by positivity) hlo
  have h_step_47213 : (c' : ℝ) * Real.log B ≤ ℓ := by
    rw [← Real.log_pow]
    calc Real.log (B ^ c') ≤ Real.log sc.Y := Real.log_le_log (by positivity) (hlo.trans h_step_40926)
      _ ≤ ℓ := h_step_8188
  have h_step_55507 : 1 ≤ Real.log B := by
    have h1 : Real.exp 1 ≤ B := by linarith [Real.exp_one_lt_d9, sc.aux_sym_5686]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) h1
  have h_step_41243 : (10 : ℝ) ^ 6 ≤ (c' : ℝ) := by exact_mod_cast h_step_40633
  have h_step_12966 : 200 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left h_step_55507 (by positivity : (0 : ℝ) ≤ c')
    linarith
  have h_step_39531 : ∀ p : ℕ, p ≤ c' → (p : ℝ) * Real.log B ≤ ℓ := fun p hp =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)).trans h_step_47213
  set ev := Real.exp ((L : ℝ) * g.η) with aux_sym_398
  have h_step_12049 : 0 < ev := Real.exp_pos _
  have h_step_51600 : (m : ℝ) ^ c' ≤ ev := h_step_12244
  set wd := g.β * ev * (m : ℝ) ^ (40 * κ + 2) with h_step_40688
  have h_step_45511 : 0 < wd := mul_pos (mul_pos h_step_45916 h_step_12049) (pow_pos hm0 _)
  have h_step_21951 : ev ≤ Real.exp (g.K * g.η) := by
    have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm1)
        (one_le_pow₀ (n := 40 * κ + 2) hm1)
      linarith
    have h2 : g.β * ev ≤ g.β * Real.exp (g.K * g.η) :=
      calc g.β * ev = g.β * ev * 1 := by ring
        _ ≤ g.β * ev * (4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * ((m : ℝ) ^ 2 * wd) := by rw [h_step_40688]; ring
        _ ≤ _ := htop
    exact le_of_mul_le_mul_left h2 h_step_45916
  have h_step_22984 : ev ≤ sc.T := h_step_21951.trans h_step_27655
  have h_step_11472 : 4 * ((m : ℝ) ^ 2 * wd) ≤ B := htop.trans (mul_le_mul_of_nonneg_left h_step_27655 h_step_45916.le)
  set S := (m : ℝ) ^ (40 * κ) with hS
  have hS0 : 0 < S := pow_pos hm0 _
  have h_step_19773 : (m : ℝ) ≤ S := le_self_pow₀ hm1 (by omega)
  have hSB : S ≤ B ^ (40 * κ) := pow_le_pow_left₀ hm0.le h_step_9677 _
  have hX : 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B ^ (40 * κ + 1) :=
    calc 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B * B ^ (40 * κ) :=
          mul_le_mul h_step_11472 hSB hS0.le hB0.le
      _ = B ^ (40 * κ + 1) := by ring
  have hXκ : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ B ^ c' := by
    refine (pow_le_pow_left₀ (by positivity) hX κ).trans ?_
    rw [← pow_mul]
    exact h_step_44554 _ aux_sym_1386
  have h_step_39578 : Real.log S ≤ ℓ := by
    rw [hS, Real.log_pow]
    refine le_trans ?_ (h_step_39531 (40 * κ) (by omega))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm0 h_step_9677) (by positivity)
  set G := B ^ (2000 * κ) with hG
  have h_step_46111 : Real.log G ≤ ℓ := by
    rw [hG, Real.log_pow]
    exact h_step_39531 _ (by omega)
  set k := m ^ a with hk
  have h_step_53081 : (k : ℝ) = (m : ℝ) ^ a := by rw [hk]; push_cast; ring
  have hA1 : m ^ 6 < 2 ^ (Nat.log 2 (m ^ 6) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hA2 : 2 ^ Nat.log 2 (m ^ 6) ≤ m ^ 6 := Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega))
  have aux_sym_5044 : 2 ^ (Nat.log 2 (m ^ 6) + 1) ≤ 2 * m ^ 6 := by rw [pow_succ]; linarith
  refine ⟨Nat.log 2 (m ^ 6) + 1, k, S, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_step_16911 : S ^ κ ≤ (k : ℝ) := by
      rw [h_step_53081, hS, ← pow_mul]
      exact pow_le_pow_right₀ hm1 h_step_25517
    have h_step_5230 : ∀ P ∈ sc.ω.S, (0 : ℝ) < (P : ℝ) := fun P hP =>
      lt_of_lt_of_le h_step_54627 (sc.aux_sym_7862 P hP).1
    exact
      { aux_sym_2732 := ⟨by linarith, by
            rw [hS, hG, ← pow_mul]
            calc (m : ℝ) ^ (40 * κ * 50) ≤ B ^ (40 * κ * 50) := pow_le_pow_left₀ hm0.le h_step_9677 _
              _ = B ^ (2000 * κ) := by ring,
          h_step_46111.trans (h_step_20545.trans h_step_19773), by
            rw [hG, ← pow_mul]
            exact (h_step_44554 _ hq3).trans hΛ⟩
        m_ge := hm
        fld_1188 := h_step_12966
        fld_581 := by
          have h1 : 200 * ℓ ≤ ℓ ^ 2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right h_step_12966 (by linarith)
          calc (200 * ℓ) ^ κ ≤ (ℓ ^ 2) ^ κ := pow_le_pow_left₀ (by linarith) h1 κ
            _ = ℓ ^ (2 * κ) := by rw [← pow_mul]
            _ ≤ ℓ ^ (40 * κ + 2) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ m := h_step_1867
        fld_1405 := hκ
        fld_1307 := le_refl _
        log_fld_50 := h_step_39578
        log_fld_64 := h_step_46111
        log_fld_18 := fun P hP => (Real.log_le_log (h_step_5230 P hP) (sc.aux_sym_7862 P hP).2).trans h_step_8188
        thin := by
          intro P hP
          obtain ⟨h1, h2⟩ := h_step_12496 P hP
          refine ⟨h1, h2.trans ?_⟩
          have hST : S ^ κ ≤ sc.T ^ c' := by
            rw [hS, ← pow_mul]
            exact h_step_5798 _ _ h_step_23666
          have hinv : (sc.T ^ c')⁻¹ ≤ (S ^ κ)⁻¹ := inv_anti₀ (pow_pos hS0 _) hST
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        fld_68 := hXκ.trans (hlo.trans hfl.le)
        fld_479 := hXκ.trans hΛ
        fld_46 := (pow_le_pow_left₀ (by positivity) h_step_11472 4).trans (pow_le_pow_right₀ hB1 (by omega))
        fld_2737 := by
          show (S * ev) ^ κ ≤ g.β
          have h1 : S * ev ≤ sc.T ^ (40 * κ + 1) := by
            rw [pow_succ]
            exact mul_le_mul (h_step_5798 _ _ le_rfl) h_step_22984 h_step_12049.le (by positivity)
          refine (pow_le_pow_left₀ (by positivity) h1 κ).trans ?_
          rw [← pow_mul]
          exact h_step_18917 _ aux_sym_1386
        aux_sym_4204 := h_step_16911
        fld_2049 := by
          show 2 * ((m : ℝ) * wd) ≤ (k : ℝ) * (g.β * ev)
          rw [h_step_53081]
          have h1 : 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) ≤ (m : ℝ) ^ a :=
            calc 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 4) := by ring
              _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm1 h_step_3763
          calc 2 * ((m : ℝ) * wd) = 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [h_step_40688]; ring
            _ ≤ (m : ℝ) ^ a * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        fld_1398 := by
          show 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ev
          rw [h_step_53081]
          calc 8 * (m : ℝ) ^ a * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ a * (m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                  (by positivity)
            _ = (m : ℝ) ^ (a + 3) := by ring
            _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 h_step_3077
            _ ≤ ev := h_step_51600
        fld_1210 := by
          show 6 * ((m : ℝ) ^ 2 * wd) ≤ ev * (g.β * ev)
          have h1 : 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) ≤ ev :=
            calc 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 2 + 3) := by ring
              _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 h_step_8426
              _ ≤ ev := h_step_51600
          calc 6 * ((m : ℝ) ^ 2 * wd) = 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [h_step_40688]; ring
            _ ≤ ev * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        fld_2382 := by
          show (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
          rw [h_step_53081, hS]
          calc (m : ℝ) ^ a * ((m : ℝ) ^ a * (m : ℝ) ^ (40 * κ)) ^ κ
              = (m : ℝ) ^ (a + (a + 40 * κ) * κ) := by ring
            _ ≤ sc.T ^ (a + (a + 40 * κ) * κ) := h_step_5798 _ _ le_rfl
            _ ≤ g.β := h_step_18917 _ aux_sym_5010
        fld_1878 := le_refl _
        top_le := htop
        fld_1681 := hη.trans (inv_anti₀ (pow_pos hm0 _) (pow_le_pow_right₀ hm1 (by omega)))
        aux_sym_10029 := by exact_mod_cast hA1.le
        aux_sym_4136 := by exact_mod_cast aux_sym_5044
        aux_sym_9473 := by
          rcases Nat.eq_zero_or_pos L with h0 | h0
          · exfalso
            have h1 : ev = 1 := by rw [aux_sym_398, h0]; simp
            have h2 : (m : ℝ) ≤ 1 := h_step_43007.trans (h_step_51600.trans h1.le)
            linarith
          · exact h0 }
  · rw [hS, ← pow_mul]
    exact pow_le_pow_right₀ hm1 h_step_1656
  · show sc.τ ≤ S⁻¹ ^ 20
    have he0 := sc.aux_sym_1729
    have h_step_14050 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]
      linarith [sc.aux_sym_2272, (div_le_one aux_sym_4786).mpr aux_sym_9572, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_step_14050 (by norm_num)
      _ ≤ sc.e := div_le_self he0.le aux_sym_9572
      _ ≤ (sc.T ^ c')⁻¹ := he
      _ ≤ (S ^ 20)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [hS, ← pow_mul]
          exact h_step_5798 _ _ hq4
      _ = S⁻¹ ^ 20 := by rw [inv_pow]
  · exact he.trans (inv_anti₀ (by positivity) (h_step_5798 _ _ (by omega)))
  · intro aux_sym_9753 hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have h_step_43370 := (sc.aux_sym_7862 P hP).2
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    refine le_trans ?_ hq
    exact mul_le_mul (pow_le_pow_left₀ hP0 h_step_43370 _) hXκ (by positivity)
      (pow_nonneg (by linarith [h_step_54627, h_step_40926]) _)
  · intro q hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have h_step_43370 := (sc.aux_sym_7862 P hP).2
    refine le_trans ?_ hq
    rw [pow_one]
    exact mul_le_mul h_step_43370 hXκ (by positivity) (by linarith [h_step_54627])

end aux_sym_9833
