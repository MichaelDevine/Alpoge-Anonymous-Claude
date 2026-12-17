module
public import Proofs.Measure.MeasureGaloisNumberField286

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6814
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem number_field_eq_lem_8 (m : ℕ) : NumberField.house (((m : 𝓞 L) : L)) = m := by
  have h := NumberField.house_intCast (K := L) (m : ℤ)
  simpa using h

set_option maxHeartbeats 800000 in
theorem number_field_log_le_of_alg_hom_lem {w : AuxNs1686 L} {c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (hc : 1 ≤ c₂) {N : ℕ}
    (hN : K.AuxNs421 N) (hY : 1 ≤ sc.Y) :
    ∃ N₁ ρ : ℕ, K.Γ ^ 2 ∣ N ∧ K.Γ ^ 2 ∣ N₁ ∧ K.Γ ^ 2 ∣ ρ ∧ 1 < K.Γ ∧ 0 < N / K.Γ ^ 2 ∧ 0 < N₁ / K.Γ ^ 2 ∧
      N₁ ≤ N ∧ K.logCardDef_6 N₁ ∧ K.logCardDef_6 ρ ∧ K.logCardDef_6 (N / K.Γ ^ 2) ∧
      N / K.Γ ^ 2 * K.Γ ≤ 2 * N₁ ∧ ρ * K.Γ ≤ 2 * N₁ ∧
      (Fintype.card w.D : ℝ) * N₁ / N ≤ sc.τ / 4 ∧
      (Fintype.card w.D : ℝ) * (w.aux_sym_9065 * ((w.aux_sym_9065 * (aux_sym_1974 p : ℕ)) * (w.aux_sym_9065 * Fintype.card w.D * ρ))) / N₁ ≤ sc.τ / 4 ∧
      Real.log (1 + NumberField.house (((K.Γ ^ 2 : ℕ) : 𝓞 L) : L)) ≤ sc.T ^ 2 ∧
      Real.log (1 + w.aux_sym_9065 * (aux_sym_1974 p : ℕ)) ≤ sc.T ^ 2 := by
  classical
  obtain ⟨⟨⟨-, h_step_37521⟩, -, -, h_step_49283, h_step_38957, -, -, -, -⟩, -⟩ := K.aux_sym_7415
  have hT := K.T_eq
  have h_step_7433 := K.fld_1559
  have h_step_20093 : K.aux_sym_7801.Y = sc.Y := K.fld_2865.2.2.1
  have hn : K.aux_sym_7801.n = sc.n := K.fld_2865.2.1
  have aux_sym_4786 : K.aux_sym_7801.T = sc.T := K.fld_2865.2.2.2.1
  obtain ⟨aux_sym_6804, hdvd, h_step_35558, h_step_25275⟩ := hN
  rw [h_step_20093, hn, aux_sym_4786] at h_step_35558
  have h_step_49552 := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_45884 : sc.T ≤ g.β := (le_self_pow₀ aux_sym_9572 (by omega)).trans h_step_49283
  have h_step_32618 : aux_sym_5427 ^ 30 ≤ g.β := by rw [← hT]; exact h_step_45884
  have h_step_19941 : aux_sym_5427 ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h_step_49034 : 0 < g.β := g.fld_2271
  have h_step_7662 : 100 ≤ g.β := by linarith
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P0, hP0⟩ := hS
  have h_step_40926 : sc.lo ≤ sc.Y := (sc.aux_sym_7862 P0 hP0).1.trans (sc.aux_sym_7862 P0 hP0).2
  have h_step_47712 : 10000 ≤ g.β * aux_sym_5427 := by
    have h1 : (100 : ℝ) * 100 ≤ g.β * aux_sym_5427 := mul_le_mul h_step_7662 h_step_7433 (by norm_num) (by linarith)
    linarith
  have h_step_14421 : g.β * aux_sym_5427 ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_step_19941 h_step_49034.le
  have h_step_24961 : 1 ≤ g.β * sc.T := by linarith
  have h_step_31605 : g.β * aux_sym_5427 ≤ sc.Y :=
    h_step_14421.trans ((le_self_pow₀ h_step_24961 (by omega)).trans (h_step_38957.trans h_step_40926))
  have h_step_40752 : 1 ≤ sc.Y := hY
  have h_step_8188 : Real.log sc.Y ≤ sc.T := by
    have h0 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_step_40752
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
    exact (le_mul_of_one_le_left h0 hn1).trans sc.log_fld_46
  have h_step_18580 : Real.log (g.β * aux_sym_5427) ≤ sc.T :=
    (Real.log_le_log (by linarith) h_step_31605).trans h_step_8188
  have aux_sym_7114 : (g.β * aux_sym_5427) ^ 3 ≤ (K.Γ : ℝ) := K.fld_2857
  have aux_sym_4670 : (K.Γ : ℝ) ≤ (g.β * aux_sym_5427) ^ 4 := K.fld_1053
  have h_step_26694 : g.β ^ 3 * aux_sym_5427 ^ 3 ≤ (K.Γ : ℝ) := by rw [← mul_pow]; exact aux_sym_7114
  have h_step_35354 : 10000 ≤ (K.Γ : ℝ) :=
    h_step_47712.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans aux_sym_7114)
  have h_step_51548 : 0 < (K.Γ : ℝ) := by linarith
  have h_step_56159 : 0 < K.Γ := by exact_mod_cast h_step_51548
  have h_step_8443 := sc.aux_sym_3445
  have h_step_34208 : 1 ≤ sc.τ * g.β := by
    have h1 := mul_le_mul_of_nonneg_right h_step_37521 h_step_49034.le
    rwa [inv_mul_cancel₀ h_step_49034.ne'] at h1
  have h_step_34544 : g.β ^ 2 * aux_sym_5427 ^ 3 ≤ sc.τ * (K.Γ : ℝ) := by
    calc g.β ^ 2 * aux_sym_5427 ^ 3 ≤ (sc.τ * g.β) * (g.β ^ 2 * aux_sym_5427 ^ 3) :=
          le_mul_of_one_le_left (by positivity) h_step_34208
      _ = sc.τ * (g.β ^ 3 * aux_sym_5427 ^ 3) := by ring
      _ ≤ sc.τ * (K.Γ : ℝ) := mul_le_mul_of_nonneg_left h_step_26694 h_step_8443.le
  have h_step_53749 : 4 ≤ aux_sym_5427 ^ 27 := by
    calc (4 : ℝ) ≤ aux_sym_5427 := by linarith
      _ ≤ aux_sym_5427 ^ 27 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_49435 : 4 * aux_sym_5427 ^ 3 ≤ g.β := by
    calc 4 * aux_sym_5427 ^ 3 ≤ aux_sym_5427 ^ 27 * aux_sym_5427 ^ 3 := by gcongr
      _ = aux_sym_5427 ^ 30 := by ring
      _ ≤ g.β := h_step_32618
  have h_step_44770 : g.β ≤ g.β ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_34892 : 4 * aux_sym_5427 ^ 6 ≤ sc.τ * (K.Γ : ℝ) := by
    calc 4 * aux_sym_5427 ^ 6 = (4 * aux_sym_5427 ^ 3) * aux_sym_5427 ^ 3 := by ring
      _ ≤ g.β * aux_sym_5427 ^ 3 := by gcongr
      _ ≤ g.β ^ 2 * aux_sym_5427 ^ 3 := by gcongr
      _ ≤ sc.τ * (K.Γ : ℝ) := h_step_34544
  have h_step_49417 : 100 ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have h_step_53568 : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have h_step_48520 : w.aux_sym_9065 < (aux_sym_1974 p : ℝ) := K.fld_2791
  have aux_sym_1538 : 1 ≤ Fintype.card w.D := w.card_lem_2
  have hP1 : (1 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by linarith
  have h_step_44540 : (aux_sym_1974 p : ℝ) ≤ aux_sym_5427 := (le_self_pow₀ hP1 (by omega)).trans K.aux_sym_6155
  have h_step_14040 : w.aux_sym_9065 ≤ aux_sym_5427 := by linarith
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ aux_sym_5427 := by linarith
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  generalize h_step_10671 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at h_step_35558
  have hA1 : 1 ≤ A := by
    rw [← h_step_10671]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_40752) (Real.one_le_rpow h_step_24961 (Nat.cast_nonneg _))
  have h_step_7288 : (K.Γ : ℝ) ^ 4 ≤ N := (le_mul_of_one_le_left (by positivity) hA1).trans h_step_35558
  have aux_sym_4939 : (1 : ℝ) ≤ (K.Γ : ℝ) := by linarith
  have h_step_1829 : (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_18710 : (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_6288 : (2 : ℝ) ≤ (K.Γ : ℝ) ^ 2 := by
    have h1 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
    linarith
  have h_step_7190 : (0 : ℝ) < N := by positivity
  obtain ⟨aux_sym_4257, hq3⟩ : ∃ q : ℕ, q = N / K.Γ ^ 3 := ⟨_, rfl⟩
  obtain ⟨aux_sym_9620, hq4⟩ : ∃ q : ℕ, q = N / K.Γ ^ 4 := ⟨_, rfl⟩
  have aux_sym_7858 : (K.Γ : ℝ) ^ 3 * aux_sym_4257 + ((N % K.Γ ^ 3 : ℕ) : ℝ) = N := by
    rw [hq3]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 3)
  have aux_sym_9946 : ((N % K.Γ ^ 3 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 3 := by
    exact_mod_cast Nat.mod_lt N (pow_pos h_step_56159 3)
  have aux_sym_755 : (K.Γ : ℝ) ^ 4 * aux_sym_9620 + ((N % K.Γ ^ 4 : ℕ) : ℝ) = N := by
    rw [hq4]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 4)
  have aux_sym_3185 : ((N % K.Γ ^ 4 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 4 := by
    exact_mod_cast Nat.mod_lt N (pow_pos h_step_56159 4)
  have aux_sym_1252 : (0 : ℝ) ≤ ((N % K.Γ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have aux_sym_8663 : (0 : ℝ) ≤ ((N % K.Γ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_47703 : (1 : ℝ) ≤ aux_sym_9620 := by
    have h1 : (0 : ℝ) < aux_sym_9620 := by
      by_contra h
      have h0 : (aux_sym_9620 : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0] at aux_sym_755
      linarith
    have h2 : 0 < aux_sym_9620 := by exact_mod_cast h1
    exact_mod_cast h2
  have h_step_35174 : ((K.Γ ^ 2 * (aux_sym_4257 + 1) : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1) := by push_cast; ring
  have hρr : ((K.Γ ^ 2 * aux_sym_9620 : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * aux_sym_9620 := by push_cast; ring
  have h_step_24670 : (0 : ℝ) < (K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1) := by positivity
  have h_step_12355 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) = (K.Γ : ℝ) ^ 3 * aux_sym_4257 + (K.Γ : ℝ) ^ 3 := by ring
  have h_step_13577 : (N : ℝ) < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) := by
    rw [h_step_12355]; linarith
  have h_step_22516 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) ≤ N + (K.Γ : ℝ) ^ 3 := by
    rw [h_step_12355]; linarith
  have h_step_45049 : (K.Γ : ℝ) ^ 3 ≤ ((K.Γ : ℝ) - 1) * N := by
    calc (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 3 * (((K.Γ : ℝ) - 1) * (K.Γ : ℝ)) :=
          le_mul_of_one_le_right (by positivity)
            (by have h1 := mul_le_mul (by linarith : (1 : ℝ) ≤ (K.Γ : ℝ) - 1) aux_sym_4939 (by norm_num) (by linarith)
                linarith)
      _ = ((K.Γ : ℝ) - 1) * (K.Γ : ℝ) ^ 4 := by ring
      _ ≤ ((K.Γ : ℝ) - 1) * N := mul_le_mul_of_nonneg_left h_step_7288 (by linarith)
  have h_step_31633 : (K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1) ≤ N := by
    refine le_of_mul_le_mul_left ?_ h_step_51548
    have h1 : ((K.Γ : ℝ) - 1) * N = (K.Γ : ℝ) * N - N := by ring
    linarith
  have h_step_22850 : (K.Γ : ℝ) ^ 2 * aux_sym_9620 * (K.Γ : ℝ) < (K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1) := by
    refine lt_of_mul_lt_mul_left ?_ h_step_51548.le
    have h1 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * aux_sym_9620 * (K.Γ : ℝ)) = (K.Γ : ℝ) ^ 4 * aux_sym_9620 := by ring
    rw [h1]; linarith
  have h_step_20219 : (0 : ℝ) ≤ aux_sym_9620 := Nat.cast_nonneg _
  have h_step_46271 : (K.Γ : ℝ) ^ 2 * aux_sym_9620 ≤ N := by
    have h1 := mul_le_mul_of_nonneg_right h_step_1829 h_step_20219
    linarith
  have h_step_32906 : A ≤ (K.Γ : ℝ) ^ 2 * aux_sym_9620 := by
    have h1 : A < aux_sym_9620 + 1 := by
      by_contra h
      have h2 : (aux_sym_9620 : ℝ) + 1 ≤ A := not_lt.1 h
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos h_step_51548 4).le
      have h4 : ((aux_sym_9620 : ℝ) + 1) * (K.Γ : ℝ) ^ 4 = (K.Γ : ℝ) ^ 4 * aux_sym_9620 + (K.Γ : ℝ) ^ 4 := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right h_step_6288 h_step_20219
    linarith
  have h_step_29914 : A ≤ (K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1) := by
    have h_step_37854 : (0 : ℝ) ≤ A := by linarith
    have h1 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) < (K.Γ : ℝ) ^ 3 * ((aux_sym_4257 : ℝ) + 1) := by
      have h2 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) = A * (K.Γ : ℝ) ^ 4 := by ring
      have h3 : (K.Γ : ℝ) ^ 3 * ((aux_sym_4257 : ℝ) + 1) = (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) := by ring
      rw [h2, h3]; linarith
    have h4 : A * (K.Γ : ℝ) < (aux_sym_4257 : ℝ) + 1 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h5 : A ≤ A * (K.Γ : ℝ) := le_mul_of_one_le_right h_step_37854 aux_sym_4939
    have aux_sym_10106 : (aux_sym_4257 : ℝ) + 1 ≤ (K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have h_step_30714 : ((N / K.Γ ^ 2 : ℕ) : ℝ) = N / (K.Γ : ℝ) ^ 2 := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have h_step_38299 : (K.Γ : ℝ) ^ 2 * (N / (K.Γ : ℝ) ^ 2) = N := by field_simp
  have h_step_51285 : ∀ M : ℕ, 0 < M → A ≤ (M : ℝ) → M ≤ N → K.logCardDef_6 M := by
    intro M hM h_step_32240 hMN
    unfold AuxNs3404.logCardDef_6
    refine ⟨hM.ne', ?_, ?_⟩
    · rw [h_step_20093, hn, aux_sym_4786, h_step_10671]; exact h_step_32240
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have h_step_17939 : (M : ℝ) ≤ N := by exact_mod_cast hMN
      calc (Fintype.card w.D : ℝ) * Real.log M ≤ Fintype.card w.D * Real.log N :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hMr h_step_17939) aux_sym_6653
        _ ≤ aux_sym_5427 := h_step_25275
  have h_step_19101 : K.Γ ^ 2 * (aux_sym_4257 + 1) ≤ N := by
    have h1 : ((K.Γ ^ 2 * (aux_sym_4257 + 1) : ℕ) : ℝ) ≤ N := by rw [h_step_35174]; exact h_step_31633
    exact_mod_cast h1
  have h_step_51486 : K.Γ ^ 2 * aux_sym_9620 ≤ N := by
    have h1 : ((K.Γ ^ 2 * aux_sym_9620 : ℕ) : ℝ) ≤ N := by rw [hρr]; exact h_step_46271
    exact_mod_cast h1
  have hs0 : 0 < N / K.Γ ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_6804) hdvd) (pow_pos h_step_56159 2)
  refine ⟨K.Γ ^ 2 * (aux_sym_4257 + 1), K.Γ ^ 2 * aux_sym_9620, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, ?_, hs0, ?_, h_step_19101,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) < K.Γ by linarith)
  · rw [Nat.mul_div_cancel_left _ (pow_pos h_step_56159 2)]; omega
  · refine h_step_51285 _ (Nat.mul_pos (pow_pos h_step_56159 2) (Nat.succ_pos _)) ?_ h_step_19101
    rw [h_step_35174]; exact h_step_29914
  · refine h_step_51285 _ ?_ ?_ h_step_51486
    · have h1 : (0 : ℝ) < ((K.Γ ^ 2 * aux_sym_9620 : ℕ) : ℝ) := by rw [hρr]; positivity
      exact_mod_cast h1
    · rw [hρr]; exact h_step_32906
  · refine h_step_51285 _ hs0 ?_ (Nat.div_le_self _ _)
    rw [h_step_30714]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h_step_1829 (by linarith : (0 : ℝ) ≤ A)
    linarith
  · have h1 : ((N / K.Γ ^ 2 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (aux_sym_4257 + 1) : ℕ) : ℝ) := by
      rw [h_step_30714, h_step_35174]
      have h2 : (N : ℝ) / (K.Γ : ℝ) ^ 2 * (K.Γ : ℝ) = N / (K.Γ : ℝ) := by field_simp
      rw [h2, div_le_iff₀ h_step_51548]
      have h3 : 2 * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) * (K.Γ : ℝ) =
          (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) + (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) := by ring
      have h4 : 0 < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) := by positivity
      linarith
    exact_mod_cast h1
  · have h1 : ((K.Γ ^ 2 * aux_sym_9620 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (aux_sym_4257 + 1) : ℕ) : ℝ) := by
      rw [hρr, h_step_35174]; linarith
    exact_mod_cast h1
  · rw [h_step_35174, div_le_iff₀ h_step_7190]
    have h_step_21241 : 8 * (Fintype.card w.D : ℝ) ≤ sc.τ * (K.Γ : ℝ) := by
      have h_step_42554 : (2 : ℝ) ≤ aux_sym_5427 ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have h_step_256 : 8 * aux_sym_5427 ≤ 4 * aux_sym_5427 ^ 6 := by
        have h_step_11541 := mul_le_mul_of_nonneg_left h_step_42554 (by linarith : (0 : ℝ) ≤ aux_sym_5427)
        have h12 : aux_sym_5427 * aux_sym_5427 ^ 5 = aux_sym_5427 ^ 6 := by ring
        linarith
      linarith
    refine le_of_mul_le_mul_left ?_ h_step_51548
    calc (K.Γ : ℝ) * ((Fintype.card w.D : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)))
        = (Fintype.card w.D : ℝ) * ((K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1))) := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653
      _ = (8 * (Fintype.card w.D : ℝ)) * N / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * N / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * N) := by ring
  · rw [hρr, h_step_35174, div_le_iff₀ h_step_24670]
    have hnum : (Fintype.card w.D : ℝ) * (w.aux_sym_9065 * ((w.aux_sym_9065 * (aux_sym_1974 p : ℕ)) *
        (w.aux_sym_9065 * Fintype.card w.D * ((K.Γ : ℝ) ^ 2 * aux_sym_9620)))) =
        ((Fintype.card w.D : ℝ) * Fintype.card w.D * w.aux_sym_9065 ^ 3 * (aux_sym_1974 p : ℕ)) * ((K.Γ : ℝ) ^ 2 * aux_sym_9620) := by
      ring
    have h_step_36023 : (Fintype.card w.D : ℝ) * Fintype.card w.D * w.aux_sym_9065 ^ 3 * (aux_sym_1974 p : ℕ) ≤ aux_sym_5427 ^ 6 := by
      have h_step_12493 : (Fintype.card w.D : ℝ) * Fintype.card w.D ≤ aux_sym_5427 * aux_sym_5427 :=
        mul_le_mul h_step_53920 h_step_53920 aux_sym_6653 (by linarith)
      have hc3 : w.aux_sym_9065 ^ 3 ≤ aux_sym_5427 ^ 3 := pow_le_pow_left₀ (by linarith) h_step_14040 3
      calc (Fintype.card w.D : ℝ) * Fintype.card w.D * w.aux_sym_9065 ^ 3 * (aux_sym_1974 p : ℕ)
          ≤ aux_sym_5427 * aux_sym_5427 * aux_sym_5427 ^ 3 * aux_sym_5427 :=
            mul_le_mul (mul_le_mul h_step_12493 hc3 (by positivity) (by positivity)) h_step_44540 (by positivity)
              (by positivity)
        _ = aux_sym_5427 ^ 6 := by ring
    rw [hnum]
    have h_step_22640 : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2 * aux_sym_9620 := by positivity
    refine le_of_mul_le_mul_left ?_ h_step_51548
    calc (K.Γ : ℝ) * (((Fintype.card w.D : ℝ) * Fintype.card w.D * w.aux_sym_9065 ^ 3 * (aux_sym_1974 p : ℕ)) *
          ((K.Γ : ℝ) ^ 2 * aux_sym_9620))
        ≤ (K.Γ : ℝ) * (aux_sym_5427 ^ 6 * ((K.Γ : ℝ) ^ 2 * aux_sym_9620)) := by gcongr
      _ = aux_sym_5427 ^ 6 * ((K.Γ : ℝ) ^ 2 * aux_sym_9620 * (K.Γ : ℝ)) := by ring
      _ ≤ aux_sym_5427 ^ 6 * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) := by gcongr
      _ = (4 * aux_sym_5427 ^ 6) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1)) / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * ((K.Γ : ℝ) ^ 2 * (aux_sym_4257 + 1))) := by ring
  · rw [number_field_eq_lem_8]
    push_cast
    have h1 : 1 + (K.Γ : ℝ) ^ 2 ≤ (g.β * aux_sym_5427) ^ 12 := by
      calc 1 + (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 3 := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (K.Γ : ℝ)) (by positivity : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2)
            have h3 : (K.Γ : ℝ) * (K.Γ : ℝ) ^ 2 = (K.Γ : ℝ) ^ 3 := by ring
            linarith
        _ ≤ ((g.β * aux_sym_5427) ^ 4) ^ 3 := pow_le_pow_left₀ h_step_51548.le aux_sym_4670 3
        _ = (g.β * aux_sym_5427) ^ 12 := by ring
    calc Real.log (1 + (K.Γ : ℝ) ^ 2) ≤ Real.log ((g.β * aux_sym_5427) ^ 12) := Real.log_le_log (by positivity) h1
      _ = 12 * Real.log (g.β * aux_sym_5427) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring
  · have h1 : 1 + w.aux_sym_9065 * (aux_sym_1974 p : ℕ) ≤ (g.β * aux_sym_5427) ^ 2 := by
      have h2 : w.aux_sym_9065 * (aux_sym_1974 p : ℕ) ≤ aux_sym_5427 * aux_sym_5427 := mul_le_mul h_step_14040 h_step_44540 (by linarith) (by linarith)
      have h3 : (2 : ℝ) * (aux_sym_5427 * aux_sym_5427) ≤ (g.β * aux_sym_5427) ^ 2 := by
        have h4 : (g.β * aux_sym_5427) ^ 2 = (g.β * g.β) * (aux_sym_5427 * aux_sym_5427) := by ring
        rw [h4]
        have aux_sym_10106 : (2 : ℝ) ≤ g.β * g.β := by
          have h7 := mul_le_mul h_step_7662 h_step_7662 (by norm_num) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
      have h5 : (1 : ℝ) ≤ aux_sym_5427 * aux_sym_5427 := by
        have h7 := mul_le_mul h_step_7433 h_step_7433 (by norm_num) (by linarith)
        linarith
      linarith
    calc Real.log (1 + w.aux_sym_9065 * (aux_sym_1974 p : ℕ)) ≤ Real.log ((g.β * aux_sym_5427) ^ 2) :=
          Real.log_le_log (by have h2 : 0 ≤ w.aux_sym_9065 * (aux_sym_1974 p : ℕ) := mul_nonneg (by linarith) (by linarith); linarith) h1
      _ = 2 * Real.log (g.β * aux_sym_5427) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6814
