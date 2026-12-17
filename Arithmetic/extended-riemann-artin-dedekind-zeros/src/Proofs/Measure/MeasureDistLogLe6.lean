module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodDistLe52
public import Proofs.Measure.MeasureLogNnrealNeZero
public import Proofs.Measure.MeasureDistNnrealLe12
public import Proofs.Measure.MeasureZmodLogEq
public import Proofs.Measure.MeasureLogNnreal10
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.General.AuxLeLemmas169
public import Proofs.Measure.MeasurableMeasureIntegrableLe73
public import Proofs.General.AuxLeLemmas172

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

namespace MeasureDistNs4

theorem aux_le_lem_6880 {M P m Θ T F ε y2 s2 : ℝ} (aux_sym_7333 : 0 ≤ M) (hP : P ≤ M) (hm0 : 0 ≤ m)
    (hT : 2 ≤ T) (h_step_26114 : M ≤ T) (aux_sym_3785 : ε ≤ 1) (hF0 : 0 ≤ F) (hsq : s2 ≤ M * m)
    (hy2 : y2 ≤ s2 + P * m + ε) (h_step_39541 : F ^ 2 ≤ M * Θ) (h_step_33908 : F ^ 2 ≤ M * (T / 100))
    (h_step_49023 : M = 0 ∨ (1 ≤ M ∧ m * 0.69 + 1 ≤ Θ ∧ m * 0.69 + 1 ≤ T / 100)) :
    1 ≤ M ^ 2 * Θ + 1 ∧ M * F ≤ M ^ 2 * Θ + 1 ∧ F + 1 ≤ 2 * (M ^ 2 * Θ + 1) ∧ F ≤ T ∧
      y2 ≤ 4 * (M ^ 2 * Θ + 1) ∧ y2 ≤ T ^ 2 := by
  have aux_sym_4786 : 0 ≤ T := by linarith
  have aux_sym_2708 : 4 ≤ T ^ 2 := by nlinarith
  have h_step_1237 : P * m ≤ M * m := mul_le_mul_of_nonneg_right hP hm0
  have h_step_7689 : 0 ≤ M * m := mul_nonneg aux_sym_7333 hm0
  rcases h_step_49023 with hM | ⟨hM1, h_step_21315, hTm⟩
  · subst hM
    have aux_sym_4641 : F ^ 2 ≤ 0 := by simpa using h_step_39541
    have h_step_9177 : F = 0 := by nlinarith [sq_nonneg F]
    subst h_step_9177
    refine ⟨by simp, by simp, by norm_num, aux_sym_4786, ?_, ?_⟩
    · simp at hsq h_step_1237; linarith
    · simp at hsq h_step_1237; linarith
  · have h_step_36657 : 1 ≤ Θ := by linarith [mul_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 0.69)]
    have h_step_23845 : 0 ≤ Θ := by linarith
    have h_step_51761 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM1 h_step_36657
    have h_step_24407 : M ≤ M * M := le_mul_of_one_le_left aux_sym_7333 hM1
    have h_step_48200 : M * Θ ≤ M ^  2 * Θ := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right h_step_24407 h_step_23845
    have h_step_50569 : 0 ≤ M * Θ := by linarith
    have h_step_25088 : F ≤ M * Θ := by
      have h2 : F ^ 2 ≤ (M *    Θ) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hF0 h_step_50569 two_ne_zero).1 h2
    have h_step_23986 : F ≤ T := by
      have h2 : F ^ 2 ≤ T ^     2 := by
        have := mul_le_mul_of_nonneg_right h_step_26114 (by linarith : (0 : ℝ) ≤ T / 100)
        nlinarith
      exact (pow_le_pow_iff_left₀ hF0 aux_sym_4786 two_ne_zero).1 h2
    have aux_sym_3307 : M * F ≤ M ^ 2 * Θ := by
      calc M * F ≤ M * (M *     Θ) := mul_le_mul_of_nonneg_left h_step_25088 aux_sym_7333
        _ = M ^ 2 * Θ := by     ring
    have h_step_24035 : M * (m * 0.69) ≤ M * Θ := mul_le_mul_of_nonneg_left (by linarith) aux_sym_7333
    have h_step_23342 : M * m ≤ T *  m := mul_le_mul_of_nonneg_right h_step_26114 hm0
    have h_step_45978 : T * (m * 0.69) ≤ T * (T / 100) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_4786
    refine ⟨by linarith, by     linarith, by linarith, h_step_23986, ?_, ?_⟩
    · nlinarith
    · nlinarith

end MeasureDistNs4

private theorem of_nnreal_lem_198 {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} (hT : (100 : ℝ) ≤ sc.T)
    (h_step_45884 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_step_43816 σ : Type} [Fintype σ] {e : aux_sym_6449 Pl h_step_43816 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : AuxNs5511 c' sc g e st m l L q₀ N Q H) :
    AuxNs5511 c sc g e st m l L q₀ N Q H := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_step_13241 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_54648 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_45884 hcc
  refine { h with aux_sym_3267 := fun α => ?_, fld_374 := fun α => ?_, fld_981 := fun α => ?_, fld_2502 := fun π => ?_ }
  · have h1 := h.aux_sym_3267 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.fld_374 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.fld_981 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.fld_2502 π
    have hH : 0 ≤ H := le_trans zero_le_one h.aux_sym_6723
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

set_option maxHeartbeats 800000 in
theorem log_nnreal_ne_zero_lem_7 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, AuxNs207.auxDef_4804 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ Z : aux_sym_1797 → Box N, AuxNs2909 Z →
      aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N).Y Z) ^ 2 ≤
        nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
          2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
          c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) + (sc.T ^ c₁)⁻¹ := by
  obtain ⟨aux_sym_519, hB⟩ := AuxNs5405.dist_nnreal_lem_3 hS (2 * c₁ + 60)
  obtain ⟨cS, h_step_50624⟩ := log_nnreal_ne_zero_lem_10 hS (2 * c₁ + 60)
  obtain ⟨cN, hN⟩ := AuxNs5731.log_nnreal_ne_zero_lem_6 hS (2 * c₁ + 60)
  obtain ⟨aux_sym_2847, hR⟩ := AuxNs5731.nnreal_le_lem_6 hS (2 * c₁ + 60)
  refine ⟨aux_sym_519 + cS + cN + aux_sym_2847 + 4000000 * (cN + 1) + 2 * cN + 160000 + 4000000, ?_⟩
  intro c hc w sc g h_step_5876 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi h_step_26770 J k ν hν hk h_step_33949
    h_step_11153 σ' hσ1 h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 Θ hΘ Z aux_sym_5944
  obtain ⟨B', h_step_55531⟩ := AuxNs5731.aux_lem_2491 Q Z aux_sym_5944
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.aux_sym_8688
  have aux_sym_799 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ1
  have aux_sym_9449 : (0 : ℝ≥0) < σ' := lt_of_lt_of_le one_pos hσ1
  have h_step_11548 : (1 : ℝ) ≤ lo := le_trans aux_sym_799 h_step_41347
  have hε0 : 0 ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have aux_sym_3785 : (sc.T ^ (2 * c₁ + 60))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨hsq, aux_sym_4448, hPl, h_step_6634⟩ := AuxNs5731.log_card_le_of_nnreal_lem (by omega : 1 ≤ c) hC hsupp h_step_11548 hhi
  have h₀ : ∀ v, dist ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 B') ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N).Y Z ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 B') ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := fun v =>
    hB c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H hC J (ν v) (h_step_11153 v) B' Z h_step_55531
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (σ' : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (σ' : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H hC J (ν v) (h_step_11153 v) _ hρ
  have aux_sym_4595 := h_step_50624 c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H hC lo hi hsupp hhi h_step_26770 J ν hν hk h_step_33949 h_step_11153 σ'
    hσ1 h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_55531
  have hK := aux_sym_7357.dist_le_of_nnreal_lem_75 (by omega : 0 < k) hν hs aux_sym_9449 (R := R)
    (fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v))
    (fun v => auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N)
    (fun V : Box Q × Box N => zmodDef_292 V.1 V.2) aux_lem_29417 (e₀ := (sc.T ^ (2 * c₁ + 60))⁻¹)
    (e₁ := (sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ')
    (o := (sc.T ^ (2 * c₁ + 60))⁻¹) hε0 hε0
    (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) h_step_55531 h₀ aux_sym_4595
  have h_step_607 := AuxNs5731.log_sum_eq_lem_41 w B' Z h_step_55531
  set F : ℝ := √(∑ α, Real.log (Q α)) with h_step_29193
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') = F := by
    rw [h_step_29193, ← h_step_607, Real.sqrt_sq (aux_sym_6881 _)]
  have hK' : dist ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
        (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
      ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N).Y Z ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 B') ≤
      100 * ((sc.T ^ (2 * c₁ + 60))⁻¹ + √((sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * F / σ') +
        √(((sc.T ^ (2 * c₁ + 60))⁻¹ + (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') * (F + 1)) +
        (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') := by
    have hK2 := hK
    rw [h_step_27243] at hK2
    exact hK2
  have h_step_7475 : cN ≤ c := by omega
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_50869 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := h_step_5876.2.2.2.1
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T :=
    one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ h_step_50869) hβ) h_step_50869
  have h_step_33655 : (0 : ℝ) ≤ sc.Y := by
    have h1 := h_step_5876.2.2.2.2.1
    have h2 := sc.aux_le_lem_5434
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := pow_nonneg (by linarith) _
    linarith
  have h_step_27925 : (g.β * sc.T) ^ cN ≤ sc.G := le_trans (pow_le_pow_right₀ h_step_17974 h_step_7475) hG
  have h_step_30753 : ((σ' : ℝ) * sc.G * sc.T) ^ cN ≤ sc.ω.Λ := by
    have aux_sym_4939 : (1 : ℝ) ≤ sc.G := le_trans (one_le_pow₀ h_step_17974) hG
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le aux_sym_799 aux_sym_4939) h_step_50869
    exact le_trans (pow_le_pow_right₀ h1 h_step_7475) hΛ
  obtain ⟨hy1, hy2⟩ := hN cN le_rfl w sc g (aux_sym_9833.AuxNs1240.mono h_step_7475 h_step_5876) h_step_27925 e st m l L q₀ N Q H
    (of_nnreal_lem_198 h_step_7475 h_step_49552 h_step_17974 h_step_33655 hC) lo hi hsupp hhi h_step_26770 J ν hν hk h_step_33949 h_step_11153 σ'
    hσ1 h_step_41347 h_step_16452 h_step_30753 R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_55531
  generalize hX : (AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N).Y Z = aux_sym_10735
    at hK' ⊢
  generalize hY : (AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
    (fun o => zmodDef_292 (B' o) (Z o)) = aux_sym_3429 at hK' hy1 hy2
  generalize h_step_34296 : aux_sym_9505 w.A.toAuxStruct53 B' = aux_sym_6220 at hK'
  have h_step_35581 : aux_sym_2804 aux_sym_10735 ≤ aux_sym_2804 aux_sym_3429 + dist (aux_sym_3429 ⊞₂ aux_sym_6220) (aux_sym_10735 ⊞₂ aux_sym_6220) := by
    have h1 : aux_sym_2804 aux_sym_10735 = dist aux_sym_6220 (aux_sym_10735 ⊞₂ aux_sym_6220) := by rw [aux_sym_7494, dist_eq_lem_127]
    have h2 : aux_sym_2804 aux_sym_3429 = dist aux_sym_6220 (aux_sym_3429 ⊞₂ aux_sym_6220) := by rw [aux_sym_7494, dist_eq_lem_127]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_step_10564 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hΘ α
      _ = Fintype.card σ * Θ := by simp
  have h_step_33816 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_step_11388 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_step_55895 : F ^ 2 = ∑ α, Real.log (Q α) := by rw [← h_step_27243]; exact h_step_607
  have h_step_49023 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ (m : ℝ) * 0.69 + 1 ≤ Θ ∧
      (m : ℝ) * 0.69 + 1 ≤ sc.T / 100) := by
    rcases isEmpty_or_nonempty σ with h_step_44511 | ⟨⟨α₀⟩⟩
    · left
      have := h_step_44511
      simp
    · right
      have h_step_37915 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_step_11388.le hm0
      exact ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, by linarith [(h_step_6634 α₀).trans (hΘ α₀)],
        by linarith [(h_step_6634 α₀).trans (hC.log_fld_21 α₀)]⟩
  obtain ⟨E, h_step_41183⟩ : ∃ E : ℝ, E = (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / (σ' : ℝ) :=
    ⟨_, rfl⟩
  rw [← h_step_41183] at hy1 hy2
  have h_step_4308 : 0 ≤ E := by rw [h_step_41183]; positivity
  have h_step_28653 : 1 ≤ √(σ' : ℝ) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(σ' : ℝ) := Real.sqrt_le_sqrt aux_sym_799
  have h_step_16813 : √(σ' : ℝ) ≤ σ' := by
    have h := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ σ')
    calc √(σ' : ℝ) = √(σ' : ℝ) * 1 := (mul_one _).symm
      _ ≤ √(σ' : ℝ) * √(σ' : ℝ) := mul_le_mul_of_nonneg_left h_step_28653 (Real.sqrt_nonneg _)
      _ = σ' := h
  have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hC.depth
  have hP0 : 0 ≤ 2 * (Fintype.card Pl : ℝ) * (hi ^ 2 * Real.log 2) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))
  have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hmn hP0]
  have h_step_8279 : ((4000000 * (cN + 1) + 2 * cN + 160000 : ℕ) : ℝ) ≤ c := by
    exact_mod_cast (by omega : 4000000 * (cN + 1) + 2 * cN + 160000 ≤ c)
  push_cast at h_step_8279
  have h_step_11206 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
  rcases h_step_49023 with aux_sym_7333 | ⟨hM1, h_step_21315, hTm⟩
  · have aux_sym_4641 : F ^ 2 ≤ 0 := by rw [h_step_55895]; rw [aux_sym_7333] at h_step_10564; linarith
    have h_step_9177 : F = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm aux_sym_4641 (sq_nonneg F))
    have h_step_55647 : (Fintype.card Pl : ℝ) = 0 := le_antisymm (hPl.trans aux_sym_7333.le) (Nat.cast_nonneg _)
    have h_step_27875 : nnrealSumDef_5 sc.n st ≤ 0 := by rw [aux_sym_7333] at hsq; linarith
    have h_step_49081 : 0 ≤ 2 * nnrealSumDef_3 e sc.n st / (k * σ') := div_nonneg (by linarith) (by positivity)
    have aux_sym_4735 : E ≤ cN / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * ((m   : ℝ) + 1) + 1 = 1 := by ring
      rw [h_step_41183, aux_sym_7333, h0, mul_one]
      exact div_le_div_of_nonneg_left h_step_11206 (by linarith) h_step_16813
    have h_step_7906 : nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 0 := by
      have hz : 2 * (Fintype.card   Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 = 0 := by
        rw [h_step_55647]; ring
      rw [hz, add_zero, sub_nonpos]
      exact h_step_27875.trans h_step_49081
    have hfin := AuxNs926.aux_le_lem_10686    (x := aux_sym_2804 aux_sym_10735) (y := aux_sym_2804 aux_sym_3429) (E := E)
      (P₀ := nnrealSumDef_5 sc.n st - 2 *  nnrealSumDef_3 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)
      (M := Fintype.card σ) (F :=   F) (t := σ') (T := sc.T)
      (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      aux_sym_10464 le_rfl rfl aux_sym_799 (aux_sym_6881 _) (aux_sym_6881 _) aux_sym_7333 h_step_9177 h_step_7906 h_step_4308
      (by linarith [hy1]) (by linarith [h_step_35581, hK'])
    have h2 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) ≤ c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * Θ     + 1 = 1 := by ring
      rw [aux_sym_7333, h0, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h3 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) = 2 * (cN / √(σ' : ℝ)) + 160000 / √(σ' : ℝ) := by ring
    linarith [hfin, h1, aux_sym_4735, h2, h3]
  · obtain ⟨α₀⟩ : Nonempty σ :=
      Fintype.card_pos_iff.1 (by exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card σ))
    have hN1 : (1 : ℝ) ≤ N α₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α₀))
    have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
    have h_step_49922 : sc.T ^ c ≤ (Q α₀ : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg aux_sym_4786.le _) hN1) (hC.fld_374 α₀)
    have h_step_8625 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) aux_sym_10464
    have h_step_754 : (c : ℝ) * Real.log sc.T ≤ Real.log (Q α₀) := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos aux_sym_4786 _) h_step_49922
    have h_step_14040 : (c : ℝ) ≤ sc.T / 69 := by
      have h1 := hC.log_fld_21 α₀
      have h2 : (c : ℝ) * 0.69 ≤ (c : ℝ) * Real.log sc.T :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have h_step_9101 : (cN : ℝ) ≤ sc.T / 69 := le_trans (by exact_mod_cast h_step_7475) h_step_14040
    have h_step_47355 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have h_step_34102 : (m : ℝ) + 1 ≤ sc.T := by linarith
    have h_step_23845 : 0 ≤ Θ := by linarith
    have h_step_37854 : 0 ≤ (Fintype.card σ : ℝ) ^ 2 * Θ + 1 := by
      have := mul_nonneg (sq_nonneg (Fintype.card σ : ℝ)) h_step_23845
      linarith
    have h_step_11531 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ 2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) := by
      have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Fintype.card σ : ℝ))
      linarith
    have aux_sym_2947 : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      rw [h_step_41183]
      calc (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / σ'
          ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / σ' := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h_step_11531 h_step_11206
        _ ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg h_step_11206 (by linarith)) (by linarith) h_step_16813
        _ = 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    have aux_sym_3652 : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      aux_sym_2947.trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num) h_step_11206) h_step_37854) h_step_28653)
    obtain ⟨hA1, aux_sym_3307, aux_sym_2568, h_step_33908, hyA, hyT⟩ := MeasureDistNs4.aux_le_lem_6880 (y2 := aux_sym_2804 aux_sym_3429 ^ 2 - E) h_step_47355 hPl hm0
      aux_sym_10464 h_step_26114 aux_sym_3785 hF0 hsq (by linarith [hy2]) (h_step_55895 ▸ h_step_10564) (h_step_55895 ▸ h_step_33816) (Or.inr ⟨hM1, h_step_21315, hTm⟩)
    have h_step_25955 : E ≤ sc.T ^ 4 / 23 := by
      have h_step_24407 : (Fintype.card σ : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h_step_47355 h_step_26114 2
      have h_step_29166 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ sc.T ^ 2 * sc.T + 1 := by
        have := mul_le_mul h_step_24407 h_step_34102 (by positivity) (by positivity)
        linarith
      have aux_sym_4384 : E ≤ (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) := by
        rw [h_step_41183]; exact div_le_self (by positivity) aux_sym_799
      have h5 := mul_le_mul h_step_9101 h_step_29166 (by positivity) (by linarith)
      have aux_sym_2708 : sc.T ^ 1 ≤ sc.T ^ 4 := pow_le_pow_right₀ h_step_50869 (by norm_num)
      rw [pow_one] at aux_sym_2708
      linarith [pow_nonneg aux_sym_4786.le 4]
    have h_step_14595 : aux_sym_2804 aux_sym_3429 ≤ sc.T ^ 2 := by
      have h_step_20334 : (4 : ℝ) ≤ sc.T ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) aux_sym_10464 2
      have h_step_23329 := mul_le_mul_of_nonneg_right h_step_20334 (sq_nonneg sc.T)
      have h4 : aux_sym_2804 aux_sym_3429 ^ 2 ≤ (sc.T ^ 2) ^ 2 := by linarith [hyT, h_step_25955]
      exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 h4
    have hK1 : (1 : ℝ) ≤ (cN : ℝ) + 1 := by linarith
    have h_step_41257 : (Fintype.card σ : ℝ) ^ 2 * Θ + 1 ≤ ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      le_mul_of_one_le_left h_step_37854 hK1
    have hfin := AuxNs926.aux_le_lem_2610 (x := aux_sym_2804 aux_sym_10735) (y := aux_sym_2804 aux_sym_3429)
      (P₀ := nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + E)
      (A := ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) (F := F) (M := Fintype.card σ)
      (t := σ') (T := sc.T) (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      aux_sym_10464 le_rfl rfl aux_sym_799 h_step_47355 hF0 (aux_sym_6881 _) (aux_sym_6881 _) (by linarith) (by linarith) (by linarith) h_step_33908
      (by linarith [hy1]) (by linarith [hyA, aux_sym_3652, mul_nonneg h_step_11206 h_step_37854]) h_step_14595 (by linarith [h_step_35581, hK'])
    have h2 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) ≤
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_right (show 4000000 * ((cN : ℝ) + 1) + 2 * cN ≤ c by linarith) h_step_37854
      linarith
    have h3 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) =
        4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    linarith [hfin, h1, aux_sym_2947, h2, h3]

end aux_sym_10207.AuxNs124
