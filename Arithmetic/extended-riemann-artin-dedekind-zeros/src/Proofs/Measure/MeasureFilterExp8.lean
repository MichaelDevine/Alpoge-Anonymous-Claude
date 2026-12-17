module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureFilterExpLe2
public import Proofs.Measure.MeasureZmodFilterLe12
public import Proofs.Measure.MeasureFilterExpLe9
public import Proofs.Measure.MeasureZmodFilterLe20
public import Proofs.Measure.MeasurePrimeFilterLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

def expLogNnrealDef : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C c : ℕ, 8 ≤ C ∧ 2 ≤ c ∧ ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ), kl ≤ i₀ → i₀ + aux_sym_2565 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (AuxStruct196 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (finsetDef_400 𝓔 N) ∧
      (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) 𝓔 N ϖ R) (AuxNs207.nnreal_aux (5 * m : ℝ≥0) id (aux_sym_2578 𝓔 N ϖ R)) (aux_sym_7357.aux_decl_302 sc 6) ∧
        AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (aux_sym_7357.aux_decl_302 sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
            Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
              (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
              (C * m ^ 3 * √(ε * κ) + aux_sym_7357.aux_decl_302 sc 7))

set_option maxHeartbeats 800000 in
theorem aux_lem_7600 (hF : expLogNnrealDef_2) (hH : aux_sym_9833.expNnrealDef_4) : expLogNnrealDef := by
  obtain ⟨aux_sym_10302, cF, hFs⟩ := hF
  obtain ⟨aux_sym_3590, aux_sym_3979, aux_sym_3024⟩ := AuxNs909.exp_log_le_lem_37
  obtain ⟨aux_sym_10572, aux_sym_2847, hrank⟩ := AuxNs909.exp_log_le_lem_72
  obtain ⟨aux_sym_3883, aux_sym_6010, h_step_31725⟩ := AuxNs909.exp_log_eq_zero_lem
  obtain ⟨cN, hmono⟩ := AuxNs909.log_nnreal_le_lem_29
  obtain ⟨h_step_8751, h_step_32456⟩ := AuxNs909.log_le_lem_403 hH
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = aux_sym_10302 + (aux_sym_10572 + aux_sym_3883) * (aux_sym_10302 + 2) + 211 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * A + 210 + aux_sym_3590 + aux_sym_10572 + aux_sym_3883 + aux_sym_10302 + 10 := ⟨_, rfl⟩
  obtain ⟨cr, h_step_36781⟩ : ∃ cr : ℕ, cr = aux_sym_2847 + 10 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 1000 * C + cr + cF + aux_sym_3979 + aux_sym_6010 + cN + 20100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * K₀ + 2 * cN + 40 + h_step_8751 := ⟨_, rfl⟩
  refine ⟨K, fun ce hce => ?_⟩
  obtain ⟨c₂, hsup⟩ := h_step_32456 ce (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = K + c₂ := ⟨_, rfl⟩
  refine ⟨C, c, by omega, by omega, ?_⟩
  intro w sc g h_step_12408 h_step_2235 hG h_step_29810 he hT ε Θ m κ hε aux_sym_3785 hη hκ hm hmn h_step_22233 h_step_14765 h_step_49939 hY hΘ h_step_36125 aux_sym_7601 ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ
    h_step_31036 h_step_9585 N _ hN h_step_33088
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_5876 : ∀ j, j ≤ K → AuxNs1240 j sc g := fun j hj => aux_sym_9833.AuxNs1240.mono hj h_step_12408
  have h_step_12723 : ∀ j, j ≤ c → Θ ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ h_step_36657 hj).trans aux_sym_7601
  have h_step_10953 : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : sc.T ^ c ≤ g.β := h_step_2235.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
    exact one_le_mul_of_one_le_of_one_le (h2.trans h1) aux_sym_9572
  have h_step_26091 : ∀ j, j ≤ c → (g.β * sc.T) ^ j ≤ sc.G := fun j hj => (pow_le_pow_right₀ h_step_10953 hj).trans hG
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := le_trans aux_sym_9572 sc.aux_sym_10381
  have h_step_17740 : ∀ j, j ≤ c → sc.G ^ j ≤ sc.ω.Λ := fun j hj => (pow_le_pow_right₀ aux_sym_4939 hj).trans h_step_29810
  have h_step_27643 : ∀ D : ℕ, D ≤ C → (D : ℝ) ≤ Θ := fun D hD => le_trans (by exact_mod_cast hD) h_step_36125
  have h_step_14675 : Θ ^ (1000 * C) ≤ sc.T := h_step_12723 _ (by omega)
  have h_step_26633 : 4 * Θ ≤ sc.T := by
    have h2 := h_step_12723 2 (by omega)
    nlinarith only [h2, hΘ]
  have h_step_9183 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := AuxNs909.aux_le_lem_7465 (j := 1) (r := 2000) h_step_36657 aux_sym_7601 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_step_4520 := AuxNs909.log_le_lem_326 hΘ aux_sym_7601 (by omega)
  have h_step_40752 : Real.log sc.Y ≤ Θ := by
    rcases le_or_gt (Real.log sc.Y) 0 with h | h
    · linarith
    · have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
      nlinarith only [hn, h, hY]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_28972 : (10 : ℝ) ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hε aux_sym_3785
    norm_num at h
    linarith
  have h_step_53165 : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have h_step_9480 : (1 : ℝ) ≤ κ := le_trans (one_le_pow₀ (by linarith)) h_step_53165
  have h_step_19820 : 1 ≤ ε * (κ : ℝ) := by
    have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h_step_53165 hε.le, h1, h_step_28972]
  have hs1 : (1 : ℝ) ≤ √(ε * κ) := Real.one_le_sqrt.mpr h_step_19820
  have aux_sym_9197 : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have h_step_24126 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_step_9480 hm1
  have h_step_32325 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ h_step_24126
  have h_step_1237 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_9197) h_step_32325
  have h_step_10439 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith only [aux_sym_9197, aux_sym_3785]
  have h_step_10443 : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ ^ 3 := by
    have h1 : (m : ℝ) + 1 ≤ Θ * Θ := by nlinarith only [h_step_22233, hΘ]
    have h2 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ * Θ) := mul_le_mul h_step_14765 h1 (by positivity) (by positivity)
    calc ((κ * (m + 1) : ℕ) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ Θ * (Θ * Θ) := h2
      _ = Θ ^ 3 := by ring
  have hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine h_step_10443.trans ?_
    have h := AuxNs909.aux_le_lem_7465 (j := 3) (r := 1000) h_step_36657 aux_sym_7601 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_step_37502 : sc.T ^ c ≤ N := by
    refine le_trans ?_ hN
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ h_step_10439
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 h_step_32325)
  have hNF : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ aux_sym_9572 hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ (2 * m) := pow_le_pow_right₀ h_step_10439 (by omega)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) h_step_32325
      _ ≤ N := hN
  obtain ⟨𝓔, h_step_34279, hinj, aux_sym_2965, aux_sym_3246⟩ := hFs w sc g (h_step_5876 cF (by omega)) (h_step_26091 cF (by omega)) (h_step_17740 cF (by omega)) hT
    ε Θ m κ hε aux_sym_3785 hη hκ hmn h_step_22233 h_step_14765 h_step_49939 h_step_40752 hΘ (h_step_27643 aux_sym_10302 (by omega)) (h_step_12723 cF (by omega)) ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ h_step_31036 h_step_9585
    N (hNF aux_sym_10302 (by omega) cF m (by omega) le_rfl) h_step_33088 m hm le_rfl
  have hsz' : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    intro x α
    refine (aux_sym_2965 x α).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity))
      (pow_le_pow_right₀ h_step_24126 (by omega)) (by positivity) (by positivity)
    exact_mod_cast (show aux_sym_10302 ≤ C by omega)
  refine ⟨𝓔, h_step_34279, hinj, hsz', fun R hR1 h_step_2433 => ?_⟩
  have h_step_1352 : (ϖ : ℝ) * Θ ^ aux_sym_10302 ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_36657 (by omega)) ϖ.2) hR1
  obtain ⟨h_step_44231, hsupp⟩ := aux_sym_3246 R h_step_1352 h_step_2433
  have h_step_1243 : ∀ j, j ≤ c → sc.T ^ j ≤ N := fun j hj => (pow_le_pow_right₀ aux_sym_9572 hj).trans h_step_37502
  have h_step_42757 := aux_sym_3024 C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (h_step_5876 K₀ (by omega)) hT hε hκ h_step_22233 h_step_14765 hΘ h_step_36125
    (h_step_12723 K₀ (by omega)) hϖ hR1 h_step_2433 hinj hsz' h_step_33088 (h_step_1243 K₀ (by omega))
  refine ⟨h_step_44231, h_step_42757, ?_⟩
  intro N₁ _ hN₁ hN₁' ζ hζ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have aux_sym_799 : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have aux_sym_9449 : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr aux_sym_4786).ne'
  have aux_sym_4050 : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one aux_sym_4786.le
    rw [← ht] at h
    nlinarith only [h, sc.aux_sym_5686]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ aux_sym_4786.le aux_sym_799 a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) aux_sym_4050 a⟩
  have h_step_29161 : ∀ j, j ≤ c → (N₁ : ℝ) * sc.T ^ j ≤ N := by
    intro j hj
    calc (N₁ : ℝ) * sc.T ^ j ≤ (N₁ : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_1237) (pow_le_pow_right₀ aux_sym_9572 hj) (by positivity)
            (by positivity)
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by ring
      _ ≤ N := hN₁
  have h_step_35655 : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N₁ := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ m * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ aux_sym_9572 hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ m := pow_le_pow_right₀ h_step_10439 hr
      _ ≤ N₁ := hN₁'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = N₁ * t ^ (cN + 11) := ⟨_, rfl⟩
  haveI : NeZero Q := ⟨by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ aux_sym_9449)⟩
  have h_step_18382 : ∀ j, j ≤ cN + 11 → (N₁ : ℝ) * sc.T ^ j ≤ Q := by
    intro j hj
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ aux_sym_9572 hj).trans (htp _).1) (by positivity)
  have h_step_6071 : (Q : ℝ) ≤ N₁ * sc.T ^ (2 * (cN + 11)) := by
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have h_step_17581 : (Q : ℝ) * sc.T ^ 10 ≤ N := by
    calc (Q : ℝ) * sc.T ^ 10 ≤ N₁ * sc.T ^ (2 * (cN + 11)) * sc.T ^ 10 := by gcongr
      _ = N₁ * sc.T ^ (2 * (cN + 11) + 10) := by ring
      _ ≤ N := h_step_29161 _ (by omega)
  have h_step_44277 : (Q : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)) h_step_17581
  have h_step_6822 : (N₁ : ℝ) ≤ Q := by simpa using h_step_18382 0 (by omega)
  have h_step_6634 : Real.log Q ≤ Θ := (Real.log_le_log (AuxNs909.aux_lt_lem_1189 Q) h_step_44277).trans h_step_33088
  have h_step_28299 : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) := h_step_6634.trans h_step_9183
  obtain ⟨τ, h_step_20118⟩ : ∃ τ : ℝ, τ = ((κ * (m + 1) : ℕ) : ℝ) / sc.T ^ 11 := ⟨_, rfl⟩
  have h_step_51044 : 0 < sc.T ^ 11 := by positivity
  have h_step_13602 : 0 ≤ τ := by rw [h_step_20118]; positivity
  have h_step_40806 : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ 11 :=
    h_step_10443.trans ((h_step_12723 3 (by omega)).trans (le_self_pow₀ aux_sym_9572 (by norm_num)))
  have hτ₁ : τ ≤ 1 := by rw [h_step_20118]; exact (div_le_one h_step_51044).mpr h_step_40806
  have h_step_55097 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q := by
    rw [h_step_20118, div_mul_eq_mul_div, le_div_iff₀ h_step_51044]
    calc ((κ * (m + 1) * N₁ : ℕ) : ℝ) * sc.T ^ 11 = ((κ * (m + 1) : ℕ) : ℝ) * ((N₁ : ℝ) * sc.T ^ 11) := by
          push_cast; ring
      _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * Q := mul_le_mul_of_nonneg_left (h_step_18382 11 (by omega)) (by positivity)
  have h_step_24743 : τ * Θ ^ C ≤ 1 := by
    rw [h_step_20118, div_mul_eq_mul_div, div_le_one h_step_51044]
    calc ((κ * (m + 1) : ℕ) : ℝ) * Θ ^ C ≤ Θ ^ 3 * Θ ^ C := by gcongr
      _ = Θ ^ (C + 3) := by ring
      _ ≤ sc.T := h_step_12723 _ (by omega)
      _ ≤ sc.T ^ 11 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have hkp := AuxNs909.aux_le_lem_3605 h_step_13602 hτ₁ h_step_24743
  have h_step_36010 : ((10 : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ := by
    have h := h_step_35655 10 (by omega) c m le_rfl le_rfl
    push_cast at h
    exact h
  have h_step_35264 : Real.log N₁ ≤ sc.T / 4 :=
    (Real.log_le_log (AuxNs909.aux_lt_lem_1189 N₁) h_step_6822).trans (by linarith only [h_step_6634, h_step_26633])
  have h_step_1917 : AuxNs909.AuxNs2680 w sc g i₀ kl aux_sym_2565 m Q :=
    hsup c (by omega) w sc g (h_step_5876 h_step_8751 (by omega)) h_step_2235 hG he hT Θ ε i₀ kl aux_sym_2565 m hΘ aux_sym_7601 hY hε aux_sym_3785 h_step_49939 hη aux_sym_8910 h_step_22961 h_step_31036
      h_step_9585 hmn Q (h_step_36010.trans h_step_6822) (by linarith only [h_step_6634, h_step_26633])
  have hsq : AuxNs909.AuxNs2680 w sc g i₀ kl aux_sym_2565 m N₁ :=
    hsup c (by omega) w sc g (h_step_5876 h_step_8751 (by omega)) h_step_2235 hG he hT Θ ε i₀ kl aux_sym_2565 m hΘ aux_sym_7601 hY hε aux_sym_3785 h_step_49939 hη aux_sym_8910 h_step_22961 h_step_31036
      h_step_9585 hmn N₁ h_step_36010 h_step_35264
  have h0 : ∀ h_step_3633 : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc Q (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (h_step_3633 α)) →
      Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := Q)) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
        (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (h_step_3633 α).toAuxStruct302)) ((aux_sym_10302 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ)) :=
    fun h_step_3633 aux_sym_4691 => hsupp Q h_step_17581 ((h_step_35655 aux_sym_10302 (by omega) cF m (by omega) le_rfl).trans h_step_6822)
      (fun α Q₀ _ h₁ h₂ => AuxNs909.nonempty_of_log_lem h_step_22961 le_rfl h_step_1917 α Q₀ h₁ h₂) h_step_3633 aux_sym_4691
  have h_step_40939 := AuxNs909.aux_le_lem_3447 sc 7
  have hbase : 0 ≤ (aux_sym_10302 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) := by positivity
  have hk : ∀ k, k < m → ∀ ζ₂ : ∀ β : AuxStruct196 κ k, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β), (∀ β, aux_sym_7357.ZmodNnrealStruct (ζ₂ β)) →
      Le (auxDef_4222 (k := k) 𝓔 N (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
        (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0)) (AuxStruct302.smul ((4 * m + k : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ₂ β).toAuxStruct302)))
        (((aux_sym_10572 : ℝ) + aux_sym_3883) * ((aux_sym_10302 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) + (m + 1) * aux_sym_7357.aux_decl_302 sc 7)) := by
    intro k aux_sym_9143 ζ₂ hζ₂
    have h_step_18030 : 0 ≤ ((m : ℝ) + 1) * aux_sym_7357.aux_decl_302 sc 7 := by have := h_step_40939.1; positivity
    rcases Nat.eq_zero_or_pos k with rfl | aux_sym_6640
    · have h := h_step_31725 C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (kl := kl) (aux_sym_2565 := aux_sym_2565) (h_step_5876 K₀ (by omega)) hT hε hκ
        h_step_22233 h_step_14765 hΘ h_step_36125 (h_step_12723 K₀ (by omega)) hϖ hR1 h_step_2433 hinj hsz' h_step_33088 (h_step_1243 K₀ (by omega)) h_step_14675 hm
        (h_step_29161 K₀ (by omega)) h_step_42757 ζ₂ hζ₂
      refine AuxNs207.aux_lem_29511 h ?_
      have h_step_48370 : (aux_sym_3883 : ℝ) ≤ (aux_sym_10572 : ℝ) + aux_sym_3883 := le_add_of_nonneg_left (Nat.cast_nonneg aux_sym_10572)
      exact mul_le_mul h_step_48370 (le_add_of_nonneg_left hbase) h_step_18030 (by positivity)
    · have h_step_47240 : (k : ℝ) ≤ m := by exact_mod_cast aux_sym_9143.le
      have h := AuxNs909.nnreal_of_exp_log_lem         hFs hrank (c := c) (K₀ := K₀) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) aux_sym_9197 (h_step_5876 K₀ (by omega)) (h_step_26091 cF (by omega)) (h_step_17740 cF (by omega)) hT hε aux_sym_3785 hη hκ h_step_9480 hmn
        h_step_22233 h_step_14765 h_step_49939 h_step_40752 hΘ h_step_36125 (h_step_12723 K₀ (by omega)) h_step_14675 aux_sym_8910 h_step_22961 hϖ h_step_31036 h_step_9585 hinj hsz' h_step_33088 (h_step_1243 K₀ (by omega)) hR1 h_step_2433
        h_step_42757 hN₁ (h_step_35655 aux_sym_10302 (by omega) cF k (by omega) aux_sym_9143.le) hsq aux_sym_6640 aux_sym_9143 ζ₂ hζ₂
      refine AuxNs207.aux_lem_29511 h ?_
      have aux_sym_8794 : (aux_sym_10572 : ℝ) ≤ (aux_sym_10572 : ℝ) + aux_sym_3883 := le_add_of_nonneg_right (Nat.cast_nonneg aux_sym_3883)
      exact mul_le_mul aux_sym_8794 (by gcongr) (by positivity) (by positivity)
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc Q (AuxNs909.nnrealDef_218 g i₀ kl aux_sym_2565 m m α.2), ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₁ α) := by
    choose ζ₁ hζ₁ using fun α : AuxStruct196 κ m => AuxNs909.aux_exists_lem_363 (kl := kl) h_step_22961 h_step_1917 m α.2
    exact ⟨ζ₁, hζ₁⟩
  have h_step_51110 := AuxNs909.nnreal_le_of_log_finset_lem hmn h_step_22961 hT h_step_4520 hcard h_step_1917 hsq (h_step_18382 10 (by omega)) h_step_28299 h_step_42757 h_step_13602 hτ₁ h_step_55097
    h0 hk m le_rfl ζ₁ hζ₁
  have hfin := hmono hT hmn h_step_22961 h_step_4520 h_step_1917 (h_step_18382 cN (by omega)) h_step_28299 ζ₁ ζ hζ₁ hζ h_step_51110 h_step_42757 h_step_13602 hτ₁ h_step_55097
  refine AuxNs207.aux_lem_29511 hfin ?_
  have h_step_24773 := AuxNs909.aux_le_lem_1483 (sc := sc) (k := 6) (by norm_num)
  have aux_sym_5187 := AuxNs909.aux_le_lem_1483 (sc := sc) (k := 2) (by norm_num)
  have h_step_7413 := (AuxNs909.aux_le_lem_3447 sc 6).1
  have h_step_35304 := (AuxNs909.aux_le_lem_3447 sc 2).1
  have h_step_39874 : √((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [h_step_9480, hm1]
    have h3 : Θ ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
      have h := AuxNs909.aux_le_lem_7465 (j := 3) (r := 2000) h_step_36657 aux_sym_7601 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    calc √((κ * (m + 1) : ℕ) : ℝ) ≤ √(((κ * (m + 1) : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx1])
      _ = ((κ * (m + 1) : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      _ ≤ Θ ^ 3 := h_step_10443
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := h3
  have aux_sym_10106 : aux_sym_7357.aux_decl_302 sc 6 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h_step_39874 h_step_7413.le).trans h_step_24773
  have h2 : aux_sym_7357.aux_decl_302 sc 2 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h_step_39874 h_step_35304.le).trans aux_sym_5187
  have h_step_44824 : 2 * (aux_sym_10302 : ℝ) + 2 * ((aux_sym_10572 : ℝ) + aux_sym_3883) * ((aux_sym_10302 : ℝ) + 2) + 632 ≤ C := by
    have h : 2 * aux_sym_10302 + 2 * (aux_sym_10572 + aux_sym_3883) * (aux_sym_10302 + 2) + 632 ≤ C := by
      rw [hC, hA]
      linarith only []
    exact_mod_cast h
  exact AuxNs909.aux_le_lem_4284 h_step_44824 hm1 hs1 h_step_40939.1.le h_step_40939.2 (by positivity) aux_sym_10106 (by positivity) h2 (Real.sqrt_nonneg _) hkp

end aux_sym_10207.AuxNs77
