module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodFilter21
public import Proofs.Measure.MeasurableMeasureZmodEq12
public import Proofs.Measure.MeasureFilterLog11
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem aux_lem_12066 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : AuxNs3837 K Q) (hK : K' ≤ K) :
    AuxNs3837 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem aux_le_lem_2518 {sc : AuxStruct286} {x ϖ : ℝ} (hx : x ≤ sc.T ^ (1 / 2 : ℝ)) (hϖ : sc.T ≤ ϖ) :
    x / ϖ ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h1 : x / ϖ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by
    rcases le_or_gt x 0 with h0 | h0
    · have : x / ϖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      exact this.trans (by positivity)
    · calc x / ϖ ≤ x / sc.T := div_le_div_of_nonneg_left h0.le aux_sym_4786 hϖ
        _ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by gcongr
  have h2 : sc.T ^ (1 / 2 : ℝ) / sc.T = sc.T ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one aux_sym_4786.ne']
  rw [h2] at h1
  refine h1.trans ?_
  unfold aux_sym_7357.aux_decl_302
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem aux_le_lem_283 {sc : AuxStruct286} (hT : (10 : ℝ) ^ 41 ≤ sc.T) : 10 * aux_sym_7357.aux_decl_302 sc 3 ≤ aux_sym_7357.aux_decl_302 sc 4 := by
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_42554 : (10 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have e1 : ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) = (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (10 : ℝ) ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
        _ ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (10 : ℝ) ≤ ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) := e1 ▸ e2
      _ ≤ sc.T ^ (2 / 81 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  unfold aux_sym_7357.aux_decl_302
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ (2 / 81 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_left h_step_42554 (by positivity)

theorem measurable_log_le_lem_3 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (κ m : ℕ), 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (𝒥 : Set ℝ), MeasurableSet 𝒥 → 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ)) →
    ∀ J : ∀ i, w.AuxNs3805 sc (Q i) (aux_sym_9833.Cone.auxDef_5939 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0))),
      AuxNs207.aux_sym_7087 (nnrealDef_221 ϖ R fun v => nnrealDef_22 (κ := κ) J v)
        (AuxStruct302.smul ((5 * m : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302))
        (aux_sym_7357.aux_decl_302 sc 4) := by
  obtain ⟨-, c₁, h_step_45126⟩ := zmod_dist_le_lem_5
  obtain ⟨c₂, htu⟩ := AuxNs4733.zmod_dist_le_lem_40
  obtain ⟨c₃, hra⟩ := AuxNs4733.log_nnreal_le_lem_28
  refine ⟨0, max (max c₁ c₂) (max c₃ 40), ?_⟩
  intro w sc g h_step_31412 Θ hΘ aux_sym_7601 κ m hm h_step_22233 h_step_14765 ϖ R h_step_3930 h_step_14753 h_step_13195 h_step_42408 Q _ hQ h_step_42729 𝒥 h_step_6528 h_step_15586 J
  unfold AuxNs207.aux_sym_7087
  intro X hX
  have hc₁ : c₁ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc₃ : c₃ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_8919 : 40 ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_17492 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_step_36657 h).trans aux_sym_7601
  have h_step_45884 : sc.T ^ (max (max c₁ c₂) (max c₃ 40)) ≤ g.β := h_step_31412.aux_sym_7415.2.2.2.1
  have h_step_7662 : (100 : ℝ) ≤ g.β := le_trans h_step_49552 (le_trans (le_self_pow₀ aux_sym_9572 (by omega)) h_step_45884)
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_43154 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → AuxNs3837 ((g.β * sc.T) ^ c') Q :=
    fun c' h => aux_lem_12066 hQ (pow_le_pow_right₀ h_step_17974 h)
  have h_step_15874 := h_step_31412.aux_sym_4140
  have hlo : (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) ≤ sc.lo := h_step_31412.aux_sym_7415.2.2.2.2.1
  have h_step_44170 : (1 : ℝ≥0) ≤ ϖ := by
    have : (1 : ℝ) ≤ ϖ := by linarith
    exact_mod_cast this
  have hS := h_step_45126 w sc g (aux_sym_6649.mono h_step_31412 hc₁) Θ hΘ (h_step_17492 c₁ hc₁) κ m hm h_step_22233 h_step_14765 ϖ R h_step_3930 h_step_14753 h_step_13195 h_step_42408 Q
    (h_step_43154 c₁ hc₁) h_step_42729 _ J X hX
  have hU := htu w sc g (aux_sym_6649.mono h_step_31412 hc₂) Θ hΘ (h_step_17492 c₂ hc₂) κ m h_step_22233 h_step_14765 Q _ J X hX
  obtain ⟨hA, hA'⟩ := hra w sc g (aux_sym_6649.mono h_step_31412 hc₃) Θ hΘ (h_step_17492 c₃ hc₃) κ m hm h_step_22233 h_step_14765 ϖ R h_step_3930 h_step_14753
    h_step_13195 h_step_42408 Q (h_step_43154 c₃ hc₃) h_step_42729 _ J X hX
  have hprime : ∀ P ∈ sc.ω.S, (m : ℝ) < ((P : ℕ) : ℝ) ∧
      (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    obtain ⟨h_step_10751, h_step_43370⟩ := sc.aux_sym_7862 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    refine ⟨?_, ?_, h_step_43370⟩
    · have h1 : (m : ℝ) ≤ sc.T := h_step_22233.trans ((le_self_pow₀ h_step_36657 (by omega)).trans aux_sym_7601)
      have h2 : sc.T < g.β * sc.T := by nlinarith
      have h3 : g.β * sc.T ≤ (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) := le_self_pow₀ h_step_17974 (by omega)
      have h4 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast h_step_10751
      linarith
    · calc (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log sc.Y := by
            gcongr
            all_goals exact_mod_cast h_step_43370
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_15874.2.1
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]
      linarith [sc.aux_sym_2272, (div_le_one aux_sym_4786).mpr aux_sym_9572, show 1 / sc.T ≤ 1 from (div_le_one aux_sym_4786).mpr aux_sym_9572]
    exact sc.fld_2523.trans (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) he)
  have aux_sym_1020 : ∀ P ∈ sc.ω.S, ∃ E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      AuxNs1163 sc.τ E (fun α o => ((X o α).val : ℤ)) := by
    intro P hP
    have h_step_43370 := (hprime P hP).2.2
    have hQP : ∀ α : AuxStruct196 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q α.2 := by
      intro α
      have hh := (J α.2).hat
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      linarith
    have h_step_18664 : ∀ α : AuxStruct196 κ m, (0 : ℝ) < Q α.2 := fun α => by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨E, h_step_50981, h_step_42209⟩ := zmod_le_lem_6 (q := fun α : AuxStruct196 κ m => Q α.2)
      (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) (fun α => by
        have h1 := hQP α
        have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α.2 := by nlinarith [h_step_18664 α, sc.aux_sym_3445]
        exact_mod_cast h2)
    refine ⟨E, h_step_50981, fun α => (h_step_42209 α).trans ?_⟩
    rw [div_le_iff₀ (h_step_18664 α)]
    push_cast
    nlinarith [hQP α, h_step_18664 α, sc.aux_sym_3445]
  have h_step_49001 : sc.ω.AuxNs6603 (1 / 8 + 1 / 8) fun P =>
      dist (w.A.auxDef_6224 P ((nnrealDef_221 ϖ R fun v => nnrealDef_22 (κ := κ) J v).Y X))
        (w.A.auxDef_6224 P ((AuxStruct302.smul ((5 * m : ℕ) : ℝ≥0)
          (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302)).Y X)) ≤ 3 * aux_sym_7357.aux_decl_302 sc 3 := by
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hS hU) le_rfl ?_
    rintro P hP ⟨hPs, h_step_32599⟩
    obtain ⟨h_step_44034, h_step_56121, -⟩ := hprime P hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    have h1 := hPs h7 E hE
    have h2 := h_step_32599 h7 E hE
    have h_step_32948 : m < (P : ℕ) := by exact_mod_cast h_step_44034
    have h_step_660 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.pos)
    have h3 := (AuxNs4733.dist_log_le_of_measurable_lem_2 w sc h7 h_step_32948 h_step_44170 h_step_6528 h_step_15586 E hE.1).trans
      (aux_le_lem_2518 ?_ h_step_3930)
    · have h13 := (dist_triangle _ _ _).trans (add_le_add h1 h3)
      have := (dist_triangle_right _ _ _).trans (add_le_add h13 h2)
      linarith
    · rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have h_step_11765 : Θ ^ 10 ≤ sc.T := h_step_17492 10 (by omega)
      have h_step_11874 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Θ ^ 5 = Real.sqrt ((Θ ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h_step_11765)
      have hL : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
        h_step_56121.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
      have h_step_14704 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := by positivity
      have hk : (κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ Θ * (2 * Θ) * Θ ^ 2 := by
        have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have h2 : (m : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by positivity) h_step_22233 2
        gcongr
      have h_step_45680 : Θ * (2 * Θ) * Θ ^ 2 ≤ Θ ^ 5 := by
        have : 0 ≤ Θ ^ 4 := by positivity
        nlinarith
      have h_step_23329 : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
        rw [← Real.rpow_add aux_sym_4786]
        norm_num
      calc (κ : ℝ) * (((m : ℝ) + 1) * (m : ℝ) ^ 2 * sc.n * Real.log ((P : ℕ) : ℝ))
          = ((κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
        _ ≤ Θ ^ 5 * sc.T ^ (1 / 2 : ℝ) := by
            apply mul_le_mul (hk.trans h_step_45680) hL h_step_14704 (by positivity)
        _ ≤ sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) := by gcongr
        _ = sc.T := h_step_23329
  have hG : (100 : ℝ) ≤ sc.G := h_step_49552.trans sc.aux_sym_10381
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_24673 : 0 < sc.ω.Λ := sc.ω.fld_258
  obtain ⟨S, h_step_38171⟩ : ∃ S : ℝ, S = sc.G ^ 10 + 2 := ⟨_, rfl⟩
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℝ, N = sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T)) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [h_step_38171]; positivity
  have aux_sym_6804 : 0 < N := by rw [h_step_50861]; positivity
  have aux_sym_6639 : S ≤ 3 * sc.G ^ 10 := by
    have : (1 : ℝ) ≤ sc.G ^ 10 := one_le_pow₀ aux_sym_4939
    linarith
  have hN' : N ≤ 36002 * sc.G ^ 21 := by
    have e : N = 2 * sc.G ^ 10 + 4000 * S ^ 2 * sc.T := by
      rw [h_step_50861]
      field_simp
      ring
    have h_step_8429 : sc.G ^ 10 ≤ sc.G ^ 21 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have hS2 : S ^ 2 ≤ (3 * sc.G ^ 10) ^ 2 := pow_le_pow_left₀ hS0.le aux_sym_6639 2
    have h1 : 4000 * S ^ 2 * sc.T ≤ 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G := by
      gcongr
      exact sc.aux_sym_10381
    have h2 : 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G = 36000 * sc.G ^ 21 := by ring
    rw [e]
    linarith
  have h_step_34892 : 32 * S * N * sc.T ^ 2 ≤ sc.ω.Λ := by
    have h1 : 32 * S * N * sc.T ^ 2 ≤ 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 := by
      gcongr
      exact sc.aux_sym_10381
    have h2 : 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 = 3456192 * sc.G ^ 33 := by ring
    have h3 : (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 40 := by
      have h7 : (3456192 : ℝ) ≤ sc.G ^ 7 :=
        calc (3456192 : ℝ) ≤ 100 ^ 7 := by norm_num
          _ ≤ sc.G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
      calc (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 7 * sc.G ^ 33 := by gcongr
        _ = sc.G ^ 40 := by ring
    have h4 : sc.G ^ 40 ≤ sc.G ^ (max (max c₁ c₂) (max c₃ 40)) := pow_le_pow_right₀ aux_sym_4939 h_step_8919
    have h5 := h_step_31412.fld_1990
    linarith
  have hK0 : 0 < 4 * N / sc.ω.Λ := by positivity
  have h_step_21803 : sc.G ^ 10 + 2 * (1 / sc.T) ≤ S := by
    have : 1 / sc.T ≤ 1 := (div_le_one aux_sym_4786).mpr aux_sym_9572
    rw [h_step_38171]
    linarith
  have hε : 1 / 8 + 1 / 8 + (sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T))) /
      (4 * N / sc.ω.Λ * sc.ω.Λ) < 1 := by
    rw [← h_step_50861]
    have e : N / (4 * N / sc.ω.Λ * sc.ω.Λ) = 1 / 4 := by
      field_simp
    rw [e]
    norm_num
  have hfin := aux_sym_9833.AuxNs1686.dist_sqrt_le_lem_4 w hA hA' (δ := 1 / sc.T) (S := S) (K := 4 * N / sc.ω.Λ)
    (by positivity) h_step_21803 h_step_21803 hK0 sc.ω h_step_49001 hε
  have hsq : Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ 1 / sc.T := by
    have h1 : 8 * S * (4 * N / sc.ω.Λ) ≤ (1 / sc.T) ^ 2 := by
      calc 8 * S * (4 * N / sc.ω.Λ) = 32 * S * N / sc.ω.Λ := by ring
        _ ≤ 32 * S * N / (32 * S * N * sc.T ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_step_34892
        _ = (1 / sc.T) ^ 2 := by
            field_simp
    calc Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ Real.sqrt ((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  have h_step_22870 : (10 : ℝ) ^ 41 ≤ sc.T := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h_step_15874.1
  have h_step_41751 : (409 : ℝ) / sc.T ≤ aux_sym_7357.aux_decl_302 sc 3 := by
    refine aux_le_lem_2518 ?_ le_rfl
    rw [← Real.sqrt_eq_rpow]
    calc (409 : ℝ) = Real.sqrt (409 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by
          have : (409 : ℝ) ^ 2 ≤ 10 ^ 41 := by norm_num
          linarith)
  have h_step_42554 := aux_le_lem_283 h_step_22870
  have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_7622 : 2 * (100 / sc.T + 100 / sc.T + 4 * (1 / sc.T)) + 1 / sc.T = 409 / sc.T := by
    field_simp
    ring
  linarith

end aux_sym_10207.Filter
