module

public import Proofs.Measure.MeasureZmodLog25
public import Proofs.Measure.MeasureZmodLogLe3
public import Proofs.Measure.MeasureDistLogLe10
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem zmod_log_le_lem_10 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {K P' P : σ → aux_sym_2427} {q q₂ q₃ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ aux_sym_4890 S₁ h_step_27043 aux_sym_2733 s : ℝ} (θ : ℝ≥0) (u : AuxStruct302 w (∀ α, ZMod (q α))),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).AuxNs149 m k₀ k₁) → (∀ α, (P' α).AuxNs149 m k₀ k₁) → (∀ α, (P α).AuxNs149 m k₀ k₁) → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ aux_sym_2733 → aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α) ≤ aux_sym_2733 ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 40 * Real.log sc.T ≤ U) →
    zc ≤ lo → lo + ((c : ℝ) + 60) * Real.log sc.T ≤ U →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, q₃ α ∣ q₂ α) → (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₂ α) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 20 * Real.log sc.T) →
    AuxNs243 u R D o → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η K) u lo U δ →
    (∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → aux_sym_2804 ((aux_sym_1960 θ u).Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (q₂ α) (aux_sym_9581 h η P' α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 u (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (δ' * Real.sqrt (Fintype.card σ))) →
    AuxNs462 u S Λ e₀ →
    AuxStruct74 aux_sym_4890 S₁ h_step_27043 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * (θ + 1) * s * (1 + Real.log (s / h_step_27043)) + 3 ≤ S₁ → D + S₁ ^ 6 * Real.log aux_sym_4890 ≤ aux_sym_4890 / 10 ^ 9 →
    ∃ st : AuxStruct23 w sc h η P q'' (D + 3 * S₁ ^ 6 * Real.log aux_sym_4890) (R + 20 * (θ + 1) * s * (1 + Real.log (s / h_step_27043)) + 3)
        (o + (2 * θ + 8) * h_step_27043)
        (Real.sqrt (sqrtDef_4 sc (∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α)) (Fintype.card σ) aux_sym_2733
          (δ + 3 * aux_sym_7357.aux_decl_302 sc 4) (δ' + 4 * aux_sym_7357.aux_decl_302 sc 4) e₀ Λ S / Fintype.card σ)),
      st.y = aux_decl_105 1 q'' (aux_sym_1960 θ u) ∧
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * aux_sym_7357.aux_decl_302 sc 4) := by
  obtain ⟨aux_sym_3044, hcb⟩ := zmod_log_le_lem_18
  obtain ⟨cc, hcc⟩ := aux_sym_7357.log_nnreal_le_lem_50
  obtain ⟨aux_sym_741, hca⟩ := aux_sym_7357.zmod_log_le_lem_6
  refine ⟨max (max aux_sym_3044 cc) aux_sym_741, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ K P' P q q₂ q₃ q'' Q _ _ _ _ _ R D o δ δ' S Λ e₀ aux_sym_4890 S₁ h_step_27043 aux_sym_2733 s θ u
    hT he hsup h_step_42528 h_step_15539 h_step_19603 hθ hKP h_step_28376 hσ h_step_43695 h_step_16038 h_step_8739 hU hq h_step_15469 h_step_15378 h_step_32625 h_step_45915 h_step_13762 h_step_12558 h_step_35081 h_step_38220
    h_step_3981 hQ aux_sym_8683 h_step_40959 h_step_14260 hle aux_sym_3024 h_step_4520 hs1 hsS h_step_7959 hRS h_step_48966
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_17555 : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ aux_sym_9572
  have h_step_20928 : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun hab => pow_le_pow_right₀ aux_sym_9572 hab
  have hcast : ∀ {x y : ℝ} (n : ℕ), 0 ≤ x → x * sc.T ^ n ≤ y → x ≤ y :=
    fun n hx hxy => le_trans (le_mul_of_one_le_right hx (h_step_17555 n)) hxy
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h_step_22718 : ∀ α, (q₃ α : ℝ) ≤ q₂ α := fun α => hcast _ (Nat.cast_nonneg _) (h_step_12558 α)
  have h_step_34006 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have h1 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (h_step_45915 α)
    have h2 := Real.log_le_log (hpos (q₂ α)) h1
    linarith [hq α]
  have h_step_40326 : ∀ α, Real.log (q₃ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q₃ α)) (h_step_22718 α)).trans (h_step_34006 α)
  have h_step_48888 : ∀ α, zc ≤ Real.log (q₂ α) := fun α =>
    (h_step_35081 α).trans (Real.log_le_log (hpos (q₃ α)) (h_step_22718 α))
  have h_step_45421 : ∀ α, Real.log (Q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [(hQ α).2]
  have h_step_6634 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_step_45421 α).trans hU
  have h_step_26593 : ∀ α, (q₂ α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (hcast 4 (Nat.cast_nonneg _) (h_step_45915 α)) (pow_nonneg aux_sym_4786.le _)) (h_step_3981 α)
  have h_step_37365 : ∀ α, (q₃ α : ℝ) * sc.T ^ cc ≤ q₂ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (h_step_20928 ((le_max_right aux_sym_3044 cc).trans (le_max_left _ _))) (Nat.cast_nonneg _)) (h_step_12558 α)
  have h_step_55402 : ∀ X : σ → aux_sym_2427, (∀ α, (X α).AuxNs149 m k₀ k₁) → ∀ α, (nnrealDef_87 θ X α).AuxNs149 m k₀ k₁ := by
    intro X hX α
    have h_step_6258 := hX α
    simp only [aux_sym_2427.AuxNs149] at h_step_6258 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h_step_6258
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      simp only [nnrealDef_87]
      exact min_le_min_right _ (h1 k hij)
    · intro j k
      simp only [nnrealDef_87]
      exact (min_le_left _ _).trans (h2 j k)
    · intro j k hj
      simp only [nnrealDef_87, h3 j k hj]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
    · intro j k aux_sym_8036
      apply h4 j k
      intro h0
      apply aux_sym_8036
      simp only [nnrealDef_87, h0]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  have h_step_17171 := h_step_55402 P' h_step_15539
  have h_step_26155 : ∀ α, (fun j μ => aux_sym_9581 h η K α j μ - θ) = aux_sym_9581 h η P α := by
    intro α; funext j μ
    simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831]
    split_ifs
    · exact hKP α j _
    · exact zero_tsub θ
  have h_step_14304 : ∀ α, (fun j μ => aux_sym_9581 h η P' α j μ - θ) = aux_sym_9581 h η P α := by
    intro α; funext j μ
    simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831]
    split_ifs
    · exact h_step_28376 α j _
    · exact zero_tsub θ
  have h_step_27231 : ∀ (X : σ → aux_sym_2427) α, aux_sym_9581 h η (nnrealDef_87 θ X) α = fun j μ => min (aux_sym_9581 h η X α j μ) θ := by
    intro X α; funext j μ
    simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831, nnrealDef_87]
    split_ifs
    · rfl
    · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm
  have h_step_19071 := h_step_27231 P'
  have h_step_45631 : ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (aux_sym_9581 h η P' α)) := fun α =>
    (hsup _ (h_step_15539 α)).1 (Q α) (hQ α).1 (h_step_45421 α)
  have h_step_39745 : ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (fun j μ => min (aux_sym_9581 h η P' α j μ) θ)) := fun α => by
    rw [← h_step_19071 α]; exact (hsup _ (h_step_17171 α)).1 (Q α) (hQ α).1 (h_step_45421 α)
  have h_step_34038 : ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (fun j μ => aux_sym_9581 h η P' α j μ - θ)) := fun α => by
    rw [h_step_14304 α]; exact (hsup _ (h_step_19603 α)).1 (Q α) (hQ α).1 (h_step_45421 α)
  have h_step_49711 : ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ZmodDistLogStruct2 w sc n (fun j μ => min (aux_sym_9581 h η P' α j μ) θ), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro α n _ h1 h2
    rw [← h_step_19071 α]
    exact (hsup _ (h_step_17171 α)).2 n h1 h2
  have hex' : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (q₂ α) (aux_sym_9581 h η P' α), aux_sym_7357.ZmodNnrealStruct ζ := fun α =>
    (hsup _ (h_step_15539 α)).2 (q₂ α) (h_step_48888 α) (h_step_34006 α)
  choose ζ' hζ' using hex'
  have h_step_15648 : 0 < aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.aux_decl_302; exact Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_54948 : Real.sqrt (∑ _α : σ, aux_sym_7357.aux_decl_302 sc 4 ^ 2) = aux_sym_7357.aux_decl_302 sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_step_15648.le, mul_comm]
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have h_step_55381 : ∀ X : σ → aux_sym_2427, (∀ α, (X α).AuxNs149 m k₀ k₁) →
      ∀ α, aux_sym_2427.AuxNs149 (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) m k₀ k₁ := by
    intro X hX α
    have h_step_6258 := hX α
    simp only [aux_sym_2427.AuxNs149] at h_step_6258 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h_step_6258
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
    · intro j k
      have hp := h2 j k
      have hm : min (X α j k) θ ≤ 1 := (min_le_left _ _).trans hp
      calc (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
        _ = 1 := by norm_num
    · intro j k hj
      simp [h3 j k hj, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
    · intro j k aux_sym_8036
      apply h4 j k
      intro h0
      apply aux_sym_8036
      simp [h0, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have h_step_44094 : ∀ (X : σ → aux_sym_2427) α, aux_sym_2427.aux_sym_3831 (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (aux_sym_9581 h η X α + fun j μ => min (aux_sym_9581 h η X α j μ) θ) := by
    intro X α; funext j μ
    simp only [aux_sym_2427.aux_sym_3831, aux_sym_9581, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp [min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have h_step_23388 := h_step_55381 P' h_step_15539
  have h_step_4025 := h_step_44094 P'
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q' α) (aux_sym_9581 h η K α)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) (fun m μ => min (aux_sym_9581 h η K α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) (fun m μ => aux_sym_9581 h η K α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α)
          ((1 / 2 : ℝ≥0) • (aux_sym_9581 h η K α + fun m μ => min (aux_sym_9581 h η K α m μ) θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hsup _ (h_step_42528 α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_⟩
    · rw [← h_step_27231 K α]; exact (hsup _ (h_step_55402 K h_step_42528 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [h_step_26155 α]; exact (hsup _ (h_step_19603 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← h_step_44094 K α]; exact (hsup _ (h_step_55381 K h_step_42528 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
  have h_step_30222 : ∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc q' (fun m μ => min (aux_sym_9581 h η K α m μ) θ), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro q' _ h1 h2 α
    rw [← h_step_27231 K α]
    exact (hsup _ (h_step_55402 K h_step_42528 α)).2 q' (h_step_15469.trans h1) h2
  have h_step_21629 : lo + ((aux_sym_741 : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc : (aux_sym_741 : ℝ) ≤ ((max (max aux_sym_3044 cc) aux_sym_741 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have := mul_le_mul_of_nonneg_right hc h_step_8625
    linarith
  have h_step_6553 : ((aux_sym_741 : ℝ) + 30) * Real.log sc.T ≤ U := by
    obtain ⟨α⟩ := (inferInstance : Nonempty σ)
    have hc : (aux_sym_741 : ℝ) ≤ ((max (max aux_sym_3044 cc) aux_sym_741 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h1 : sc.T ^ (max (max aux_sym_3044 cc) aux_sym_741) ≤ (q₂ α : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg aux_sym_4786.le _)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q₃ α)))) (h_step_12558 α)
    have h2 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (h_step_45915 α)
    have h3 : Real.log (sc.T ^ (max (max aux_sym_3044 cc) aux_sym_741)) ≤ Real.log (q α) :=
      Real.log_le_log (pow_pos aux_sym_4786 _) (h1.trans h2)
    rw [Real.log_pow] at h3
    have := mul_le_mul_of_nonneg_right hc h_step_8625
    linarith [hq α]
  have h_step_52030 := hca (p := aux_sym_9581 h η K) hT hσ hU hθ h_step_21629 h_step_6553 u hex h_step_30222 h_step_40959
  have h_step_24404 : (fun α j μ => aux_sym_9581 h η K α j μ - θ) = aux_sym_9581 h η P := by
    funext α; exact h_step_26155 α
  have h_step_25463 : aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) (aux_sym_1960 θ u) lo (U - 10 * Real.log sc.T) (δ + 3 * aux_sym_7357.aux_decl_302 sc 4) :=
    h_step_24404 ▸ h_step_52030
  have h_step_34798 : ∀ α (h_step_44586 : ZmodDistLogStruct2 w sc (q₂ α) (aux_sym_9581 h η P α)), aux_sym_7357.ZmodNnrealStruct h_step_44586 →
      aux_sym_7087 (aux_sym_1960 θ (ζ' α).toAuxStruct302) h_step_44586.toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 4) := by
    intro α
    set N : ℕ := ⌈sc.T ^ 10⌉₊ with hN
    have hN1 : sc.T ^ 10 ≤ (N : ℝ) := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ 2 * sc.T ^ 10 := by
      have := Nat.ceil_lt_add_one (pow_nonneg aux_sym_4786.le 10 : (0 : ℝ) ≤ sc.T ^ 10)
      linarith [h_step_17555 10]
    have h_step_7190 : 0 < N := Nat.ceil_pos.mpr (pow_pos aux_sym_4786 10)
    haveI : NeZero (Q α * N) := ⟨Nat.mul_ne_zero (NeZero.ne _) h_step_7190.ne'⟩
    have h_step_17208 := hpos (Q α)
    have h_step_16365 : (0 : ℝ) < N := by exact_mod_cast h_step_7190
    have h_step_48228 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hN1 h_step_17208.le
    have h_step_33088 : Real.log (N : ℝ) ≤ Real.log 2 + 10 * Real.log sc.T := by
      calc Real.log (N : ℝ) ≤ Real.log (2 * sc.T ^ 10) := Real.log_le_log h_step_16365 hN2
        _ = Real.log 2 + 10 * Real.log sc.T := by
          rw [Real.log_mul (by norm_num) (pow_pos aux_sym_4786 10).ne', Real.log_pow]; push_cast; ring
    have h_step_34751 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) aux_sym_10464
    have h_step_49379 : Real.log ((Q α * N : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
      rw [Nat.cast_mul, Real.log_mul h_step_17208.ne' h_step_16365.ne']
      linarith [(hQ α).2]
    have h_step_43415 : lo ≤ Real.log ((Q α * N : ℕ) : ℝ) := by
      have h_step_20237 : (1 : ℝ) ≤ N := by exact_mod_cast h_step_7190
      rw [Nat.cast_mul, Real.log_mul h_step_17208.ne' h_step_16365.ne']
      linarith [(hQ α).1, Real.log_nonneg h_step_20237]
    have h_step_45909 : Nonempty (w.AuxNs3805 sc (Q α * N) (aux_sym_9581 h η P' α)) :=
      (hsup _ (h_step_15539 α)).1 (Q α * N) h_step_43415 h_step_49379
    have h_step_45384 : Nonempty (w.AuxNs3805 sc (Q α * N) (fun j μ => min (aux_sym_9581 h η P' α j μ) θ)) := by
      rw [← h_step_19071 α]; exact (hsup _ (h_step_17171 α)).1 (Q α * N) h_step_43415 h_step_49379
    have hfH : Nonempty (w.AuxNs3805 sc (Q α)
        ((1 / 2 : ℝ≥0) • (aux_sym_9581 h η P' α + fun j μ => min (aux_sym_9581 h η P' α j μ) θ))) := by
      rw [← h_step_4025 α]; exact (hsup _ (h_step_23388 α)).1 (Q α) (hQ α).1 (h_step_45421 α)
    have h_step_39626 : ∃ h_step_2587 : ZmodDistLogStruct2 w sc (q₂ α)
        ((1 / 2 : ℝ≥0) • (aux_sym_9581 h η P' α + fun j μ => min (aux_sym_9581 h η P' α j μ) θ)), aux_sym_7357.ZmodNnrealStruct h_step_2587 := by
      rw [← h_step_4025 α]; exact (hsup _ (h_step_23388 α)).2 (q₂ α) (h_step_48888 α) (h_step_34006 α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => aux_sym_9581 h η P' α j μ - θ) = b →
        ∀ h_step_44586 : ZmodDistLogStruct2 w sc (q₂ α) b, aux_sym_7357.ZmodNnrealStruct h_step_44586 → aux_sym_7087 (aux_sym_1960 θ (ζ' α).toAuxStruct302) h_step_44586.toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 4) := by
      intro b hb h_step_44586 h_step_25168
      subst hb
      obtain ⟨h_step_8617, h_step_30632⟩ := h_step_49711 α (q₂ α) (h_step_48888 α) (h_step_34006 α)
      exact hcc (w := w) (sc := sc) (q := q₂ α) (q' := q₃ α) (Q := Q α) (a := aux_sym_9581 h η P' α) (θ := θ)
        hT hθ (h_step_13762 α) (h_step_37365 α) (h_step_26593 α) (h_step_6634 α) (h_step_45631 α) (h_step_39745 α) (h_step_34038 α)
        (h_step_49711 α (q₃ α) (h_step_35081 α) (h_step_40326 α)) (Q₂ := Q α * N) h_step_48228 (h_step_49379.trans hU) h_step_45909 h_step_45384 hfH h_step_39626
        (hζ' α) h_step_30632 h_step_25168
    exact key _ (h_step_14304 α)
  have h_step_13603 : ∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (q₂ α) (aux_sym_9581 h η P α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 (aux_sym_1960 θ u) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
        ((δ' + 4 * aux_sym_7357.aux_decl_302 sc 4) * Real.sqrt (Fintype.card σ)) := by
    intro ζ hζ
    have h1 := of_nnreal_lem_453 (hle ζ' hζ') θ
    have h_step_42453 : aux_sym_7087 (aux_sym_1960 θ (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302)) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
        (aux_sym_7357.aux_decl_302 sc 4 * Real.sqrt (Fintype.card σ)) := by
      intro X hX
      rw [eq_of_nnreal_lem_236 θ (fun α => (ζ' α).toAuxStruct302) X hX, ← h_step_54948]
      exact (aux_sym_7087.aux_decl_151 (e := fun _ => aux_sym_7357.aux_decl_302 sc 4) fun α => h_step_34798 α (ζ α) (hζ α)) X hX
    refine aux_lem_29511 (aux_lem_32163 h1 h_step_42453) ?_
    have h0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 * Real.sqrt (Fintype.card σ) := mul_nonneg h_step_15648.le (Real.sqrt_nonneg _)
    have e : (δ' + 4 * aux_sym_7357.aux_decl_302 sc 4) * Real.sqrt (Fintype.card σ) =
        δ' * Real.sqrt (Fintype.card σ) + 4 * (aux_sym_7357.aux_decl_302 sc 4 * Real.sqrt (Fintype.card σ)) := by ring
    rw [e]
    linarith
  have h_step_52098 : 0 < h_step_27043 := lt_of_lt_of_le (one_div_pos.mpr (by linarith [h_step_4520.fld_2679])) h_step_4520.fld_1423
  have h_step_14704 : 0 ≤ 1 + Real.log (s / h_step_27043) := by
    have h1 : 1 ≤ s / h_step_27043 := (one_le_div h_step_52098).mpr (le_trans h_step_4520.fld_2776 hs1)
    have := Real.log_nonneg h1
    linarith
  have h_step_37396 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  have hp1 : 0 ≤ (θ : ℝ) * s * (1 + Real.log (s / h_step_27043)) := mul_nonneg (mul_nonneg h_step_54337 (by linarith)) h_step_14704
  have hp2 : 0 ≤ s * (1 + Real.log (s / h_step_27043)) := mul_nonneg (by linarith) h_step_14704
  have aux_sym_3783 : 20 * ((θ : ℝ) + 1) * s * (1 + Real.log (s / h_step_27043)) =
      20 * ((θ : ℝ) * s * (1 + Real.log (s / h_step_27043))) + 20 * (s * (1 + Real.log (s / h_step_27043))) := by ring
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * s * (1 + Real.log (s / h_step_27043)) + 1 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / h_step_27043)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / h_step_27043))) := by ring
    linarith
  have h_step_34500 : 0 ≤ S₁ ^ 6 * Real.log aux_sym_4890 :=
    mul_nonneg (pow_nonneg (by linarith [h_step_4520.fld_2679]) _) (Real.log_nonneg (by linarith [h_step_4520.fld_1307]))
  have hD : D ≤ aux_sym_4890 / 10 ^ 9 := by linarith
  have hH : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ s ^ 2 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    exact h_step_7959
  have h_step_4107 := log_of_nnreal_card_lem_2 h_step_4520 θ (h_step_37396.trans (by linarith)) hs1 hsS hH hR hR' hD aux_sym_8683
  have h_step_42796 : sc.e ≤ (sc.T ^ aux_sym_3044)⁻¹ := le_trans he (inv_anti₀ (pow_pos aux_sym_4786 _) (h_step_20928 ((le_max_left aux_sym_3044 cc).trans (le_max_left _ _))))
  have hRb : R + 20 * θ * s * (1 + Real.log (s / h_step_27043)) + 1 + 20 * s * (1 + Real.log (s / h_step_27043)) + 2 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / h_step_27043)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / h_step_27043))) := by ring
    have aux_sym_7858 : 20 * s * (1 + Real.log (s / h_step_27043)) = 20 * (s * (1 + Real.log (s / h_step_27043))) := by ring
    linarith
  have h_step_5352 : AuxNs2680 w sc h η m k₀ k₁ lo (U - 10 * Real.log sc.T + 30 * Real.log sc.T) zc := by
    intro X hX
    exact ⟨fun Q' _ h1 h2 => (hsup X hX).1 Q' h1 (by linarith), fun q' _ h1 h2 => (hsup X hX).2 q' h1 (by linarith)⟩
  have h_step_35108 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hqb : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U - 10 * Real.log sc.T := fun α => by
    linarith [hq α]
  have hQb : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
    fun α => ⟨(hQ α).1, by linarith [(hQ α).2]⟩
  obtain ⟨st, h_step_48498, h_step_31786⟩ := hcb (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (P := P) (q := q) (q₂ := q₂) (q'' := q'') (Q := Q)
    (R := R + 20 * θ * s * (1 + Real.log (s / h_step_27043)) + 1) (D := D + S₁ ^ 6 * Real.log aux_sym_4890)
    (o := o + (2 * θ + 3) * h_step_27043) (δ := δ + 3 * aux_sym_7357.aux_decl_302 sc 4) (δ' := δ' + 4 * aux_sym_7357.aux_decl_302 sc 4) (S := S) (Λ := Λ)
    (e₀ := e₀) (aux_sym_4890 := aux_sym_4890) (S₁ := S₁) (h_step_27043 := h_step_27043) (aux_sym_2733 := aux_sym_2733) (s := s)
    (aux_sym_1960 θ u) hT h_step_42796 h_step_5352 h_step_19603 hσ h_step_43695 h_step_16038 h_step_8739 h_step_35108 hqb h_step_32625 h_step_45915 h_step_38220 h_step_3981 hQb h_step_4107 h_step_25463 h_step_14260 h_step_13603
    (of_nnreal_lem_354 θ aux_sym_3024) h_step_4520 hs1 hsS h_step_7959 hRb h_step_48966
  have h_step_31210 : aux_sym_7357.auxDef_10536 sc ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.auxDef_10536 aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_12286 : aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * aux_sym_7357.aux_decl_302 sc 4) := by
    intro Q' _ h1 h2 J
    have h2' : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
      fun α => ⟨(h2 α).1, by linarith [(h2 α).2]⟩
    exact aux_lem_29511 (h_step_31786 Q' h1 h2' J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨{ ζ := st.ζ, good := st.good, y := st.y, rat := ?_, aux_sym_3679 := st.aux_sym_3679 }, h_step_48498, h_step_12286⟩
  have hr := st.rat
  convert hr using 1 <;> ring

end aux_sym_10207.AuxNs200
