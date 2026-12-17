module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.ZMod.Zmod
public import Proofs.Measure.MeasureNnreal15
public import Proofs.Measure.MeasureExpLogEq5
public import Proofs.ZMod.ZmodFinsetCardLe8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs3225

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem zmod_log_le_lem_19 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → aux_sym_2427} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ aux_sym_4890 S₁ h_step_27043 s : ℝ} (θ : ℝ≥0) (u : AuxStruct302 w (∀ α, ZMod (q α))),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).AuxNs149 m k₀ k₁) → (∀ α, (P' α).AuxNs149 m k₀ k₁) → (∀ α, (P α).AuxNs149 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.AuxNs3805 sc (q α) (aux_sym_9581 h η K α),
      aux_sym_7087 u (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (ε * Real.sqrt (Fintype.card σ))) →
    AuxNs243 u R D o → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η K) u lo U δ →
    (∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (q₁ α) (aux_sym_9581 h η P' α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 u (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AuxNs462 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    AuxStruct74 aux_sym_4890 S₁ h_step_27043 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ aux_sym_4890 / 10 ^ 9 →
    (∀ h_step_42203 : ∀ i, ZmodDistLogStruct2 w sc (q₃ i) (aux_sym_9581 h η P i), (∀ i, aux_sym_7357.ZmodNnrealStruct (h_step_42203 i)) →
        Le zmodDef_186 (aux_sym_7357.auxDef_6047 θ qx u) (AuxStruct302.aux_decl_151 fun i => (h_step_42203 i).toAuxStruct302)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * aux_sym_406 ((sc.T ^ 9)⁻¹) S +
              aux_sym_7357.aux_decl_302 sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨cc, hcc⟩ := aux_sym_7357.aux_le_lem_5506
  refine ⟨max cc 4, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _
    R D o ε δ δ₁ S Λ e₀ aux_sym_4890 S₁ h_step_27043 s θ u
    hT _ hsup _ h_step_15539 h_step_19603 hθ₀ hθ _ h_step_28376 h_step_22632 hU hlo _ aux_sym_10234 h_step_51167 aux_sym_1439 h_step_14307 hq₁ h_step_22324 h_step_43295 h_step_19041
    _ _ _ _ _ hle aux_sym_3024 h_step_36126 h_step_16150 _ _ _ _ _ _ h_step_42203 h_step_17898
  have h_step_17854 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10141 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have aux_sym_1930 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hn : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_step_8279 : 4 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_20793 : cc ≤ c := le_trans (le_max_left _ _) hc
  obtain ⟨Q₀, Q₂, h_step_53933, h_step_25665, h_step_40118, h_step_25562, h_step_5584, h_step_47057⟩ := log_le_lem_417 h_step_17854 q hlo h_step_51167
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_step_53933 α).ne'⟩
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(h_step_25665 α).ne'⟩
  have h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_step_5584 α).2.trans hU
  have h_step_24580 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_step_47057 α).2.trans hU
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => by exact_mod_cast NeZero.pos r
  have h_step_52403 : ∀ {x y : ℝ}, 0 ≤ x → x * sc.T ^ 10 ≤ y → x ≤ y := fun hx hxy =>
    le_trans (le_mul_of_one_le_right hx h_step_53901) hxy
  have h_step_10218 : ∀ α, (q₁ α : ℝ) ≤ q α := fun α => h_step_52403 (hpos _).le (hq₁ α)
  have h_step_20977 : ∀ α, (q₁' α : ℝ) ≤ q₁ α := fun α => h_step_52403 (hpos _).le (h_step_43295 α)
  have h_step_31138 : ∀ α, (q₃ α : ℝ) ≤ q₁' α := fun α =>
    le_trans (le_mul_of_one_le_right (hpos _).le (one_le_pow₀ aux_sym_9572)) (h_step_19041 α)
  have h_step_24412 : ∀ α, (q α : ℝ) ≤ Q₀ α := fun α => by exact_mod_cast h_step_40118 α
  have h_step_2927 : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hq₁ α).trans (h_step_24412 α)
  have h_step_37218 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α =>
    (mul_le_mul_of_nonneg_right (h_step_20977 α) (by positivity)).trans (h_step_2927 α)
  have h_step_31422 : ∀ α, (q₁' α : ℝ) * sc.T ^ 4 ≤ q₁ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (hpos _).le) (h_step_43295 α)
  have h_step_54979 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_51167 α]
  have h_step_55207 : ∀ α, zc ≤ Real.log (q₁' α) := fun α =>
    (aux_sym_1439 α).trans (Real.log_le_log (hpos _) (h_step_31138 α))
  have h_step_49567 : ∀ α, Real.log (q₁' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) ((h_step_20977 α).trans (h_step_10218 α))).trans (h_step_54979 α)
  have h_step_21311 : ∀ α, zc ≤ Real.log (q₁ α) := fun α =>
    (h_step_55207 α).trans (Real.log_le_log (hpos _) (h_step_20977 α))
  have h_step_3554 : ∀ α, Real.log (q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) (h_step_10218 α)).trans (h_step_54979 α)
  have h_step_52136 : ∀ (g : ℝ≥0 → ℝ≥0), g 0 = 0 → Monotone g → (∀ x, x ≤ 1 → g x ≤ 1) → ∀ α,
      (∀ (r : ℕ) [NeZero r], lo ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        Nonempty (w.AuxNs3805 sc r fun j μ => g (aux_sym_9581 h η P' α j μ))) ∧
      ∀ (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        ∃ ζ : ZmodDistLogStruct2 w sc r (fun j μ => g (aux_sym_9581 h η P' α j μ)), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro g hg0 hgm hg1 α
    have := hsup _ (aux_lem_17604 (h_step_15539 α) g hg0 hgm hg1)
    rw [eq_of_nnreal_lem_147 _ h η g hg0] at this
    exact this
  have aux_sym_935 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      (∃ ζ : ZmodDistLogStruct2 w sc r f, aux_sym_7357.ZmodNnrealStruct ζ) → ∃ ζ : ZmodDistLogStruct2 w sc r g, aux_sym_7357.ZmodNnrealStruct ζ := by
    rintro r _ f g rfl hf
    exact hf
  have h_step_13910 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      Nonempty (w.AuxNs3805 sc r f) → Nonempty (w.AuxNs3805 sc r g) := by
    rintro r _ f g rfl hf
    exact hf
  have aux_sym_8482 : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → (1 / 2 : ℝ≥0) * (x + y) ≤ 1 := fun x y hx hy =>
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) zero_le).trans (by norm_num)
  have aux_sym_10453 := h_step_52136 (fun x => min x θ) (by simp) (fun a b hab => min_le_min_right θ hab)
    (fun x hx => (min_le_left _ _).trans hx)
  have aux_sym_4890 := h_step_52136 (fun x => x - θ) (by simp) (fun a b hab => tsub_le_tsub_right hab θ)
    (fun x hx => tsub_le_self.trans hx)
  have S0 := h_step_52136 (fun x => (1 / 2 : ℝ≥0) * x) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left hab zero_le)
    (fun x hx => by simpa using aux_sym_8482 x 0 hx zero_le_one)
  have S1 := h_step_52136 (fun x => (1 / 2 : ℝ≥0) * (x + min x θ)) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (min_le_min_right θ hab)) zero_le)
    (fun x hx => aux_sym_8482 x _ hx ((min_le_left _ _).trans hx))
  have aux_sym_7370 := h_step_52136 (fun x => (1 / 2 : ℝ≥0) * (x + (x - θ))) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (tsub_le_tsub_right hab θ)) zero_le)
    (fun x hx => aux_sym_8482 x _ hx (tsub_le_self.trans hx))
  have h_step_55077 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * aux_sym_9581 h η P' α j μ) = (1 / 2 : ℝ≥0) • aux_sym_9581 h η P' α :=
    fun α => by funext j μ; simp
  have heq1 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * (aux_sym_9581 h η P' α j μ + min (aux_sym_9581 h η P' α j μ) θ)) =
      (1 / 2 : ℝ≥0) • (aux_sym_9581 h η P' α + fun m μ => min (aux_sym_9581 h η P' α m μ) θ) :=
    fun α => by funext j μ; simp
  have heq2 : ∀ α, (fun j μ => (1 / 2 : ℝ≥0) * (aux_sym_9581 h η P' α j μ + (aux_sym_9581 h η P' α j μ - θ))) =
      (1 / 2 : ℝ≥0) • (aux_sym_9581 h η P' α + fun m μ => aux_sym_9581 h η P' α m μ - θ) :=
    fun α => by funext j μ; simp
  have h_step_39623 : ∀ α, aux_sym_9581 h η P α = fun j μ => aux_sym_9581 h η P' α j μ - θ := fun α => by
    have h_step_26073 : P α = fun j k => P' α j k - θ := by funext j k; exact (h_step_28376 α j k).symm
    simp only [aux_sym_9581]
    rw [h_step_26073, eq_of_nnreal_lem_147 _ h η (fun x => x - θ) (by simp)]
  choose ζ hζ using fun α => (hsup (P' α) (h_step_15539 α)).2 (q₁ α) (h_step_21311 α) (h_step_3554 α)
  choose h_step_49150 h_step_6966 using fun α => (aux_sym_10453 α).2 (q₁ α) (h_step_21311 α) (h_step_3554 α)
  choose h_step_44586 h_step_25168 using fun α => (aux_sym_4890 α).2 (q₁' α) (h_step_55207 α) (h_step_49567 α)
  choose h_step_33576 h_step_38405 using fun α => (aux_sym_4890 α).2 (q₁ α) (h_step_21311 α) (h_step_3554 α)
  choose h_step_39718 h_step_22581 using fun α => aux_sym_935 (h_step_55077 α) ((S0 α).2 (q₁ α) (h_step_21311 α) (h_step_3554 α))
  choose h_step_14729 h_step_43173 using fun α => aux_sym_935 (heq1 α) ((S1 α).2 (q₁ α) (h_step_21311 α) (h_step_3554 α))
  choose h_step_43552 h_step_45621 using fun α => aux_sym_935 (heq2 α) ((aux_sym_7370 α).2 (q₁ α) (h_step_21311 α) (h_step_3554 α))
  have h_step_42453 := aux_sym_7357.log_nnreal_le_lem_13 (Q := Q₀) (a := aux_sym_9581 h η P') hθ₀ hθ hT hn ζ h_step_49150 h_step_44586 h_step_33576
    hζ h_step_6966 h_step_25168 h_step_38405
    h_step_39718 h_step_14729 h_step_43552 h_step_22581 h_step_43173 h_step_45621 h_step_31422 h_step_2927 h_step_183
    (fun α => ⟨(hsup (P' α) (h_step_15539 α)).1 (Q₀ α) (h_step_5584 α).1 (h_step_5584 α).2,
      (aux_sym_10453 α).1 (Q₀ α) (h_step_5584 α).1 (h_step_5584 α).2, (aux_sym_4890 α).1 (Q₀ α) (h_step_5584 α).1 (h_step_5584 α).2⟩)
    (fun α => ⟨h_step_13910 (h_step_55077 α) ((S0 α).1 (Q₀ α) (h_step_5584 α).1 (h_step_5584 α).2),
      h_step_13910 (heq1 α) ((S1 α).1 (Q₀ α) (h_step_5584 α).1 (h_step_5584 α).2),
      h_step_13910 (heq2 α) ((aux_sym_7370 α).1 (Q₀ α) (h_step_5584 α).1 (h_step_5584 α).2)⟩)
    Q₂ h_step_25562 h_step_24580 (fun α => (aux_sym_10453 α).1 (Q₂ α) (h_step_47057 α).1 (h_step_47057 α).2)
  have aux_sym_446 : ∀ α,
      Le (aux_sym_7357.zmodDef_178 (q₁' α) (q₃ α)) (h_step_44586 α).toAuxStruct302 (h_step_42203 α).toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 2) := fun α =>
    hcc (a := fun m μ => aux_sym_9581 h η P' α m μ - θ) (b := aux_sym_9581 h η P α)
      (fun m μ => (congrFun (congrFun (h_step_39623 α) m) μ).ge)
      ((aux_sym_4890 α).1 (Q₀ α) (h_step_5584 α).1 (h_step_5584 α).2).some
      ((hsup (P α) (h_step_19603 α)).1 (Q₀ α) (h_step_5584 α).1 (h_step_5584 α).2).some
      ((aux_sym_4890 α).1 (Q₂ α) (h_step_47057 α).1 (h_step_47057 α).2).some (h_step_25168 α) (h_step_17898 α)
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 h_step_20793) (hpos _).le) (h_step_19041 α))
      (h_step_37218 α) (h_step_25562 α) (h_step_24580 α) (h_step_183 α) hT
  have hpi := AuxNs207.sqrt_sum_lem_2 (act := fun α => aux_sym_7357.zmodDef_178 (q₁' α) (q₃ α)) (F := fun α => (h_step_44586 α).toAuxStruct302)
    (G := fun α => (h_step_42203 α).toAuxStruct302) (δ := fun _ => aux_sym_7357.aux_decl_302 sc 2) aux_sym_446
  have aux_sym_903 := aux_lem_22173 (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) hpi
  have h1 := aux_sym_7357.of_zmod_nnreal_lem_57 (q' := qx) (q₁' := q₁') θ u (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
    (hle ζ hζ) aux_sym_3024 hT hn hq₁ h_step_22324 h_step_43295
  have h2 := AuxNs207.aux_lem_32163 h1 h_step_42453
  have h3 := AuxNs207.aux_lem_17874 h2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))
  have hM := AuxNs207.aux_lem_29905
    (AuxNs207.aux_lem_18682 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s)))
    (aux_sym_7357.of_zmod_log_lem_11 hθ aux_sym_3024 h_step_36126 h_step_16150)
  have h_step_31128 : (0 : ℝ) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have aux_sym_2708 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [mul_inv_le_iff₀ aux_sym_2708, one_mul]
    linarith
  have h_step_16526 : ∀ d, Function.Bijective fun a => zmodDef_186 (P := Sum.elim q qx) (Q := q₃) a d := fun d =>
    Finite.injective_iff_bijective.mp fun a b hab => by
      funext s
      have := congrFun hab s
      cases s with
      | inl i => simpa [zmodDef_186] using this
      | inr i => exact add_right_cancel (by simpa [zmodDef_186] using this)
  refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_18612 (h_step_36454 := zmodDef_186) (τ := (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹)
    h3 aux_sym_903 h_step_16526 h_step_31128 hτ1 ?_ hM) ?_
  · have h_step_6688 : ∀ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) ≤
        (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := fun i => by
      have h_step_40890 :=
        finset_card_le_lem_42 (Γ := ∀ s, ZMod (Sum.elim q qx s)) (Δ₁ := ∀ α, ZMod (q₁ α)) q₁' q₃ i
      have hq : (q₃ i : ℝ) ≤ (sc.T ^ 4)⁻¹ * q₁' i := by
        rw [inv_mul_eq_div, le_div_iff₀ aux_sym_2708]
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 h_step_8279) (hpos _).le) (h_step_19041 i)
      refine le_of_mul_le_mul_right ?_ (hpos (q₁' i))
      calc _ ≤ (q₃ i : ℝ) * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
            ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := by
              exact_mod_cast h_step_40890
        _ ≤ _ := by
          nlinarith [hq, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card
            ((∀ s, ZMod (Sum.elim q qx s)) ×
              ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))))]
    calc _ ≤ ((Finset.univ.biUnion fun i =>
          Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
          by_contra hno
          simp only [not_exists, not_le] at hno
          apply hp
          funext s
          cases s with
          | inl i => simp [zmodDef_186, aux_sym_7357.zmodDef_226, zmodDef_292, Equiv.sumPiEquivProdPi]
          | inr i =>
            simp only [Sum.elim_inr, Equiv.sumPiEquivProdPi, Sum.elim_inl, Equiv.symm_mk,
              aux_sym_7357.zmodDef_226, Equiv.coe_fn_mk, zmodDef_186, zmodDef_292, ZMod.natCast_val, aux_sym_7357.zmodDef_178]
            simp only [← ZMod.natCast_val]
            rw [zmod_eq_lem_86 _ _ (hno i)]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
      _ ≤ ∑ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : σ, (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) :=
          Finset.sum_le_sum fun i _ => h_step_6688 i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_prod]
          push_cast
          ring
  · have hsq :
        Real.sqrt (∑ _α : σ, aux_sym_7357.aux_decl_302 sc 2 ^ 2) = aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul aux_sym_1930,
        Real.sqrt_sq (by unfold aux_sym_7357.aux_decl_302; positivity), mul_comm]
    apply le_of_eq
    simp only [aux_sym_7357.auxDef_10536]
    rw [hsq]
    ring

end aux_sym_10207.AuxNs200.AuxNs3225
