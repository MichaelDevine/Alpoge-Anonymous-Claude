module
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Metric.DistNnrealFinset13
public import Proofs.Metric.DistNnrealFinset18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs16

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem nnreal_le_lem_56 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      AuxNs207.AuxNs5581 (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N) ρ (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 4, fun c hc w sc g h_step_5876 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J u hu ρ hρ => ?_⟩
  intro X hX
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_18917 : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_step_10179.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hV : AuxNs2909 fun o => zmodDef_292 (X o).1 (X o).2 := AuxNs207.aux_lem_24513 aux_lem_29417 X hX
  have hB : AuxNs2909 fun o => (X o).1 := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 X hX
  set R₀ : ℕ := ⌈(Fintype.card σ : ℝ) * (sc.G + 2)⌉₊ with h_step_12208
  have hR₀ : (Fintype.card σ : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2) ≤ R₀ := by
    simpa using Nat.le_ceil ((Fintype.card σ : ℝ) * (sc.G + 2))
  obtain ⟨u₁, hu₁, hd₁⟩ := aux_sym_10207.aux_sym_5838.DistNnrealNs2.card_of_nnreal_lem_5 J (e.aux_sym_4519 u) (e.aux_lem_9120 u) one_pos hR₀
    _ hV
  set e₂ : ℝ := (sc.T ^ (c₁ + 1))⁻¹ with h_step_14524
  have he₂ : 0 < e₂ := by positivity
  have h_step_2709 : e₂ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have h_step_14151 : aux_sym_4249.aux_sym_1256.H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    rw [AuxNs2909.H hB, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_step_10179.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * sc.T := by nlinarith
      _ = sc.T ^ 2 := by ring
  obtain ⟨aux_sym_2424, hu₂, hd₂⟩ := aux_sym_9833.aux_lem_15272 w hB.1 aux_sym_9572 he₂ h_step_2709 h_step_14151
  have hβ : sc.T ^ c ≤ g.β := h_step_5876.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hβ
  have h_step_32086 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ h_step_18917.le (by nlinarith) c).trans hG
  have h_step_8279 : sc.T ^ (c₁ + 4) ≤ sc.G := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_32086
  have h_step_5230 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have h_step_47183 : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  refine ⟨u₁ ⊞₂ aux_sym_2424, ?_, ?_⟩
  · have h_step_41509 : 0 ≤ sc.G := by linarith
    have h_step_16178 : (R₀ : ℝ) ≤ Fintype.card σ * (sc.G + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))).le
    have aux_sym_4352 : 10 * sc.T ^ 2 / e₂ = 10 * sc.T ^ (c₁ + 3) := by
      rw [h_step_14524, div_inv_eq_mul]; ring
    have h_step_11167 : 10 * sc.T ^ (c₁ + 3) ≤ sc.G / 10 := by
      have : sc.T ^ (c₁ + 4) =     sc.T * sc.T ^ (c₁ + 3) := by ring
      have h0 : 0 ≤ sc.T ^ (c₁     + 3) := by positivity
      nlinarith
    have aux_sym_4071 : (Fintype.card σ : ℝ) * (sc.G + 2) ≤ sc.G * (sc.G + 2) :=
      mul_le_mul_of_nonneg_right   (hcard.trans h_step_41943) (by linarith)
    have aux_sym_6163 : sc.G ^ 2 * 100 ^ 3 ≤ sc.G ^ 5 := by
      have : (100 : ℝ) ^ 3 ≤ sc.G  ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h2 : 0 ≤ sc.G ^ 2 :=    by positivity
      nlinarith
    refine aux_sym_4249.aux_sym_1256.aux_sym_740.mono (hu₁.box hu₂.range) ?_
    rw [aux_sym_4352, NNReal.coe_one, div_one]
    nlinarith
  · have hY : (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y X =
        (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (X o).1 (X o).2) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 (fun o => (X o).1) := by
      show _ ⊞₂ (1 : ℝ≥0) • _ = _
      rw [one_smul]
      rfl
    rw [hY]
    refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    have h_step_5003 : dist u₁ ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (X o).1 (X o).2)) ≤
        Fintype.card σ * sc.e := hd₁
    have aux_sym_7728 : sc.e ≤ (sc.T ^ (c₁ + 4))⁻¹ :=
      h_step_5876.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
    have hsplit : (sc.T ^ (c₁ + 4))⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show c₁ + 4 = c₁ + 1 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ, mul_inv, mul_inv, mul_inv]
    have h_step_25577 : (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by rw [pow_succ, mul_inv]
    have h_step_23329 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ h_step_18917.ne'
    have hA : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    have h_step_10087 : 0 ≤ sc.T⁻¹ := by positivity
    have h1 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
      mul_le_mul hcard aux_sym_7728 sc.aux_sym_1729.le h_step_18917.le
    rw [hsplit, h_step_25577] at h1
    rw [h_step_14524, h_step_25577] at hd₂
    have h3 : sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T * sc.T⁻¹) * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) by ring, h_step_23329, one_mul]
    rw [h3] at h1
    have h_step_4202 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left h_step_47183 hA
    have h_step_3972 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by
      have aux_sym_3145 : sc.T⁻¹ * sc.T⁻¹ ≤ 1 := by nlinarith
      have : 0 ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := mul_nonneg hA h_step_10087
      calc (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ = ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * (sc.T⁻¹ * sc.T⁻¹) := by ring
        _ ≤ ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * 1 := mul_le_mul_of_nonneg_left aux_sym_3145 this
        _ = _ := mul_one _
    linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs16
