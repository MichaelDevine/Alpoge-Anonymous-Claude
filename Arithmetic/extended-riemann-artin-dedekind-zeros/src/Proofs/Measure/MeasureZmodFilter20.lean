module

public import Proofs.Measure.MeasureFilterExp5
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureFilterLog11
public import Proofs.Measure.MeasureDistLog8
public import Proofs.Measure.MeasureFilterNnrealLe11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs114

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem aux_lem_19567 {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (h : AuxNs3837 K Q) :
    AuxNs3837 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  have : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by positivity
  exact mul_le_mul_of_nonneg_left hK this

private theorem aux_le_lem_46 {G m σ : ℝ} (hG : 10 ^ 4 ≤ G) (h_step_43070 : m ≤ G) (hσ : 1 ≤ σ)
    (h_step_9794 : σ ≤ 3 * G ^ 3) :
    G ^ 10 + 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) + 2 * (1 / (8 * (2 * G ^ 10)))
      ≤ 2 * G ^ 10 := by
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_46964 : 0 < G ^ 10 := by positivity
  have hx : σ / (1 / (2 * G ^ 10)) = σ * (2 * G ^ 10) := by field_simp
  have hx0 : 0 < σ * (2 * G ^ 10) := by positivity
  have h_step_55359 : σ * (2 * G ^ 10) ≤ G ^ 14 := by
    have h1 : σ * (2 * G ^ 10) ≤ 3 * G ^ 3 * (2 * G ^ 10) := mul_le_mul_of_nonneg_right h_step_9794 (by positivity)
    have h2 : 3 * G ^ 3 * (2 * G ^ 10) = 6 * G ^ 13 := by ring
    have h3 : 6 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : G * G ^ 13 = G ^ 14 := by ring
    linarith
  have aux_sym_5417 : Real.log (σ / (1 / (2 * G ^ 10))) ≤ 14 * G := by
    rw [hx]
    calc Real.log (σ * (2 * G ^ 10)) ≤ Real.log (G ^ 14) := Real.log_le_log hx0 h_step_55359
      _ = 14 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 14 * G := by linarith [Real.log_le_sub_one_of_pos h_step_41509]
  have h_step_46413 : 0 ≤ Real.log (σ / (1 / (2 * G ^ 10))) := by
    rw [hx]; apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hσ (by have := one_le_pow₀ (n := 10) aux_sym_4939; linarith)
  have hA : 20 * (5 * m) * σ ≤ 300 * G ^ 4 := by
    have : m * σ ≤ G * (3 * G ^ 3) := mul_le_mul h_step_43070 h_step_9794 (by linarith) h_step_41509.le
    nlinarith
  have hB : 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) ≤ 300 * G ^ 4 * (15 * G) := by
    apply mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have aux_sym_6163 : (10 : ℝ) ^ 20 ≤ G ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hG 5
    norm_num at this ⊢; linarith
  have hC : 300 * G ^ 4 * (15 * G) ≤ G ^ 10 / 2 := by
    have e1 : 300 * G ^ 4 * (15 * G) = 4500 * G ^ 5 := by ring
    have e2 : G ^ 10 = G ^ 5 * G ^ 5 := by ring
    rw [e1, e2]; nlinarith
  have hD : 2 * (1 / (8 * (2 * G ^ 10))) ≤ G ^ 10 / 2 := by
    have : 2 * (1 / (8 * (2 * G ^ 10))) ≤ 1 := by
      rw [div_eq_mul_inv]; have : (8 * (2 * G ^ 10))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  linarith

private theorem aux_sym_33 {G : ℝ} (hG : 10 ^ 4 ≤ G) :
    G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8) ≤ G ^ 64 := by
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h2 : 2 * G ^ 10 ≤ G ^ 11 := by
    have : 2 * G ^ 10 ≤ G * G ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : G * G ^ 10 = G ^ 11 := by ring
    linarith
  have aux_sym_5417 : Real.log ((2 * G ^ 10) ^ 8) ≤ 88 * G := by
    rw [Real.log_pow]
    have : Real.log (2 * G ^ 10) ≤ Real.log (G ^ 11) := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    have hl := Real.log_le_sub_one_of_pos h_step_41509
    push_cast at this ⊢
    nlinarith
  have hp : (2 * G ^ 10) ^ 6 = 64 * G ^ 60 := by ring
  have hp0 : 0 ≤ (2 * G ^ 10) ^ 6 := by positivity
  have aux_sym_7114 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  calc G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8)
      ≤ G ^ 10 + 64 * G ^ 60 * (88 * G) := by rw [hp] at hp0 ⊢; nlinarith
    _ ≤ G ^ 64 := by
      have e1 : G ^ 64 = G ^ 61 * G ^ 3 := by ring
      have e2 : G ^ 10 ≤ G ^ 61 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      have aux_sym_7858 : 0 ≤ G ^ 61 := by positivity
      have aux_sym_755 : 64 * G ^ 60 * (88 * G) = 5632 * G ^ 61 := by ring
      rw [e1, aux_sym_755]; nlinarith

private theorem aux_le_lem_2929 {T G m : ℝ} (hT : 10 ^ 8 ≤ T) (h_step_41943 : T ≤ G) (h_step_25893 : m ≤ T) :
    100 / T + 5 * m * (1 / (2 * G ^ 10)) + 3 * (1 / (8 * (2 * G ^ 10))) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_46964 : T ^ 3 ≤ G ^ 10 := by
    have h1 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 3
    have h2 : G ^ 3 ≤ G ^ 10 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    linarith
  have aux_sym_9278 : 5 * T ^ 2 ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_step_10412 : m * T ≤ T ^ 2 := by
    have e : T ^ 2 = T * T := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right h_step_25893 aux_sym_4786.le
  have a1 : 5 * m * (1 / (2 * G ^ 10)) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_4786]
    nlinarith
  have a2 : 3 * (1 / (8 * (2 * G ^ 10))) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_4786]
    nlinarith
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le, ← Real.sqrt_eq_rpow]
  set t := Real.sqrt T with h_step_40009
  have h_step_36891 : t * t = T := Real.mul_self_sqrt aux_sym_4786.le
  have aux_sym_9449 : 0 < t := Real.sqrt_pos.mpr aux_sym_4786
  have ht : 102 ≤ t := by nlinarith
  have h3 : 100 / T + 1 / T + 1 / T ≤ t⁻¹ := by
    have e : 100 / T + 1 / T + 1 / T = 102 / T := by ring
    rw [e, ← h_step_36891, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem log_nnreal_le_lem_36 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R' : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R' →
      (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (K : ∀ i, w.AuxNs3805 sc (Q i) a) (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q), AuxNs2909 B →
      w.aux_sym_49 ((nnrealDef_97 (κ := κ) ϖ R' K).Y B) (sc.G ^ 64) (sc.G ^ 64) (aux_sym_7357.aux_decl_302 sc 4) := by
  obtain ⟨c₀, hc₀⟩ := aux_sym_10207.Filter.AuxNs4733.log_nnreal_le_lem_28
  refine ⟨c₀ + 13000, ?_⟩
  intro w sc g h_step_31412 Θ hΘ aux_sym_7601 κ m hm h_step_22233 h_step_14765 ϖ R' h_step_3930 h_step_14753 h_step_13195 h_step_42408 Q _ hQ h_step_42729 a K B hB
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_19540 : Θ ^ c₀ ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601
  have h_step_44833 : (10 : ℝ) ^ 8 ≤ sc.T := by
    have h1 : Θ ^ 4 ≤ Θ ^ (c₀ + 13000) := pow_le_pow_right₀ h_step_36657 (by omega)
    have h2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    norm_num at h2 ⊢; linarith
  have aux_sym_4670 : (10 : ℝ) ^ 4 ≤ sc.G := by linarith
  have h_step_41509 : 0 < sc.G := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_18429 : Θ ≤ sc.T := by
    have : Θ ≤ Θ ^ (c₀ + 13000) := le_self_pow₀ h_step_36657 (by omega)
    linarith
  have h_step_19128 : aux_sym_6649 c₀ sc g := h_step_31412.mono (by omega)
  have h_step_24271 : AuxNs3837 ((g.β * sc.T) ^ c₀) Q :=
    aux_lem_19567 (pow_le_pow_right₀ h_step_31412.aux_le_lem_4673 (by omega)) hQ
  obtain ⟨hA, -⟩ := hc₀ w sc g h_step_19128 Θ hΘ h_step_19540 κ m hm h_step_22233 h_step_14765 ϖ R' h_step_3930 h_step_14753 h_step_13195 h_step_42408 Q h_step_24271 h_step_42729 a K B hB
  set G := sc.G with h_step_15761
  set S₁ : ℝ := 2 * G ^ 10 with hS₁
  set σ : ℝ := 1 + (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) with h_step_55035
  have h_step_14704 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_23698 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    simpa using this
  have hσ1 : 1 ≤ σ := by have : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) := by positivity
                         linarith
  have h_step_9794 : σ ≤ 3 * G ^ 3 := by
    have hk : (κ : ℝ) ≤ sc.T := h_step_14765.trans h_step_18429
    have hm1 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T * (2 * sc.T) * sc.T := by
      apply mul_le_mul (mul_le_mul hk hm1 (by positivity) aux_sym_4786.le) h_step_23698 h_step_14704 (by positivity)
    have h2 : sc.T * (2 * sc.T) * sc.T ≤ 2 * G ^ 3 := by
      have : sc.T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 3
      nlinarith
    have h3 : (1 : ℝ) ≤ G ^ 3 := one_le_pow₀ aux_sym_4939
    linarith
  have hcard : Real.log (Fintype.card (aux_sym_2880 (κ := κ) Q)) ≤ σ ^ 2 := by
    have h1 : (Fintype.card (aux_sym_2880 (κ := κ) Q) : ℝ) = ∏ α : AuxStruct196 κ m, (Q α.2 : ℝ) := by
      simp [aux_sym_2880, Fintype.card_pi, ZMod.card]
    rw [h1, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    have h2 : ∑ α : AuxStruct196 κ m, Real.log (Q α.2) ≤ ∑ _α : AuxStruct196 κ m, sc.T ^ (1 / 1000 : ℝ) :=
      Finset.sum_le_sum fun α _ => (h_step_42729 α.2).trans (by linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith
  have hS0 : 0 < S₁ := by positivity
  have h_step_35702 : G ≤ G ^ 3 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have aux_sym_7114 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) aux_sym_4670 3
    norm_num at this ⊢; linarith
  have h_step_9992 : 4 * G ^ 3 ≤ G ^ 10 := by
    have e : G ^ 10 = G ^ 7 * G ^ 3 := by ring
    have h7 : G ≤ G ^ 7 := le_self_pow₀ aux_sym_4939 (by norm_num)
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have aux_sym_5782 : 8 * G ^ 3 ≤ S₁ := by rw [hS₁]; linarith
  have hr : AuxNs207.AuxNs1723.AuxNs1240 (S₁ ^ 8) S₁ (1 / S₁) := by
    refine ⟨?_, le_rfl, ?_, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · have h1 : S₁ ^ 8 ≤ G ^ 81 := by
        have e : G ^ 81 = G * (G ^ 10) ^ 8 := by ring
        have e2 : S₁ ^ 8 = 2 ^ 8 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
        rw [e, e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (S₁ ^ 8) ^ 140 ≤ (G ^ 81) ^ 140 := pow_le_pow_left₀ (by positivity) h1 140
      have h3 : (G ^ 81) ^ 140 ≤ G ^ (c₀ + 13000) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ aux_sym_4939 (by omega)
      exact h2.trans (h3.trans h_step_31412.fld_1990)
  have hθ : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ S₁ := by
    push_cast
    have : (m : ℝ) ≤ G := h_step_22233.trans (h_step_18429.trans h_step_41943)
    linarith
  have h_step_43070 : (m : ℝ) ≤ G := h_step_22233.trans (h_step_18429.trans h_step_41943)
  have hR := aux_le_lem_46 aux_sym_4670 h_step_43070 hσ1 h_step_9794
  have key := AuxNs207.AuxNs1723.log_of_nnreal_card_lem hr (η := 1 / (8 * S₁)) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) hB
    ((nnrealDef_221 ϖ R' fun v => nnrealDef_22 (κ := κ) K v).fix B hB) (5 * (m : ℝ≥0)) hθ hσ1 (by linarith) hcard hA
    (by push_cast; linarith)
    (by have : G ^ 10 ≤ S₁ ^ 8 / 4 := by
          have e : S₁ ^ 8 / 4 = 64 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
          rw [e]; nlinarith [one_le_pow₀ (n := 10) aux_sym_4939, one_le_pow₀ (n := 7) (one_le_pow₀ (n := 10) aux_sym_4939),
            (by ring : (G ^ 10) ^ 8 = G ^ 10 * (G ^ 10) ^ 7)]
        exact this)
  refine AuxNs1686.aux_sym_49.mono w key ?_ ?_ ?_
  · push_cast
    have : S₁ ≤ G ^ 64 := by
      have e : G ^ 64 = G ^ 54 * G ^ 10 := by ring
      have h_step_37546 : G ≤ G ^ 54 := le_self_pow₀ aux_sym_4939 (by norm_num)
      rw [hS₁, e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · exact aux_sym_33 aux_sym_4670
  · push_cast
    exact aux_le_lem_2929 h_step_44833 h_step_41943 (h_step_22233.trans h_step_18429)

end aux_sym_10207.Filter.MeasureZmodNs114
