module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureDetZmodLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.MeasureDetNs

theorem dist_log_ne_zero_lem_9 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M k, (∀ u, D.g u = aux_sym_3825 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * nnrealSumDef_5 sc.n st - nnrealSumDef_3 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨c₀, -, h_step_20283⟩ := log_nnreal_ne_zero_lem_3 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J k ν hν hk
    h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_14181 hΛ h_step_34892 Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 D h_step_5815 hDz
  obtain ⟨aux_sym_6647, hε, hb, -⟩ := h_step_20283 c hc w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_step_49063 J σ' h_step_41347 h_step_34892 Z h_step_18853
  obtain ⟨hsq, aux_sym_4448, -, -⟩ := eq_zero_of_nnreal_lem_4 e sc.n aux_sym_6647
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_5248 : 0 ≤ hi := by linarith
  have aux_sym_3785 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, aux_sym_2804 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    have h1 : ∑ u, aux_sym_2804 (D.z u) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => le_of_dist_nnreal_lem_11 (hDz u) (hε _ (h_step_11153 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_nonneg h_step_5248 (by linarith : (0 : ℝ) ≤ sc.T)]
  have key := le_of_sum_lem_17 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (aux_eq_lem_6109 (by linarith) c₁) aux_sym_3785 (hε s h_step_53213)
    (hb s h_step_53213) h_step_5248 h_step_14181 hS
  rw [hsq, aux_sym_4448]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_step_5248 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem dist_log_ne_zero_lem_2 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = aux_sym_3825 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z)) ≤ e₀ →
      k * σ' * nnrealSumDef_5 sc.n st - nnrealSumDef_3 e sc.n st + lo * nnrealSumDef_16 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨c₀, -, h_step_20283⟩ := log_nnreal_ne_zero_lem_3 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J k ν hν hk
    h_step_11153 σ' hσ1 h_step_41347 h_step_14181 hΛ h_step_34892 Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750 D h_step_5815 hDz h_step_15703 h_step_29931
  obtain ⟨aux_sym_6647, hε, hb, h_step_39879⟩ := h_step_20283 c hc w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_step_49063 J σ' h_step_41347 h_step_34892 Z h_step_18853
  obtain ⟨hsq, aux_sym_4448, aux_sym_10764, h_step_45958⟩ := eq_zero_of_nnreal_lem_4 e sc.n aux_sym_6647
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_54627 : 0 ≤ lo := by linarith
  have h_step_5248 : 0 ≤ hi := by linarith
  have aux_sym_3785 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, aux_sym_2804 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, aux_sym_2804 (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => le_of_dist_nnreal_lem_11 (hDz u) (hε _ (h_step_11153 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := le_of_dist_nnreal_lem_11 h_step_29931 (h_step_39879 (fun z π => e.aux_sym_4519 v z (e.up π)))
    rw [Real.coe_toNNReal _ h_step_54627] at h2
    have h3 : lo * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right hlh (by linarith)
    linarith
  have key := le_of_sum_lem_17 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (aux_eq_lem_6109 (by linarith) c₁) aux_sym_3785 (hε s h_step_53213)
    (hb s h_step_53213) h_step_5248 h_step_14181 hS
  rw [hsq, aux_sym_4448, aux_sym_10764]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_step_5248 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem dist_log_ne_zero_lem_5 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ≤ e₀ →
      k * σ' * nnrealSumDef_5 sc.n st + hi * nnrealSumDef_20 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨c₀, -, h_step_20283⟩ := log_nnreal_ne_zero_lem_3 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J k ν hν hk
    h_step_11153 σ' hσ1 h_step_41347 h_step_14181 hΛ h_step_34892 Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 D h_step_5815 hDz h_step_15703 h_step_29931
  obtain ⟨aux_sym_6647, hε, hb, h_step_39879⟩ := h_step_20283 c hc w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_step_49063 J σ' h_step_41347 h_step_34892 Z h_step_18853
  obtain ⟨hsq, aux_sym_4448, aux_sym_10764, h_step_45958⟩ := eq_zero_of_nnreal_lem_4 e sc.n aux_sym_6647
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_54627 : 0 ≤ lo := by linarith
  have h_step_5248 : 0 ≤ hi := by linarith
  have aux_sym_3785 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, aux_sym_2804 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, aux_sym_2804 (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => le_of_dist_nnreal_lem_11 (hDz u) (hε _ (h_step_11153 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := le_of_dist_nnreal_lem_11 h_step_29931 (h_step_39879 (fun z x => z (aux_sym_8068 e x)))
    rw [Real.coe_toNNReal _ h_step_5248] at h2
    have h3 : hi * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right le_rfl (by linarith)
    linarith
  have key := le_of_sum_lem_17 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (aux_eq_lem_6109 (by linarith) c₁) aux_sym_3785 (hε s h_step_53213)
    (hb s h_step_53213) h_step_5248 h_step_14181 hS
  rw [hsq, h_step_45958]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_step_5248 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

end aux_sym_10207.AuxNs124.AuxNs1530
