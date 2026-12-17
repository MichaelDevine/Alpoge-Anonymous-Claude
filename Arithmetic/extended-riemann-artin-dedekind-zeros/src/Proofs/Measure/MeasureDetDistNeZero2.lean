module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureDistLogNeZero8
public import Proofs.Measure.MeasureDistLogNeZero2
public import Proofs.Measure.MeasureDistLogNeZero6
public import Proofs.Measure.MeasureDistLogNeZero5
public import Proofs.Measure.MeasureDistLogNeZero4
public import Proofs.Measure.MeasurableMeasureIntegrableLe73

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

theorem dist_log_ne_zero_lem (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M k, (∀ u, D.g u = aux_sym_3825 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * nnrealSumDef_5 sc.n st - nnrealSumDef_3 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := AuxNs1530.log_nnreal_ne_zero_lem_5 hS (c₁ + 1)
  obtain ⟨aux_sym_519, hB⟩ := AuxNs1530.dist_nnreal_lem_3 hS (c₁ + 1)
  obtain ⟨aux_sym_6010, aux_sym_5944⟩ := AuxNs1530.dist_log_ne_zero_lem_9 hS c₁
  refine ⟨max cH (max aux_sym_519 aux_sym_6010), ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J k ν hν hk h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_14181 hΛ Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 D h_step_5815 hDz
  have h_step_39626 : cH ≤ c := (le_max_left _ _).trans hc
  have h_step_30259 : aux_sym_519 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_step_12891 : aux_sym_6010 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_step_34892 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact aux_sym_5944 c h_step_12891 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J ν hν hk h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_14181
      hΛ h_step_34892 Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 D h_step_5815 hDz
  push_neg at h_step_34892
  obtain ⟨B', hB'⟩ := AuxNs5731.aux_lem_2491 Q Z h_step_18853
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.aux_sym_8688]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_step_51115.2.2.2.1
  have aux_sym_4939 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_step_40938
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_45356 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_2433 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_step_25584 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_step_31845 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have aux_sym_4200 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_step_9794 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_step_9794 (by positivity)
    have aux_sym_4670 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ aux_sym_4939
    have h_step_33709 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have aux_sym_7114 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ aux_sym_4939
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr aux_sym_10464
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_step_16452 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_step_16452
  have h_step_5248 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                  linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_step_5248 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have aux_sym_1538 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have aux_sym_5488 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_step_56180 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : aux_sym_10033.AuxStruct29 w.A.M k :=
    { g := D.g, det := D.det, aux_sym_6434 := D.aux_sym_6434, z := fun u => aux_sym_10033.aux_decl_664 R (σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)),
      R := fun _ => R, int := fun _ => aux_sym_10033.aux_lem_6400 R _ }
  have h1 := hH c h_step_39626 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J ν hν hk h_step_33949 h_step_11153 σ' hσ1
    h_step_41347 h_step_14181 hΛ R hR1 h_step_45356 h_step_2433 B' Z hB' s h_step_53213 h_step_6090 D₁ h_step_5815 (fun _ => rfl) (fun _ => rfl)
  have h2 := hB c h_step_30259 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_step_22233 h_step_49063 J ν hν hk h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_14181 R
    hR1 h_step_45356 h_step_2433 B' Z hB' e₀ he₀ s h_step_53213 h_step_6090 D D₁ h_step_5815 h_step_5815 hDz (fun _ => rfl) (fun _ => rfl)
  linarith


theorem dist_log_ne_zero_lem_7 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = aux_sym_3825 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z)) ≤ e₀ →
      k * σ' * nnrealSumDef_5 sc.n st - nnrealSumDef_3 e sc.n st + lo * nnrealSumDef_16 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := AuxNs1530.log_nnreal_ne_zero_lem_2 hS (c₁ + 1)
  obtain ⟨aux_sym_519, hB⟩ := AuxNs1530.dist_log_ne_zero_lem_6 hS (c₁ + 1)
  obtain ⟨aux_sym_6010, aux_sym_5944⟩ := AuxNs1530.dist_log_ne_zero_lem_2 hS c₁
  refine ⟨max cH (max aux_sym_519 aux_sym_6010), ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J k ν hν hk h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_14181 hΛ Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750 D h_step_5815 hDz h_step_15703 h_step_29931
  have h_step_39626 : cH ≤ c := (le_max_left _ _).trans hc
  have h_step_30259 : aux_sym_519 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_step_12891 : aux_sym_6010 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_step_34892 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact aux_sym_5944 c h_step_12891 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J ν hν hk h_step_11153 σ' hσ1 h_step_41347 h_step_14181
      hΛ h_step_34892 Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750 D h_step_5815 hDz h_step_15703 h_step_29931
  push_neg at h_step_34892
  obtain ⟨B', hB'⟩ := AuxNs5731.aux_lem_2491 Q Z h_step_18853
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.aux_sym_8688]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_step_51115.2.2.2.1
  have aux_sym_4939 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_step_40938
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_45356 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_2433 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_step_25584 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_step_31845 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have aux_sym_4200 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_step_9794 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_step_9794 (by positivity)
    have aux_sym_4670 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ aux_sym_4939
    have h_step_33709 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have aux_sym_7114 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ aux_sym_4939
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr aux_sym_10464
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_step_16452 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_step_16452
  have h_step_5248 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                  linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_step_5248 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have aux_sym_1538 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have aux_sym_5488 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_step_56180 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : aux_sym_10033.AuxStruct29 w.A.M (k + 1) :=
    { g := D.g, det := D.det, aux_sym_6434 := D.aux_sym_6434,
      z := fun u => aux_sym_10033.aux_decl_664 R (Fin.lastCases (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z) ⊞₂ lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B')) (fun u' => σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u') N).Y (aux_sym_352 B' Z)) u),
      R := fun _ => R, int := fun _ => aux_sym_10033.aux_lem_6400 R _ }
  have aux_sym_10234 : ∀ u : Fin k, D₁.z u.castSucc = aux_sym_10033.aux_decl_664 R (σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = aux_sym_10033.aux_decl_664 R (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z) ⊞₂ lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c h_step_39626 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J ν hν hk h_step_33949 h_step_11153 σ' hσ1
    h_step_41347 h_step_14181 hΛ R hR1 h_step_45356 h_step_2433 B' Z hB' s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750 D₁ h_step_5815 (fun _ => rfl) aux_sym_10234 h_step_15703 hz2
  have h2 := hB c h_step_30259 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_step_22233 h_step_49063 J ν hν hk h_step_11153 σ' hσ1 h_step_41347 h_step_14181 R
    hR1 h_step_45356 h_step_2433 B' Z hB' e₀ he₀ s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750 D D₁ h_step_5815 h_step_5815 h_step_15703 h_step_15703 hDz h_step_29931 (fun _ => rfl) aux_sym_10234 hz2
  linarith


theorem dist_log_ne_zero_lem_3 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ≤ e₀ →
      k * σ' * nnrealSumDef_5 sc.n st + hi * nnrealSumDef_20 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := AuxNs1530.log_nnreal_ne_zero_lem_13 hS (c₁ + 1)
  obtain ⟨aux_sym_519, hB⟩ := AuxNs1530.dist_log_ne_zero_lem_8 hS (c₁ + 1)
  obtain ⟨aux_sym_6010, aux_sym_5944⟩ := AuxNs1530.dist_log_ne_zero_lem_5 hS c₁
  refine ⟨max cH (max aux_sym_519 aux_sym_6010), ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J k ν hν hk h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_14181 hΛ Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 D h_step_5815 hDz h_step_15703 h_step_29931
  have h_step_39626 : cH ≤ c := (le_max_left _ _).trans hc
  have h_step_30259 : aux_sym_519 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_step_12891 : aux_sym_6010 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_step_34892 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact aux_sym_5944 c h_step_12891 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J ν hν hk h_step_11153 σ' hσ1 h_step_41347 h_step_14181
      hΛ h_step_34892 Z h_step_18853 e₀ he₀ s h_step_53213 h_step_6090 D h_step_5815 hDz h_step_15703 h_step_29931
  push_neg at h_step_34892
  obtain ⟨B', hB'⟩ := AuxNs5731.aux_lem_2491 Q Z h_step_18853
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.aux_sym_8688]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_step_51115.2.2.2.1
  have aux_sym_4939 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_step_40938
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_45356 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_2433 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_step_25584 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_step_31845 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have aux_sym_4200 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_step_9794 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_step_9794 (by positivity)
    have aux_sym_4670 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ aux_sym_4939
    have h_step_33709 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have aux_sym_7114 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ aux_sym_4939
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr aux_sym_10464
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_step_16452 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_step_16452
  have h_step_5248 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                  linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_step_5248 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have aux_sym_1538 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have aux_sym_5488 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_step_56180 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : aux_sym_10033.AuxStruct29 w.A.M (k + 1) :=
    { g := D.g, det := D.det, aux_sym_6434 := D.aux_sym_6434,
      z := fun u => aux_sym_10033.aux_decl_664 R (Fin.lastCases (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) (fun u' => σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u') N).Y (aux_sym_352 B' Z)) u),
      R := fun _ => R, int := fun _ => aux_sym_10033.aux_lem_6400 R _ }
  have aux_sym_10234 : ∀ u : Fin k, D₁.z u.castSucc = aux_sym_10033.aux_decl_664 R (σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = aux_sym_10033.aux_decl_664 R (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c h_step_39626 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 h_step_49063 J ν hν hk h_step_33949 h_step_11153 σ' hσ1
    h_step_41347 h_step_14181 hΛ R hR1 h_step_45356 h_step_2433 B' Z hB' s h_step_53213 h_step_6090 D₁ h_step_5815 (fun _ => rfl) aux_sym_10234 h_step_15703 hz2
  have h2 := hB c h_step_30259 w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_step_22233 h_step_49063 J ν hν hk h_step_11153 σ' hσ1 h_step_41347 h_step_14181 R
    hR1 h_step_45356 h_step_2433 B' Z hB' e₀ he₀ s h_step_53213 h_step_6090 D D₁ h_step_5815 h_step_5815 h_step_15703 h_step_15703 hDz h_step_29931 (fun _ => rfl) aux_sym_10234 hz2
  linarith


end aux_sym_10207.AuxNs124
