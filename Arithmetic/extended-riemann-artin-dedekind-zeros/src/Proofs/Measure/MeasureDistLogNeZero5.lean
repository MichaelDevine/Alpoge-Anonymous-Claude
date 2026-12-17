module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureDistNnrealLe6
public import Proofs.Measure.MeasureMatrixDet29

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem dist_nnreal_lem_3 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : aux_sym_10033.AuxStruct29 w.A.M k, (∀ u, D.g u = aux_sym_3825 (ν u)) → (∀ u, D₁.g u = aux_sym_3825 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) → (∀ u, D₁.R u = R) →
      (∀ u, D₁.z u = aux_sym_10033.aux_decl_664 R (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) →
        aux_sym_6129 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨c₀, -, h_step_10179⟩ := AuxNs853.dist_log_ne_zero_lem_11 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_step_22233 h_step_49063 J k ν hν hk
    h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_14181 R hR1 h_step_2433 h_step_49090 B' Z h_step_10233 e₀ he₀ s h_step_53213 hs D D₁ h_step_5815 h_step_11832 hDz h_step_13894 h_step_29484
  obtain ⟨hU, hA1, hA2, aux_sym_5044, aux_sym_9466, hF, h_step_45346, h_step_7463, h_step_9407, h_step_22850, h_step_42354, hT, hε0, aux_sym_3785⟩ :=
    h_step_10179 c hc w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_step_22233 h_step_49063 J σ' hσ1 h_step_41347 R h_step_2433 B' Z h_step_10233
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22134 (Φ := Box Q) (Γ := Box N))
  have hB : AuxNs2909 B' := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22755 (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_step_18803, h_step_51237, h_step_18181, -⟩ := hU s h_step_53213
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_step_41279 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : aux_sym_2804 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) ≤
      aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := AuxNs5031.dist_le_lem_333 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)))
      ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) (aux_sym_9505 w.A.toAuxStruct53 B')
    linarith
  have aux_sym_9943 : aux_sym_34 B' (σ' • aux_sym_9505 w.A.toAuxStruct53 B') := (aux_lem_5172 B').1.smul σ' _ (aux_sym_9660 hB.1)
  have aux_sym_9320 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      aux_sym_2804 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := MeasureDistNs17.dist_le_lem_73 y (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B')
    have e2 := AuxNs5031.aux_le_lem_1798 (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) (σ' • aux_sym_9505 w.A.toAuxStruct53 B')
    rw [aux_eq_lem_14871, aux_eq_lem_14871] at e2
    have aux_sym_7858 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_step_41279
    have aux_sym_755 := mul_le_mul_of_nonneg_left hF h_step_41279
    linarith
  have h_step_16452 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_step_9407 h_step_16452
  have h1 : ∀ u, dist (D₁.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B') ≤
      1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ := fun u => by
    rw [h_step_29484 u]; exact (hU (ν u) (h_step_11153 u)).2.2.2
  have core := MeasureDistNs21.sum_le_of_dist_lem (δ₁ := fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) hν hs h_step_10233 D D₁ h_step_5815 h_step_11832
    (fun u => σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) (fun _ => σ' • aux_sym_9505 w.A.toAuxStruct53 B')
    (fun u => (aux_lem_5172 Z).1.smul σ' _ ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).fix Z aux_sym_5944)) (fun _ => aux_sym_9943) hDz h1
    ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z)
    ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).fix Z aux_sym_5944) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).mean Z aux_sym_5944) h_step_18803
  have hsum : ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) = k + 3 * k * σ' * (sc.T ^ (c₁ + 3))⁻¹ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h_step_27243 : aux_sym_2804 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ≤
      ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) + 3 * k * σ' * sc.T := by
    have e1 := AuxNs5031.sum_le_lem_31 D₁ hp0
    have e2 : ∑ u, aux_sym_2804 (D₁.z u) ≤ ∑ _u : Fin k, ((1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T) :=
      Finset.sum_le_sum fun u _ => aux_sym_9320 (ν u) (h_step_11153 u) _ (h1 u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2 ⊢
    have aux_sym_7858 : (k : ℝ) * (2 * σ' * sc.T) ≤ 3 * k * σ' * sc.T := by nlinarith [hT]
    linarith
  have aux_sym_9696 := MeasureDistNs21.aux_le_lem_3896 (k := k) (K := k) (M := Fintype.card σ) (c := c) (e₀ := e₀) (D := 3)
    aux_sym_6640 (Nat.cast_nonneg k) (by linarith) (aux_sym_6881 _) h_step_51237 h_step_18181 hA1 hA2 aux_sym_5044 aux_sym_9466 h_step_42354 hε0.le aux_sym_3785 h_step_14561 hT he₀
    (by norm_num) (by norm_num) (aux_sym_6881 _) hnx (by rw [hsum]) h_step_27243
  linarith

theorem dist_log_ne_zero_lem_6 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D D₁ : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = aux_sym_3825 (ν u)) → D.g (Fin.last k) = aux_sym_3825 v → D₁.g (Fin.last k) = aux_sym_3825 v →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = aux_sym_10033.aux_decl_664 R (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) →
      D₁.z (Fin.last k) = aux_sym_10033.aux_decl_664 R (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z) ⊞₂
        lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B')) →
        aux_sym_6129 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨c₀, -, h_step_10179⟩ := AuxNs853.dist_log_ne_zero_lem_11 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_step_22233 h_step_49063 J k ν hν hk
    h_step_11153 σ' hσ1 h_step_41347 h_step_14181 R hR1 h_step_2433 h_step_49090 B' Z h_step_10233 e₀ he₀ s h_step_53213 hs v aux_sym_6589 h_step_15461 aux_sym_4750 D D₁ h_step_5815 h_step_11832 h_step_15703 h_step_31915 hDz h_step_29931
    h_step_13894 h_step_29484 h_step_5062
  obtain ⟨hU, hA1, hA2, aux_sym_5044, aux_sym_9466, hF, h_step_45346, h_step_7463, h_step_9407, h_step_22850, h_step_42354, hT, hε0, aux_sym_3785⟩ :=
    h_step_10179 c hc w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_step_22233 h_step_49063 J σ' hσ1 h_step_41347 R h_step_2433 B' Z h_step_10233
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22134 (Φ := Box Q) (Γ := Box N))
  have hB : AuxNs2909 B' := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22755 (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_step_18803, h_step_51237, h_step_18181, -⟩ := hU s h_step_53213
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_step_41279 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : aux_sym_2804 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) ≤
      aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := AuxNs5031.dist_le_lem_333 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)))
      ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) (aux_sym_9505 w.A.toAuxStruct53 B')
    linarith
  have aux_sym_9943 : aux_sym_34 B' (σ' • aux_sym_9505 w.A.toAuxStruct53 B') := (aux_lem_5172 B').1.smul σ' _ (aux_sym_9660 hB.1)
  have aux_sym_9320 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      aux_sym_2804 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := MeasureDistNs17.dist_le_lem_73 y (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B')
    have e2 := AuxNs5031.aux_le_lem_1798 (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) (σ' • aux_sym_9505 w.A.toAuxStruct53 B')
    rw [aux_eq_lem_14871, aux_eq_lem_14871] at e2
    have aux_sym_7858 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_step_41279
    have aux_sym_755 := mul_le_mul_of_nonneg_left hF h_step_41279
    linarith
  have h_step_16452 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_step_9407 h_step_16452
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have aux_sym_9449 : 0 ≤ lo := by linarith
  have aux_sym_3163 : 4 * lo ≤ k * σ' := by linarith
  have hn1 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z)) ≤ sc.T := h_step_45346 (fun (z : Box N) π => e.aux_sym_4519 v z (e.up π))
  have hn2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B')) ≤ sc.T := h_step_7463 (fun (z : Box Q) π => e.aux_sym_4519 v z (e.up π))
  have h_step_24145 : ((lo.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ aux_sym_9449]
    have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381]
    have e1 := mul_le_mul_of_nonneg_left h_step_22850 aux_sym_9449
    have e2 : lo * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) h_step_41509
    linarith
  have hlast := AuxNs853.dist_le_of_log_nnreal_lem_4 (MeasureDistNs17.aux_lem_16242 aux_sym_5944.1 (fun (z : Box N) π => e.aux_sym_4519 v z (e.up π))) (MeasureDistNs17.aux_lem_16242 hB.1 (fun (z : Box Q) π => e.aux_sym_4519 v z (e.up π)))
    (by linarith) hε0 aux_sym_3785 hn1 hn2 lo.toNNReal h_step_24145
  obtain ⟨ν', h_step_29439, h_step_33662⟩ : ∃ ν' : Fin (k + 1) → ℤ, (∀ u : Fin k, ν' u.castSucc = ν u) ∧ ν' (Fin.last k) = v :=
    ⟨Fin.lastCases (motive := fun _ => ℤ) v ν, fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hν' : Function.Injective ν' := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => rw [h_step_33662, h_step_29439] at hab; exact absurd hab.symm (h_step_15461 j)
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [h_step_33662, h_step_29439] at hab; exact absurd hab (h_step_15461 i)
      | cast j => rw [h_step_29439, h_step_29439] at hab; rw [hν hab]
  have hs' : ∀ u, s ≠ ν' u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_step_33662]; exact aux_sym_4750
    | cast j => rw [h_step_29439]; exact hs j
  have h_step_38221 : ∀ u, D.g u = aux_sym_3825 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_step_33662]; exact h_step_15703
    | cast j => rw [h_step_29439]; exact h_step_5815 j
  have h_step_49301 : ∀ u, D₁.g u = aux_sym_3825 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_step_33662]; exact h_step_31915
    | cast j => rw [h_step_29439]; exact h_step_11832 j
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ∧
      P (Fin.last k) = lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z))
      (fun u => σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨aux_sym_6353, h_step_35832, hQl⟩ : ∃ aux_sym_6353 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, aux_sym_6353 u.castSucc = σ' • aux_sym_9505 w.A.toAuxStruct53 B') ∧
      aux_sym_6353 (Fin.last k) = lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B'))
      (fun _ => σ' • aux_sym_9505 w.A.toAuxStruct53 B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨h_step_22903, h_step_53108, h_step_55247⟩ : ∃ h_step_22903 : Fin (k + 1) → ℝ, (∀ u : Fin k, h_step_22903 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      h_step_22903 (Fin.last k) = 1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, aux_sym_34 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact MeasureDistNs17.of_nnreal_lem_407 aux_sym_5944.1 (fun (z : Box N) π => e.aux_sym_4519 v z (e.up π)) _
    | cast j => rw [hPc j]; exact (aux_lem_5172 Z).1.smul σ' _ ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν j) N).fix Z aux_sym_5944)
  have hQ : ∀ u, aux_sym_34 B' (aux_sym_6353 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact MeasureDistNs17.of_nnreal_lem_407 hB.1 (fun (z : Box Q) π => e.aux_sym_4519 v z (e.up π)) _
    | cast j => rw [h_step_35832 j]; exact aux_sym_9943
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact h_step_29931
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ aux_sym_6353 u) ≤ h_step_22903 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, h_step_55247, h_step_5062]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ aux_sym_9449]
      linarith
    | cast j => rw [hPc j, h_step_35832 j, h_step_53108 j, h_step_29484 j]; exact (hU (ν j) (h_step_11153 j)).2.2.2
  have core := MeasureDistNs21.sum_le_of_dist_lem hν' hs' h_step_10233 D D₁ h_step_38221 h_step_49301 P aux_sym_6353 hP hQ h0 h1
    ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z)
    ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).fix Z aux_sym_5944) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).mean Z aux_sym_5944) h_step_18803
  have h_step_32591 : ∀ j : Fin k, aux_sym_2804 (D₁.z j.castSucc) ≤ h_step_22903 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, h_step_35832 j, h_step_53108 j] at e1
    rw [h_step_53108 j]
    exact aux_sym_9320 (ν j) (h_step_11153 j) _ e1
  have h_step_42937 : aux_sym_2804 (D₁.z (Fin.last k)) ≤ h_step_22903 (Fin.last k) + 2 * lo * sc.T := by
    have e1 := MeasureDistNs17.dist_le_lem_73 (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ aux_sym_6353 (Fin.last k))
    have e2 := AuxNs5031.aux_le_lem_1798 (P (Fin.last k)) (aux_sym_6353 (Fin.last k))
    have aux_sym_7858 : aux_sym_2804 (P (Fin.last k)) ≤ lo * sc.T := by
      rw [hPl, aux_eq_lem_14871, Real.coe_toNNReal _ aux_sym_9449]; exact mul_le_mul_of_nonneg_left hn1 aux_sym_9449
    have aux_sym_755 : aux_sym_2804 (aux_sym_6353 (Fin.last k)) ≤ lo * sc.T := by
      rw [hQl, aux_eq_lem_14871, Real.coe_toNNReal _ aux_sym_9449]; exact mul_le_mul_of_nonneg_left hn2 aux_sym_9449
    linarith [h1 (Fin.last k)]
  have aux_sym_10018 := MeasureDistNs17.sum_le_lem_108 h_step_22903 (fun u => aux_sym_2804 (D₁.z u)) h_step_41279 hε0.le aux_sym_4786 aux_sym_9449 aux_sym_3163 h_step_53108 h_step_55247 h_step_32591 h_step_42937
  have h_step_27243 := (AuxNs5031.sum_le_lem_31 D₁ hp0).trans aux_sym_10018.2
  have aux_sym_9696 := MeasureDistNs21.aux_le_lem_3896 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) aux_sym_6640 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (aux_sym_6881 _) h_step_51237 h_step_18181 hA1 hA2
    aux_sym_5044 aux_sym_9466 h_step_42354 hε0.le aux_sym_3785 h_step_14561 hT he₀ (by norm_num) (by norm_num) (aux_sym_6881 _) hnx aux_sym_10018.1 h_step_27243
  linarith

theorem dist_log_ne_zero_lem_8 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = aux_sym_3825 (ν u)) → D.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty →
      D₁.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = aux_sym_10033.aux_decl_664 R (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) →
      D₁.z (Fin.last k) = aux_sym_10033.aux_decl_664 R (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂
        hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) →
        aux_sym_6129 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) := by
  obtain ⟨c₀, -, h_step_10179⟩ := AuxNs853.dist_log_ne_zero_lem_11 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_step_22233 h_step_49063 J k ν hν hk
    h_step_11153 σ' hσ1 h_step_41347 h_step_14181 R hR1 h_step_2433 h_step_49090 B' Z h_step_10233 e₀ he₀ s h_step_53213 hs D D₁ h_step_5815 h_step_11832 h_step_15703 h_step_31915 hDz h_step_29931
    h_step_13894 h_step_29484 h_step_5062
  obtain ⟨hU, hA1, hA2, aux_sym_5044, aux_sym_9466, hF, h_step_45346, h_step_7463, h_step_9407, h_step_22850, h_step_42354, hT, hε0, aux_sym_3785⟩ :=
    h_step_10179 c hc w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_step_22233 h_step_49063 J σ' hσ1 h_step_41347 R h_step_2433 B' Z h_step_10233
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22134 (Φ := Box Q) (Γ := Box N))
  have hB : AuxNs2909 B' := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22755 (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_step_18803, h_step_51237, h_step_18181, -⟩ := hU s h_step_53213
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_step_41279 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : aux_sym_2804 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) ≤
      aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := AuxNs5031.dist_le_lem_333 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)))
      ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) (aux_sym_9505 w.A.toAuxStruct53 B')
    linarith
  have aux_sym_9943 : aux_sym_34 B' (σ' • aux_sym_9505 w.A.toAuxStruct53 B') := (aux_lem_5172 B').1.smul σ' _ (aux_sym_9660 hB.1)
  have aux_sym_9320 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      aux_sym_2804 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := MeasureDistNs17.dist_le_lem_73 y (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B')
    have e2 := AuxNs5031.aux_le_lem_1798 (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) (σ' • aux_sym_9505 w.A.toAuxStruct53 B')
    rw [aux_eq_lem_14871, aux_eq_lem_14871] at e2
    have aux_sym_7858 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_step_41279
    have aux_sym_755 := mul_le_mul_of_nonneg_left hF h_step_41279
    linarith
  have h_step_16452 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_step_9407 h_step_16452
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have aux_sym_9449 : 0 ≤ hi := by linarith
  have aux_sym_3163 : 4 * hi ≤ k * σ' := by linarith
  have hn1 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ≤ sc.T := h_step_45346 (fun (z : Box N) (x : Pl ⊕ h_step_43816) => z (aux_sym_8068 e x))
  have hn2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) ≤ sc.T := h_step_7463 (fun (z : Box Q) (x : Pl ⊕ h_step_43816) => z (aux_sym_8068 e x))
  have h_step_24145 : ((hi.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ aux_sym_9449]
    have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381]
    have e1 := mul_le_mul_of_nonneg_left h_step_22850 aux_sym_9449
    have e2 : hi * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) h_step_41509
    linarith
  have hlast := AuxNs853.dist_le_of_log_nnreal_lem_4 (MeasureDistNs17.aux_lem_16242 aux_sym_5944.1 (fun (z : Box N) (x : Pl ⊕ h_step_43816) => z (aux_sym_8068 e x))) (MeasureDistNs17.aux_lem_16242 hB.1 (fun (z : Box Q) (x : Pl ⊕ h_step_43816) => z (aux_sym_8068 e x)))
    (by linarith) hε0 aux_sym_3785 hn1 hn2 hi.toNNReal h_step_24145
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ∧
      P (Fin.last k) = hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z))
      (fun u => σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨aux_sym_6353, h_step_35832, hQl⟩ : ∃ aux_sym_6353 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, aux_sym_6353 u.castSucc = σ' • aux_sym_9505 w.A.toAuxStruct53 B') ∧
      aux_sym_6353 (Fin.last k) = hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B'))
      (fun _ => σ' • aux_sym_9505 w.A.toAuxStruct53 B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨h_step_22903, h_step_53108, h_step_55247⟩ : ∃ h_step_22903 : Fin (k + 1) → ℝ, (∀ u : Fin k, h_step_22903 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      h_step_22903 (Fin.last k) = 1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, aux_sym_34 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact MeasureDistNs17.of_nnreal_lem_407 aux_sym_5944.1 (fun (z : Box N) (x : Pl ⊕ h_step_43816) => z (aux_sym_8068 e x)) _
    | cast j => rw [hPc j]; exact (aux_lem_5172 Z).1.smul σ' _ ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν j) N).fix Z aux_sym_5944)
  have hQ : ∀ u, aux_sym_34 B' (aux_sym_6353 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact MeasureDistNs17.of_nnreal_lem_407 hB.1 (fun (z : Box Q) (x : Pl ⊕ h_step_43816) => z (aux_sym_8068 e x)) _
    | cast j => rw [h_step_35832 j]; exact aux_sym_9943
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact h_step_29931
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ aux_sym_6353 u) ≤ h_step_22903 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, h_step_55247, h_step_5062]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ aux_sym_9449]
      linarith
    | cast j => rw [hPc j, h_step_35832 j, h_step_53108 j, h_step_29484 j]; exact (hU (ν j) (h_step_11153 j)).2.2.2
  have core := MeasureMatrixNs22.sum_le_of_dist_lem_3 hν hs h_step_10233 D D₁ h_step_5815 h_step_11832 h_step_15703 h_step_31915 P aux_sym_6353 hP hQ h0 h1
    ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z)
    ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).fix Z aux_sym_5944) ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).mean Z aux_sym_5944) h_step_18803
  have h_step_32591 : ∀ j : Fin k, aux_sym_2804 (D₁.z j.castSucc) ≤ h_step_22903 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, h_step_35832 j, h_step_53108 j] at e1
    rw [h_step_53108 j]
    exact aux_sym_9320 (ν j) (h_step_11153 j) _ e1
  have h_step_42937 : aux_sym_2804 (D₁.z (Fin.last k)) ≤ h_step_22903 (Fin.last k) + 2 * hi * sc.T := by
    have e1 := MeasureDistNs17.dist_le_lem_73 (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ aux_sym_6353 (Fin.last k))
    have e2 := AuxNs5031.aux_le_lem_1798 (P (Fin.last k)) (aux_sym_6353 (Fin.last k))
    have aux_sym_7858 : aux_sym_2804 (P (Fin.last k)) ≤ hi * sc.T := by
      rw [hPl, aux_eq_lem_14871, Real.coe_toNNReal _ aux_sym_9449]; exact mul_le_mul_of_nonneg_left hn1 aux_sym_9449
    have aux_sym_755 : aux_sym_2804 (aux_sym_6353 (Fin.last k)) ≤ hi * sc.T := by
      rw [hQl, aux_eq_lem_14871, Real.coe_toNNReal _ aux_sym_9449]; exact mul_le_mul_of_nonneg_left hn2 aux_sym_9449
    linarith [h1 (Fin.last k)]
  have aux_sym_10018 := MeasureDistNs17.sum_le_lem_108 h_step_22903 (fun u => aux_sym_2804 (D₁.z u)) h_step_41279 hε0.le aux_sym_4786 aux_sym_9449 aux_sym_3163 h_step_53108 h_step_55247 h_step_32591 h_step_42937
  have h_step_27243 := (AuxNs5031.sum_le_lem_31 D₁ hp0).trans aux_sym_10018.2
  have aux_sym_9696 := MeasureDistNs21.aux_le_lem_3896 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) aux_sym_6640 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (aux_sym_6881 _) h_step_51237 h_step_18181 hA1 hA2
    aux_sym_5044 aux_sym_9466 h_step_42354 hε0.le aux_sym_3785 h_step_14561 hT he₀ (by norm_num) (by norm_num) (aux_sym_6881 _) hnx aux_sym_10018.1 h_step_27243
  linarith

end aux_sym_10207.AuxNs124.AuxNs1530
