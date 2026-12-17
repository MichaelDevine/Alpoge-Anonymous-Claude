module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodLogEqZero

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.DistLogNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem log_sqrt_le_lem_10 (hS : expNnrealDef_4) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs124.AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (ζ : ∀ α, ZmodDistLogStruct2 w sc (N α) (st α)), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
    ∀ {v : ℤ} {Hn J₀ ϖ : ℝ}, 0 ≤ v → (v : ℝ) ≤ Hn → Hn ≤ H → 4 ≤ J₀ →
      (∀ π, Hn * J₀ * N (e.lo π) ≤ N (e.up π)) → ϖ ^ 2 = 10 * Real.log J₀ / J₀ → 0 ≤ ϖ →
      aux_sym_7087 (e.auxDef_15 v (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) (AuxNs124.auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) v N)
        (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := by
  obtain ⟨c₀, hc₀⟩ := AuxNs124.log_nnreal_le_lem_44 hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG σ Pl h_step_43816 _ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J ζ _ v Hn J₀ ϖ aux_sym_6589 h_step_738 h_step_38948 hJ₀ aux_sym_3898 hϖ h_step_47700
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have habs : ((|v| : ℤ) : ℝ) = (v : ℝ) := by rw [abs_of_nonneg aux_sym_6589]
  have h_step_3873 := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_step_10179 J v
    (by simp only [Int.cast_abs] at habs ⊢; rw [habs]; linarith) ζ J₀ (by linarith) (by
      intro π
      have h1 := aux_sym_3898 π
      have hN : (0 : ℝ) ≤ (N (e.lo π) : ℝ) := Nat.cast_nonneg _
      simp only [Int.cast_abs] at habs ⊢
      rw [habs, mul_one]
      have : (v : ℝ) * J₀ * N (e.lo π) ≤ Hn * J₀ * N (e.lo π) := by
        apply mul_le_mul_of_nonneg_right _ hN
        exact mul_le_mul_of_nonneg_right h_step_738 (by linarith)
      linarith)
  have h_step_615 : √(10 * Real.log J₀ / J₀) = ϖ := by
    rw [← hϖ, Real.sqrt_sq h_step_47700]
  rw [h_step_615] at h_step_3873
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    rw [← h]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card h_step_43816) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  intro X hX
  have hw := h_step_3873 X hX
  have h_step_26685 : aux_sym_4249.aux_sym_1256.H (fun o => e.aux_sym_6877 v (X o)) ≤ Fintype.card Pl * (10 * Real.log J₀ / J₀) :=
    aux_sym_6449.log_card_le_lem_58 e aux_sym_6589 h_step_738 (by linarith) X hX aux_sym_3898
  have hloc : Loc (fun o => e.aux_sym_6877 v (X o)) := hX.1.comp fun x => e.aux_sym_6877 v x
  have h_step_14260 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o)) ^ 2 ≤ (ϖ * √(Fintype.card σ)) ^ 2 := by
    rw [aux_eq_lem_12804 hloc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hϖ, mul_comm]
    exact h_step_26685.trans (mul_le_mul_of_nonneg_right hcard (by rw [← hϖ]; positivity))
  have h_step_52342 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o)) ≤ ϖ * √(Fintype.card σ) :=
    (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 h_step_14260
  have aux_sym_9320 : dist ((e.auxDef_15 v (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)).Y X)
      ((AuxNs124.zmodDef_145 e (fun α => (ζ α).toAuxStruct302) v).Y X) ≤ ϖ * √(Fintype.card σ) := by
    change dist ((AuxNs124.zmodDef_145 e (fun α => (ζ α).toAuxStruct302) v).Y X ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o)) _ ≤ _
    rw [dist_comm, aux_sym_4249.aux_sym_10020.dist_eq_lem_127, aux_sym_4249.aux_sym_10020.aux_eq_lem_14871, NNReal.coe_one, one_mul]
    exact h_step_52342
  have hs : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have h_step_47183 : 10 / sc.T ≤ 20 / sc.T := by
    apply div_le_div_of_nonneg_right (by norm_num) (by linarith)
  calc dist ((e.auxDef_15 v (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)).Y X)
        ((AuxNs124.auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) v N).Y X)
      ≤ dist ((e.auxDef_15 v (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)).Y X)
          ((AuxNs124.zmodDef_145 e (fun α => (ζ α).toAuxStruct302) v).Y X) +
        dist ((AuxNs124.zmodDef_145 e (fun α => (ζ α).toAuxStruct302) v).Y X)
          ((AuxNs124.auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) v N).Y X) := dist_triangle _ _ _
    _ ≤ ϖ * √(Fintype.card σ) + √(Fintype.card σ) * (5 * ϖ + 10 / sc.T) := by
        rw [dist_comm ((AuxNs124.zmodDef_145 e _ v).Y X)]
        exact add_le_add aux_sym_9320 hw
    _ ≤ 9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T := by
        have h1 : √(Fintype.card σ : ℝ) * (10 / sc.T) ≤ √(Fintype.card σ : ℝ) * (20 / sc.T) :=
          mul_le_mul_of_nonneg_left h_step_47183 hs
        have h2 : 0 ≤ ϖ * √(Fintype.card σ : ℝ) := mul_nonneg h_step_47700 hs
        have e1 : 20 * Real.sqrt (Fintype.card σ) / sc.T = √(Fintype.card σ : ℝ) * (20 / sc.T) := by ring
        rw [e1]
        nlinarith

end aux_sym_10207.aux_sym_5838.DistLogNs
