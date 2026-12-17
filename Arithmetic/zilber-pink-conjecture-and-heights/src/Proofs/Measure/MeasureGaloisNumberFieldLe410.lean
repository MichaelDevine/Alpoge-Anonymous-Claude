module
public import Proofs.Measure.MeasureGaloisNumberField298
public import Proofs.General.ExpLe9
public import Proofs.Metric.PrimeDistNnrealLe3
public import Proofs.Metric.PrimeDistNnreal
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.General.LogLe72
public import Proofs.General.AuxLeLemmas194

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs35

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (S : AuxNs3891 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

theorem number_field_log_le_lem_4 (v : C) :
    Real.log (1 + NumberField.house ((S.D.ul v : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
  LogNs15.log_le_lem_601 (by rw [S.T_eq]; exact LogNs15.aux_sym_5686 S.fld_1559) (NumberField.house_nonneg _)
    (S.D.aux_sym_7599 v)

theorem aux_le_lem_5078 : aux_sym_2804 S.D.auxDef_261 ^ 2 ≤ S.aux_sym_6063 + S.aux_sym_5427 ^ (-200 : ℤ) := by
  obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := S.fld_833 S.D.c₀
  have h1 := S.D.le_of_number_field_log_lem_2 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (number_field_log_le_lem_4 S S.D.c₀) V₀ h_step_47763 hpr _ aux_sym_6778
  have h2 := LogNs15.aux_le_lem_10447 S.fld_1559 (aux_sym_6881 _) S.aux_sym_663
  rw [S.T_eq] at h1
  simp only [AuxNs3891.aux_sym_6063, AuxNs3891.Φ]
  linarith

end MeasureGaloisNs35

namespace AuxNs3891

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (S : AuxNs3891 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

theorem of_nnreal_lem_66 (hτ : S.E.aux_sym_7877.τ = S.D.aux_sym_7877.τ) (aux_sym_2277 HI : ℝ≥0) (h_step_46242 : (aux_sym_2277 : ℝ) ≤ S.D.lo)
    (h_step_36193 : (aux_sym_2277 : ℝ) ≤ g.β * S.aux_sym_5427 ^ 2) (h_step_17712 : 1 ≤ HI) (h_step_11065 : S.D.hi ≤ HI)
    (h_step_278 : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.nnrealDef_102 S.D.auxDef_261 aux_sym_2277 HI S.D.aux_sym_1718 S.D.aux_sym_1612 := by
  have hβ := g.fld_2271
  have hT := S.fld_1559
  have aux_sym_4786 : 0 < S.aux_sym_5427 := by linarith
  have aux_sym_2202 : ∀ v, S.E.aux_sym_283 v = S.D.aux_sym_283 v := by
    intro v; simp only [aux_sym_2505.aux_sym_283, hτ, S.aux_sym_7830]
  have h_step_12402 : ∀ v, S.E.aux_sym_3073 v = S.D.aux_sym_3073 v := by
    intro v; simp only [aux_sym_2505.aux_sym_3073, S.X_eq, S.aux_sym_7830, S.aux_sym_8968]
  have ho : S.D.o ≤ S.aux_sym_2487 := by
    simp only [aux_sym_2505.o, AuxNs3891.aux_sym_2487]; rw [S.T_eq]; exact LogNs15.aux_sym_3641 hT hβ.le
  have h_step_6475 : 0 ≤ S.D.o := by simp only [aux_sym_2505.o]; have := sc.T; positivity
  unfold AuxNs3891.nnrealDef_102
  refine ⟨S.D.aux_sym_4288, MeasureGaloisNs35.aux_le_lem_5078 S, ?_, ?_, ?_, ?_⟩
  · have h1 := S.D.le_of_nnreal_lem_193 HI h_step_17712 h_step_11065 h_step_278
    rw [S.aux_sym_8968]
    refine le_trans ?_ h1
    linarith
  · intro v
    have h1 := S.D.le_of_nnreal_lem_50 v aux_sym_2277 h_step_46242
    rw [aux_sym_2202 v, h_step_12402 v, S.fld_2483]
    refine le_trans ?_ h1
    linarith
  · intro v
    obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := S.fld_833 v
    have h_step_53108 : ((S.δ * aux_sym_2277 : ℝ≥0) : ℝ) = S.aux_sym_5427 ^ (-40 : ℤ) * aux_sym_2277 := by
      simp only [AuxNs3891.δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg aux_sym_4786.le _)]
    have h_step_15983 : ((S.δ * aux_sym_2277 : ℝ≥0) : ℝ) ≤ g.β := by
      rw [h_step_53108]; exact LogNs15.aux_le_lem_6812 hT hβ.le aux_sym_2277.2 h_step_36193
    have h_step_39691 : ((S.δ * aux_sym_2277 : ℝ≥0) : ℝ) ≤ S.D.aux_sym_7877.aux_sym_998 := by rw [S.fld_974]; exact h_step_15983
    have h1 := S.D.le_of_number_field_log_lem_3 (S.D.ul v) (S.D.off v) (MeasureGaloisNs35.number_field_log_le_lem_4 S v) v rfl V₀ h_step_47763 hpr _ aux_sym_6778 (S.δ * aux_sym_2277) h_step_39691
    rw [aux_sym_2202 v]
    refine le_trans ?_ h1
    rw [S.aux_sym_7192 v, S.T_eq]
    have h2 := LogNs15.aux_le_lem_538 hT (NNReal.coe_nonneg _) h_step_15983 (aux_sym_6881 _) S.aux_sym_663
    simp only [AuxNs3891.aux_sym_6063, AuxNs3891.Φ, AuxNs3891.aux_sym_2487]
    linarith
  · have h1 := S.D.aux_le_lem_6281 S.B S.hB
    have h_step_43712 : (0 : ℝ) ≤ HI := HI.2
    have hpos : 0 < g.β * sc.T ^ 2 := by
      have : 0 < sc.T := by rw [S.T_eq]; positivity
      positivity
    have h2 : (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ S.D.o := by
      calc (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ (g.β * sc.T ^ 2) * (S.D.o / (g.β * sc.T ^ 2)) :=
            mul_le_mul_of_nonneg_right h_step_278 (div_nonneg h_step_6475 hpos.le)
        _ = S.D.o := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 h_step_43712
    linarith

set_option maxHeartbeats 800000 in
theorem le_of_exp_lem_50 (hτ : S.E.aux_sym_7877.τ = S.D.aux_sym_7877.τ) (hη : S.aux_sym_5427⁻¹ ≤ g.η) (h_step_21851 : g.η ≤ 1)
    (hθ : S.D.hi ≤ Real.exp (-g.η) * S.E.lo) (h_step_37396 : 1 ≤ Real.exp (-g.η) * S.E.lo)
    (h_step_47149 : S.E.lo ≤ g.β * S.aux_sym_5427 ^ 3) :
    aux_sym_6129 S.E.auxDef_261 S.D.auxDef_261 ≤ aux_sym_6129 (S.Φ S.D.c₀) (w.auxDef_6224 p S.u') + S.aux_sym_5427 ^ (-31 : ℤ) := by
  have hβ := g.fld_2271
  have hT := S.fld_1559
  have aux_sym_4786 : 0 < S.aux_sym_5427 := by linarith
  have h_step_25833 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr aux_sym_4786) hη
  have h_step_54627 : 0 ≤ S.E.lo := le_trans hβ.le S.E.aux_sym_4805
  have h_step_41881 : 0 < Real.exp (-g.η) := Real.exp_pos _
  have h_step_13406 : Real.exp (-g.η) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero] at h
  obtain ⟨θ, h_step_5732⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, h_step_41881.le⟩, rfl⟩
  obtain ⟨aux_sym_2232, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = S.E.lo := ⟨⟨_, h_step_54627⟩, rfl⟩
  obtain ⟨h_step_20933, h_step_54648⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hβ.le⟩, rfl⟩
  have h_step_54337 : 0 < θ := by rw [← NNReal.coe_pos, h_step_5732]; exact h_step_41881
  have h_step_19380 : θ < 1 := by rw [← NNReal.coe_lt_coe, h_step_5732, NNReal.coe_one]; exact h_step_13406
  have h_step_21054 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt h_step_19380
  have h_step_43201 : 0 < h_step_20933 := by rw [← NNReal.coe_pos, h_step_54648]; exact hβ
  obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * aux_sym_2232 := ⟨_, rfl⟩
  obtain ⟨ε, h_step_56105⟩ : ∃ ε : ℝ≥0, ε = (1 - θ) * h_step_20933 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [h_step_56105]; exact mul_pos h_step_21054 h_step_43201
  have hc : ε / (1 - θ) = h_step_20933 := by rw [h_step_56105, mul_div_cancel_left₀ _ h_step_21054.ne']
  have h_step_9407 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
    rw [h_step_56105, NNReal.coe_mul, NNReal.coe_sub h_step_19380.le, NNReal.coe_one, h_step_5732, h_step_54648]
  have htc : (t : ℝ) = Real.exp (-g.η) * S.E.lo := by rw [htd, NNReal.coe_mul, h_step_5732, hloc]
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
  have h_step_30750 : (t : ℝ) ≤ S.E.lo := by rw [htc]; nlinarith
  have htT : (t : ℝ) ≤ g.β * S.aux_sym_5427 ^ 3 := h_step_30750.trans h_step_47149
  have aux_sym_9278 : g.β * S.aux_sym_5427 ^ 3 ≤ g.β * sc.T ^ 2 := by
    rw [S.T_eq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hβ.le
  obtain ⟨F, h_step_55963⟩ : ∃ F, F = S.D.aux_sym_7528 S.D.Y := ⟨_, rfl⟩
  obtain ⟨y, h_step_33282⟩ : ∃ y, y = w.auxDef_6224 p S.u' := ⟨_, rfl⟩
  have hEF : S.E.aux_sym_7528 S.E.Y = F := by rw [h_step_55963, S.aux_sym_8968]
  have hOr := S.aux_sym_667
  obtain ⟨Or, h_step_12883⟩ : ∃ Or, Or = S.E.aux_sym_7097 (6 * S.E.aux_sym_2174 * √sc.T) := ⟨_, rfl⟩
  rw [← h_step_12883] at hOr
  have aux_sym_6142 : (0 : ℝ) ≤ S.E.cur.k := Nat.cast_nonneg _
  have h_step_5902 := S.E.aux_sym_7877.fld_529
  have h_step_47831 : 0 < S.E.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ h_step_5902
  have h_step_18571 : 0 < sc.T := by rw [S.T_eq]; positivity
  have h_step_43569 : 0 ≤ Or := by
    rw [h_step_12883]; simp only [aux_sym_2505.aux_sym_7097, aux_sym_2505.aux_sym_2174]; positivity
  have h_step_33009 := S.fld_2038
  have hny := aux_sym_6881 y
  have h_step_50586 : S.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
  have h_step_22445 : S.E.aux_sym_2174 = 4 * sc.T ^ (-9 : ℤ) := rfl
  have h_step_18320 : S.D.aux_sym_2174 = 4 * sc.T ^ (-9 : ℤ) := rfl
  obtain ⟨h_step_15509, h_step_37721⟩ : ∃ h_step_15509 : ℝ, h_step_15509 = 20 * g.β * sc.T ^ (-20 : ℤ) + Or / (S.E.cur.k * S.E.aux_sym_7877.aux_sym_998) +
      S.E.lo * S.aux_sym_3172 + g.β * (aux_sym_2804 y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (S.E.cur.k * S.E.aux_sym_7877.aux_sym_998 ^ 2) := ⟨_, rfl⟩
  have aux_sym_8976 := S.E.le_of_nnreal_lem_135 hOr aux_sym_2232 hloc.le
  rw [hEF] at aux_sym_8976
  have aux_sym_2955 : θ⁻¹ • (t • F) = aux_sym_2232 • F := by rw [smul_smul, htd, inv_mul_cancel_left₀ h_step_54337.ne']
  have hg1 : (t : ℝ) * (S.E.sumDef_92 + S.aux_sym_3172) / θ - h_step_15509 ≤ AuxNs4528.aux_sym_281 OnePoint.infty (θ⁻¹ • (t • F)) S.E.auxDef_261 := by
    rw [aux_sym_2955]
    refine le_trans ?_ aux_sym_8976
    have h_step_33380 : (θ : ℝ) ≠ 0 := by rw [h_step_5732]; exact h_step_41881.ne'
    have e1 : (t : ℝ) * (S.E.sumDef_92 + S.aux_sym_3172) / θ = aux_sym_2232 * (S.E.sumDef_92 + S.aux_sym_3172) := by
      rw [htd, NNReal.coe_mul]; field_simp
    rw [e1, hloc]
    have : 0 ≤ g.β * (aux_sym_2804 y + 1) * sc.T ^ (-8 : ℤ) := by positivity
    have : 0 ≤ g.β * Or / (S.E.cur.k * S.E.aux_sym_7877.aux_sym_998 ^ 2) := by positivity
    rw [h_step_37721, ← h_step_50586]
    nlinarith
  have h_step_42453 := S.E.le_of_nnreal_lem_32 hOr S.u' S.fld_2762 (ε / (1 - θ)) (by rw [hc, h_step_54648]; exact h_step_5902)
  rw [← h_step_33282] at h_step_42453
  have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * aux_sym_2804 y ^ 2 - h_step_15509 ≤
      AuxNs4528.aux_sym_281 OnePoint.infty ((ε / (1 - θ)) • y) S.E.auxDef_261 := by
    refine le_trans ?_ h_step_42453
    have hcc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = g.β := by rw [hc, h_step_54648]
    rw [hcc]
    have : 0 ≤ 20 * g.β * sc.T ^ (-20 : ℤ) := by positivity
    have : 0 ≤ Or / (S.E.cur.k * S.E.aux_sym_7877.aux_sym_998) := by positivity
    have : 0 ≤ S.E.lo * S.aux_sym_3172 := mul_nonneg h_step_54627 h_step_33009
    rw [h_step_37721]
    linarith
  have hg3 : aux_sym_6129 (t • F) y ≤ (t : ℝ) * (S.E.sumDef_92 + S.aux_sym_3172) := by
    rw [aux_sym_1725, aux_sym_876, h_step_33282, h_step_55963]
    exact mul_le_mul_of_nonneg_left S.aux_sym_10615 aux_sym_9449
  have h_step_39062 := S.E.dist_le_lem_318 hOr S.u' S.fld_2762
  rw [← h_step_33282] at h_step_39062
  have h_step_9445 := aux_sym_9833.Field.AuxNs6869.aux_sym_5421 _ OnePoint.infty θ ε h_step_54337 h_step_19380 hε0 hg1 hg2 hg3 h_step_39062
  have h_step_46002 : F = w.auxDef_6224 p (S.aux_sym_2822.top w.W) := by
    rw [aux_eq_lem_7841, h_step_55963]; exact S.aux_sym_2192.top.symm
  have h_step_33404 : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (S.aux_sym_2822.top w.W)) (w.auxDef_6224 p (S.aux_sym_2822.aux_sym_191 w.W)) := by
    have h := of_nnreal_lem_53 w.toAuxStruct6 p S.aux_sym_2822 1
    rwa [one_smul, one_smul] at h
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (t • F) (t • w.auxDef_6224 p (S.aux_sym_2822.aux_sym_191 w.W)) := by
    rw [h_step_46002]; exact h_step_33404.smul t
  have hk : aux_sym_6440.AuxNs5301 (t • F) (t • w.auxDef_6224 p (S.aux_sym_2822.aux_sym_191 w.W)) y := by
    rw [h_step_46002, h_step_33282]; exact aux_sym_6440.aux_sym_9799.of_nnreal_lem_149 h_step_33404 S.aux_sym_8226 t
  have hζ := S.E.aux_le_lem_236 S.u' S.fld_2762
  rw [← h_step_33282] at hζ
  have h_step_42946 := S.D.le_of_nnreal_lem_193 t (by rw [← NNReal.coe_le_coe, NNReal.coe_one, htc]; exact h_step_37396)
    (by rw [htc]; exact hθ) (htT.trans aux_sym_9278)
  rw [← h_step_55963] at h_step_42946
  obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := S.fld_833 S.D.c₀
  have h_step_23817 := S.D.dist_le_of_number_field_log_lem (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (MeasureGaloisNs35.number_field_log_le_lem_4 S S.D.c₀) S.D.c₀ rfl V₀ h_step_47763 hpr _ aux_sym_6778
  have hβ' : -((t : ℝ) * (S.D.aux_sym_1612 + S.aux_sym_3172)) ≤ aux_sym_6129 (S.Φ S.D.c₀) (t • w.auxDef_6224 p (S.aux_sym_2822.aux_sym_191 w.W)) := by
    rw [eq_of_nnreal_lem_359]
    have h := mul_le_mul_of_nonneg_left S.negY aux_sym_9449
    unfold AuxNs3891.Φ
    linarith
  rw [sub_sub] at h_step_9445
  have h_step_12413 := aux_sym_9833.Field.AuxNs6869.swap _ OnePoint.infty (S.D.aux_sym_283 S.D.c₀) ε h_step_19063 hk h_step_9445 hζ S.D.aux_sym_4288 h_step_42946 h_step_23817 hβ'
  have hω : aux_sym_2804 S.D.auxDef_261 ^ 2 ≤ S.aux_sym_5427 ^ 6 + 1 := by
    have h1 := MeasureGaloisNs35.aux_le_lem_5078 S
    have h2 : S.aux_sym_5427 ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h3 : S.aux_sym_6063 ≤ S.aux_sym_5427 ^ 6 := S.aux_sym_663
    linarith
  have h_step_51897 : g.β / (2 * S.aux_sym_5427) ≤ ε := by rw [h_step_9407]; exact exp_le_lem_10 aux_sym_4786 hη h_step_21851 hβ.le
  have h_step_19282 : (ε : ℝ) ≤ g.β := by rw [h_step_9407]; nlinarith
  have hnum := AuxNs4051.aux_le_lem_4729 (T := sc.T) (aux_sym_998 := S.E.aux_sym_7877.aux_sym_998) (k := S.E.cur.k) (lo := S.E.lo) (aux_sym_3172 := S.aux_sym_3172)
    (ny := aux_sym_2804 y) (h_step_46425 := aux_sym_2804 F) (h_step_9067 := aux_sym_2804 S.D.auxDef_261) (Or := Or) hT S.T_eq hβ h_step_5902 aux_sym_6142
    (by rw [h_step_12883]; rfl) h_step_51897 h_step_19282 aux_sym_9449 htT h_step_54627 h_step_47149 h_step_33009 S.fld_2660 hny (by rw [h_step_33282]; exact S.aux_sym_7832)
    (aux_sym_6881 _) (by rw [h_step_55963]; exact S.aux_sym_7424) (aux_sym_6881 _) hω
  rw [aux_eq_lem_14871] at h_step_12413
  rw [← h_step_37721] at hnum
  rw [h_step_18320, h_step_22445] at h_step_12413
  have h_step_32980 : (ε : ℝ) * aux_sym_6129 S.E.auxDef_261 S.D.auxDef_261 ≤ ε * aux_sym_6129 (w.auxDef_6224 p (S.xs S.D.c₀)) y + t * (S.D.aux_sym_1612 + S.aux_sym_3172) -
      (t * S.D.aux_sym_1612 - 20 * g.β * sc.T ^ (-20 : ℤ)) + 4 * sc.T ^ (-9 : ℤ) * (t * aux_sym_2804 F + ε * aux_sym_2804 y) +
      aux_sym_2804 S.D.auxDef_261 * √((ε : ℝ) ^ 2 * ((aux_sym_2804 y + 1) * sc.T ^ (-8 : ℤ)) +
        2 * ε * (h_step_15509 + t * aux_sym_2804 F * (4 * sc.T ^ (-9 : ℤ) + √(2 * Or / S.E.cur.k) / S.E.aux_sym_7877.aux_sym_998))) := h_step_12413
  have hfin : (ε : ℝ) * aux_sym_6129 S.E.auxDef_261 S.D.auxDef_261 ≤ ε * (aux_sym_6129 (S.Φ S.D.c₀) y + S.aux_sym_5427 ^ (-31 : ℤ)) := by
    clear * - h_step_32980 hnum
    unfold AuxNs3891.Φ
    linarith
  rw [← h_step_33282]
  exact le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)

end AuxNs3891

end aux_sym_9833.Field.AuxNs305.AuxNs6869
