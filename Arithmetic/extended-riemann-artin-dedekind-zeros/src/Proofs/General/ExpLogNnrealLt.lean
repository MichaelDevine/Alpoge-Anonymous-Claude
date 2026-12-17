module

public import Proofs.Metric.RingHomZmodDist
public import Proofs.Measure.MeasureExpLog5
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureMatrixZmod20
public import Proofs.Measure.MeasureIntegrableZmod
public import Proofs.Measure.MeasureMatrixDet32
public import Proofs.Metric.AlgHomZmodPrimeEq3
public import Proofs.Measure.MeasureIntegrableIntegralLe78
public import Proofs.Measure.MeasureMatrixZmod26
public import Proofs.Measure.MeasureMatrixZmod15
public import Proofs.Metric.ZmodPrimeDistEqZero
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Measure.MeasureExpNnrealLt

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs3354

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]


theorem log_lt_of_nnreal_lem_4 (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η μ : ℝ} (hμ : 0 < μ) (α : σ) (j : ℕ) :
    aux_sym_9581 h η (auxDef_10359 A f) α j μ = A * (if j < f α (⌈Real.log (μ / h) / η⌉ - 1) then 1 else 0) := by
  simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831, hμ, ↓reduceIte, auxDef_10359, nnrealDef_179, aux_sym_2427.aux_decl_583]

theorem aux_eq_zero_lem_1113 (P : σ → aux_sym_2427) {h η μ : ℝ} (hμ : μ ≤ 0) (α : σ) (j : ℕ) : aux_sym_9581 h η P α j μ = 0 := by
  simp [aux_sym_9581, aux_sym_2427.aux_sym_3831, not_lt.2 hμ]

theorem log_lt_of_nnreal_lem_3 (e : aux_sym_6449 Pl h_step_43816 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.up π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then aux_sym_9581 h η (auxDef_10359 A f) (e.up π) j μ - aux_sym_6449.aux_decl_26 h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else aux_sym_9581 h η (auxDef_10359 A f) (e.up π) j μ := by
  simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831, hμ, ↓reduceIte, nnrealDef_75, aux_sym_6449.nnrealDef_46, aux_sym_6449.up, Equiv.symm_apply_apply]

theorem log_lt_of_nnreal_lem (e : aux_sym_6449 Pl h_step_43816 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.lo π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) j μ + aux_sym_6449.aux_decl_26 h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) j μ := by
  simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831, hμ, ↓reduceIte, nnrealDef_75, aux_sym_6449.nnrealDef_46, aux_sym_6449.lo, Equiv.symm_apply_apply]
  rfl


theorem exp_log_le_lem_130 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set x := Real.log (μ / h) / η with hx
  have h1 : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by
    push_cast; linarith [Int.ceil_lt_add_one x]
  have h2 : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil x]
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  have hl : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  constructor
  · have : ((⌈x⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by rw [hl]; exact mul_lt_mul_of_pos_right h1 hη
    have := Real.exp_lt_exp.2 this
    rw [Real.exp_log h_step_27654] at this
    rw [lt_div_iff₀ hh] at this
    linarith
  · have : Real.log (μ / h) ≤ (((⌈x⌉ - 1 : ℤ) : ℝ) + 1) * η := by rw [hl]; exact mul_le_mul_of_nonneg_right h2 hη.le
    have := Real.exp_le_exp.2 this
    rw [Real.exp_log h_step_27654, div_le_iff₀ hh] at this
    linarith

theorem aux_le_lem_782 {h η μ H lam : ℝ} (hh : 0 < h) (hη : 0 < η) (h_step_6656 : H * Real.exp (-η) < μ) (h_step_43708 : μ ≤ H)
    (h_step_20396 : H ≤ 1.9 * h) (aux_sym_6910 : 16 * h ≤ lam) : 0 ≤ (H - μ) / lam ∧ (H - μ) / lam ≤ η / 4 := by
  have h_step_41741 : 0 < lam := by linarith
  have he : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h_step_13406 : Real.exp (-η) < 1 := by
    have := Real.exp_lt_exp.2 (show -η < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h_step_8519 : 0 ≤ H := by nlinarith [Real.exp_pos (-η)]
  constructor
  · exact div_nonneg (by linarith) h_step_41741.le
  · rw [div_le_iff₀ h_step_41741]
    have : H - μ ≤ H * η := by nlinarith
    nlinarith


theorem exp_log_le_of_nnreal_lem {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)) :
    j < m ∧ h < μ ∧ μ ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) * Real.exp (-η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
  have h_step_12154 : (0 : ℝ) < t := by exact_mod_cast hH.aux_sym_2130
  have hh : 0 < h := lt_of_lt_of_le h_step_12154 hH.aux_sym_3801
  have hη := hH.fld_2681
  obtain ⟨hb1, hb2⟩ := exp_log_le_lem_130 hh hη hμ
  rw [← hκ] at hb1 hb2
  have h_step_37854 : A ≠ 0 := by
    intro h0
    have := hH.aux_sym_10029
    rw [h0] at this
    norm_num at this
  have aux_sym_8036 : auxDef_10359 A f (e.up π) j κ ≠ 0 := by
    simp only [auxDef_10359, nnrealDef_179, aux_sym_2427.aux_decl_583, (hD.1 ▸ hD.2 : j < f (e.up π) κ), ↓reduceIte, mul_one]
    exact h_step_37854
  obtain ⟨aux_sym_6142, aux_sym_6640⟩ := (hH.ok (e.up π)).2.2.2 j κ aux_sym_8036
  have hjm : j < m := lt_of_lt_of_le (hD.1 ▸ hD.2) (hH.aux_sym_1246 _ _)
  have h_step_2061 : (0 : ℝ) ≤ κ := by exact_mod_cast le_trans hH.fld_864 aux_sym_6142
  have h_step_12079 : (κ : ℝ) + 1 ≤ k₁ := by exact_mod_cast aux_sym_6640
  have h_step_34010 : 1 ≤ Real.exp ((κ : ℝ) * η) := Real.one_le_exp (mul_nonneg h_step_2061 hη.le)
  have h_step_19585 : Real.exp (((κ : ℝ) + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_step_12079 hη.le)) hH.ratio
  have hsplit : Real.exp (((κ : ℝ) + 1) * η) * Real.exp (-η) = Real.exp ((κ : ℝ) * η) := by
    rw [← Real.exp_add]; ring_nf
  refine ⟨hjm, ?_, ?_, ?_, ?_, hb2⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [mul_assoc, hsplit]; exact hb1

theorem nnreal_le_lem_70 {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π) - Cone.aux_sym_6004 k (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π))
        (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.up π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π) - Cone.aux_sym_6004 k (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π))
        (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)))) j μ ≠ aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.up π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have h_step_12154 : (0 : ℝ) < t := by exact_mod_cast hH.aux_sym_2130
  have aux_sym_9449 : t ≠ 0 := ne_of_gt hH.aux_sym_2130
  have h_step_52513 : 0 ≤ η / 4 := by linarith [hH.fld_2681]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Cone.aux_sym_6004]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [aux_eq_zero_lem_1113 _ hμ, h_step_52513]
  rw [log_lt_of_nnreal_lem_3 e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, h_step_6790, h_step_49273, h_step_20396, h_step_16224, h_step_47422⟩ := exp_log_le_of_nnreal_lem hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with h_step_41540
    have h_step_37854 : A ≠ 0 := by
      intro h0
      have := hH.aux_sym_10029
      rw [h0] at this
      norm_num at this
    have hA2 : (1 / 2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hH.aux_sym_10029
    have hX : aux_sym_9581 h η (auxDef_10359 A f) (e.up π) j μ = A := by
      rw [log_lt_of_nnreal_lem_4 A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) j μ = 0 := by
      rw [log_lt_of_nnreal_lem_4 A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have aux_sym_8036 : ¬ (t * A = t * 0) := by simp [aux_sym_9449, h_step_37854]
    rw [if_neg aux_sym_8036]
    have aux_sym_6142 : (0 : ℝ) < k := by have := hH.aux_sym_4204; exact_mod_cast (by omega : 0 < k)
    have aux_sym_6910 := hH.aux_sym_2466
    have h_step_28674 := hH.aux_sym_6560
    have hh : 0 < h := lt_of_lt_of_le h_step_12154 hH.aux_sym_3801
    have h_step_45126 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have h_step_13370 : μ.toNNReal / (k : ℝ≥0) ≤ t * A := by
      rw [← NNReal.coe_le_coe, h_step_45126, NNReal.coe_mul, div_le_iff₀ aux_sym_6142]
      nlinarith
    have h_step_22666 : ((aux_sym_6449.aux_decl_26 h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [aux_sym_6449.aux_decl_26, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have h_step_12890 : aux_sym_6449.aux_decl_26 h η lam κ ≤ A := by
      rw [← NNReal.coe_le_coe, h_step_22666, div_le_iff₀ (by linarith)]
      nlinarith
    have aux_sym_1515 : ((t⁻¹ * (t * A - μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((A - aux_sym_6449.aux_decl_26 h η lam κ : ℝ≥0) : ℝ) =
        (H - μ) / lam := by
      rw [NNReal.coe_mul, NNReal.coe_sub h_step_13370, NNReal.coe_sub h_step_12890, h_step_45126, h_step_22666, NNReal.coe_inv, NNReal.coe_mul, aux_sym_6910]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := aux_le_lem_782 hh hH.fld_2681 h_step_16224 h_step_47422 h_step_20396 h_step_28674
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [aux_sym_1515, abs_of_nonneg hg0]
    exact hg1
  · have heq : aux_sym_9581 h η (auxDef_10359 A f) (e.up π) j μ = aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) j μ := by
      rw [log_lt_of_nnreal_lem_4 A f hμ, log_lt_of_nnreal_lem_4 A f hμ]
      congr 1
      have aux_sym_7039 := hH.aux_sym_3472 π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 aux_sym_7039.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, aux_sym_9449, h_step_52513]

theorem nnreal_le_lem_3 {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) + Cone.aux_sym_6004 k (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π))
        (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.lo π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) + Cone.aux_sym_6004 k (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π))
        (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)))) j μ ≠ aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.lo π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have h_step_12154 : (0 : ℝ) < t := by exact_mod_cast hH.aux_sym_2130
  have aux_sym_9449 : t ≠ 0 := ne_of_gt hH.aux_sym_2130
  have h_step_52513 : 0 ≤ η / 4 := by linarith [hH.fld_2681]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Cone.aux_sym_6004]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [aux_eq_zero_lem_1113 _ hμ, h_step_52513]
  rw [log_lt_of_nnreal_lem e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, h_step_6790, h_step_49273, h_step_20396, h_step_16224, h_step_47422⟩ := exp_log_le_of_nnreal_lem hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with h_step_41540
    have h_step_37854 : A ≠ 0 := by
      intro h0
      have := hH.aux_sym_10029
      rw [h0] at this
      norm_num at this
    have hX : aux_sym_9581 h η (auxDef_10359 A f) (e.up π) j μ = A := by
      rw [log_lt_of_nnreal_lem_4 A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) j μ = 0 := by
      rw [log_lt_of_nnreal_lem_4 A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have aux_sym_8036 : ¬ (t * A = t * 0) := by simp [aux_sym_9449, h_step_37854]
    rw [if_neg aux_sym_8036]
    have aux_sym_6142 : (0 : ℝ) < k := by have := hH.aux_sym_4204; exact_mod_cast (by omega : 0 < k)
    have aux_sym_6910 := hH.aux_sym_2466
    have h_step_28674 := hH.aux_sym_6560
    have hh : 0 < h := lt_of_lt_of_le h_step_12154 hH.aux_sym_3801
    have h_step_45126 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have h_step_22666 : ((aux_sym_6449.aux_decl_26 h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [aux_sym_6449.aux_decl_26, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have aux_sym_1515 : ((t⁻¹ * (t * 0 + μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((0 + aux_sym_6449.aux_decl_26 h η lam κ : ℝ≥0) : ℝ) =
        -((H - μ) / lam) := by
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_add, h_step_45126, h_step_22666, NNReal.coe_inv, NNReal.coe_mul, aux_sym_6910]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := aux_le_lem_782 hh hH.fld_2681 h_step_16224 h_step_47422 h_step_20396 h_step_28674
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [aux_sym_1515, abs_neg, abs_of_nonneg hg0]
    exact hg1
  · have heq : aux_sym_9581 h η (auxDef_10359 A f) (e.up π) j μ = aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) j μ := by
      rw [log_lt_of_nnreal_lem_4 A f hμ, log_lt_of_nnreal_lem_4 A f hμ]
      congr 1
      have aux_sym_7039 := hH.aux_sym_3472 π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 aux_sym_7039.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, aux_sym_9449, h_step_52513]

end aux_sym_10207.AuxNs3354
