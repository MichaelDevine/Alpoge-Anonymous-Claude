module
public import Proofs.General.LogNnrealLe15
public import Proofs.Measure.MeasureIntegralExp8
public import Proofs.Measure.MeasureIntegralExpLe5
public import Proofs.Measure.MeasurableMeasureIntegrableLe86
public import Proofs.Measure.MeasureZmodLogNe4
public import Proofs.Measure.MeasureDistLog11
public import Proofs.Measure.MeasureZmodNnreal30
public import Proofs.Measure.MeasurableMeasureLog8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs4016
open aux_sym_9833.AuxNs38

section complexDistDef_7
variable {w : AuxNs1686} {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA aux_sym_6470 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem of_measurable_nnreal_lem_27 {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    (h_step_33313 : ∀ μ, γ μ ≤ 1) : AuxNs5949 n (aux_sym_8013 γ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => ?_⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold aux_sym_8013
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold aux_sym_8013
    split_ifs
    · exact h_step_33313 μ
    · exact zero_le_one
  · simp [aux_sym_8013]
  · unfold aux_sym_8013
    split_ifs with h0
    · omega
    · rfl

theorem of_measurable_log_lem_2 {ω : AuxNs26} {S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {f : ι → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i μ, f i μ ≤ 1) (hS : 1 ≤ S)
    (hc : (Fintype.card ι : ℝ) ≤ S) (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    AuxNs2219 ω S n (fun (_ : Nat.Primes) i => aux_sym_8013 (f i)) := by
  refine ⟨fun P _ => ⟨fun i => of_measurable_nnreal_lem_27 hn (hf i) (hf1 i), fun i d μ => ?_⟩, hc, hP⟩
  have : aux_sym_8013 (f i) d μ ≤ 1 := by
    unfold aux_sym_8013
    split_ifs
    · exact hf1 i μ
    · exact zero_le_one
  exact le_trans (by exact_mod_cast this) hS

theorem measurable_lem_82 (g : aux_sym_6503) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν => (aux_decl_55 A α (auxDef_11423 g L m ℓ wd ν)).toNNReal := by
  have hc : Continuous (aux_decl_55 A α) := by
    unfold aux_decl_55
    fun_prop
  exact (hc.measurable.comp (measurable_lem_21 g L m ℓ wd)).real_toNNReal

theorem aux_le_lem_2188 (A α : ℕ) (x : ℝ) : (aux_decl_55 A α x).toNNReal ≤ 1 := by
  have : aux_decl_55 A α x ≤ 1 := min_le_left _ _
  exact Real.toNNReal_le_one.mpr this

theorem le_of_nnreal_lem_122 {γ : ℝ → ℝ≥0} (h_step_33313 : ∀ μ, γ μ ≤ 1) (d : ℕ) (μ : ℝ) :
    (aux_sym_8013 γ d μ : ℝ) ≤ 1 := by
  have : aux_sym_8013 γ d μ ≤ 1 := by
    unfold aux_sym_8013
    split_ifs
    · exact h_step_33313 μ
    · exact zero_le_one
  exact_mod_cast this

theorem exp_le_lem_50 {g : aux_sym_6503} {L m : ℕ} {wd : ℝ} (aux_sym_3668 : 2 ≤ (m : ℝ)) (hj : 0 < g.auxDef_4211 L)
    (h_step_27819 : g.auxDef_4211 L ≤ (m : ℝ) * wd) :
    0 ≤ logDef_138 g L m ((m : ℝ) * wd) ∧
    g.auxDef_4211 L / 2 * Real.exp (((logDef_138 g L m ((m : ℝ) * wd) : ℝ) + auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) := by
  have hm : 1 ≤ (m : ℝ) := by linarith
  have h_step_19633 : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have h_step_53068 : ((m : ℝ) ^ 40)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) (aux_sym_3668.trans (le_self_pow₀ hm (by norm_num)))
  have hj2 : 0 < g.auxDef_4211 L / 2 := by positivity
  have hx1 : 1 ≤ (m : ℝ) * wd / (g.auxDef_4211 L / 2) := by
    rw [le_div_iff₀ hj2]
    linarith
  have aux_sym_5417 : 0 ≤ Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) := Real.log_nonneg hx1
  have h_step_5968 : logDef_138 g L m ((m : ℝ) * wd) =
      ⌊Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := rfl
  refine ⟨?_, ?_⟩
  · rw [h_step_5968]
    exact Int.floor_nonneg.mpr (div_nonneg aux_sym_5417 h_step_19633.le)
  · have hfl : ((logDef_138 g L m ((m : ℝ) * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
        Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) := by
      rw [h_step_5968]
      have := Int.floor_le (Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
      rwa [le_div_iff₀ h_step_19633] at this
    have h_step_42392 : (auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
      unfold auxDef_1837
      have hc := Nat.ceil_lt_add_one (show 0 ≤ (1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ by positivity)
      have h2 : ((⌈(1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹⌉₊ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          ((1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ + 1) * ((m : ℝ) ^ 40)⁻¹ :=
        mul_le_mul_of_nonneg_right hc.le h_step_19633.le
      rw [add_mul, div_mul_cancel₀ _ h_step_19633.ne'] at h2
      linarith
    have hsum : (((logDef_138 g L m ((m : ℝ) * wd) : ℤ) : ℝ) + auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
        ((m : ℝ) ^ 40)⁻¹ ≤ Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) + 1 := by
      rw [add_mul]
      linarith
    have hM : 0 ≤ (m : ℝ) * wd := by linarith
    calc g.auxDef_4211 L / 2 * Real.exp ((((logDef_138 g L m ((m : ℝ) * wd) : ℤ) : ℝ) +
          auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.auxDef_4211 L / 2 * Real.exp (Real.log ((m : ℝ) * wd / (g.auxDef_4211 L / 2)) + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) * wd * Real.exp 1 := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
          field_simp
      _ ≤ 3 * ((m : ℝ) * wd) := by
          have := Real.exp_one_lt_d9
          nlinarith

theorem integral_le_lem_35 {g : aux_sym_6503} {L m h : ℕ} {ℓ wd : ℝ} {iA aux_sym_6470 : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (h_step_40688 : 0 < wd) (hj : 0 < g.auxDef_4211 L) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470) :
    ∫ μ, auxDef_11423 g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  have hle : ∀ μ, auxDef_11423 g L m ℓ wd μ ≤ (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ := by
    intro μ
    by_cases h1 : μ ≤ g.auxDef_4211 L / 3
    · rw [hE.2.2.2.2 μ h1]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    by_cases h2 : 2 * ((m : ℝ) * wd) < μ
    · rw [aux_eq_zero_lem_1109 hm hℓ h_step_40688 h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    have h_step_48525 : g.auxDef_4211 L / 3 < μ := lt_of_not_ge h1
    have h2' : μ ≤ 2 * ((m : ℝ) * wd) := le_of_not_gt h2
    rw [Set.indicator_of_mem (show μ ∈ Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd)) from ⟨by linarith, h2'⟩)]
    exact (aux_le_lem_5203 hm hℓ μ).2
  have hint : Integrable ((Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  calc ∫ μ, auxDef_11423 g L m ℓ wd μ ≤ ∫ μ, (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (aux_le_lem_5203 hm hℓ μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 * ((m : ℝ) * wd) := by
        rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]

theorem of_integral_exp_lem (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) (hE : integralExpFinsetDef g L m h ℓ wd iA aux_sym_6470)
    (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : AuxNs5372 κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (h_step_27518 : 10 ≤ κ₃) (h_step_51350 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, AuxNs2226 κ₃ ω g L m h k Y ℓ S G wd → AuxNs5372 κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.auxDef_4211 L / 2 * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun μ =>
          (aux_decl_55 (2 ^ h) α (logDef_107 ((fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.auxDef_4211 L / 2) j₁ j₂ μ)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, logDef_107 ((fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.auxDef_4211 L / 2) j₁ j₂ μ) +
          g.auxDef_4211 L / 2 * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => aux_sym_8013 fun ν =>
              (aux_decl_55 (2 ^ h) (2 ^ h - 1 - ((h_step_5853 x).1 : ℕ)) (auxDef_11423 g L m ℓ wd ν)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hreg := h_step_51115.aux_sym_2732
  have h_step_26471 := h_step_51115.fld_1405
  have h_step_46769 : (10 : ℝ) ^ 6 ≤ m := h_step_51115.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have h_step_53307 : (2 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have aux_sym_3668 : 2 ≤ m := by exact_mod_cast h_step_53307
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_step_47870 : (1 : ℝ) ≤ ℓ := by linarith [h_step_51115.fld_1188]
  have h_step_18002 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_step_20545 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_step_18002 (by omega)) h_step_51115.fld_581
  have h_step_50624 : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_step_51115.fld_1307
  have h_step_55672 : S ^ 10 ≤ wd := aux_le_lem_10002 h_step_51115
  have h_step_45511 : 0 < wd := lt_of_lt_of_le (by positivity) h_step_55672
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := h_step_51115.aux_sym_4136
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_step_41257 : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have h_step_26068 : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have h_step_16873 : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have h_step_51847 : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have h_step_43576 : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := h_step_51115.log_fld_18 P hP
    have h_step_17229 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have h_step_11754 : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans h_step_11754) h_step_17229 (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_step_50624
  have hj : 0 < g.auxDef_4211 L := by
    unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36
    exact mul_pos g.fld_2271 (Real.exp_pos _)
  have h_step_27819 : g.auxDef_4211 L ≤ (m : ℝ) * wd := by
    calc g.auxDef_4211 L ≤ g.auxDef_4211 L * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := h_step_51115.fld_1878
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left h_step_45511.le hm1
  obtain ⟨hj₂, aux_sym_4200⟩ := exp_le_lem_50 h_step_53307 hj h_step_27819
  have h_step_29088 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have h_step_7935 := aux_sym_4200.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (logDef_138 g L m ((m : ℝ) * wd)) (h_step_51115.mono h_step_27518 h_step_51350)
    (aux_lem_11320 h_step_51115 h_step_51350 (aux_lem_30259 h_step_51115 hq)) le_rfl hj₂ h_step_7935
  have hint := integral_le_lem_35 aux_sym_3668 h_step_47870 h_step_45511 hj hE
  have h_step_45232 : 0 ≤ ∫ μ, auxDef_11423 g L m ℓ wd μ :=
    integral_nonneg fun μ => (aux_le_lem_5203 aux_sym_3668 h_step_47870 μ).1
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_49658 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have aux_sym_5406 : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_step_18002 h_step_51350
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_step_18002 (by omega)
  have aux_sym_7333 : 0 ≤ (m : ℝ) * wd := by positivity
  have h_step_4308 : 0 ≤ g.auxDef_4211 L / 2 * Real.exp (((logDef_138 g L m ((m : ℝ) * wd) : ℝ) +
      auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have h_step_7688 : Real.log q * (∫ μ, auxDef_11423 g L m ℓ wd μ) +
      g.auxDef_4211 L / 2 * Real.exp (((logDef_138 g L m ((m : ℝ) * wd) : ℝ) +
        auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, auxDef_11423 g L m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint h_step_45232 (by positivity)
    have h2 := mul_le_mul aux_sym_4200 aux_sym_5406 (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have aux_sym_8842 := mul_le_mul_of_nonneg_left h_step_7688 (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have h_step_2670 : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) h_step_50624)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) h_step_55672)
  have h_step_36967 : 1 ≤ wd := le_trans (one_le_pow₀ hm1) h_step_2670
  have h_step_1237 : (200 * ℓ) ^ κ ≤ m := h_step_51115.fld_581
  have h_step_51013 : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := h_step_2670.trans (le_self_pow₀ h_step_36967 (by norm_num))
    have h_step_21241 : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul h_step_41257 (mul_le_mul_of_nonneg_left h_step_1237 (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := h_step_51115.fld_46
  have h_step_13824 : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) h_step_51013
  have hmeas : ∀ α : ℕ, Measurable fun ν => (aux_decl_55 (2 ^ h) α (auxDef_11423 g L m ℓ wd ν)).toNNReal :=
    fun α => measurable_lem_82 g L m (2 ^ h) α ℓ wd
  have h_step_22516 : ∀ (α : ℕ) μ, (aux_decl_55 (2 ^ h) α (auxDef_11423 g L m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => aux_le_lem_2188 _ _ _
  have H2 : w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) α (auxDef_11423 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    AuxNs1686.AuxNs346.mono' H1 aux_sym_8842 le_rfl
  have h_step_28653 : AuxNs2219 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) α (auxDef_11423 g L m ℓ wd ν)).toNNReal) :=
    of_measurable_log_lem_2 le_rfl (fun α => hmeas α) (fun α => h_step_22516 α) hS1 h_step_16873 (h_step_43576 1 (by omega))
  have aux_sym_5587 : w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) α (auxDef_11423 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => AuxNs1686.AuxNs3528.aux_decl_132 (by omega) h_step_28653 (H2 X hX)
  have h_step_12117 : AuxNs2219 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) α (auxDef_11423 g L m ℓ wd ν)).toNNReal) :=
    of_measurable_log_lem_2 (by omega) (fun α => hmeas α) (fun α => h_step_22516 α) hS1 h_step_16873 (h_step_43576 (2 * m) le_rfl)
  have aux_sym_9345 : w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine AuxNs2014.of_nnreal_lem_448 Fin.revPerm (fun _ => rfl) h_step_12117 (fun P _ α => ?_) aux_sym_5587
    have hα := α.isLt
    have h_step_28251 : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [h_step_28251]
  have aux_sym_7683 := AuxNs1686.AuxNs346.aux_decl_100 (w := w) hreg (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (auxDef_11423 g L m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => h_step_13824)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact h_step_51013)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => of_measurable_nnreal_lem_27 (by omega) (hmeas _) (h_step_22516 _))
    (fun _ P α d μ => le_of_nnreal_lem_122 (h_step_22516 _) d μ)
    (aux_le_lem_10203 h_step_51115 hq (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => aux_sym_9345)
  have h_step_47097 : AuxNs2219 ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (auxDef_11423 g L m ℓ wd ν)).toNNReal) :=
    of_measurable_log_lem_2 (by omega) (fun y => hmeas _) (fun y => h_step_22516 _) hS1 h_step_51847 (h_step_43576 (2 * m) le_rfl)
  have aux_sym_515 := AuxNs2014.of_nnreal_lem_448 h_step_5853.symm (q := fun _ => q) (fun _ => rfl) h_step_47097
    (a' := fun (_ : Nat.Primes) (x : σ) => aux_sym_8013 fun ν =>
      (aux_decl_55 (2 ^ h) (2 ^ h - 1 - ((h_step_5853 x).1 : ℕ)) (auxDef_11423 g L m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) aux_sym_7683
  refine AuxNs1686.AuxNs346.mono' aux_sym_515 (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end complexDistDef_7

end AuxNs4016
end aux_sym_9833
