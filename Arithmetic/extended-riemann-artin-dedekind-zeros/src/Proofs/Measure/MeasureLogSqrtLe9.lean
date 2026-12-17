module
public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasurableMeasureZmodMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureLogNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs1422 aux_sym_10207.AuxNs4689

theorem sqrt_nnreal_le_lem_2 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      (((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ : ℝ≥0) : ℝ) * Real.sqrt (aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) ≤ aux_sym_7357.aux_decl_302 sc 1 := by
  refine ⟨2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc hN hR P hP
  have aux_sym_7601 : Θ ^ 2 ≤ sc.T := hR.env.fld_1300
  have h_step_6216 : sc.T ^ 2 ≤ h := hR.env.aux_sym_10381
  have h_step_55190 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hR.env.log_fld_55
  have h_step_8765 : (aux_sym_637 β r : ℝ) ≤ Θ := hR.fld_2346
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ aux_sym_637 β r := by
    have hpos : 0 < 60 * (r : ℝ) / β := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
      have := hN.fld_2271
      positivity
    have : 1 ≤ aux_sym_637 β r := Nat.one_le_iff_ne_zero.mpr (by
      unfold aux_sym_637; exact (Nat.ceil_pos.mpr hpos).ne')
    exact_mod_cast this
  have h_step_36657 : (1 : ℝ) ≤ Θ := hr1.trans h_step_8765
  have h_step_5230 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
  have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have aux_sym_5417 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have := Real.log_le_log h_step_5230 h_step_43370
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hr0 : (0 : ℝ) ≤ aux_sym_637 β r := by positivity
  have h_step_1806 : aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n ≤ 2 * Θ ^ 4 := by
    unfold aux_decl_862
    have hA : (0 : ℝ) ≤ ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_637 β r : ℝ) ^ 2 := by positivity
    have hB : ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_637 β r : ℝ) ^ 2 ≤ (Θ + 1) * Θ ^ 2 := by
      have h1 : (aux_sym_637 β r : ℝ) + 1 ≤ Θ + 1 := by linarith
      have h2 : (aux_sym_637 β r : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 h_step_8765 2
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_637 β r : ℝ) ^ 2 * (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)
        = ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_637 β r : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
      _ ≤ ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_637 β r : ℝ) ^ 2 * Θ := mul_le_mul_of_nonneg_left aux_sym_5417 hA
      _ ≤ (Θ + 1) * Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hB (by linarith)
      _ ≤ 2 * Θ ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 3]
  have h_step_54948 : Real.sqrt (aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 4]⟩
  have hρ : (1 : ℝ) ≤ aux_sym_3513 β r := by
    unfold aux_sym_3513; push_cast
    have : (0 : ℝ) ≤ r := by positivity
    linarith
  have hh : 0 < h := hN.h_pos
  have hpos : 0 < aux_sym_9400 h * aux_sym_3513 β r := by unfold aux_sym_9400; positivity
  have hcoe : (((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (aux_sym_9400 h * aux_sym_3513 β r))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, aux_sym_8043, Real.coe_toNNReal _ hpos.le]
    push_cast; ring
  have hden : 4 * h ≤ 3 * (aux_sym_9400 h * aux_sym_3513 β r) := by
    unfold aux_sym_9400; nlinarith
  rw [hcoe]
  have aux_sym_4786 : 0 < sc.T := by linarith
  calc (3 * (aux_sym_9400 h * aux_sym_3513 β r))⁻¹ * Real.sqrt (aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n)
      ≤ (4 * h)⁻¹ * (2 * Θ ^ 2) := by
        apply mul_le_mul (inv_anti₀ (by positivity) hden) h_step_54948 (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) := by
        apply mul_le_mul (inv_anti₀ (by positivity) (by linarith)) (by linarith) (by positivity)
          (by positivity)
    _ ≤ sc.T⁻¹ := by
        rw [show (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) = (2 * sc.T)⁻¹ by field_simp; ring]
        exact inv_anti₀ aux_sym_4786 (by linarith)
    _ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ aux_sym_7357.aux_decl_302 sc 1 := by
        unfold aux_sym_7357.aux_decl_302
        apply Real.rpow_le_rpow_of_exponent_le aux_sym_9572
        norm_num

end aux_sym_10207.AuxNs200.MeasureLogNs2
