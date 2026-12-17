module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasureExpLogLe15

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422.ExpNnrealNs

open aux_sym_9833 aux_sym_4249 aux_sym_10207.AuxNs200

theorem aux_le_lem_2251 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      2 ≤ h * Real.exp (k₀ * η) ∧ 3 * aux_sym_9400 h ≤ ((P : ℕ) : ℝ) * (h * Real.exp (k₀ * η)) ∧
        (∀ μ ∈ expDef_70 h η k₀, μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ)) ∧ aux_sym_637 β r < (P : ℕ) ∧
        (((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n)) ≤
          aux_sym_7357.aux_decl_302 sc 1 := by
  obtain ⟨c, hc⟩ := aux_sym_10207.AuxNs200.AuxNs1915.exp_log_le_lem_7
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc hN hR P hP
  obtain ⟨hr, ha, h2, h_step_41930, aux_sym_9899, -, h_step_1806⟩ := hc hN hR P hP
  have hh : 0 < h := hN.h_pos
  have h_step_5230 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_46271 : 0 < aux_sym_3513 β r := by
    have := hN.fld_2639
    unfold aux_sym_3513
    omega
  have hρ : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by exact_mod_cast h_step_46271
  have h_step_24638 : 0 < aux_sym_9400 h := by
    unfold aux_sym_9400
    positivity
  refine ⟨h2, ?_, ?_, hr, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 h_step_5230]
  · intro μ hμ
    exact h_step_41930 μ hμ.1 (by linarith [hμ.2, mul_le_mul_of_nonneg_left aux_sym_9899 hh.le])
  · have ht : ((aux_sym_8043 h β r : ℝ≥0) : ℝ) = aux_sym_9400 h * aux_sym_3513 β r := by
      unfold aux_sym_8043
      exact Real.coe_toNNReal _ (by positivity)
    have hcoe : (((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (aux_sym_9400 h * aux_sym_3513 β r))⁻¹ := by
      rw [NNReal.coe_inv, NNReal.coe_mul, ht]
      push_cast
      ring
    rw [hcoe]
    have hs : 0 ≤ √(AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) := Real.sqrt_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < 3 * (aux_sym_9400 h * aux_sym_3513 β r) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [mul_nonneg hcard hs]

end aux_sym_10207.AuxNs200.AuxNs1422.ExpNnrealNs
