module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Metric.ZmodDistNnrealLe4
public import Proofs.Measure.MeasureZmodLogLe10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_sqrt_le_lem_74 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → aux_sym_2427)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    aux_sym_1607 (aux_sym_7357.zmod_nnreal_aux (1 / 2) (fun _ : σ => q₂) Y.y) ≤ C * Real.sqrt ((m + 1) * Fintype.card σ) := by
  refine ⟨0, 2, fun ce _ => ⟨0, fun c _ => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  refine (ZmodDistNs10.le_of_zmod_lem_45 (q' := fun _ : σ => q₂) Y.y).trans ?_
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.aux_sym_4392.fld_2143
  have h_step_21851 : η ≤ 1 / 50 := le_trans H.step.aux_sym_6187 (by norm_num)
  have hmn : m ≤ sc.n := by exact_mod_cast H.aux_sym_2600
  have hs0 : 0 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : aux_sym_1797 → Box fun _ : σ => q, AuxNs2909 X
  · obtain ⟨X, hX⟩ := hex
    obtain ⟨ζ, hζ, hN⟩ := Y.aux_sym_3679
    rw [aux_eq_lem_14495 _ X hX]
    have h1 := ZmodDistNs10.dist_le_lem_360 (Y.y.Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X)
    have h2 := hN X hX
    have h3 := MeasureZmodNs34.card_le_of_zmod_lem_4 hT hh H.step.aux_sym_10092 h_step_21851 hmn H.aux_sym_2448 ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hc : (Fintype.card σ : ℝ) ≤ (m + 1) * Fintype.card σ := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have h5 : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right H.aux_sym_2272 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
            rw [one_mul]
            exact Real.sqrt_le_sqrt hc
    linarith
  · have h0 : aux_sym_1607 Y.y = 0 := by
      unfold aux_sym_1607
      rw [dif_neg hex]
    rw [h0]
    positivity

end aux_sym_10207.AuxNs259.aux_sym_6797
