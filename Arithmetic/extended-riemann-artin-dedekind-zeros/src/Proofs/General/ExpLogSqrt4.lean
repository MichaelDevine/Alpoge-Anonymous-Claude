module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.General.ExpLogNnrealLe6
public import Proofs.Metric.DistLogSqrt3
public import Proofs.Metric.ZmodDistNnrealLe4
public import Proofs.Measure.MeasureZmodLogLe10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem of_exp_lem_8 {r : ℕ} {η : ℝ} (hη : 0 < η) (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (aux_sym_5972 r g l).AuxNs149 r 0 (AuxNs5455.logDef_54 η) := by
  refine ⟨fun k i j hij => ?_, fun j k => aux_le_lem_1487 r g l j k, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · show aux_sym_5972 r g l j k ≤ aux_sym_5972 r g l i k
    unfold aux_sym_5972
    by_cases h1 : j < g k
    · have h2 : i < g k := lt_of_le_of_lt hij h1
      rw [if_pos h1, if_pos h2]
      apply Real.toNNReal_le_toNNReal
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      have h_step_54988 : max 0 ((l : ℝ) + i + 1 - g k) ≤ max 0 ((l : ℝ) + j + 1 - g k) :=
        max_le_max le_rfl (by linarith)
      linarith
    · rw [if_neg h1]
      exact zero_le
  · show aux_sym_5972 r g l j k = 0
    unfold aux_sym_5972
    split_ifs
    · rw [Real.toNNReal_eq_zero]
      have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have h_step_54988 := le_max_left 0 ((l : ℝ) + j + 1 - g k)
      exact div_nonpos_iff.2 (Or.inr ⟨by linarith, Nat.cast_nonneg r⟩)
    · rfl
  · have h_step_52986 : j < g k := by
      by_contra h_step_52986
      apply aux_sym_8036
      unfold aux_sym_5972
      rw [if_neg h_step_52986]
    have hgk : g k ≠ 0 := by omega
    obtain ⟨hlo, hhi⟩ := hg k hgk
    have aux_sym_6142 : 0 ≤ k := by
      by_contra hk
      push_neg at hk
      have h_step_20961 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hk) hη
      have := Real.exp_lt_exp.2 h_step_20961
      rw [Real.exp_zero] at this
      linarith
    refine ⟨aux_sym_6142, ?_⟩
    have aux_sym_5417 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      have := Real.log_le_log (Real.exp_pos _) hhi
      rwa [Real.log_exp] at this
    have h_step_25110 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have aux_sym_8910 : (k : ℝ) < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    unfold AuxNs5455.logDef_54
    exact Int.cast_lt.mp (lt_of_lt_of_le aux_sym_8910 (Int.le_ceil _))

theorem log_sqrt_le_lem_74 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2))
      (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    aux_sym_1607 (auxDef_4646 q₁ Y.y) ≤ C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
  obtain ⟨h_step_15061, hce⟩ := log_sqrt_le_lem_14 hH
  refine ⟨h_step_15061, 12, fun ce h_step_9678 => ?_⟩
  obtain ⟨c₀, hc⟩ := hce ce h_step_9678
  refine ⟨c₀, fun c hc₀ => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  obtain ⟨ζ, hζ, hN⟩ := hc c hc₀ Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.aux_sym_4392.fld_2143
  have h_step_21851 : η ≤ 1 / 50 := le_trans H.fld_1681 (by norm_num)
  have hrn : r ≤ sc.n := by exact_mod_cast H.r_le
  have hs0 : 0 ≤ Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : aux_sym_1797 → Box fun _ : σ₀ × Fin (r + 1) => q, AuxNs2909 X
  · obtain ⟨X, hX⟩ := hex
    rw [aux_eq_lem_14495 _ X hX]
    have h1 := ZmodDistNs10.dist_le_lem_360 ((auxDef_4646 q₁ Y.y).Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X)
    have h2 := hN X hX
    have h3 := MeasureZmodNs34.card_le_of_zmod_lem_4 hT hh H.fld_2681 h_step_21851 hrn
      (fun α => of_exp_lem_8 H.fld_2681 (g α.1) (H.depth.2 α.1) α.2) ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have h_step_1806 : aux_sym_7357.aux_decl_302 sc 9 ≤ 1 := by
      unfold aux_sym_7357.aux_decl_302
      exact Real.rpow_le_one_of_one_le_of_nonpos hT (by rw [neg_nonpos]; positivity)
    have hcM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ ((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1)) := by
      have : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    have h_step_35520 := Real.sqrt_le_sqrt hcM
    have h_step_35554 : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
    have h5 : (10 * e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) ≤
        11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
      have aux_sym_10106 : 10 * e + aux_sym_7357.aux_decl_302 sc 9 ≤ 11 := by linarith [H.aux_sym_2272]
      calc (10 * e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
          ≤ 11 * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := mul_le_mul_of_nonneg_right aux_sym_10106 h_step_35554
        _ ≤ 11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by linarith
    linarith
  · have h0 : aux_sym_1607 (auxDef_4646 q₁ Y.y) = 0 := by
      unfold aux_sym_1607
      rw [dif_neg hex]
    rw [h0]
    positivity

end aux_sym_10207.AuxNs259.AuxNs3492
