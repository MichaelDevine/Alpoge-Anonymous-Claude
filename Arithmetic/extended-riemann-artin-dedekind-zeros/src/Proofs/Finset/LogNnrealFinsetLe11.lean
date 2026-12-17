module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.General.ExpLogNnrealLe6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

set_option maxHeartbeats 800000 in
theorem log_le_lem_371 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2))
      (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    AuxNs243 (auxDef_4646 q₁ Y.y) (10 * R + Θ ^ C) (10 * (D + sc.T ^ c)) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 5, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : sc.T ≠ 0 := ne_of_gt (by linarith)
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_step_41210 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_step_36657 hk).trans hy.step.pow_le
  have aux_sym_7601 : Θ ≤ sc.T := by simpa using h_step_41210 1 hc1
  have h_step_26633 : Θ ^ 4 ≤ sc.T := h_step_41210 4 (by omega)
  have h_step_13241 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ aux_sym_9572 hk
  have hh : sc.T ≤ h := by
    have := hy.aux_sym_4392.fld_2143
    exact (by simpa using h_step_13241 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have h_step_23650 : (1 : ℝ) ≤ h := by linarith
  have h_step_36435 : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := by linarith
  have aux_sym_8951 : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (h_step_41210 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have h_step_53901 : (10 : ℝ) ^ 10 ≤ sc.T := by norm_num at aux_sym_8951 ⊢; linarith
  have h_step_23329 : sc.T * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hh (by linarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 300 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 300 with aux_sym_5513
  have h_step_30236 : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have h_step_47183 : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_41448 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_36597 : δ' ≤ 1 := by rw [aux_sym_5513]; linarith
  have aux_sym_6035 : 0 ≤ δ' := by rw [aux_sym_5513]; positivity
  have h_step_22082 : 300 * sc.T ≤ h * sc.T := by nlinarith
  have h_step_6671 : (300 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by linarith) h_step_22082 8
  have h_step_29694 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ h_step_17128 (by norm_num)
  have h_step_1006 : (300 * sc.T) ^ 8 ≤ S := h_step_6671.trans h_step_29694
  have h_step_4520 : AuxStruct74 S S₁ δ' := by
    refine ⟨?_, ?_, ?_, h_step_1006, ?_, h_step_36597, ?_⟩
    · have : h * sc.T ≤ (h * sc.T) ^ 9 := le_self_pow₀ h_step_17128 (by norm_num)
      linarith
    · rw [hS₁]; norm_num at h_step_53901 ⊢; linarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      exact (le_self_pow₀ h1 (by norm_num)).trans h_step_1006
    · rw [hS₁, aux_sym_5513, one_div, mul_inv]
      have : (300 : ℝ)⁻¹ * sc.T⁻¹ ≤ (300 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_step_47183 (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ h_step_17128 (by omega)).trans hy.aux_sym_4392.fld_1990
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_14938 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  have h_step_26630 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_10218 : (q₁ : ℝ) ≤ q := by nlinarith [hy.fld_1934]
  have hlq : Real.log q ≤ Θ := hy.log_fld_15
  have h_step_49658 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have h_step_38090 : Real.log q₁ ≤ Real.log q := Real.log_le_log (by linarith) h_step_10218
  have h_step_40966 : 0 ≤ Real.log q₁ := Real.log_nonneg h_step_14938
  have hM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hy.step.names
  have aux_sym_903 : Real.log ((∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) * ∏ _α : σ₀ × Fin (r + 1), (q₁ : ℝ)) ≤
      (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
      mul_le_mul hM hlq h_step_49658 (by linarith)
    have h2 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ Θ * Θ :=
      mul_le_mul hM (h_step_38090.trans hlq) h_step_40966 (by linarith)
    nlinarith
  have hθ : (((1 / 10 : ℝ≥0)) : ℝ) = 1 / 10 := by norm_num
  have h_step_42554 : (((10 : ℝ≥0)) : ℝ) = 10 := by norm_num
  have aux_sym_5417 : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [aux_sym_5513]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [aux_sym_5513, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 300) ≥ sc.T ^ 3 * (sc.T⁻¹ / 300) := by
        have : sc.T⁻¹ / 300 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 300 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 300) = sc.T * sc.T / 300 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by
        have h_step_8625 : Real.log sc.T ≤ Θ := by
          refine le_trans ?_ hy.step.hT
          exact Real.log_le_log (by linarith) (by nlinarith)
        linarith
  have hK : 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤
      1300 * Θ ^ 2 := by
    rw [hθ]
    have h1 : 0 ≤ 420 * Θ := by linarith
    have h2 : 420 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 420 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 100 * ((1 : ℝ) / 10 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        420 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    nlinarith
  have h_step_8675 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_step_18324 : Θ ≤ Θ ^ 2 := by nlinarith
  have h_step_28216 : 10000 * Θ ^ 2 ≤ Θ ^ 4 := by
    have : Θ ^ 4 = Θ ^ 2 * Θ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_step_8675 (by positivity)
  have h_step_7507 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_step_11874 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 5 := by
    have : Θ ^ 5 = Θ ^ 2 * Θ ^ 3 := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left h_step_7507 (by positivity)
  have hR : R ≤ Θ := hy.aux_sym_11018
  have hRS : R ≤ S₁ := by rw [hS₁]; linarith
  have hRK : R + 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤ S₁ := by
    rw [hS₁]; linarith
  have hD0 : D ≤ h * sc.T := hy.fld_2568
  have aux_sym_10464 : (10 : ℝ) ^ 20 ≤ sc.T ^ 2 := by
    calc (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 := by norm_num
      _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) h_step_53901 2
  have hX : (10 : ℝ) ^ 20 ≤ h * sc.T := by nlinarith
  have h_step_34078 : Real.log S ≤ 9 * sc.T := by
    have : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    linarith
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; exact one_le_pow₀ h_step_17128
  have h_step_37854 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) (Real.log_nonneg hS1)
  have hA : S₁ ^ 6 * Real.log S ≤ 9 * 300 ^ 6 * sc.T ^ 7 := by
    have aux_sym_10106 : 0 ≤ S₁ ^ 6 := by positivity
    calc S₁ ^ 6 * Real.log S ≤ S₁ ^ 6 * (9 * sc.T) := mul_le_mul_of_nonneg_left h_step_34078 aux_sym_10106
      _ = 9 * 300 ^ 6 * sc.T ^ 7 := by rw [hS₁]; ring
  have h_step_6786 : sc.T ^ 7 ≤ (h * sc.T) ^ 4 := by
    have e1 : sc.T ^ 7 ≤ sc.T ^ 8 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have e2 : sc.T ^ 8 = (sc.T * sc.T) ^ 4 := by ring
    have aux_sym_7858 : (sc.T * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_23329 4
    linarith
  have hX1 : h * sc.T ≤ (h * sc.T) ^ 4 := le_self_pow₀ h_step_17128 (by norm_num)
  have h_step_50073 : (10 : ℝ) ^ 100 ≤ (h * sc.T) ^ 5 := by
    calc (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 20) ^ 5 := by norm_num
      _ ≤ (h * sc.T) ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have h_step_15949 : 0 ≤ (h * sc.T) ^ 4 := by positivity
  have h_step_38412 : S = (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by rw [hS]; ring
  have h_step_34892 : (10 : ℝ) ^ 100 * (h * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_step_50073 h_step_15949
  have h_step_41229 : D + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have h_step_48966 : D ≤ S / 10 ^ 9 := by linarith
  have h_step_31735 := AuxNs207.log_of_zmod_nnreal_lem_7 (q := fun _ : σ₀ × Fin (r + 1) => q) h_step_4520 (1 / 10)
    (by rw [hθ, hS₁]; linarith) (fun _ => q₁) (σ := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) aux_sym_903 hRS
    hRK h_step_48966 Y.rat
  have aux_sym_4595 := AuxNs207.aux_lem_31831 h_step_4520 10 (by rw [h_step_42554, hS₁]; linarith) hRK h_step_41229 h_step_31735
  unfold auxDef_4646
  refine aux_lem_32701 aux_sym_4595 ?_ ?_ ?_
  · have aux_sym_6595 : Θ ^ (5 : ℝ) = Θ ^ 5 := by exact_mod_cast Real.rpow_natCast Θ 5
    rw [h_step_42554, aux_sym_6595]; linarith
  · have h_step_35467 : sc.T ^ 9 ≤ sc.T ^ c := h_step_13241 9 (by omega)
    have h_step_2109 : 0 ≤ sc.T ^ 7 := by positivity
    have aux_sym_1340 : sc.T ^ 9 = sc.T ^ 7 * sc.T ^ 2 := by ring
    have h_step_54035 : (10 : ℝ) ^ 20 * sc.T ^ 7 ≤ sc.T ^ 7 * sc.T ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left aux_sym_10464 h_step_2109
    rw [h_step_42554]; linarith
  · rw [h_step_42554, hθ, aux_sym_5513]
    linarith

end aux_sym_10207.AuxNs259.AuxNs3492
