module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

set_option maxHeartbeats 800000 in
theorem log_le_lem_371 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → aux_sym_2427)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    AuxNs243 (aux_sym_7357.zmod_nnreal_aux (1 / 2) (fun _ : σ => q₂) Y.y) (R + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 4, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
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
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    refine le_trans ?_ hy.step.hT
    exact Real.log_le_log (by linarith) (by nlinarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 30 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 30 with aux_sym_5513
  have h_step_30236 : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have h_step_47183 : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_4953 : (100 : ℝ) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by norm_num) h_step_36435 8
  have h_step_12788 : 10 ^ 9 * (h * sc.T) ≤ S := by
    rw [hS, pow_succ]; nlinarith
  have h_step_38790 : (30 * sc.T) ^ 8 ≤ S := by
    have h1 : (30 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 8
    have h2 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ h_step_17128 (by norm_num)
    linarith
  have aux_sym_8951 : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (h_step_41210 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have h_step_4520 : AuxStruct74 S S₁ δ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (1 : ℝ) ≤ (h * sc.T) ^ 8 := one_le_pow₀ h_step_17128
      nlinarith
    · rw [hS₁]; nlinarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      have h2 : S₁ ≤ S₁ ^ 8 := le_self_pow₀ h1 (by norm_num)
      exact h2.trans h_step_38790
    · exact h_step_38790
    · rw [hS₁, aux_sym_5513, one_div, mul_inv]
      have : (30 : ℝ)⁻¹ * sc.T⁻¹ ≤ (30 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_step_47183 (by norm_num)
      linarith
    · rw [aux_sym_5513]
      have : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ h_step_17128 (by omega)).trans hy.aux_sym_4392.fld_1990
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_55814 : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_43962 : (q₂ : ℝ) ≤ q := by nlinarith [hy.fld_50]
  have hlq : Real.log q ≤ Θ := hy.log_fld_15
  have h_step_49658 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have h_step_15093 : Real.log q₂ ≤ Real.log q := Real.log_le_log (by linarith) h_step_43962
  have h_step_43095 : 0 ≤ Real.log q₂ := Real.log_nonneg h_step_55814
  have hM : (Fintype.card σ : ℝ) ≤ Θ := hy.step.names
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have aux_sym_903 : Real.log ((∏ _α : σ, (q : ℝ)) * ∏ _α : σ, (q₂ : ℝ)) ≤ (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card σ : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul hM hlq h_step_49658 (by linarith)
    have h2 : (Fintype.card σ : ℝ) * Real.log q₂ ≤ Θ * Θ :=
      mul_le_mul hM (h_step_15093.trans hlq) h_step_43095 (by linarith)
    nlinarith
  have hθ : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
  have aux_sym_5417 : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [aux_sym_5513]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [aux_sym_5513, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 30) ≥ sc.T ^ 3 * (sc.T⁻¹ / 30) := by
        have : sc.T⁻¹ / 30 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 30 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 30) = sc.T * sc.T / 30 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by linarith
  have hK : 200 * (((1 / 2 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 20 ≤ Θ ^ 4 := by
    rw [hθ]
    have h1 : 0 ≤ 1000 * Θ := by linarith
    have h2 : 1000 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 1000 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 200 * ((1 : ℝ) / 2 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        1000 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    have h4 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    nlinarith
  have hR : R ≤ Θ := hy.aux_sym_11018
  have hsplit := aux_sym_7357.log_of_zmod_nnreal_lem_9 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) h_step_4520 (1 / 2)
    (by rw [hθ, hS₁]; linarith) (s := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) aux_sym_903
    (by rw [hS₁]; linarith)
    (by rw [hS₁]; linarith)
    (by
      have : D ≤ h * sc.T := hy.fld_2568
      rw [le_div_iff₀ (by norm_num)]; nlinarith)
    Y.rat
  refine aux_lem_32701 hsplit ?_ ?_ ?_
  · have : Θ ^ (4 : ℝ) = Θ ^ 4 := by exact_mod_cast Real.rpow_natCast Θ 4
    rw [this]; linarith
  · have h_step_34078 : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    have aux_sym_10106 : 0 ≤ 20 * S₁ ^ 6 := by positivity
    have h1 : 20 * S₁ ^ 6 * Real.log S ≤ 20 * S₁ ^ 6 * (9 * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) aux_sym_10106
    have h2 : 20 * S₁ ^ 6 * (9 * sc.T) = 131220000000 * sc.T ^ 7 := by rw [hS₁]; ring
    have h3 : (10 : ℝ) ^ 12 ≤ sc.T ^ 6 := by
      calc (10 : ℝ) ^ 12 = 100 ^ 6 := by norm_num
        _ ≤ sc.T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    have h4 : sc.T ^ 13 ≤ sc.T ^ c := h_step_13241 13 (by omega)
    have h5 : sc.T ^ 13 = sc.T ^ 7 * sc.T ^ 6 := by ring
    have h7 : 0 ≤ sc.T ^ 7 := by positivity
    nlinarith
  · rw [hθ, aux_sym_5513]
    nlinarith

end aux_sym_10207.AuxNs259.aux_sym_6797
