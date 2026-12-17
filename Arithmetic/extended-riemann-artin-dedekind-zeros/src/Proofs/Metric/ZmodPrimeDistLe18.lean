module

public import Proofs.Metric.ZmodPrimeDist30
public import Proofs.Measure.MeasureZmodDistLe30
public import Proofs.Measure.MeasurePrimeFilterLe12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5055

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {Dg : AuxNs413 W}

theorem dist_le_lem_337 (aux_sym_9860 : aux_sym_10109 Dg) {n : ℕ} {σ Δ : Type} [Fintype σ] [DecidableEq σ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, aux_sym_9833.AuxNs5949 n (A α)) {ϱ : ℝ≥0} (h_step_2350 : ∀ α, ∀ μ ∈ aux_decl_165 p, A α 0 μ ≤ ϱ)
    {S : ℝ} (hS : 100 ≤ S) (h_step_1873 : (ϱ : ℝ) ≤ S) {F f : aux_sym_1797 → σ → ZMod (p ^ n)} (hF : AuxNs2909 F) {V : aux_sym_1797 → Δ}
    (hV : Loc V) (hf : auxDef_10189 f V) (aux_sym_5417 : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ S ^ 2)
    (hpr : aux_sym_297 (fun ω => F ω ≠ f ω) ≤ S ^ (-77 : ℝ)) :
    ∃ y₀ : W.M.F, aux_sym_34 V y₀ ∧ dist (aux_sym_9833.Cone.aux_decl_413 aux_sym_9860 n A F) y₀ ≤ S ^ (-13 : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set J : ℝ := S ^ 25 with h_step_5234
  have h_step_35628 : 0 < J := by positivity
  have aux_sym_5952 : 2 ≤ (⟨J, 0⟩ : Sc).J := by
    show (2 : ℝ) ≤ S ^ 25
    have : S ≤ S ^ 25 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hl : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ (⟨J, 0⟩ : Sc).J := by
    show _ ≤ S ^ 25
    exact aux_sym_5417.trans (pow_le_pow_right₀ hS1 (by norm_num))
  have h_step_36575 : distDef_23 0 (aux_sym_9833.Cone.aux_decl_413 aux_sym_9860 n A) fun E => ϱ • aux_sym_9505 W E :=
    aux_sym_4249.aux_sym_1256.aux_sym_85.1 (aux_sym_9833.Cone.of_nnreal_lem_357 aux_sym_9860 hA h_step_2350)
  have h_step_32990 : S ^ (-77 : ℝ) = (S ^ 77)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  have hτ : S ^ (-77 : ℝ) + S ^ (-77 : ℝ) ≤ (⟨J, 0⟩ : Sc).J⁻¹ ^ 3 := by
    show _ ≤ (S ^ 25)⁻¹ ^ 3
    rw [h_step_32990, inv_pow, ← pow_mul]
    have h2 : (2 : ℝ) ≤ S ^ 2 := by nlinarith
    have hp : (0 : ℝ) < S ^ 75 := by positivity
    have e : (S ^ 77 : ℝ) = S ^ 75 * S ^ 2 := by rw [← pow_add]
    rw [e, ← two_mul, mul_inv, show (25 * 3 : ℕ) = 75 by norm_num]
    have : (S ^ 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have hi : 0 < (S ^ 75)⁻¹ := by positivity
    nlinarith
  have h_step_42453 := AuxNs1721.dist_le_lem_357 (s := ⟨J, 0⟩) aux_sym_5952 hl (aux_sym_9833.Cone.aux_lem_11819 aux_sym_9860 hA).eqv h_step_36575 hF hV hf hpr hτ
  refine ⟨aux_decl_921 V (aux_sym_9833.Cone.aux_decl_413 aux_sym_9860 n A F), AuxNs1721.aux_lem_12094 V _, h_step_42453.trans ?_⟩
  have ha0 : (0 : ℝ) ≤ J⁻¹ ^ 3 := by positivity
  have aux_sym_4153 : J⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have h_step_24100 := aux_sym_9833.aux_le_lem_4596 ha0 aux_sym_4153
  have hr : (J⁻¹ ^ 3) ^ ((3 : ℝ) / 4) ≤ (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) aux_sym_4153 (by norm_num)
  have h23 : (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) = J⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h_step_16957 : J⁻¹ ^ 3 * J = J⁻¹ ^ 2 := by
    field_simp
  have h_step_29808 : AuxNs1721.aux_sym_10288 ⟨J, 0⟩ ≤ 2 * J⁻¹ := by
    unfold AuxNs1721.aux_sym_10288
    show √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * J) ≤ 2 * J⁻¹
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h13 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  rw [h13]
  have h_step_41078 : (0 : ℝ) ≤ ϱ := ϱ.2
  have aux_sym_5024 : 2 * 0 + 4 * (ϱ : ℝ) * AuxNs1721.aux_sym_10288 ⟨J, 0⟩ ≤ 8 * S * J⁻¹ := by
    have := mul_le_mul h_step_1873 h_step_29808 (AuxNs1721.aux_le_lem_2907 _) hS0.le
    nlinarith
  refine aux_sym_5024.trans ?_
  rw [h_step_5234, show (S ^ 25 : ℝ) = S ^ 13 * S ^ 12 by rw [← pow_add], mul_inv]
  have h12 : 8 * S ≤ S ^ 12 := by
    have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hi : 0 < (S ^ 13)⁻¹ := by positivity
  have h_step_47599 : 0 < S ^ 12 := by positivity
  calc 8 * S * ((S ^ 13)⁻¹ * (S ^ 12)⁻¹) = (S ^ 13)⁻¹ * (8 * S / S ^ 12) := by ring
    _ ≤ (S ^ 13)⁻¹ * 1 := by
        gcongr
        rw [div_le_one h_step_47599]
        exact h12
    _ = (S ^ 13)⁻¹ := mul_one _

end aux_sym_10207.AuxNs214.AuxNs5055
