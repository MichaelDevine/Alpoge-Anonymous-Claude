module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasurableMeasureGalois8
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasurableMeasureIntegrableMem4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs5123
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_card_le_lem {K : Type} [Field K] (W : AuxStruct53 K) {Γ Δ : Type} [Fintype Γ] {V : aux_sym_1797 → Γ} (hV : AuxNs2909 V)
    {Z : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 Z V) : aux_sym_2804 (aux_sym_9505 W Z) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  rw [aux_eq_lem_12804 (hV.1.aux_decl_1006 aux_sym_5944)]
  exact (aux_le_lem_9674 hV.1 aux_sym_5944).trans_eq hV.H

theorem finset_sum_eq_lem_74 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type}
    [∀ i, Fintype (Γ i)] {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y : ι → w.W.M.F)
    (hy : ∀ i, AuxNs3846 (y i)) (hf : ∀ i, aux_sym_34 (X i) (y i)) :
    aux_sym_2804 (aux_sym_4518 Finset.univ y) ^ 2 = ∑ i, aux_sym_2804 (y i) ^ 2 := by
  have h := aux_sym_10207.AuxNs205.sum_eq_lem_800 hX y y hy hy hf hf
  simpa only [aux_sym_2604] using h

theorem of_nnreal_lem_478 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {Δ : Type} {Z : aux_sym_1797 → Δ} {x : w.W.M.F} (hx : aux_sym_34 Z x) (c : ℝ≥0) :
    aux_sym_34 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem le_of_measurable_nnreal_lem {g : aux_sym_6503} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.AuxNs4445 a) (hm : ∀ k, Measurable (a k))
    (c : ℝ≥0) (h1 : ∀ k μ, c * a k μ ≤ 1) : (c : ℝ) ^ 2 * integralNnrealFinsetDef n a a ≤ n * (g.K * g.η) := by
  have hb : g.AuxNs4445 (fun k μ => c * a k μ) :=
    ⟨fun k i hi μ hμ μ' hμ' => by simp only [ht.1 k i hi μ hμ μ' hμ'], fun k μ hμ => by simp [ht.2 k μ hμ]⟩
  have h := le_of_measurable_nnreal_lem_7 (n := n) hb h1 (fun k => (hm k).const_mul c)
  have he : integralNnrealFinsetDef n (fun k μ => c * a k μ) (fun k μ => c * a k μ) = (c : ℝ) ^ 2 * integralNnrealFinsetDef n a a := by
    unfold integralNnrealFinsetDef
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext μ
    push_cast
    ring
  linarith

theorem alg_hom_log_le_lem_6 (E : AuxNs3964 L) (hc : 4 ≤ E.aux_sym_2847) (hZT : E.Z ≤ E.sc.T) {m q : ℕ} [NeZero q] {s : ℝ}
    (hs : 0 < s) {v : AuxNs3964.AuxNs4072 L} (hon : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 v)) (hm1 : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (hAv : ∀ τ j k, (E.A : ℝ) * v τ j k ≤ s) (h_step_42946 : E.g.β ≤ s) (hq : aux_sym_7570 E.w E.sc m q)
    {X : aux_sym_1797 → aux_sym_8728 E.w.D q} (hX : AuxNs2909 X) :
    aux_sym_2804 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 v) q X) ^ 2 ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z + 1) := by
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_8338 v) := ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, hon⟩
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) (by omega) aux_sym_7163 aux_sym_7163 hq hX
  rw [aux_sym_2604] at h1
  have h_step_48525 := (abs_le.mp h1).2
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_37854 : (0 : ℝ) ≤ E.A := (E.A).2
  have h_step_27655 : (E.g.K : ℝ) * E.g.η ≤ Real.log E.Z := (Real.le_log_iff_exp_le h_step_1054).2 E.aux_sym_4968
  have h_step_8739 : (E.A : ℝ) ^ 2 * aux_sym_10827 m (E.aux_sym_8338 v) (E.aux_sym_8338 v) ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
    unfold aux_sym_10827
    rw [Finset.mul_sum]
    have hτ : ∀ τ : L ≃ₐ[ℚ] L, (E.A : ℝ) ^ 2 * integralNnrealFinsetDef m (E.aux_sym_8338 v τ) (E.aux_sym_8338 v τ) ≤
        s ^ 2 * (m * Real.log E.Z) := by
      intro τ
      set c : ℝ≥0 := E.A / s.toNNReal with h_step_47321
      have h_step_36781 : (c : ℝ) = E.A / s := by
        rw [h_step_47321, NNReal.coe_div, Real.coe_toNNReal _ hs.le]
      have hle : ∀ k μ, c * E.aux_sym_8338 v τ k μ ≤ 1 := by
        intro k μ
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, h_step_36781, NNReal.coe_one, div_mul_eq_mul_div,
          div_le_one hs]
        by_cases hμ : ∃ j < E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
        · obtain ⟨j, hj, h_step_14393⟩ := hμ
          rw [AuxNs3964.MeasurableMeasureNs12.eq_of_alg_hom_lem_214 E v hj h_step_14393]
          exact hAv τ j k
        · push_neg at hμ
          rw [AuxNs3964.MeasurableMeasureNs12.eq_zero_of_alg_hom_lem_20 E v hμ]
          simp [hs.le]
      have hg := le_of_measurable_nnreal_lem (n := m) (hon τ).2.1 (hon τ).1.1 c hle
      rw [h_step_36781, div_pow] at hg
      have aux_sym_4074 : (0 : ℝ) < s ^ 2 := by positivity
      have h_step_50450 : (m : ℝ) * (E.g.K * E.g.η) ≤ m * Real.log E.Z :=
        mul_le_mul_of_nonneg_left h_step_27655 (Nat.cast_nonneg _)
      have : (E.A : ℝ) ^ 2 * integralNnrealFinsetDef m (E.aux_sym_8338 v τ) (E.aux_sym_8338 v τ) ≤ s ^ 2 * (m * (E.g.K * E.g.η)) := by
        have := mul_le_mul_of_nonneg_left hg aux_sym_4074.le
        rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ aux_sym_4074.ne'] at this
        linarith
      linarith [mul_le_mul_of_nonneg_left h_step_50450 aux_sym_4074.le]
    calc ∑ τ, (E.A : ℝ) ^ 2 * integralNnrealFinsetDef m (E.aux_sym_8338 v τ) (E.aux_sym_8338 v τ)
        ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, s ^ 2 * (m * Real.log E.Z) := Finset.sum_le_sum fun τ _ => hτ τ
      _ = s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_1806 : (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ s ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have h_step_45916 : 0 ≤ E.g.β := E.g.fld_2271.le
    have hA : (E.A : ℝ) ≤ E.g.β * E.sc.T := by
      have : (E.A : ℝ) = max (E.g.β * E.Z) 0 := rfl
      rw [this]
      exact max_le (mul_le_mul_of_nonneg_left hZT h_step_45916) (by positivity)
    have aux_sym_2708 : E.sc.T ^ 4 ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hc
    have h_step_18917 : (0 : ℝ) < E.sc.T ^ E.aux_sym_2847 := by positivity
    have aux_sym_7719 : E.sc.e * E.sc.T ^ 4 ≤ 1 := by
      calc E.sc.e * E.sc.T ^ 4 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ E.aux_sym_2847 :=
            mul_le_mul he aux_sym_2708 (by positivity) (inv_nonneg.mpr h_step_18917.le)
        _ = 1 := inv_mul_cancel₀ h_step_18917.ne'
    have he0 : 0 ≤ E.sc.e := E.sc.aux_sym_1729.le
    calc (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ (E.g.β * E.sc.T) ^ 2 * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_37854 hA 2) (by positivity)
      _ = E.g.β ^ 2 * (E.sc.e * E.sc.T ^ 4) := by ring
      _ ≤ E.g.β ^ 2 * 1 := mul_le_mul_of_nonneg_left aux_sym_7719 (by positivity)
      _ ≤ s ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ h_step_45916 h_step_42946 2
  rw [aux_eq_lem_14871, mul_pow]
  have hA2 : (0 : ℝ) ≤ (E.A : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h_step_48525 hA2
  nlinarith [this, h_step_8739, h_step_1806]

theorem aux_le_lem_3726 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := aux_eq_lem_15214 x y
  have hi := (abs_le.mp (aux_le_lem_2748 x y)).2
  nlinarith [aux_sym_6881 (x ⊞₂ y), aux_sym_6881 x, aux_sym_6881 y]

end aux_sym_10207.AuxNs5123

end
