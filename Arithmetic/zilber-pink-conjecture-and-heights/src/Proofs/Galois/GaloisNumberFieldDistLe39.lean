module
public import Proofs.Measure.MeasureGaloisNumberFieldLe407
public import Proofs.Measure.MeasureGaloisNumberFieldLe397
public import Proofs.Measure.MeasureGaloisNumberField379
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Ideal.IdealRingHomNnrealEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_le_of_log_lem_2 (w : AuxNs1686 L) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : aux_sym_4249.aux_sym_1256.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : w.W.M.F, w.AuxNs1526 y ∧ AuxNs2652 y R₀ ∧ w.aux_decl_136 y ≤ w.aux_sym_9065 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • aux_sym_9505 w.W Z) ≤ 3 ∧
      (∀ p : aux_sym_360 L, dist (w.auxDef_6224 p y) (t.toNNReal • aux_sym_9505 (w.A.res p.1.P) Z) ≤ 3) ∧
      ∀ P ∈ w.aux_sym_5458, dist (w.aux_sym_27 P y) (t.toNNReal • aux_sym_9505 (w.A.res P) Z) ≤ 3 := by
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one aux_sym_9449]; exact ht
  obtain ⟨y₀, hy₀, hd₀, -⟩ := dist_log_le_lem_12 w aux_sym_5944 hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, h_step_41110, -, hD, h_step_24935⟩ := dist_le_lem_293 w hy₀ ht
  have aux_sym_5417 : σ / (1 / t) = σ * t := by field_simp
  rw [aux_sym_5417] at h_step_41110
  have h_step_42370 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have h_step_36891 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ aux_sym_9449.le
  have aux_sym_3753 : t * (1 / t) = 1 := by field_simp
  have aux_sym_10160 : (0 : ℝ) ≤ w.aux_sym_9065 := le_trans (Nat.cast_nonneg _) w.fld_2853.aux_sym_2988
  have aux_sym_1270 : dist (t.toNNReal • y₀) (t.toNNReal • aux_sym_9505 w.W Z) ≤ 1 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, h_step_36891]
    calc t * dist y₀ (aux_sym_9505 w.W Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ aux_sym_9449.le
      _ = 1 := aux_sym_3753
  have h_step_16059 : ∀ p : aux_sym_360 L, dist (w.auxDef_6224 p z) (t.toNNReal • aux_sym_9505 (w.A.res p.1.P) Z) ≤ 3 := by
    intro p
    have h1 : dist (w.auxDef_6224 p z) (w.auxDef_6224 p (t.toNNReal • y₀)) ≤ 2 :=
      (aux_sym_9833.Field.AuxStruct6.aux_lem_20003 w.toAuxStruct6 p z (t.toNNReal • y₀)).trans h_step_24935
    have hF : w.auxDef_6224 p (aux_sym_9505 w.W Z) = aux_sym_9505 (w.A.res p.1.P) Z :=
      aux_sym_9833.Field.AuxStruct6.aux_eq_lem_9831 w.toAuxStruct6 p _ (aux_lem_15041 aux_sym_5944)
    have h2 : dist (w.auxDef_6224 p (t.toNNReal • y₀)) (t.toNNReal • aux_sym_9505 (w.A.res p.1.P) Z) ≤ 1 := by
      have hs : w.auxDef_6224 p (t.toNNReal • y₀) = t.toNNReal • w.auxDef_6224 p y₀ := aux_sym_5890.eq_of_nnreal_lem_449 _ _ _
      rw [hs, ← hF, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_36891]
      calc t * dist (w.auxDef_6224 p y₀) (w.auxDef_6224 p (aux_sym_9505 w.W Z)) ≤ t * (1 / t) :=
            mul_le_mul_of_nonneg_left ((aux_sym_9833.Field.AuxStruct6.aux_lem_20003 w.toAuxStruct6 p _ _).trans hd₀) aux_sym_9449.le
        _ = 1 := aux_sym_3753
    calc dist (w.auxDef_6224 p z) (t.toNNReal • aux_sym_9505 (w.A.res p.1.P) Z)
          ≤ dist (w.auxDef_6224 p z) (w.auxDef_6224 p (t.toNNReal • y₀)) +
            dist (w.auxDef_6224 p (t.toNNReal • y₀)) (t.toNNReal • aux_sym_9505 (w.A.res p.1.P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num
  refine ⟨z, hf, hN.mono h_step_42370, ?_, ?_, h_step_16059, fun P hP => ?_⟩
  · calc w.aux_decl_136 z ≤ t * (w.aux_sym_9065 * (σ + 1)) := hD
      _ ≤ w.aux_sym_9065 * (t * σ + t + 1) := by nlinarith
  · calc dist z (t.toNNReal • aux_sym_9505 w.W Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • aux_sym_9505 w.W Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h_step_24935 aux_sym_1270
      _ = 3 := by norm_num
  · rw [AuxNs1686.aux_sym_4429 w hP]
    exact h_step_16059 (w.auxDef_7721 P hP)

end aux_sym_9833.Field.AuxNs305
