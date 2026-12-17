module
public import Proofs.Measure.MeasureGaloisNumberField261
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.Measure.MeasureSubgroupZmod6
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureMatrixAlgHom2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs16
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)

theorem log_le_lem_686 (w : AuxNs1686 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.aux_sym_1597 Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have hle : Y * w.aux_sym_1597 Y N' ≤ (Y * N') ^ Fintype.card w.D := by
    unfold AuxNs1686.aux_sym_1597
    exact Nat.mul_div_le _ _
  have hq : (1 : ℝ) ≤ ((Y * N' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have key : Real.log ((Y : ℝ) * w.aux_sym_1597 Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.aux_sym_1597 Y N') with h0 | hpos
    · have h_step_51736 : (Y : ℝ) * w.aux_sym_1597 Y N' = 0 := by exact_mod_cast h0
      rw [h_step_51736, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ hq)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hle
  linarith

theorem aux_le_lem_5887 (w : AuxNs1686 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.aux_sym_1597 Y N' := by
  unfold AuxNs1686.aux_sym_1597
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.card_lem_2).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  nlinarith

theorem log_sqrt_le_of_alg_hom_lem (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    aux_sym_2804 (w.W.F (aux_sym_1917.F (Setoid.ker (T.aux_sym_2277 β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have aux_sym_5181 : Setoid.ker (T.aux_sym_2277 β N' l) = Setoid.ker (T.AuxNs34 β N' l) := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    exact ((numberFieldDef_21 L).injective.eq_iff).symm
  rw [aux_sym_5181]
  show aux_sym_2804 (aux_sym_9505 w.W (T.AuxNs34 β N' l)) ≤ _
  exact (T.log_sqrt_le_of_alg_hom_lem_2 w.W β hY hN l).trans (Real.sqrt_le_sqrt (log_le_lem_686 w hY hN))

theorem log_sqrt_le_of_nnreal_lem_3 (w : AuxNs1686 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (g : auxDef_4947) :
    aux_sym_2804 (w.W.F (((aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')).aux_sym_226 θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := log_sqrt_le_lem_35 w.W hY (aux_le_lem_5887 w hY hN)
  have hp : (((aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')).aux_sym_226 θ).move g.1).AuxNs392 :=
    aux_sym_9833.AuxNs5018.of_nnreal_lem_264 Y (w.aux_sym_1597 Y N') hθ g
  have hs : ((aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')).aux_sym_226 θ).AuxNs392 :=
    aux_sym_10855.scale (of_finset_lem_193 _) (by exact_mod_cast hθ)
  rw [(AuxStruct53.aux_eq_zero_lem_665 _ hp).2, hs.norm_eq_lem_67 g.2, (of_finset_lem_193 _).norm_eq_lem_136 (by exact_mod_cast hθ),
    ← (AuxStruct53.aux_eq_zero_lem_665 w.W (of_finset_lem_193 _)).2]
  have h0 : 0 ≤ aux_sym_2804 (w.W.F (aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N'))) := dist_nonneg
  calc (θ : ℝ) * aux_sym_2804 (w.W.F (aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')))
      ≤ 1 * aux_sym_2804 (w.W.F (aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N'))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
    _ = aux_sym_2804 (finsetDef_215 w.W (w.finsetDef_213 Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.aux_sym_1597 Y N')) := hR.2.2
    _ ≤ _ := Real.sqrt_le_sqrt (log_le_lem_686 w hY hN)

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs16
