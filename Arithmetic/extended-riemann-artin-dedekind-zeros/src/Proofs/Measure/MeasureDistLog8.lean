module
public import Proofs.Measure.MeasureDistLogDefs
import Proofs.Measure.MeasureDistExpLe2
import Proofs.Measure.MeasureDistLogLe9
import Proofs.Measure.MeasureFilterDistLe24
import Proofs.Metric.DistSqrtNnrealLe
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasurableMeasureEnnreal3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.AuxNs1723

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem log_of_dist_nnreal_lem {S S₁ δ : ℝ} (hr : AuxNs1240 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.aux_sym_49 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {v s : w.A.M.F} {σ : ℝ}
    (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁) (hs : IsRat w.d s (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)))
    (aux_sym_4289 : dist s v ≤ δ) {η : ℝ} (hη : 1 / S ≤ η) (h_step_21851 : η ≤ 1) :
    w.aux_sym_49 (x ⊞₂ ρ • v) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  obtain ⟨h1, h_step_17716, hS, aux_sym_6035, hinv, aux_sym_2961, h_step_42263⟩ := hr.aux_decl_217
  have hS₁ := hr.fld_2679
  have h5 := hr.aux_le_lem_8229
  have hδ1 := hr.fld_2776
  have h_step_22640 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_step_40232 : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ aux_sym_6035]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) aux_sym_6035)).trans (by linarith)
  have h_step_10028 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  set aux_sym_5292 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_step_22905 : 0 ≤ aux_sym_5292 := by positivity
  have h_step_55384 : aux_sym_5292 ≤ 100 * S₁ ^ 3 := by
    have : aux_sym_5292 ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_step_50133 : ρ * aux_sym_5292 ≤ 100 * S₁ ^ 4 := by
    calc ρ * aux_sym_5292 ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ h_step_55384 h_step_22905 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have h_step_42846 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have aux_sym_2784 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have h_step_46660 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω hS hη h_step_21851 (by linarith) (by linarith) (by linarith)
    (by linarith) h_step_46660 hr' (IsRat.smul w.aux_sym_8186 hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * aux_sym_5292 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h_step_14704 : 0 ≤ Real.log S := by linarith
    have h_step_24143 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have h_step_43846 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * aux_sym_5292 + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul h_step_43846 aux_sym_2961 (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * aux_sym_5292 + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) h_step_14704
    nlinarith
  · show dist u (x ⊞₂ ρ • v) ≤ o + ρ * δ + η
    have e1 := aux_sym_10020.dist_lem_19 r (ρ • s) x (ρ • v)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem] at e1
    have e2 := mul_le_mul_of_nonneg_left aux_sym_4289 h_step_22640
    have aux_sym_7858 := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • v)
    nlinarith


theorem log_of_nnreal_card_lem {S S₁ δ : ℝ} (hr : AuxNs1240 S S₁ δ) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η) (h_step_21851 : η ≤ 1)
    {Γ : Type} [Fintype Γ] {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {x : w.A.M.F} (hx : aux_sym_34 X x) (θ : ℝ≥0)
    (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2)
    {R D o : ℝ} (h : w.aux_sym_49 x R D o) (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η ≤ S₁)
    (hD : D ≤ S / 4) :
    w.aux_sym_49 (aux_sym_23 w.A.toAuxStruct53 θ x) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η)
      (D + S₁ ^ 6 * Real.log S) (o + θ * δ + 3 * η) := by
  obtain ⟨h1, h_step_17716, hS, aux_sym_6035, hinv, aux_sym_2961, h_step_42263⟩ := hr.aux_decl_217
  have hS₁ := hr.fld_2679
  have h5 := hr.aux_le_lem_8229
  have hδ1 := hr.fld_2776
  have h_step_39578 := hr.aux_sym_1586
  have hind : aux_sym_1256.Indep X (fun _ : aux_sym_1797 => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [aux_sym_1069.aux_eq_lem_2827 (A := fun ω => (fun _ : aux_sym_1797 => ()) ω = z) (fun _ => Subsingleton.elim _ _), mul_one]
    exact aux_sym_1069.aux_eq_lem_4678 (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨B, hB, -⟩ := AuxNs2909.aux_lem_17258 hX hind
  have h_step_26491 : aux_sym_23 w.A.toAuxStruct53 θ x = aux_decl_921 X (x ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53) := aux_eq_lem_11924 hB hx θ
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ≤ σ := by
    have h2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ^ 2 ≤ σ ^ 2 := by rw [aux_eq_lem_12804 hX.1, AuxNs2909.H hX]; exact hH
    nlinarith [aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 X)]
  have hnN : aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) = aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) := by
    have ho : B.top w.A.toAuxStruct53 ⊞₂ B.aux_sym_191 w.A.toAuxStruct53 = 0 := aux_sym_788.aux_sym_2786 (W := w.A.toAuxStruct53) B
    have e := dist_eq_lem_127 (B.top w.A.toAuxStruct53) (B.aux_sym_191 w.A.toAuxStruct53)
    rw [ho] at e
    have e2 := dist_eq_lem_127 (0 : w.A.M.F) (B.top w.A.toAuxStruct53)
    rw [aux_sym_3680] at e2
    rw [← e, dist_comm, e2, aux_sym_788.Is.top hB]
  have h_step_13645 : ((aux_sym_1917.aux_sym_8411 ⊤ B.I).move B.g.1).AuxNs392 := (of_finset_lem_193 B.I).move B.g.2
  have hneg : B.aux_sym_191 w.A.toAuxStruct53 = w.A.toAuxStruct53.F ((aux_sym_1917.aux_sym_8411 ⊤ B.I).move B.g.1) := by
    rw [aux_sym_788.aux_sym_191, finsetDef_215]
    exact aux_eq_lem_8788 B.g (of_finset_lem_193 B.I)
  obtain ⟨s, hs, aux_sym_4289, -⟩ := dist_log_le_lem_31 w.aux_sym_8186 h_step_13645 hσ aux_sym_6035 hδ1 (by
    show aux_sym_2804 (w.A.toAuxStruct53.F _) ≤ σ
    rw [← hneg, hnN]; exact h_step_27243)
  rw [← hneg] at aux_sym_4289
  have h_step_25833 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h_step_55228 : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) h_step_17716) hη
  have h_step_10028 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  have h_step_22905 : 0 ≤ 20 * (θ : ℝ) * σ * (1 + Real.log (σ / δ)) := by positivity
  have hA1 := log_of_dist_nnreal_lem hr h (by linarith) hD θ hθ hσ h_step_13932 hs aux_sym_4289 h_step_55228 h_step_21851
  have h_step_14704 : 0 ≤ Real.log S := by linarith
  have h_step_10886 : 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
    have : 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have hsq : (2 * 10 ^ 6 : ℝ) ≤ S₁ ^ 2 := by nlinarith
      have h_step_31637 : 0 ≤ S₁ ^ 4 := by positivity
      calc 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := mul_le_mul_of_nonneg_right hsq h_step_31637
        _ = S₁ ^ 6 := by ring
    exact mul_le_mul_of_nonneg_right this h_step_14704
  have hA2 := log_lem_72 hr hA1 (by linarith) (by nlinarith) hX.1 hη h_step_21851
  rw [h_step_26491]
  obtain ⟨u, hu, hud⟩ := hA2
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · linarith
  · have : 2 * 10 ^ 6 * S₁ ^ 4 + 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
      have h_step_5302 : 2 * 10 ^ 8 * S₁ ^ 5 + 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ * S₁ ^ 5 := by
        have h_step_13364 : S₁ ^ 4 ≤ S₁ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
        have h_step_28278 : 0 ≤ S₁ ^ 5 := by positivity
        nlinarith
      calc _ ≤ S₁ * S₁ ^ 5 := by linarith
        _ = S₁ ^ 6 := by ring
    nlinarith
  · linarith

end aux_sym_10207.AuxNs207.AuxNs1723
