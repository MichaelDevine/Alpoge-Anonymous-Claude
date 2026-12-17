module
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureDistExpLe2
import Proofs.Measure.MeasureDistLogLe9
import Proofs.Measure.MeasureFilterDistLe24
import Proofs.Metric.DistSqrtNnrealLe
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureDistLogLe5
import Proofs.Measure.MeasureZmodLog24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

structure AuxStruct74 (S S₁ δ : ℝ) : Prop where
  fld_1307 : 100 ≤ S
  fld_2679 : 10 ^ 9 ≤ S₁
  fld_526 : S₁ ≤ S
  fld_780 : S₁ ^ 8 ≤ S
  fld_1423 : 1 / S₁ ≤ δ
  fld_2776 : δ ≤ 1
  aux_sym_7314 : ∃ ω : AuxNs26, S ^ 140 ≤ ω.Λ

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem aux_lem_32701 {y : AuxStruct302 w Γ} {R R' D D' o o' : ℝ} (h : AuxNs243 y R D o) (hR : R ≤ R') (hD : D ≤ D')
    (ho : o ≤ o') : AuxNs243 y R' D' o' := by
  exact fun X hX => AuxNs1686.aux_sym_49.mono _ (h X hX) hR hD ho

theorem aux_lem_9576 {f : Γ' → Γ} (hf : AuxNs234 f) {y : AuxStruct302 w Γ} {R D o : ℝ} (h : AuxNs243 y R D o) :
    AuxNs243 (aux_sym_254 f hf y) R D o := by
  exact fun X hX => h _ (aux_lem_24513 hf X hX)

theorem aux_lem_31831 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (c : ℝ≥0) (hc : (c : ℝ) ≤ S₁) {y : AuxStruct302 w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (y.smul c) (c * R + δ) (c * D + S₁ ^ 6 * Real.log S) (c * o + δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by have := hr.fld_2679; positivity) hr.fld_1423
  have aux_sym_5417 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.fld_1307])
  have aux_sym_10106 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (pow_nonneg (by linarith [hr.fld_2679]) 6) aux_sym_5417
  refine ⟨c • r, (IsRat.smul w.aux_sym_8186 hr' c).mono (by linarith) (by linarith), ?_⟩
  show dist (c • r) (c • y.Y X) ≤ c * o + δ
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  have := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg c)
  linarith

theorem log_of_nnreal_lem_4 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (φ : Γ → Θ) {σ : ℝ}
    (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁) (hH : ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → H (fun o => φ (X o)) ≤ σ ^ 2) {y : AuxStruct302 w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (nnreal_aux ρ φ y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 1) * δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  have hS := hr.fld_1307
  have hS₁ := hr.fld_2679
  have h_step_36512 := hr.fld_526
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hr.fld_1423
  have hδ1 := hr.fld_2776
  have aux_sym_5417 : 0 < Real.log S := Real.log_pos (by linarith)
  have aux_sym_5944 : Loc fun o => φ (X o) := hX.1.comp φ
  obtain ⟨s, hs, aux_sym_4289, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 aux_sym_5944 hσ aux_sym_6035 hδ1 (hH X hX)
  have h_step_22640 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_step_40232 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ aux_sym_6035]
    have : 1 ≤ S₁ * δ := by
      have h_step_32629 := hr.fld_1423
      rw [div_le_iff₀ (by linarith)] at h_step_32629
      linarith
    nlinarith
  have hln : Real.log (σ / δ) ≤ S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) aux_sym_6035)).trans (by linarith)
  have h_step_10028 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  set aux_sym_5292 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_step_22905 : 0 ≤ aux_sym_5292 := by positivity
  have h_step_50133 : ρ * aux_sym_5292 ≤ 40 * S₁ ^ 4 := by
    have h1 : aux_sym_5292 ≤ 20 * S₁ * (1 + S₁ ^ 2) := by
      rw [hRs]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc ρ * aux_sym_5292 ≤ S₁ * (20 * S₁ * (1 + S₁ ^ 2)) := mul_le_mul hρ h1 h_step_22905 (by linarith)
      _ ≤ 40 * S₁ ^ 4 := by nlinarith
  have h_step_42846 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) := mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have aux_sym_4548 : 100 ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
  have aux_sym_2784 : S₁ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by linarith) h_step_36512 4
  have h_step_54026 : 100 * S ^ 4 ≤ S ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ S by linarith) 4]
  have h_step_49971 : S ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) ≤ S by linarith) 4]
  have hinv : 1 / S ^ 5 ≤ δ := by
    refine le_trans ?_ hr.fld_1423
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h_step_46660 : (S ^ 5) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have h_step_19628 : D ≤ S ^ 5 := by linarith
  obtain ⟨u, hu, hud, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω aux_sym_4548 hinv hδ1 (by linarith) (by nlinarith) h_step_19628
    (by nlinarith) h_step_46660 hr' (IsRat.smul w.aux_sym_8186 hs ρ)
  have h_step_29234 : Real.log (S ^ 5) = 5 * Real.log S := by rw [Real.log_pow]; norm_num
  rw [h_step_29234] at hu
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * aux_sym_5292 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h3 : (1 : ℝ) ≤ S₁ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ * 1 := by ring
        _ ≤ S₁ * S₁ ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = S₁ ^ 4 := by ring
    have hR1 : R + ρ * aux_sym_5292 + 1 ≤ 42 * S₁ ^ 4 := by linarith
    have aux_sym_2961 : 1 ≤ Real.log S := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h_step_14704 : 0 ≤ Real.log S := by linarith
    have hA : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 * Real.log S :=
      h_step_42846.trans (le_mul_of_one_le_right (by positivity) aux_sym_2961)
    have hB : 10 ^ 4 * (R + ρ * aux_sym_5292 + 1) * (5 * Real.log S) ≤ 10 ^ 4 * (42 * S₁ ^ 4) * (5 * Real.log S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) (by linarith)
    have h2 : (10 : ℝ) ^ 18 ≤ S₁ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hS₁ 2
      norm_num at this ⊢
      linarith
    have h_step_43846 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have aux_sym_10106 : (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
        _ = S₁ ^ 6 := by ring
    have hC : 4000 * S₁ ^ 2 + 10 ^ 4 * (42 * S₁ ^ 4) * 5 ≤ S₁ ^ 6 := by linarith
    have aux_sym_7773 := mul_le_mul_of_nonneg_right hC h_step_14704
    have hfin : ρ * (2000 * (σ + 1)) + 10 ^ 4 * (R + ρ * aux_sym_5292 + 1) * (5 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
      nlinarith
    linarith
  · show dist u (y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) ≤ o + (2 * ρ + 1) * δ
    have h1 := aux_sym_10020.dist_lem_19 r (ρ • s) (y.Y X) (ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o))
    rw [aux_sym_10020.dist_eq_of_nnreal_lem] at h1
    have h2 := mul_le_mul_of_nonneg_left aux_sym_4289 h_step_22640
    have h3 := dist_triangle u (r ⊞₂ ρ • s) (y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o))
    nlinarith

theorem log_lem_6 [Nonempty Φ] {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) {y : AuxStruct302 w (Γ × Φ)} {R D o : ℝ} (hR : R ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) : AuxNs243 (push y) (R + δ) (D + S₁ ^ 6 * Real.log S) (o + 2 * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := aux_lem_9289 Φ hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.2 ⟨hX, hU, hind.symm⟩
  rw [aux_eq_lem_14559 y X U h_step_36681]
  obtain ⟨r, hr', hd⟩ := h _ h_step_36681
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  have hS := hr.fld_1307
  have hS₁ := hr.fld_2679
  have h_step_36512 := hr.fld_526
  have aux_sym_5406 : S₁ ^ 5 ≤ S := le_trans (pow_le_pow_right₀ (by linarith [hr.fld_2679]) (by norm_num)) hr.fld_780
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hr.fld_1423
  have hδ1 := hr.fld_2776
  have h_step_42263 : 1 ≤ S₁ * δ := by
    have h_step_32629 := hr.fld_1423
    rw [div_le_iff₀ (by linarith)] at h_step_32629
    linarith
  set a : ℝ := 2 * S₁ / δ with ha
  have ha0 : 0 ≤ a := by positivity
  have h_step_14396 : a * δ = 2 * S₁ := by rw [ha]; field_simp
  have haS : a ≤ 2 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ aux_sym_6035]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have aux_sym_6804 : 0 < N := Nat.succ_pos _
  have h_step_55367 : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have h_step_41110 : (N : ℝ) ≤ 4 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have h2 : a ^ 2 ≤ (2 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h4 : (2 : ℝ) ≤ S₁ ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ S₁ by linarith)]
  have h5 : 5 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 5 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_step_44574 : (N : ℝ) ≤ S := by linarith
  have hinv : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le (by linarith) h_step_36512) hr.fld_1423
  obtain ⟨u, hu, hud, -⟩ := dist_log_le_lem_48 w.aux_sym_8186 ω hS hinv hδ1 (by linarith) (by linarith) hX.1 hr' aux_sym_6804 h_step_44574
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h_step_55367
  have h_step_27875 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast aux_sym_6804)
  have h_step_23906 : 2 * R / Real.sqrt N ≤ δ := by
    rw [div_le_iff₀ h_step_27875]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have aux_sym_2961 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    have h_step_42370 : (N : ℝ) * (R + 1) ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with h0 | h0
      · exact mul_le_mul h_step_41110 (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by positivity
        linarith
    have aux_sym_10106 : 4 * 10 ^ 5 * ((4 * S₁ ^ 4 + 2) * (S₁ + 1)) ≤ S₁ ^ 6 := by
      have e1 : (4 * S₁ ^ 4 + 2) * (S₁ + 1) ≤ 10 * S₁ ^ 5 := by nlinarith
      have e2 : 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ ^ 6 := by
        have := mul_le_mul_of_nonneg_right (show (4 * 10 ^ 6 : ℝ) ≤ S₁ by linarith)
          (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
        calc 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
          _ = S₁ ^ 6 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_42370 (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 5)) aux_sym_2961
    have := mul_le_mul_of_nonneg_right aux_sym_10106 aux_sym_2961
    nlinarith
  · have h1 := AuxNs57.dist_le_lem_256 X r (y.Y (aux_sym_352 X U))
    have h2 := dist_triangle u (aux_decl_921 X r) (aux_decl_921 X (y.Y (aux_sym_352 X U)))
    linarith

theorem log_of_nnreal_card_lem_2 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ)
    (h_step_13932 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {y : AuxStruct302 w Γ} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (aux_sym_1960 θ y) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * θ + 3) * δ) := by
  have hro : AuxNs1723.AuxNs1240 S S₁ δ := ⟨hr.fld_2679, hr.fld_780,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.fld_2679]) (by linarith [hr.fld_2679])) hr.fld_1423, hr.fld_2776, hr.aux_sym_7314⟩
  intro X hX
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by have := hr.fld_2679; positivity) hr.fld_1423
  have hS : 0 ≤ S := by linarith [hr.fld_1307]
  have hη : 1 / (8 * S₁) ≤ δ / 2 := by
    have h := hr.fld_1423
    rw [div_le_iff₀ (by linarith [hr.fld_2679])] at h
    rw [div_le_div_iff₀ (by linarith [hr.fld_2679]) (by norm_num)]
    linarith
  have hA := AuxNs1723.log_of_nnreal_card_lem hro hη (by linarith [hr.fld_2776]) hX (y.fix X hX) θ hθ hσ h_step_13932 hH (h X hX)
    (by linarith [hr.fld_2776]) (by linarith)
  have h_step_45155 : 0 ≤ (θ : ℝ) * δ := mul_nonneg (NNReal.coe_nonneg θ) aux_sym_6035.le
  exact AuxNs1686.aux_sym_49.mono _ hA (by linarith [hr.fld_2776]) le_rfl (by linarith)

theorem log_lem_57 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) {N : ℕ} (hN : 1 ≤ N) {y : AuxStruct302 w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : AuxNs243 y R D o) :
    AuxNs243 (AuxStruct302.aux_decl_151 fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  exact MeasureDistNs5.log_lem_34 hr.fld_1307 hr.fld_2679 hr.fld_526 hr.fld_1423 hr.fld_2776 ω hΛ hN hR hD h

end One

section AuxNs1836

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem log_of_zmod_nnreal_lem_5 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {y : AuxStruct302 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (aux_decl_105 ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  have hro : AuxNs1723.AuxNs1240 S S₁ δ := ⟨hr.fld_2679, hr.fld_780,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.fld_2679]) (by linarith [hr.fld_2679])) hr.fld_1423, hr.fld_2776, hr.aux_sym_7314⟩
  exact AuxNs1723.log_of_zmod_nnreal_lem_8 hro hr.fld_1423 ρ hρ q' hσ h_step_13932 hH hR hR' hD h

theorem log_of_zmod_nnreal_lem_7 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (zmod_nnreal_aux_2 θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  have hro : AuxNs1723.AuxNs1240 S S₁ δ := ⟨hr.fld_2679, hr.fld_780,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.fld_2679]) (by linarith [hr.fld_2679])) hr.fld_1423, hr.fld_2776, hr.aux_sym_7314⟩
  exact AuxNs1723.log_of_zmod_nnreal_lem_2 hro hr.fld_1423 θ hθ q' hσ h_step_13932 hH hR hR' hD h

end AuxNs1836

end AuxNs207

end aux_sym_10207
