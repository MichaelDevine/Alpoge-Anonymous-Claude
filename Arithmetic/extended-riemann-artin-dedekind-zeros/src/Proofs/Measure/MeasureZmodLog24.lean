module
public import Proofs.Measure.MeasureDistLog8
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureLogFinsetEq2
import Proofs.Metric.DistSqrtNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.AuxNs1723

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}
variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem zmod_lem_5 (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    AuxNs234 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmodDef_292 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zmodDef_292 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zmodDef_292]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zmodDef_292] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem zmod_lem_65 (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    AuxNs234 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_292 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmodDef_292 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zmodDef_292]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zmodDef_292] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem zmod_card_eq_lem_5 (q : σ' → ℕ) [∀ α, NeZero (q α)] :
    (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  simp [ZMod.card]

omit [DecidableEq σ'] in
theorem prod_le_lem_21 (q : σ' → ℕ) [∀ α, NeZero (q α)] : (1 : ℝ) ≤ ∏ α, (q α : ℝ) := by
  have h : 0 < ∏ α, q α := Finset.prod_pos fun α _ => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have : (1 : ℝ) ≤ ((∏ α, q α : ℕ) : ℝ) := by exact_mod_cast h
  simpa using this

namespace AuxNs1240

variable {S S₁ δ : ℝ}

theorem log_le_lem_295 (hr : AuxNs1240 S S₁ δ) : 2 * 10 ^ 9 * (2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, aux_sym_2961, -⟩ := hr.aux_decl_217
  have hS₁ := hr.fld_2679
  have h2 : 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 6 := by
    have : (2 * 10 ^ 9 * (2 * 10 ^ 6) : ℝ) ≤ S₁ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
      _ = S₁ ^ 6 := by ring
  have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ Real.log S by linarith)
  linarith

theorem log_le_lem_16 (hr : AuxNs1240 S S₁ δ) : 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, aux_sym_2961, -⟩ := hr.aux_decl_217
  have hS₁ := hr.fld_2679
  have h2 : 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show (2 * 10 ^ 8 : ℝ) ≤ S₁ by linarith)
      (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
    calc 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
      _ = S₁ ^ 6 := by ring
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

end AuxNs1240

theorem log_of_zmod_nnreal_lem_8 {S S₁ δ : ℝ} (hr : AuxNs1240 S S₁ δ) (hδ : 1 / S₁ ≤ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁)
    (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2) {y : AuxStruct302 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (aux_decl_105 ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := aux_lem_9289 (∀ α, ZMod (q α)) hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.2 ⟨hX, hU, hind.symm⟩
  rw [show aux_decl_105 ρ q' y = push (zmodNnrealDef_24 ρ q' y) from rfl, aux_eq_lem_14559 _ X U h_step_36681]
  obtain ⟨h1, h_step_950, hS, aux_sym_6035, hinv, aux_sym_2961, -⟩ := hr.aux_decl_217
  have hδ1 := hr.fld_2776
  have aux_sym_5417 := hr.aux_sym_1586
  have h4 := hr.log_le_lem_295
  have h5 := hr.log_le_lem_16
  have hS₁ := hr.fld_2679
  have h_step_45126 := aux_lem_24513 (zmod_lem_65 (q := q) q') (aux_sym_352 X U) h_step_36681
  have aux_sym_5944 : Loc fun o => (aux_sym_352 X U o).2 := h_step_36681.1.comp Prod.snd
  have h_step_5967 : H (fun o => (aux_sym_352 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [AuxNs2909.H hU, zmod_card_eq_lem_5]
    exact hH
  have hη : 1 / (8 * S₁) ≤ δ := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hδ
  have hA := log_of_nnreal_lem_2 hr (h _ h_step_45126) hR (by linarith) ρ hρ aux_sym_5944 hσ h_step_13932 h_step_5967 hinv hδ1
  have h_step_20021 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  have h_step_22640 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_step_19038 : 0 ≤ (ρ : ℝ) * σ := mul_nonneg h_step_22640 (by linarith)
  have h_step_39091 : 0 ≤ (ρ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg h_step_19038 h_step_20021
  have h_step_733 : 0 ≤ (ρ : ℝ) * δ := mul_nonneg h_step_22640 aux_sym_6035.le
  have aux_sym_10106 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hP := log_lem_72 hr hA (by linarith) (by linarith) hX.1 hη hδ1
  exact AuxNs1686.aux_sym_49.mono _ hP (by linarith) (by linarith) (by linarith)

theorem log_of_zmod_nnreal_lem_2 {S S₁ δ : ℝ} (hr : AuxNs1240 S S₁ δ) (hδ : 1 / S₁ ≤ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (zmod_nnreal_aux_2 θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := aux_lem_9289 (∀ α, ZMod (q' α)) hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.2 ⟨hX, hU, hind.symm⟩
  rw [show zmod_nnreal_aux_2 θ q' y = push (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y)) from rfl, aux_eq_lem_14559 _ X U h_step_36681]
  obtain ⟨h1, h_step_950, hS, aux_sym_6035, hinv, aux_sym_2961, -⟩ := hr.aux_decl_217
  have hδ1 := hr.fld_2776
  have aux_sym_5417 := hr.aux_sym_1586
  have h4 := hr.log_le_lem_295
  have h5 := hr.log_le_lem_16
  have hS₁ := hr.fld_2679
  have h_step_45126 := aux_lem_24513 (zmod_lem_5 (q := q) q') (aux_sym_352 X U) h_step_36681
  have aux_sym_1386 := prod_le_lem_21 q
  have h_step_36723 := prod_le_lem_21 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_step_33329 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg aux_sym_1386
  have h_step_24669 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_step_36723
  have aux_sym_1266 : Loc fun o => (aux_sym_352 X U o).1 := h_step_36681.1.comp Prod.fst
  have hZ2 : Loc fun o => (aux_sym_352 X U o).2 := h_step_36681.1.comp Prod.snd
  have h_step_37984 : H (fun o => (aux_sym_352 X U o).1) ≤ σ ^ 2 := by
    show H X ≤ σ ^ 2
    rw [AuxNs2909.H hX, zmod_card_eq_lem_5]
    linarith
  have h_step_5967 : H (fun o => (aux_sym_352 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [AuxNs2909.H hU, zmod_card_eq_lem_5]
    linarith
  have aux_sym_8532 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ σ ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, zmod_card_eq_lem_5, zmod_card_eq_lem_5]
    exact hH
  have h_step_20021 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  have h_step_54337 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_step_53833 : 0 ≤ (θ : ℝ) * σ := mul_nonneg h_step_54337 (by linarith)
  have h_step_12632 : 0 ≤ (θ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg h_step_53833 h_step_20021
  have h_step_36291 : 0 ≤ σ * Real.log (σ / δ) := mul_nonneg (by linarith) h_step_20021
  have h_step_45155 : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_step_54337 aux_sym_6035.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h_step_21851 : δ / 8 ≤ 1 := by linarith
  have h_step_55228 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_step_950) hη
  have aux_sym_10106 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_step_6083 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := log_of_nnreal_lem_2 hr (h _ h_step_45126) hR (by linarith) θ hθ hZ2 hσ h_step_13932 h_step_5967 h_step_55228 h_step_21851
  have hA2 := log_of_nnreal_lem_2 hr hA1 (by linarith) (by linarith) 2 h_step_6083 aux_sym_1266 hσ h_step_13932 h_step_37984 h_step_55228 h_step_21851
  rw [h2] at hA2
  have aux_sym_5044 := log_of_nnreal_lem_2 hr hA2 (by linarith) (by linarith) 2 h_step_6083 hZ2 hσ h_step_13932 h_step_5967 h_step_55228 h_step_21851
  rw [h2] at aux_sym_5044
  have hfix := (nnreal_aux 2 Prod.snd (nnreal_aux 2 Prod.fst (zmodNnrealDef_21 θ q' y))).fix (aux_sym_352 X U) h_step_36681
  have aux_sym_9466 := log_of_nnreal_card_lem hr hη h_step_21851 h_step_36681 hfix 2 h_step_6083 hσ h_step_13932 aux_sym_8532 aux_sym_5044 (by rw [h2]; linarith) (by linarith)
  rw [h2] at aux_sym_9466
  have aux_sym_1810 := log_lem_72 hr aux_sym_9466 (by linarith) (by linarith) hX.1 hη h_step_21851
  exact AuxNs1686.aux_sym_49.mono _ aux_sym_1810 (by linarith) (by linarith) (by linarith)

end aux_sym_10207.AuxNs207.AuxNs1723
