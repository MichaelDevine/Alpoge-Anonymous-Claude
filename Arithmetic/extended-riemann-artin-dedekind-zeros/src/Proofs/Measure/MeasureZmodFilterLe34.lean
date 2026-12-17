module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Measure.MeasureDistExpLe2
import Proofs.Measure.MeasureDistLogLe9
import Proofs.Metric.ZmodDistLog2
import Proofs.Measure.MeasureLogFinsetEq2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterDist32
import Proofs.Topology.EventuallyFilterDistDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs100

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

private theorem dist_le_of_log_list_lem_2 {S ε aux_sym_5292 AuxStruct50 δ K : ℝ} (ω : AuxNs26) (hS : 100 ≤ S) (hε : 1 / S ≤ ε)
    (hε₁ : ε ≤ 1) (hΛ : S ^ 10 ≤ ω.Λ) (h_step_22905 : 0 ≤ aux_sym_5292) (h_step_27672 : 0 ≤ AuxStruct50) (hK0 : 0 ≤ K) (hRs : aux_sym_5292 ≤ S)
    (hBs : AuxStruct50 ≤ S) (l : List w.A.M.F) (hl : ∀ x ∈ l, ∃ s, IsRat w.d s aux_sym_5292 AuxStruct50 ∧ dist s x ≤ δ)
    (h_step_35672 : (l.length : ℝ) * (aux_sym_5292 + ε) ≤ S) (h_step_50404 : (l.length : ℝ) * (AuxStruct50 + K) ≤ S)
    (hK : 10 ^ 4 * ((l.length : ℝ) * (aux_sym_5292 + ε) + 1) * Real.log S ≤ K) :
    ∃ u, IsRat w.d u (l.length * (aux_sym_5292 + ε)) (l.length * (AuxStruct50 + K)) ∧
      dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * (δ + ε) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  induction l with
  | nil => exact ⟨0, by simpa using IsRat.aux_sym_256 w.aux_sym_8186, by simp⟩
  | cons x t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h_step_35672 h_step_50404 hK ⊢
    have aux_sym_9449 : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
    obtain ⟨s, hs, aux_sym_4289⟩ := hl x (by simp)
    have h_step_12115 : 10 ^ 4 * ((t.length : ℝ) * (aux_sym_5292 + ε) + 1) * Real.log S ≤ K :=
      le_trans (by gcongr; nlinarith) hK
    obtain ⟨u', hu', hud⟩ := ih (fun y hy => hl y (by simp [hy])) (by nlinarith) (by nlinarith) h_step_12115
    obtain ⟨u, hu, hd, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω hS hε hε₁ hRs (by nlinarith) hBs (by nlinarith) hΛ
      hs hu'
    refine ⟨u, hu.mono (by nlinarith) ?_, ?_⟩
    · have : 10 ^ 4 * (aux_sym_5292 + (t.length : ℝ) * (aux_sym_5292 + ε) + 1) * Real.log S ≤ K :=
        le_trans (by gcongr; nlinarith) hK
      nlinarith
    · simp only [List.foldr_cons]
      have h1 := aux_sym_10020.dist_lem_19 s u' x (t.foldr (· ⊞₂ ·) 0)
      have h2 := dist_triangle u (s ⊞₂ u') (x ⊞₂ t.foldr (· ⊞₂ ·) 0)
      nlinarith

private theorem zmod_lem_135 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : AuxNs269) :
    AuxNs234 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_66 a.2 (aux_decl_980 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmodDef_66 a.2 (aux_decl_980 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((aux_decl_980 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [zmodDef_66]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zmodDef_66] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem log_of_zmod_nnreal_lem_4 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (v : AuxNs269) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : AuxStruct302 w (∀ α, ZMod (q α))} {R D o : ℝ}
    (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1 ≤ S₁)
    (hD : D + (r + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : AuxNs243 Y R D o) :
    AuxNs243 (zmodNnrealDef_32 (q' := q') v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1)
      (D + (r + 1) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 1) * δ) := by
  intro X hX
  show w.aux_sym_49 (zmodNnrealFinsetDef_17 v ρ₀ Y X) _ _ _
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  have hS := hr.fld_1307
  have hS₁ := hr.fld_2679
  have h_step_36512 := hr.fld_526
  have h_step_38949 := hr.fld_780
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hr.fld_1423
  have hδ1 := hr.fld_2776
  have h_step_22640 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg ρ₀
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_45509 : (0 : ℝ) ≤ S₁ := by linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_step_37691 : S₁ ^ 2 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_step_38949
  have h_step_8488 : S₁ ≤ S₁ ^ 2 := by nlinarith
  have h_step_39907 : S ≤ S ^ 2 := by nlinarith
  have aux_sym_6639 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  have h_step_5934 : (10 : ℝ) ^ 6 ≤ S₁ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hS₁ 4
    norm_num at this ⊢; linarith
  have h_step_19550 : 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right h_step_5934 (pow_nonneg h_step_45509 2)
    calc 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 4 * S₁ ^ 2 := this
      _ = S₁ ^ 6 := by ring
  have aux_sym_9303 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_step_14704 : 0 ≤ Real.log S := by linarith
  have h_step_8232 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_40232 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ aux_sym_6035]
    have : 1 ≤ S₁ * δ := by
      have h_step_32629 := hr.fld_1423
      rw [div_le_iff₀ (by linarith)] at h_step_32629
      linarith
    have h2 := mul_le_mul_of_nonneg_left this h_step_45509
    calc σ ≤ S₁ * 1 := by linarith
      _ ≤ S₁ * (S₁ * δ) := h2
      _ = S₁ ^ 2 * δ := by ring
  have h_step_10028 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  set aux_sym_5292 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  set AuxStruct50 := 2000 * (σ + 1) with hBs
  have h_step_22905 : 0 ≤ aux_sym_5292 := by rw [hRs]; positivity
  have h_step_27672 : 0 ≤ AuxStruct50 := by rw [hBs]; linarith
  have h_step_50099 : AuxStruct50 ≤ 4000 * S₁ := by rw [hBs]; linarith
  set T := S ^ 5 with hT
  set ε := 1 / T with hε
  have aux_sym_2708 : 10 ^ 6 * S ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_right aux_sym_6639 (pow_nonneg hS0 2)
    calc 10 ^ 6 * S ^ 2 ≤ S ^ 3 * S ^ 2 := this
      _ = T := by rw [hT]; ring
  have h_step_49552 : 100 ≤ T := by linarith
  have h_step_46660 : T ^ 10 ≤ ω.Λ := by
    rw [hT, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεδ : 2 * ε ≤ δ := by
    have h1 : 2 * ε ≤ 1 / S := by
      rw [hε, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact h1.trans ((one_div_le_one_div_of_le (by linarith) h_step_36512).trans hr.fld_1423)
  have aux_sym_3785 : ε ≤ 1 := by linarith
  have h_step_23698 : Real.log T = 5 * Real.log S := by rw [hT, Real.log_pow]; norm_num
  set K := 10 ^ 4 * (S₁ + 1) * Real.log T with hK
  have h_step_15909 : S₁ * Real.log S ≤ S₁ ^ 2 * Real.log S := mul_le_mul_of_nonneg_right h_step_8488 h_step_14704
  have hK0 : 0 ≤ K := by rw [hK, h_step_23698]; positivity
  have h_step_5042 : K ≤ 10 ^ 5 * (S₁ * Real.log S) := by
    have h1 : Real.log S ≤ S₁ * Real.log S := le_mul_of_one_le_left h_step_14704 (by linarith)
    rw [hK, h_step_23698]; linarith
  have h_step_46499 : K ≤ 10 ^ 5 * S ^ 2 := by
    have h1 : S₁ * Real.log S ≤ S * S := mul_le_mul (by linarith) h_step_8232 h_step_14704 hS0
    have h2 : S * S = S ^ 2 := by ring
    linarith
  have hu : AuxNs2909 fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1)) := hX.comp (zmod_lem_135 v)
  obtain ⟨y₀, hy₀, hd₀⟩ := h _ hu
  have h_step_12408 : 0 ≤ R := AuxNs57.IsRat.aux_le_lem_620 hy₀
  have hrR : (0 : ℝ) ≤ r * aux_sym_5292 := mul_nonneg hr0 h_step_22905
  have h_step_49983 : (0 : ℝ) ≤ ρ₀ * aux_sym_5292 := mul_nonneg h_step_22640 h_step_22905
  have h_step_4142 : R + (r * aux_sym_5292 + ρ₀ * aux_sym_5292 + aux_sym_5292) + r + 1 ≤ S₁ := by
    have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * aux_sym_5292 + ρ₀ * aux_sym_5292 + aux_sym_5292 := by rw [hRs]; ring
    linarith
  have hrε : r * ε ≤ r := mul_le_of_le_one_right hr0 aux_sym_3785
  have h_step_55754 : (r : ℝ) * (aux_sym_5292 + ε) = r * aux_sym_5292 + r * ε := by ring
  have h_step_14115 : (r : ℝ) ≤ S₁ := by linarith
  have h_step_49515 : (ρ₀ : ℝ) ≤ S₁ := by linarith
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h_step_43708 : H (fun o => (X o).2) ≤ σ ^ 2 := by
    refine (aux_sym_9833.log_card_le_lem_38 hL2).trans (le_trans (le_of_eq ?_) hH)
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rfl
  have h_step_51623 : ∀ i, H (fun o => zmodDef_88 i (X o).2) ≤ σ ^ 2 := fun i =>
    (aux_le_lem_9674 hL2 (fun a b hab => by simp only [hab])).trans h_step_43708
  obtain ⟨s₀, hs₀, h_step_6660, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 hL2 hσ aux_sym_6035 hδ1 h_step_43708
  have aux_sym_8842 : (r : ℝ) * (AuxStruct50 + K) ≤ 2 * 10 ^ 5 * S ^ 2 := by
    have h1 : AuxStruct50 + K ≤ 2 * 10 ^ 5 * (S₁ * S) := by
      have h2 : S₁ * Real.log S ≤ S₁ * S := mul_le_mul_of_nonneg_left h_step_8232 h_step_45509
      have h3 : S₁ ≤ S₁ * S := le_mul_of_one_le_right h_step_45509 (by linarith)
      linarith
    calc (r : ℝ) * (AuxStruct50 + K) ≤ S₁ * (2 * 10 ^ 5 * (S₁ * S)) :=
          mul_le_mul h_step_14115 h1 (by positivity) h_step_45509
      _ = 2 * 10 ^ 5 * (S₁ ^ 2 * S) := by ring
      _ ≤ 2 * 10 ^ 5 * (S * S) := by gcongr
      _ = 2 * 10 ^ 5 * S ^ 2 := by ring
  have h_step_50404 : (r : ℝ) * (AuxStruct50 + K) ≤ T := by linarith
  have hlen : ((((Finset.range r).toList.map
      (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2)).length : ℕ) : ℝ) = r := by
    rw [List.length_map, Finset.length_toList, Finset.card_range]
  have h_step_23863 := dist_le_of_log_list_lem_2 (w := w) (δ := δ) (K := K) ω h_step_49552 (le_of_eq hε.symm) aux_sym_3785 h_step_46660
    h_step_22905 h_step_27672 hK0 (by linarith) (by linarith)
    ((Finset.range r).toList.map (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2))
    (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨s, hs, aux_sym_4289, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 (hX.1.comp fun a => zmodDef_88 i a.2) hσ aux_sym_6035 hδ1 (h_step_51623 i)
      exact ⟨s, hs, aux_sym_4289⟩)
    (by rw [hlen]; linarith) (by rw [hlen]; exact h_step_50404)
    (by rw [hlen, hK]; gcongr; all_goals linarith)
  rw [hlen] at h_step_23863
  obtain ⟨u₁, hu₁, h_step_18743⟩ := h_step_23863
  have h_step_55897 := IsRat.smul w.aux_sym_8186 hs₀ ρ₀
  have h_step_42846 : (ρ₀ : ℝ) * AuxStruct50 ≤ 4000 * S := by
    have h1 := mul_le_mul h_step_49515 h_step_50099 h_step_27672 h_step_45509
    have h2 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
    linarith
  obtain ⟨aux_sym_2424, hu₂, h_step_10020, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω h_step_49552 (le_of_eq hε.symm) aux_sym_3785 (by linarith)
    (by linarith) h_step_50404 (by linarith) h_step_46660 hu₁ h_step_55897
  have hb1 : 10 ^ 4 * (r * (aux_sym_5292 + ε) + ρ₀ * aux_sym_5292 + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hb2 : 10 ^ 4 * (R + (r * (aux_sym_5292 + ε) + ρ₀ * aux_sym_5292 + ε) + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have h_step_45113 : r * (AuxStruct50 + K) + ρ₀ * AuxStruct50 + K ≤ T := by linarith
  have h_step_24382 : D ≤ T := by
    have : 0 ≤ (r + 1) * S₁ ^ 6 * Real.log S := by positivity
    linarith
  obtain ⟨u₃, hu₃, h_step_6885, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω h_step_49552 (le_of_eq hε.symm) aux_sym_3785 (by linarith)
    (by linarith) h_step_24382 (by linarith) h_step_46660 hy₀ hu₂
  refine ⟨u₃, hu₃.mono ?_ ?_, ?_⟩
  · have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * aux_sym_5292 + ρ₀ * aux_sym_5292 + aux_sym_5292 := by rw [hRs]; ring
    rw [this]
    linarith
  · have hA1 : AuxStruct50 + K ≤ S₁ ^ 6 * Real.log S := by
      have h1 : S₁ ≤ S₁ * Real.log S := le_mul_of_one_le_right h_step_45509 aux_sym_9303
      have h2 := mul_le_mul_of_nonneg_right h_step_19550 h_step_14704
      linarith
    have hA2 : ρ₀ * AuxStruct50 + 2 * K ≤ S₁ ^ 6 * Real.log S := by
      have h1 := mul_le_mul h_step_49515 h_step_50099 h_step_27672 h_step_45509
      have h3 : S₁ ^ 2 ≤ S₁ ^ 2 * Real.log S := le_mul_of_one_le_right (by positivity) aux_sym_9303
      have h2 := mul_le_mul_of_nonneg_right h_step_19550 h_step_14704
      have h4 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
      have h5 : 0 ≤ S₁ ^ 2 * Real.log S := by positivity
      linarith
    have aux_sym_5044 := mul_le_mul_of_nonneg_left hA1 hr0
    linarith
  · have h1 := aux_sym_10020.dist_lem_19 y₀ aux_sym_2424 (Y.Y fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1)))
      (aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) ⊞₂
        ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).2)
    have h2 := aux_sym_10020.dist_lem_19 u₁ (ρ₀ • s₀)
      (aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2))
      (ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).2)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem] at h2
    have h3 := mul_le_mul_of_nonneg_left h_step_6660 h_step_22640
    have h4 := dist_triangle u₃ (y₀ ⊞₂ aux_sym_2424) ((Y.Y fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1))) ⊞₂
      (aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) ⊞₂
        ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).2))
    have h5 := dist_triangle aux_sym_2424 (u₁ ⊞₂ ρ₀ • s₀)
      (aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) ⊞₂
        ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).2)
    have hbF : aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) =
        ((Finset.range r).toList.map (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2)).foldr
          (· ⊞₂ ·) 0 := rfl
    rw [← hbF] at h_step_18743
    have aux_sym_10106 := mul_le_mul_of_nonneg_left hεδ hr0
    have h7 : 0 ≤ (r : ℝ) * δ := mul_nonneg hr0 aux_sym_6035.le
    have h_step_21241 : 0 ≤ (ρ₀ : ℝ) * δ := mul_nonneg h_step_22640 aux_sym_6035.le
    show dist u₃ ((Y.Y fun o => zmodDef_66 (X o).2 (aux_decl_980 v (lift (X o).1))) ⊞₂
      (aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2) ⊞₂
        ρ₀ • aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).2)) ≤ _
    linarith

end aux_sym_10207.aux_sym_86.MeasureZmodNs100
