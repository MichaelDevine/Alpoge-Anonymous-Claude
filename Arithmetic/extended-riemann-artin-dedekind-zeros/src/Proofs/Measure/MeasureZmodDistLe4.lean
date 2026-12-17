module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Metric.DistNnrealFinset19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a g : ℕ → ℝ → ℝ≥0}


theorem le_of_zmod_log_lem_8 (hT : auxDef_12108 sc) {aux_sym_2733 : ℝ} (h_step_16038 : 1 ≤ aux_sym_2733) (h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hga : integralNnrealFinsetDef sc.n a a ≤ aux_sym_2733 ^ 2) (hgg : integralNnrealFinsetDef sc.n g g ≤ aux_sym_2733 ^ 2) {Δ : Type} [Fintype Δ]
    {q' Q : ℕ} [NeZero q'] [NeZero Q] (χ : Δ → ZMod q') (hχ : AuxNs234 χ) (aux_sym_2264 : w.AuxNs3805 sc Q a)
    (y : AuxStruct302 w Δ)
    (hy : ∀ X : aux_sym_1797 → Δ, AuxNs2909 X → aux_sym_2804 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ} (h : Le (fun (b : ZMod Q) (d : Δ) => b + ((χ d).val : ZMod Q)) aux_sym_2264.toAuxStruct96.toAuxStruct302 y δ)
    (hQ : (q' : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_10514 : w.AuxNs3805 sc Q g)
    {ζ : ZmodDistLogStruct2 w sc q' g} (hζ : ZmodNnrealStruct ζ) {X : aux_sym_1797 → Δ} (hX : AuxNs2909 X) :
    integralNnrealFinsetDef sc.n a g - aux_decl_302 sc 1 - 10 * δ * aux_sym_2733 ≤ aux_sym_6129 (y.Y X) (ζ.Y fun o => χ (X o)) := by
  classical
  obtain ⟨h_step_962, -, h_step_14050⟩ := hT
  obtain ⟨h_step_45552, h_step_40036⟩ := aux_sym_7504.small sc.T sc.e h_step_962 h_step_14050
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_962
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  clear h_step_962
  have aux_sym_1417 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := aux_sym_7504.aux_lem_13630 h_step_49552
  have h_step_50461 : Real.log Q ≤ sc.T / 2 := h_step_49029.trans aux_sym_1417
  set X' : aux_sym_1797 → ZMod q' := fun o => χ (X o) with hX'
  have h_step_55675 : auxDef_10189 X' X := fun ω ω' hω => by simp only [hX', hω]
  have h_step_13705 : AuxNs2909 X' := AuxNs2909.comp hX hχ
  obtain ⟨B, h_step_53770, hBX⟩ := aux_sym_1256.aux_lem_9289 (ZMod Q) hX.1
  have h_step_39383 : AuxNs2909 (aux_sym_352 B X) := aux_sym_3104.2 ⟨h_step_53770, hX, hBX⟩
  have h_step_12779 : AuxNs2909 (aux_sym_352 B X') :=
    aux_sym_3104.2 ⟨h_step_53770, h_step_13705, hBX.mono (fun _ _ hω => hω) h_step_55675⟩
  set B' : aux_sym_1797 → ZMod Q := fun o => B o + ((χ (X o)).val : ZMod Q) with hB'
  have h_step_20029 : AuxNs2909 (aux_sym_352 B' X) := by
    let e : ZMod Q × Δ ≃ ZMod Q × Δ :=
      { toFun := fun p => (p.1 + ((χ p.2).val : ZMod Q), p.2)
        invFun := fun p => (p.1 - ((χ p.2).val : ZMod Q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact AuxNs2909.comp h_step_39383 (aux_sym_1256.aux_lem_18682 e)
  have h_step_11954 : AuxNs2909 B' := (aux_sym_3104.1 h_step_20029).1
  have hB'X : Indep B' X := (aux_sym_3104.1 h_step_20029).2.2
  have h_step_36575 : dist (aux_sym_2264.Y B ⊞₂ y.Y X) (aux_sym_2264.Y B' ⊞₂ y.Y X) ≤ δ := h.2 B X h_step_39383
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_step_36575
  have h_step_45126 : aux_sym_76 B (aux_sym_1850 X') = B' := by
    funext o
    simp [aux_sym_76, aux_sym_1850, hB', hX']
  have hc := ζ.cell Q hQ h_step_50461 h_step_10514 B X' h_step_12779
  rw [h_step_45126] at hc
  set F : w.A.M.F := aux_sym_9505 w.A.toAuxStruct53 B with hF
  have h_step_45346 : AuxNs3846 F := aux_lem_13361 h_step_53770.1
  have h_step_10659 : aux_sym_34 B F := aux_sym_9660 h_step_53770.1
  have h_step_23037 : AuxNs3846 (aux_sym_2264.Y B) := aux_lem_17726 (A := w.A) (aux_sym_2264.mean B h_step_53770)
  have h_step_49171 : AuxNs3846 (aux_sym_2264.Y B ⊞₂ F) := by
    refine aux_lem_17726 (A := w.A) ?_
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_2264.mean B h_step_53770, h_step_45346.aux_sym_181, add_zero]
  have h_step_54588 : aux_sym_34 X (ζ.Y X') := aux_sym_7504.aux_lem_28815 h_step_55675 (ζ.fix X' h_step_13705)
  have aux_sym_918 := (dist_eq_lem_155 hBX h_step_23037 h_step_45346 h_step_49171 (aux_sym_2264.fix B h_step_53770) h_step_10659 (y.fix X hX) h_step_54588).2.1
  have aux_sym_3199 := (dist_eq_lem_155 hBX h_step_23037 h_step_45346 h_step_49171 (aux_sym_2264.fix B h_step_53770) h_step_10659 (y.fix X hX) (aux_sym_7504.aux_sym_10174 X)).2.1
  rw [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at aux_sym_3199
  have h_step_39966 : AuxNs3846 (aux_sym_2264.Y B') := aux_lem_17726 (A := w.A) (aux_sym_2264.mean B' h_step_11954)
  have h_step_38065 : AuxNs3846 (h_step_10514.Y B') := aux_lem_17726 (A := w.A) (h_step_10514.mean B' h_step_11954)
  have h_step_4901 : AuxNs3846 (aux_sym_2264.Y B' ⊞₂ h_step_10514.Y B') := by
    refine aux_lem_17726 (A := w.A) ?_
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_2264.mean B' h_step_11954, h_step_10514.mean B' h_step_11954, add_zero]
  have aux_sym_7320 := (dist_eq_lem_155 hB'X h_step_39966 h_step_38065 h_step_4901 (aux_sym_2264.fix B' h_step_11954) (h_step_10514.fix B' h_step_11954) (y.fix X hX)
    (aux_sym_7504.aux_sym_10174 X)).2.1
  rw [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at aux_sym_7320
  set Y := aux_sym_2264.Y B ⊞₂ y.Y X with hY
  have aux_sym_7635 := aux_le_lem_3977 Y (h_step_10514.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F)
  have aux_sym_4725 := aux_lem_27896 Y (h_step_10514.Y B') F
  have aux_sym_5959 := aux_le_lem_3977 (h_step_10514.Y B') Y (aux_sym_2264.Y B' ⊞₂ y.Y X)
  rw [aux_sym_876 (h_step_10514.Y B') Y, aux_sym_876 (h_step_10514.Y B') (aux_sym_2264.Y B' ⊞₂ y.Y X), aux_sym_7320] at aux_sym_5959
  have aux_sym_6145 := aux_sym_2264.aux_le_lem_3977 w h_step_10514 h_step_11954
  have aux_sym_8537 := h_step_10514.le_of_nnreal_lem_24 w h_step_11954
  have h_step_50573 : aux_sym_2804 (h_step_10514.Y B') ≤ 2 * aux_sym_2733 := by
    have h0 := aux_sym_6881 (h_step_10514.Y B')
    have h1 := (abs_le.1 aux_sym_8537).2
    nlinarith
  have h_step_55190 : aux_sym_2804 Y ≤ 3 * √sc.T := by
    have h1 := aux_sym_7504.aux_le_lem_3726 (aux_sym_2264.Y B) (y.Y X)
    have h2 := aux_sym_2264.aux_sym_9458 w h_step_53770
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have P1' : aux_sym_6129 Y (ζ.Y X' ⊞₂ F) = aux_sym_6129 (aux_sym_2264.Y B) F + aux_sym_6129 (y.Y X) (ζ.Y X') := by
    rw [aux_sym_7494 (ζ.Y X') F]
    exact aux_sym_918
  rw [P1'] at aux_sym_7635
  have aux_sym_1538 : aux_sym_2804 Y * dist (h_step_10514.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T / sc.T := by
    calc aux_sym_2804 Y * dist (h_step_10514.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T * (1 / sc.T) :=
          mul_le_mul h_step_55190 hc dist_nonneg (by positivity)
      _ = 3 * √sc.T / sc.T := by ring
  have aux_sym_5488 : aux_sym_2804 (h_step_10514.Y B') * dist Y (aux_sym_2264.Y B' ⊞₂ y.Y X) ≤ 2 * aux_sym_2733 * δ :=
    mul_le_mul h_step_50573 h_step_36575 dist_nonneg (by linarith)
  have h_step_1806 : aux_decl_302 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [h_step_1806]
  have a1 := abs_le.1 aux_sym_7635
  have a3 := abs_le.1 aux_sym_5959
  have aux_sym_6438 := abs_le.1 aux_sym_6145
  have h_step_39059 : 0 ≤ δ * aux_sym_2733 := mul_nonneg hδ (by linarith)
  linarith [a1.1, a1.2, a3.1, a3.2, aux_sym_6438.1, aux_sym_6438.2]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 400000 in
theorem card_sum_le_of_zmod_lem_8 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {aux_sym_2733 : ℝ} (h_step_16038 : 1 ≤ aux_sym_2733)
    (h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ)) {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {as aux_sym_7356 : σ → ℕ → ℝ → ℝ≥0} (hga : ∀ α, integralNnrealFinsetDef sc.n (as α) (as α) ≤ aux_sym_2733 ^ 2)
    (hgg : ∀ α, integralNnrealFinsetDef sc.n (aux_sym_7356 α) (aux_sym_7356 α) ≤ aux_sym_2733 ^ 2)
    (aux_sym_2264 : ∀ α, w.AuxNs3805 sc (Q α) (as α)) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (hy : ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → aux_sym_2804 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ}
    (h : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302) y (δ * √(Fintype.card σ)))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_10514 : ∀ α, w.AuxNs3805 sc (Q α) (aux_sym_7356 α)) {ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (aux_sym_7356 α)}
    (hζ : ∀ α, ZmodNnrealStruct (ζ α)) {X : aux_sym_1797 → ∀ α, ZMod (q α)} (hX : AuxNs2909 X) :
    ∑ α, integralNnrealFinsetDef sc.n (as α) (aux_sym_7356 α) - (aux_decl_302 sc 1 + 10 * δ * aux_sym_2733) * Fintype.card σ ≤
      aux_sym_6129 (y.Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) := by
  classical
  obtain ⟨h_step_962, -, h_step_14050⟩ := hT
  obtain ⟨h_step_45552, h_step_40036⟩ := aux_sym_7504.small sc.T sc.e h_step_962 h_step_14050
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_962
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  clear h_step_962
  have aux_sym_1417 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := aux_sym_7504.aux_lem_13630 h_step_49552
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have aux_sym_6804 : 0 ≤ N := Nat.cast_nonneg _
  have hsN : √N ≤ N := aux_sym_7504.aux_le_lem_1939 _
  have h_step_19959 : √N * √N = N := Real.mul_self_sqrt aux_sym_6804
  have h_step_45125 : 0 ≤ √N := Real.sqrt_nonneg N
  have h_step_53037 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  obtain ⟨B, h_step_53770, hBX⟩ := aux_sym_1256.aux_lem_9289 (∀ α, ZMod (Q α)) hX.1
  have h_step_39383 : AuxNs2909 (aux_sym_352 B X) := aux_sym_3104.2 ⟨h_step_53770, hX, hBX⟩
  set B' : aux_sym_1797 → ∀ α, ZMod (Q α) := fun o => zmodDef_292 (B o) (X o) with hB'
  have h_step_20029 : AuxNs2909 (aux_sym_352 B' X) := by
    let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zmodDef_292 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => by ext α <;> simp [zmodDef_292]
        right_inv := fun p => by ext α <;> simp [zmodDef_292] }
    exact AuxNs2909.comp h_step_39383 (aux_sym_1256.aux_lem_18682 e)
  have h_step_11954 : AuxNs2909 B' := (aux_sym_3104.1 h_step_20029).1
  have hB'X : Indep B' X := (aux_sym_3104.1 h_step_20029).2.2
  have hBc := (aux_iff_lem_1763 (E := fun α ω => B ω α)).1 h_step_53770
  have h_step_19327 := (aux_iff_lem_1763 (E := fun α ω => B' ω α)).1 h_step_11954
  have h_step_22935 : AuxNs2909 (fun ω α => (B ω α, X ω α)) :=
    AuxNs2909.comp h_step_39383 (aux_sym_1256.aux_lem_18682
      ({ toFun := fun p α => (p.1 α, p.2 α)
         invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (Q α) × ZMod (q α)))
  obtain ⟨h_step_47508, h_step_1174⟩ := (aux_iff_lem_1763 (E := fun α ω => (B ω α, X ω α))).1 h_step_22935
  have h_step_18364 : ∀ α, AuxNs2909 fun o => X o α := fun α => (aux_sym_3104.1 (h_step_47508 α)).2.1
  have h_step_36575 : dist ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B ⊞₂ y.Y X)
      ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ y.Y X) ≤ δ * √N := h.2 B X h_step_39383
  have hδ : 0 ≤ δ * √N := le_trans dist_nonneg h_step_36575
  have h_step_39059 : 0 ≤ δ * N := by
    by_cases hN' : N = 0
    · simp [hN']
    · have hpos : 0 < √N := Real.sqrt_pos.2 (lt_of_le_of_ne aux_sym_6804 (Ne.symm hN'))
      have h0 : 0 * √N ≤ δ * √N := by simpa using hδ
      exact mul_nonneg (le_of_mul_le_mul_right h0 hpos) aux_sym_6804
  set F : w.A.M.F := aux_sym_9505 w.A.toAuxStruct53 B with hF
  have h_step_45346 : AuxNs3846 F := aux_lem_13361 h_step_53770.1
  have h_step_10659 : aux_sym_34 B F := aux_sym_9660 h_step_53770.1
  have h_step_23037 : AuxNs3846 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B) :=
    aux_lem_17726 (A := w.A) ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).mean B h_step_53770)
  have h_step_49171 : AuxNs3846 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B ⊞₂ F) := by
    refine aux_lem_17726 (A := w.A) ?_
    rw [aux_sym_6440.aux_eq_lem_2289, (AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).mean B h_step_53770, h_step_45346.aux_sym_181, add_zero]
  have aux_sym_918 := (dist_eq_lem_155 hBX h_step_23037 h_step_45346 h_step_49171 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).fix B h_step_53770) h_step_10659
    (y.fix X hX) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).fix X hX)).2.1
  have aux_sym_3199 := (dist_eq_lem_155 hBX h_step_23037 h_step_45346 h_step_49171 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).fix B h_step_53770) h_step_10659
    (y.fix X hX) (aux_sym_7504.aux_sym_10174 X)).2.1
  rw [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at aux_sym_3199
  have h_step_39966 : AuxNs3846 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B') :=
    aux_lem_17726 (A := w.A) ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).mean B' h_step_11954)
  have h_step_38065 : AuxNs3846 ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') :=
    aux_lem_17726 (A := w.A) ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).mean B' h_step_11954)
  have h_step_4901 : AuxNs3846 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂
      (AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') := by
    refine aux_lem_17726 (A := w.A) ?_
    rw [aux_sym_6440.aux_eq_lem_2289, (AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).mean B' h_step_11954,
      (AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).mean B' h_step_11954, add_zero]
  have aux_sym_7320 := (dist_eq_lem_155 hB'X h_step_39966 h_step_38065 h_step_4901 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).fix B' h_step_11954)
    ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).fix B' h_step_11954) (y.fix X hX) (aux_sym_7504.aux_sym_10174 X)).2.1
  rw [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at aux_sym_7320
  have h_step_6773 : ∀ α, (aux_sym_2264 α).Y (fun o => B' o α) ∈ auxDef_11741 w.A (fun o => B' o α) :=
    fun α => ⟨(aux_sym_2264 α).fix _ (h_step_19327.1 α), (aux_sym_2264 α).mean _ (h_step_19327.1 α)⟩
  have h_step_22950 : ∀ α, (h_step_10514 α).Y (fun o => B' o α) ∈ auxDef_11741 w.A (fun o => B' o α) :=
    fun α => ⟨(h_step_10514 α).fix _ (h_step_19327.1 α), (h_step_10514 α).mean _ (h_step_19327.1 α)⟩
  have aux_sym_2948 : aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B') ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') =
      ∑ α, aux_sym_6129 ((aux_sym_2264 α).Y fun o => B' o α) ((h_step_10514 α).Y fun o => B' o α) :=
    aux_sym_7504.finset_sum_eq_lem_75 h_step_19327.2 h_step_6773 h_step_22950
  have aux_sym_2651 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') ^ 2 =
      ∑ α, aux_sym_2804 ((h_step_10514 α).Y fun o => B' o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7504.finset_sum_eq_lem_75 h_step_19327.2 h_step_22950 h_step_22950
  have h_step_12702 : ∀ α, (aux_sym_2264 α).Y (fun o => B o α) ∈ auxDef_11741 w.A (fun o => B o α) :=
    fun α => ⟨(aux_sym_2264 α).fix _ (hBc.1 α), (aux_sym_2264 α).mean _ (hBc.1 α)⟩
  have aux_sym_9809 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B) ^ 2 =
      ∑ α, aux_sym_2804 ((aux_sym_2264 α).Y fun o => B o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7504.finset_sum_eq_lem_75 hBc.2 h_step_12702 h_step_12702
  have hcell : ∀ α, dist ((h_step_10514 α).Y (fun o => B' o α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α))
      ((ζ α).Y (fun o => X o α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α)) ≤ 1 / sc.T := by
    intro α
    have hc := (ζ α).cell (Q α) (hQ α) ((h_step_49029 α).trans aux_sym_1417) (h_step_10514 α) (fun o => B o α) (fun o => X o α) (h_step_47508 α)
    have h_step_45126 : aux_sym_76 (fun o => B o α) (aux_sym_1850 fun o => X o α) = fun o => B' o α := by
      funext o
      simp [aux_sym_76, aux_sym_1850, hB', zmodDef_292]
    rwa [h_step_45126] at hc
  have h_step_29050 : ∀ α, auxDef_10189 (fun o => B' o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    simp [hB', zmodDef_292, hω.1, hω.2]
  have aux_sym_10569 : ∀ α, auxDef_10189 (fun o => B o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have aux_sym_6232 : ∀ α, auxDef_10189 (fun o => X o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.2
  have mu : ∀ α, (h_step_10514 α).Y (fun o => B' o α) ∈ auxDef_11741 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨aux_sym_7504.aux_lem_28815 (h_step_29050 α) ((h_step_10514 α).fix _ (h_step_19327.1 α)), (h_step_10514 α).mean _ (h_step_19327.1 α)⟩
  have aux_sym_2417 : ∀ α, aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α) ∈ auxDef_11741 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨aux_sym_7504.aux_lem_28815 (aux_sym_10569 α) (aux_sym_9660 (hBc.1 α).1), (aux_lem_13361 (hBc.1 α).1).aux_sym_181⟩
  have aux_sym_7331 : ∀ α, (ζ α).Y (fun o => X o α) ∈ auxDef_11741 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨aux_sym_7504.aux_lem_28815 (aux_sym_6232 α) ((ζ α).fix _ (h_step_18364 α)), (ζ α).mean _ (h_step_18364 α)⟩
  have h_step_9688 : F = aux_sym_4518 Finset.univ (fun α => aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α)) :=
    (finset_eq_lem_162 w.A hBc.2 (fun α => (hBc.1 α).1)).symm
  have aux_sym_6736 : (AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ F =
      aux_sym_4518 Finset.univ (fun α => (h_step_10514 α).Y (fun o => B' o α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α)) := by
    rw [h_step_9688]
    exact (aux_sym_9833.dist_finset_eq_lem_6 w.A h_step_1174 mu aux_sym_2417).2
  have aux_sym_7689 : (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X ⊞₂ F =
      aux_sym_4518 Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α)) := by
    rw [h_step_9688]
    exact (aux_sym_9833.dist_finset_eq_lem_6 w.A h_step_1174 aux_sym_7331 aux_sym_2417).2
  have h_step_28296 := (aux_sym_9833.dist_finset_eq_lem_6 w.A h_step_1174 (fun α => (aux_lem_16178 w.A _).box _ (mu α) _ (aux_sym_2417 α))
    (fun α => (aux_lem_16178 w.A _).box _ (aux_sym_7331 α) _ (aux_sym_2417 α))).1
  have h_step_12533 : dist ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ F)
      ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X ⊞₂ F) ≤ √N / sc.T := by
    rw [aux_sym_6736, aux_sym_7689]
    have hs : ∑ α, dist ((h_step_10514 α).Y (fun o => B' o α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α))
        ((ζ α).Y (fun o => X o α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α)) ^ 2 ≤ N * (1 / sc.T) ^ 2 := by
      calc _ ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
        _ = N * (1 / sc.T) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← h_step_28296] at hs
    have hc0 : 0 ≤ √N / sc.T := div_nonneg h_step_45125 aux_sym_4786.le
    have hcs : (√N / sc.T) ^ 2 = N * (1 / sc.T) ^ 2 := by
      rw [div_pow, Real.sq_sqrt aux_sym_6804]
      ring
    have aux_sym_6653 := dist_nonneg (x := aux_sym_4518 Finset.univ (fun α => (h_step_10514 α).Y (fun o => B' o α) ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α))) (y := aux_sym_4518 Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 (fun o => B o α)))
    nlinarith
  have h_step_50573 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') ≤ 2 * aux_sym_2733 * √N := by
    have hs1 : ∑ α, aux_sym_2804 ((h_step_10514 α).Y fun o => B' o α) ^ 2 ≤ N * (4 * aux_sym_2733 ^ 2) := by
      calc _ ≤ ∑ _α : σ, 4 * aux_sym_2733 ^ 2 := Finset.sum_le_sum fun α _ => by
            have h1 := (abs_le.1 ((h_step_10514 α).le_of_nnreal_lem_24 w (h_step_19327.1 α))).2
            have h2 := hgg α
            nlinarith
        _ = N * (4 * aux_sym_2733 ^ 2) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← aux_sym_2651] at hs1
    have h0 := aux_sym_6881 ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B')
    have hc0 : 0 ≤ 2 * aux_sym_2733 * √N := mul_nonneg (by linarith) h_step_45125
    nlinarith
  have h_step_29875 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B) ≤ 2 * √N * √sc.T := by
    have hs1 : ∑ α, aux_sym_2804 ((aux_sym_2264 α).Y fun o => B o α) ^ 2 ≤ N * (4 * sc.T) := by
      calc _ ≤ ∑ _α : σ, 4 * sc.T := Finset.sum_le_sum fun α _ => by
            have h1 := (aux_sym_2264 α).aux_sym_9458 w (hBc.1 α)
            have h2 := aux_sym_6881 ((aux_sym_2264 α).Y fun o => B o α)
            have h3 := Real.sq_sqrt aux_sym_4786.le
            nlinarith
        _ = N * (4 * sc.T) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← aux_sym_9809] at hs1
    have h0 := aux_sym_6881 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B)
    have hc0 : 0 ≤ 2 * √N * √sc.T := by positivity
    have hsq : (2 * √N * √sc.T) ^ 2 = N * (4 * sc.T) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt aux_sym_6804, Real.sq_sqrt aux_sym_4786.le]
      ring
    have h4 := Real.sqrt_le_sqrt hs1
    rwa [Real.sqrt_sq h0, ← hsq, Real.sqrt_sq hc0] at h4
  set Y := (AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B ⊞₂ y.Y X with hY
  have h_step_55190 : aux_sym_2804 Y ≤ 2 * √N * √sc.T + √sc.T := by
    have h1 := aux_sym_7504.aux_le_lem_3726 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B) (y.Y X)
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have aux_sym_1538 : aux_sym_2804 Y * dist ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ F)
      ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X ⊞₂ F) ≤ 3 * N * √sc.T / sc.T := by
    calc _ ≤ (2 * √N * √sc.T + √sc.T) * (√N / sc.T) := mul_le_mul h_step_55190 h_step_12533 dist_nonneg (by positivity)
      _ = (2 * (√N * √N) + √N) * √sc.T / sc.T := by ring
      _ ≤ 3 * N * √sc.T / sc.T := by
        rw [h_step_19959]
        gcongr
        linarith
  have aux_sym_5488 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') *
      dist Y ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ y.Y X) ≤ 2 * aux_sym_2733 * δ * N := by
    calc _ ≤ 2 * aux_sym_2733 * √N * (δ * √N) := mul_le_mul h_step_50573 h_step_36575 dist_nonneg (mul_nonneg (by linarith) h_step_45125)
      _ = 2 * aux_sym_2733 * δ * (√N * √N) := by ring
      _ = 2 * aux_sym_2733 * δ * N := by rw [h_step_19959]
  have hsum : ∑ α, integralNnrealFinsetDef sc.n (as α) (aux_sym_7356 α) - N * (100 * sc.e * sc.T) ≤
      ∑ α, aux_sym_6129 ((aux_sym_2264 α).Y fun o => B' o α) ((h_step_10514 α).Y fun o => B' o α) := by
    have h1 : ∑ α, (integralNnrealFinsetDef sc.n (as α) (aux_sym_7356 α) - 100 * sc.e * sc.T) ≤
        ∑ α, aux_sym_6129 ((aux_sym_2264 α).Y fun o => B' o α) ((h_step_10514 α).Y fun o => B' o α) :=
      Finset.sum_le_sum fun α _ => by
        have := (abs_le.1 ((aux_sym_2264 α).aux_le_lem_3977 w (h_step_10514 α) (h_step_19327.1 α))).1
        linarith
    rw [Finset.sum_sub_distrib] at h1
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] using h1
  have P1' : aux_sym_6129 Y ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X ⊞₂ F) =
      aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B) F + aux_sym_6129 (y.Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) := by
    rw [aux_sym_7494 _ F]
    exact aux_sym_918
  have aux_sym_7635 := aux_le_lem_3977 Y ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ F)
    ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X ⊞₂ F)
  rw [P1'] at aux_sym_7635
  have aux_sym_4725 := aux_lem_27896 Y ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') F
  have aux_sym_5959 := aux_le_lem_3977 ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') Y
    ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ y.Y X)
  rw [aux_sym_876 _ Y, aux_sym_876 _ ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ y.Y X), aux_sym_7320, aux_sym_2948] at aux_sym_5959
  have h_step_1806 : aux_decl_302 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [h_step_1806]
  have a1 := abs_le.1 aux_sym_7635
  have a3 := abs_le.1 aux_sym_5959
  have aux_sym_5336 : 0 ≤ δ * N * aux_sym_2733 := mul_nonneg h_step_39059 (by linarith)
  have aux_sym_5555 := mul_le_mul_of_nonneg_right h_step_40036 aux_sym_6804
  have t2 : aux_sym_6129 Y ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') + aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (aux_sym_2264 α).toAuxStruct96.toAuxStruct302).Y B) F ≤
      aux_sym_6129 Y ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B' ⊞₂ F) := by
    rw [← aux_sym_3199]
    exact aux_sym_4725
  have t1 := a1.2
  have aux_sym_9222 := a3.1
  have aux_sym_8421 : ∑ α, integralNnrealFinsetDef sc.n (as α) (aux_sym_7356 α) - N * (100 * sc.e * sc.T) - 2 * aux_sym_2733 * δ * N ≤
      aux_sym_6129 Y ((AuxStruct302.aux_decl_151 fun α => (h_step_10514 α).toAuxStruct96.toAuxStruct302).Y B') := by linarith
  have aux_sym_9739 : ∑ α, integralNnrealFinsetDef sc.n (as α) (aux_sym_7356 α) - N * (100 * sc.e * sc.T) - 2 * aux_sym_2733 * δ * N - 3 * N * √sc.T / sc.T ≤
      aux_sym_6129 (y.Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) := by linarith
  linear_combination aux_sym_9739 + aux_sym_5555 + 8 * aux_sym_5336

end aux_sym_10207.aux_sym_7357

