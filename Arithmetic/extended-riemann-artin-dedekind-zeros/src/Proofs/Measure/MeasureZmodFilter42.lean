module

public import Proofs.ZMod.ZmodNnreal7
public import Proofs.Metric.DistLogNnreal8
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Metric.ZmodDistLogEq2
public import Proofs.Prime.PrimeLogNnrealEq
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Metric.DistNnrealFinset18
public import Proofs.Measure.MeasureZmodDistLe32
public import Proofs.Metric.ZmodDistLog2
public import Proofs.General.LogSqrtLe21
public import Proofs.Measure.MeasureMatrixZmodLe8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Pair

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem of_zmod_lem_194 (v : AuxNs269) (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α))
    (h_step_27813 : AuxNs2909 (aux_sym_352 X A)) (α : Φ × Fin (r + 1)) :
    AuxNs2909 (fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α) := by
  obtain ⟨-, hA, h_step_18705⟩ := aux_sym_3104.1 h_step_27813
  have h_step_13381 : AuxNs2909 fun o => A o α := ((aux_iff_lem_1763 (E := fun α o => A o α)).1 hA).1 α
  have hi : Indep (fun o => A o α) X :=
    AuxNs325.aux_lem_28188 (Y := fun o => A o α) h_step_18705.symm (fun ω ω' h => congrFun h α)
  exact (Indep.aux_sym_4519 h_step_13381 hi fun x => Equiv.addRight (((aux_decl_980 v (lift x) α : ℤ)) : ZMod (Q α))).1

private theorem aux_le_lem_4123 {T : ℝ} (hT : 100 ≤ T) : aux_sym_406 (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  unfold aux_sym_406
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have aux_sym_7858 : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have aux_sym_755 : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [aux_sym_7858, aux_sym_755]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

private theorem aux_le_lem_9131 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {N : ℝ} (hN : N ≤ sc.T ^ (1 / 1000 : ℝ)) :
    N * sc.e ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have he := aux_sym_9897.2.2
  have he0 := sc.aux_sym_1729
  rcases le_or_gt N 0 with aux_sym_6804 | aux_sym_6804
  · have : N * sc.e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg aux_sym_6804 he0.le
    exact this.trans (Real.rpow_nonneg aux_sym_4786.le _)
  calc N * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) := mul_le_mul hN he he0.le (by positivity)
    _ = sc.T ^ ((1 / 1000 : ℝ) + (-20)) := (Real.rpow_add aux_sym_4786 _ _).symm
    _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem dist_finset_le_of_zmod_lem_5 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (g α)) (aux_sym_5417 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (h_step_27813 : AuxNs2909 (aux_sym_352 X A)) :
    sc.ω.AuxNs6603 (sc.T ^ (-(1 / 2 : ℝ))) fun P =>
      dist (w.A.auxDef_6224 P (zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A)))
        (aux_sym_4518 Finset.univ (fun α => wt ρ₀ α •
            w.A.auxDef_6224 P ((J α).Y fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α)) ⊞₂
          aux_sym_4646 (w.A.res P) (fun α o => A o α) (wt ρ₀)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have he0 := sc.aux_sym_1729
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_3958 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨-, hA, -⟩ := aux_sym_3104.1 h_step_27813
  obtain ⟨h_step_13381, hAI⟩ := (aux_iff_lem_1763 (E := fun α o => A o α)).1 hA
  have hB := of_zmod_lem_194 v X A h_step_27813
  have hwt : ∀ α : Φ × Fin (r + 1), (wt ρ₀ α : ℝ) ≤ sc.T := by
    intro α
    have h1 : ((r - (α.2 : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r _
    simp only [wt, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have h_step_53901 : (10 : ℝ) ^ 10 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) aux_sym_9897.1
  have h_step_14050 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := aux_sym_9897.2.2
    have h_step_41701 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 20
    rw [Real.rpow_neg aux_sym_4786.le, h_step_41701] at h
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_step_39840 : sc.T * sc.e ≤ 1 := by
    have h := aux_le_lem_9450 aux_sym_9572 he0 h_step_14050
    calc sc.T * sc.e ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_left h aux_sym_4786.le
      _ = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  obtain ⟨h_step_43054, h_step_52494, h_step_47537, h_step_54683, he1⟩ := aux_le_lem_6077 aux_sym_9572 h_step_41943 he0 h_step_14050
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans h_step_41943
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.fld_1990
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) + 1 with h_step_50861
  have hN1 : (1 : ℝ) ≤ N := by simp [h_step_50861]; positivity
  have hN2 : (N : ℝ) ≤ 2 * sc.T := by
    have : (N : ℝ) = Fintype.card (Φ × Fin (r + 1)) + 1 := by simp [h_step_50861]
    linarith
  set B := fun α : Φ × Fin (r + 1) => fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α with h_step_18648
  have hentry : zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A) =
      (aux_sym_4518 Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂ aux_sym_4646 w.A.toAuxStruct53 (fun α o => A o α) (wt ρ₀) := by
    rw [← finset_of_zmod_nnreal_lem_10 w.A.toAuxStruct53 ⟨2, by norm_num, by norm_num⟩ ρ₀ A hA]
    rfl
  have h_step_32842 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.aux_sym_49 (wt ρ₀ α • (J α).Y (B α)) (sc.T * sc.G) (sc.T * sc.G) (sc.T * sc.e) := by
    intro α _
    refine AuxNs1686.aux_sym_49.mono (w := w) (AuxNs1686.aux_sym_49.smul w ((J α).approx _ (hB α)) (wt ρ₀ α)) ?_ ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) he0.le
  have h_step_37522 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), (wt ρ₀ α • (J α).Y (B α)).aux_sym_181 = 0 := by
    intro α _
    rw [aux_sym_6440.aux_sym_1080, (J α).mean _ (hB α), mul_zero]
  obtain ⟨h_step_6214, h_step_45809⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) (by simp [h_step_50861]) (by simp [h_step_50861])
    (fun α => wt ρ₀ α • (J α).Y (B α)) (fun _ => 1) sc.ω (e₁ := sc.e) h_step_37522 h_step_32842 (fun _ _ => le_rfl)
    (by nlinarith) (mul_nonneg aux_sym_4786.le (by linarith)) (mul_pos aux_sym_4786 he0) h_step_39840 he0 rfl
    (log_le_lem_743 aux_sym_9572 h_step_39840 h_step_43054 h_step_52494 h_step_47537 he0 (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) (h_step_53901.trans h_step_43054)) hN1
      (by linarith) aux_sym_4939 hΛ)
  have h_step_8108 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.aux_sym_49 (wt ρ₀ α • aux_sym_9505 w.A.toAuxStruct53 (fun o => A o α)) (10 * sc.T ^ 6) (4000 * sc.T ^ 2)
        (sc.T * (sc.T ^ 3)⁻¹) := by
    intro α _
    have hH : H (fun o => A o α) ≤ sc.T ^ 2 := by
      refine (aux_sym_9833.log_card_le_lem_38 (h_step_13381 α).1).trans ?_
      rw [ZMod.card]
      nlinarith [aux_sym_5417 α]
    have aux_sym_9278 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
    refine AuxNs1686.aux_sym_49.mono (w := w) (AuxNs1686.aux_sym_49.smul w (aux_lem_15272 w (h_step_13381 α).1 aux_sym_9572 (by positivity) aux_sym_9278 hH)
      (wt ρ₀ α)) ?_ ?_ ?_
    · rw [div_inv_eq_mul]
      calc (wt ρ₀ α : ℝ) * (10 * sc.T ^ 2 * sc.T ^ 3) ≤ sc.T * (10 * sc.T ^ 2 * sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ = 10 * sc.T ^ 6 := by ring
    · calc (wt ρ₀ α : ℝ) * (2000 * (sc.T + 1)) ≤ sc.T * (2000 * (sc.T + 1)) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ ≤ 4000 * sc.T ^ 2 := by nlinarith
    · exact mul_le_mul_of_nonneg_right (hwt α) (by positivity)
  have h_step_55019 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      (wt ρ₀ α • aux_sym_9505 w.A.toAuxStruct53 (fun o => A o α)).aux_sym_181 = 0 := by
    intro α _
    have h0 : (aux_sym_9505 w.A.toAuxStruct53 fun o => A o α).aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_13381 α).1)).1
    rw [aux_sym_6440.aux_sym_1080, h0, mul_zero]
  obtain ⟨hPa, -⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) (by simp [h_step_50861]) (by simp [h_step_50861])
    (fun α => wt ρ₀ α • aux_sym_9505 w.A.toAuxStruct53 (fun o => A o α)) (fun _ => 1) sc.ω (e₁ := 1) h_step_55019 h_step_8108
    (fun _ _ => le_rfl) (by nlinarith [pow_le_pow_left₀ (by norm_num) aux_sym_9572 6]) (by positivity) (by positivity)
    (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ aux_sym_9572 (n := 2)]) one_pos rfl
    (log_le_lem_714 h_step_53901 hN1 hN2 h_step_54683 hΛ)
  simp only [one_smul] at h_step_6214 h_step_45809 hPa
  have h_step_31418 : w.aux_sym_49 (aux_sym_4646 w.A.toAuxStruct53 (fun α o => A o α) (wt ρ₀)) _ _ _ := hPa
  set S₁ : ℝ := N * (sc.T * sc.G + 2) with hS₁
  set S₂ : ℝ := N * (10 * sc.T ^ 6 + 2) with hS₂
  set aux_sym_5898 : ℝ := 2 * S₁ + 2 * S₂ + 2 with h_step_43592
  set L : ℝ := sc.G / sc.e with hL
  have h_step_45509 : 0 ≤ S₁ := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have h_step_26543 : 0 ≤ S₂ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK : 0 < (L ^ 10)⁻¹ := inv_pos.2 (pow_pos (div_pos (by linarith) he0) 10)
  have h3 := w.dist_le_lem_364 h_step_6214 h_step_31418 he0 (S := aux_sym_5898) (by linarith) (by linarith) hK sc.ω
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_45809 h3
  refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 ?_ ?_
  · exact aux_le_lem_8075 h_step_53901 h_step_39840 h_step_14050 h_step_43054 h_step_54683 h_step_52494 h_step_47537 he0 hN1 hN2 aux_sym_4939 hΛ
  · intro P _ ⟨hPJ, h_step_9506⟩
    have aux_sym_4595 : (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P (wt ρ₀ α • (J α).Y (B α))) =
        aux_sym_4518 Finset.univ fun α => wt ρ₀ α • w.A.auxDef_6224 P ((J α).Y (B α)) := by
      congr 1
      funext α
      exact aux_sym_279.eq_of_nnreal_lem_449 P _ _
    rw [aux_sym_4595] at hPJ
    have h_step_54988 : w.A.auxDef_6224 P (aux_sym_4646 w.A.toAuxStruct53 (fun α o => A o α) (wt ρ₀)) =
        aux_sym_4646 (w.A.res P) (fun α o => A o α) (wt ρ₀) := eq_of_nnreal_lem_370 w P hAI (fun α => (h_step_13381 α).1) (wt ρ₀)
    rw [h_step_54988] at h_step_9506
    rw [hentry]
    refine (dist_triangle _ (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂
      aux_sym_4646 (w.A.res P) (fun α o => A o α) (wt ρ₀)) _).trans ?_
    refine (add_le_add h_step_9506 ((dist_lem_19 _ _ _ _).trans (add_le_add hPJ (le_of_eq (dist_self _))))).trans ?_
    exact aux_sym_6813 h_step_53901 h_step_39840 h_step_14050 he0 h_step_43054 h_step_54683 h_step_52494 h_step_47537 hN1 hN2 aux_sym_4939

theorem zmod_dist_le_of_nnreal_lem_4 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (g α)) (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (h_step_27813 : AuxNs2909 (aux_sym_352 X A)) :
    sc.ω.AuxNs6603 (sc.T ^ (-(1 / 2 : ℝ))) fun P => ∀ α, ∀ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E' →
      aux_sym_297 (fun o => E' o ≠ aux_sym_4713 _ (aux_sym_1850 fun o' => zmodDef_66 (A o') (aux_decl_980 v (lift (X o'))) α) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
      dist (w.A.auxDef_6224 P ((J α).Y fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α)) (w.aux_decl_194 P sc.n (g α) E') ≤
        3 / sc.T := by
  classical
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_10087 : 0 < sc.T⁻¹ := by positivity
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.aux_sym_1729.le aux_sym_4786.le
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ aux_sym_4786]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
      have := sc.aux_sym_2272
      rw [one_div] at this
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.fld_2523]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one h_step_10087.le (by rw [inv_le_one₀ aux_sym_4786]; linarith) (by norm_num)
    have : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_step_43370 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.aux_sym_7862 P hP).2 _
  have hq : ∀ (q : ℕ) [NeZero q], 10 * sc.Y ^ sc.n ≤ sc.τ * q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ sc.τ := by
    intro q _ hq P hP
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ aux_sym_2439]
    have := h_step_43370 P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.aux_sym_7862 P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.log_fld_46
  have hN : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.ω.AuxNs6603 sc.e fun P =>
      ∀ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        AuxNs2068 (3 * (sc.T ^ 4)⁻¹) E' (aux_sym_1850 fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α) →
        dist (w.A.auxDef_6224 P ((J α).Y fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α)) (w.aux_decl_194 P sc.n (g α) E') ≤
          sc.e + 4 * aux_sym_406 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T := by
    intro α _
    obtain ⟨J', hJ'⟩ := AuxNs1686.AuxStruct96.aux_sym_1710 w (J α).toAuxStruct96 (J α).aux_sym_3831 (J α).le_one hτ' hτ2
      (hq (Q α) (J α).hat) hh
    have h := J'.names _ (of_zmod_lem_194 v X A h_step_27813 α)
    rw [hJ'] at h
    exact h
  have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ (fun _ => sc.e) _ hN
  refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact aux_le_lem_9131 aux_sym_9897 hnm
  · intro P _ hP α E' h_step_42058 hpr
    have h := hP α (Finset.mem_univ _) E' ⟨h_step_42058, hpr⟩
    have hk := aux_le_lem_4123 hT
    have he1 : sc.e ≤ sc.T⁻¹ := by have := sc.aux_sym_2272; rwa [one_div] at this
    rw [div_eq_mul_inv]
    linarith


end aux_sym_10207.Pair
