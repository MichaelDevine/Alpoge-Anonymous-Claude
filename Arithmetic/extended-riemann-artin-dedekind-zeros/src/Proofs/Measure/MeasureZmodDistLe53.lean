module
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasurableMeasureIntegrable95

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430.MeasureZmodNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem zmod_dist_le_of_exp_lem_2 {w : aux_sym_9833.AuxNs1686} {S : AuxStruct286} {Q Q₂ q : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 S Q a) (J₂ : w.AuxNs3805 S Q₂ a) {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q}
    {D : aux_sym_1797 → ZMod Q₂} (hBX : AuxNs2909 (aux_sym_352 B X)) (hD : AuxNs2909 D) (h_step_44711 : Indep D (aux_sym_352 B X))
    (hQ₂ : 4 * (Q : ℝ) ≤ S.τ * Q₂) (hcard : (Q₂ : ℝ) ≤ Real.exp S.T) (h_step_3981 : 4 * (q : ℝ) ≤ Q) {o : ℝ}
    (hip : aux_sym_6129 (J.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B) ≤ o) :
    AuxNs2909 (aux_sym_352 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) X) ∧
      dist (aux_decl_921 X (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B))
        (aux_decl_921 X (J₂.Y (aux_sym_76 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) (aux_sym_1850 X)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)))) ≤
        (70 * S.e + 20 * aux_sym_2300 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) +
          Real.sqrt (2 * o + 2 * (70 * S.e + 20 * aux_sym_2300 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) *
            Real.sqrt (Real.log Q)) := by
  classical
  set V : aux_sym_1797 → ZMod Q := aux_sym_76 B (aux_sym_1850 X) with h_step_49860
  set B₂ : aux_sym_1797 → ZMod Q₂ := fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂) with h_step_40537
  set W : aux_sym_1797 → ZMod Q₂ := aux_sym_76 D (aux_sym_1850 V) with h_step_33335
  set W' : aux_sym_1797 → ZMod Q₂ := aux_sym_76 B₂ (aux_sym_1850 X) with h_step_44747
  have hB : AuxNs2909 B := ((aux_sym_3104).1 hBX).1
  have hX : AuxNs2909 X := ((aux_sym_3104).1 hBX).2.1
  have h_step_31241 : Indep B X := ((aux_sym_3104).1 hBX).2.2
  have hV : AuxNs2909 V := AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 hBX (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q)))
  have h_step_41594 : auxDef_10189 V (aux_sym_352 B X) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    simp only [h_step_49860, aux_sym_76, aux_sym_1850, h.1, h.2]
  have h_step_8360 : Indep D V := h_step_44711.mono (fun _ _ h => h) h_step_41594
  have h_step_5771 : Indep D (aux_sym_1850 V) := h_step_44711.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [aux_sym_1850, h_step_41594 ω ω' h])
  have hW : AuxNs2909 W := AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 ((aux_sym_3104).2 ⟨hD, hV, h_step_8360⟩)
    (fun v : ZMod Q => (((v.val : ℤ)) : ZMod Q₂)))
  have h_step_28652 : AuxNs2909 (aux_sym_352 D (aux_sym_352 B X)) := (aux_sym_3104).2 ⟨hD, hBX, h_step_44711⟩
  have h_step_15073 : AuxNs2909 (aux_sym_352 B₂ (aux_sym_352 B X)) :=
    AuxNs2909.aux_lem_5600 h_step_28652 (fun aux_sym_3409 : ZMod Q × ZMod q => (((aux_sym_3409.1.val : ℕ)) : ZMod Q₂))
  have hB₂ : AuxNs2909 B₂ := ((aux_sym_3104).1 h_step_15073).1
  have h_step_38130 : AuxNs2909 (aux_sym_352 B₂ X) := (aux_sym_3104).2 ⟨hB₂, hX,
    ((aux_sym_3104).1 h_step_15073).2.2.mono (fun _ _ h => h) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; exact h.2)⟩
  have hW' : AuxNs2909 W' := AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 h_step_38130 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₂)))
  have hτ := S.aux_sym_3445
  have he := S.aux_sym_1729
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_9729 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have h_step_27044 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hunit : dist (J₂.Y W ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J.Y V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) ≤ 50 * S.e := by
    refine aux_sym_10207.AuxNs204.dist_le_of_zmod_coprime_lem w J₂ J (aux_sym_9563 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hD.1 (by simpa [ZMod.card] using hcard) hV h_step_8360.symm (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hW ?_
    have h_step_3873 := aux_le_lem_4354 (X := D) (V := aux_sym_1850 V) hD h_step_5771 (m := Q) (fun ω => by
      have h1 : ((V ω).val : ℝ) < Q := by exact_mod_cast ZMod.val_lt (V ω)
      simp only [aux_sym_1850]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q : ℝ) / Q₂ ≤ S.τ / 4 := by
      rw [div_le_div_iff₀ h_step_9729 (by norm_num)]
      linarith
    refine le_trans (le_of_eq ?_) (h_step_3873.trans hle)
    simp [aux_sym_1850, W]
  have h_step_26612 : dist (J₂.Y W) (J₂.Y W') ≤ 20 * S.e + 20 * aux_sym_2300 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    refine AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w J₂ J₂ hW hW' ?_ ?_
    · rw [div_le_iff₀ h_step_18664]; linarith
    · have h_step_10050 : Indep B (aux_sym_1850 X) := h_step_31241.mono (fun _ _ h => h) (fun ω ω' h => by simp only [aux_sym_1850, h])
      have h_step_3873 := aux_le_lem_4354 (X := B) (V := aux_sym_1850 X) hB h_step_10050 (m := q) (fun ω => by
        have h1 : ((X ω).val : ℝ) < q := by exact_mod_cast ZMod.val_lt (X ω)
        simp only [aux_sym_1850]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
      refine le_trans ?_ h_step_3873
      unfold aux_sym_297
      refine measureReal_mono (fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro aux_sym_8036
      apply hω
      have hne' : (((aux_sym_76 B (aux_sym_1850 X) ω).val : ℤ)) = ((B ω).val : ℤ) + ((X ω).val : ℤ) := aux_sym_8036
      have h_step_698 : W ω = W' ω := by
        show D ω + ((((aux_sym_76 B (aux_sym_1850 X)) ω).val : ℤ) : ZMod Q₂) =
          (D ω + (((B ω).val : ℕ) : ZMod Q₂)) + (((X ω).val : ℤ) : ZMod Q₂)
        rw [hne']
        push_cast
        ring
      show (((W ω).val : ℤ)) = ((W' ω).val : ℤ)
      rw [h_step_698]
  have aux_sym_903 : dist (J₂.Y W ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y W' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) ≤
      20 * S.e + 20 * aux_sym_2300 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T :=
    by
      refine (dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h_step_26612
  have hd : dist (J.Y V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y W' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) ≤
      70 * S.e + 20 * aux_sym_2300 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    have := dist_triangle (J.Y V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y W ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D)
      (J₂.Y W' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D)
    rw [dist_comm] at hunit
    linarith
  have hXD : AuxNs2909 (aux_sym_352 X D) := (aux_sym_3104).2 ⟨hX, hD,
    (h_step_44711.mono (fun _ _ h => h) (fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.2)).symm⟩
  have h_step_13084 : Indep B (aux_sym_352 D X) := (Indep.aux_lem_58 h_step_44711 h_step_31241).2
  have h_step_43048 : Indep B (aux_sym_352 X D) := h_step_13084.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hU : AuxNs2909 fun ω => (B ω, X ω, D ω) := (aux_sym_3104).2 ⟨hB, hXD, h_step_43048⟩
  have aux_sym_8343 : aux_sym_34 (aux_sym_352 B X) (J.Y V) := aux_sym_34.mono (J.fix V hV) h_step_41594
  have h_step_13395 : aux_sym_34 (aux_sym_352 B₂ X) (J₂.Y W') := aux_sym_34.mono (J₂.fix W' hW') (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [W', aux_sym_76, aux_sym_1850, h.1, h.2])
  have h_step_13266 := aux_sym_10207.AuxNs204.dist_sqrt_le_lem w.A hU (fun b : ZMod Q => (((b.val : ℕ)) : ZMod Q₂))
    (J.mean V hV) aux_sym_8343 (J₂.mean W' hW') h_step_13395 hd hip
  have h_step_14151 : H B = Real.log Q := by rw [AuxNs2909.H hB, ZMod.card]
  rw [h_step_14151] at h_step_13266
  exact ⟨h_step_38130, h_step_13266.2.1⟩

end aux_sym_10207.AuxNs4430.MeasureZmodNs124
