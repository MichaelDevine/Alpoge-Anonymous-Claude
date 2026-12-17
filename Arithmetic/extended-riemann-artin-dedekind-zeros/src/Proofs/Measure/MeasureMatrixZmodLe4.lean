module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureZmodPrime101
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureZmodPrime107
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Metric.DistNnrealFinsetEq10
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs4960

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem le_of_zmod_nnreal_lem_18 {u : (aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) → W.M.F}
    (hN : ∀ E, AuxNs2909 E → AuxNs3846 (u E)) (hfix : ∀ E, AuxNs2909 E → aux_sym_34 E (u E)) {η : ℕ → ℝ → ℝ≥0}
    (hη : AuxNs5949 n η) {ρ : ℝ≥0} (h_step_2032 : ∀ m μ, η m μ ≤ ρ)
    (hshift : ∀ E D' : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 (aux_sym_352 E D') →
      u E ⊞₂ aux_decl_413 S n (fun _ => η) D' = u (fun o => E o - D' o) ⊞₂ aux_decl_413 S n (fun _ => η) D')
    {E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hE : AuxNs2909 E) {Γ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V)
    {Y : W.M.F} (hY : aux_sym_34 V Y) :
    aux_sym_6129 (u E) Y ≤ aux_sym_6129 (aux_decl_413 S n (fun _ => η) E) Y := by
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_step_41553 : DependsOn (aux_sym_352 E V) ((I₁ ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273 hI₁ hI₂
  obtain ⟨C, J, h_step_11957, hC, h_step_23322⟩ := aux_lem_31689 (Fin (r + 1) → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_47312 : DependsOn C (J : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_23322
  have h_step_28219 : Indep C (aux_sym_352 E V) := of_finset_lem_76 h_step_47312 h_step_41553 h_step_11957.symm
  have hCE : Indep C E :=
    h_step_28219.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_10186 E V)
  have h_step_35719 : Indep C V :=
    h_step_28219.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_2975 E V)
  have h_step_18098 : AuxNs2909 (aux_sym_352 C E) := aux_sym_3104.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, h_step_53407⟩ : ∃ A : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have h_step_6701 : AuxNs2909 (aux_sym_352 A E) := by
    have h := AuxNs2909.aux_sym_4519 h_step_18098 (fun e => Equiv.subLeft e)
    rw [h_step_53407]
    simpa only [Equiv.subLeft_apply] using h
  have h_step_7257 : AuxNs2909 (aux_sym_352 E A) := h_step_6701.swap
  have hAC : AuxNs2909 (aux_sym_352 A C) := by
    have h := AuxNs2909.aux_lem_5600 h_step_18098.swap (fun c => -c)
    rw [h_step_53407]
    simpa only [sub_eq_add_neg] using h
  have hA : AuxNs2909 A := hAC.aux_decl_90
  have h_step_3160 : Indep A C := hAC.aux_lem_150
  have h_step_26488 : Indep E C := hCE.symm
  have h_step_20197 : (fun ω => E ω - A ω) = C := by
    funext ω
    rw [h_step_53407]
    exact sub_sub_cancel (E ω) (C ω)
  have h_step_21388 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [h_step_53407]
    exact sub_add_cancel (E ω) (C ω)
  have h_step_30811 := aux_lem_11819 S (fun _ : Fin (r + 1) => hη)
  have h_step_33243 : AuxNs3846 (aux_decl_413 S n (fun _ => η) A) := h_step_30811.aux_sym_3123 A hA
  have h_step_3727 : aux_sym_34 A (aux_decl_413 S n (fun _ => η) A) := h_step_30811.eqv.aux_sym_35 hA
  have h_step_120 : AuxNs3846 (aux_decl_413 S n (fun _ => η) E) := h_step_30811.aux_sym_3123 E hE
  have h_step_45468 : aux_sym_34 E (aux_decl_413 S n (fun _ => η) E) := h_step_30811.eqv.aux_sym_35 hE
  have h_step_23429 : AuxNs3846 (u C) := hN C hC
  have hfC : aux_sym_34 C (u C) := hfix C hC
  have h_step_45528 : aux_sym_34 C (ρ • aux_sym_9505 W C) := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hC.1) ρ
  have h_step_13381 : ∀ α, AuxNs2909 fun ω => A ω α :=
    fun α => ((aux_iff_lem_1763 (E := fun α ω => A ω α)).1 hA).1 α
  have hpos : 0 ≤ aux_sym_6129 (aux_decl_413 S n (fun _ => η) A) Y := by
    rw [aux_sym_10020.aux_sym_876]
    refine le_trans ?_ (sum_lem_175 _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [aux_sym_10020.aux_sym_876]
    exact aux_lem_3482 S hη (h_step_13381 α) (hY.aux_lem_32935 ⟨I₂, hI₂⟩)
  have h1 : aux_sym_6129 (u E) Y ≤ aux_sym_6129 (u E ⊞₂ aux_decl_413 S n (fun _ => η) A) Y := by
    have hb := aux_sym_10020.aux_lem_27896 Y (u E) (aux_decl_413 S n (fun _ => η) A)
    rw [aux_sym_10020.aux_sym_876 Y (u E), aux_sym_10020.aux_sym_876 Y (aux_decl_413 S n (fun _ => η) A), aux_sym_10020.aux_sym_876 Y] at hb
    linarith
  have h2 : u E ⊞₂ aux_decl_413 S n (fun _ => η) A = u C ⊞₂ aux_decl_413 S n (fun _ => η) A := by
    have hd := hshift E A h_step_7257
    rw [h_step_20197] at hd
    exact hd
  have h3 : aux_sym_6129 (u C ⊞₂ aux_decl_413 S n (fun _ => η) A) Y ≤
      aux_sym_6129 ((u C ⊞₂ aux_decl_413 S n (fun _ => η) A) ⊞₂ ρ • aux_sym_9505 W C) Y := by
    have hb := aux_sym_10020.aux_lem_27896 Y (u C ⊞₂ aux_decl_413 S n (fun _ => η) A) (ρ • aux_sym_9505 W C)
    have h0 : aux_sym_6129 (ρ • aux_sym_9505 W C) Y = 0 := aux_eq_zero_lem_338 h_step_35719 (AuxNs3846.smul (aux_lem_13361 hC.1) ρ) h_step_45528 hY
    rw [aux_sym_10020.aux_sym_876 Y (u C ⊞₂ aux_decl_413 S n (fun _ => η) A), aux_sym_10020.aux_sym_876 Y (ρ • aux_sym_9505 W C),
      aux_sym_10020.aux_sym_876 Y] at hb
    linarith
  have e1 : (u C ⊞₂ aux_decl_413 S n (fun _ => η) A) ⊞₂ ρ • aux_sym_9505 W C =
      u C ⊞₂ (aux_decl_413 S n (fun _ => η) A ⊞₂ ρ • aux_sym_9505 W C) := by
    rw [aux_sym_10020.aux_sym_7494 (u C) (aux_decl_413 S n (fun _ => η) A), ← (dist_eq_lem_62 h_step_3160 h_step_33243 h_step_3727 hfC h_step_45528).2]
    exact AuxNs1721.aux_eq_lem_14527 h_step_3160 h_step_33243 h_step_3727 hfC h_step_45528
  have e2 : aux_decl_413 S n (fun _ => η) A ⊞₂ ρ • aux_sym_9505 W C = aux_decl_413 S n (fun _ => η) E ⊞₂ ρ • aux_sym_9505 W C := by
    have h := of_nnreal_lem_357 S (fun _ : Fin (r + 1) => hη) (fun _ μ _ => h_step_2032 0 μ) A C hAC
    rw [h_step_21388] at h
    exact h.symm
  have aux_sym_7858 : u C ⊞₂ (aux_decl_413 S n (fun _ => η) E ⊞₂ ρ • aux_sym_9505 W C) =
      aux_decl_413 S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • aux_sym_9505 W C) :=
    (AuxNs1721.aux_eq_lem_14527 h_step_26488 h_step_120 h_step_45468 hfC h_step_45528).symm
  have h_step_33908 : aux_sym_9505 W C = aux_sym_9505 W (aux_sym_9859 J) :=
    (aux_sym_788.Is.top h_step_23322).symm.trans
      (aux_sym_788.Is.top ((aux_sym_1069.iff_of_finset_lem_31).2 (eq_of_finset_lem_348 J)))
  have hX : AuxNs3846 (u C ⊞₂ ρ • aux_sym_9505 W C) := by
    have hk := AuxNs6681.aux_sym_10934 (W := W) (hfC.aux_sym_7447 h_step_47312)
    have h_step_10977 : auxDef_10762 (aux_sym_9505 W (aux_sym_9859 J)) :=
      ⟨J, (aux_sym_9660 (aux_sym_1069.of_finset_lem_390 J)).aux_sym_7447 (aux_sym_1069.of_finset_lem_354 J)⟩
    have h := (of_nnreal_lem_262 (of_finset_lem_244 J) ⟨aux_lem_13361 (aux_sym_1069.of_finset_lem_390 J), h_step_10977⟩
      ⟨DistNnrealNs3.of_finset_lem_215 J, ⟨J, DistNnrealNs3.of_finset_lem_296 J⟩⟩ h_step_23429 hk ρ).1
    rw [h_step_33908]
    exact h
  have h_step_40098 : aux_sym_34 C (u C ⊞₂ ρ • aux_sym_9505 W C) := AuxNs1721.aux_sym_459 hfC h_step_45528
  have h5 : aux_sym_6129 (aux_decl_413 S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • aux_sym_9505 W C)) Y = aux_sym_6129 (aux_decl_413 S n (fun _ => η) E) Y := by
    rw [aux_sym_10020.aux_sym_7494]
    exact AuxNs2796.aux_eq_lem_7479 h_step_28219 hX h_step_40098 (h_step_45468.mono (aux_sym_1069.aux_sym_10186 E V))
      (hY.mono (aux_sym_1069.aux_sym_2975 E V))
  rw [e1, e2, aux_sym_7858, h5] at h3
  rw [h2] at h1
  linarith

def auxDef_12074 (s : ZMod (p ^ n)) : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) where
  toFun := aux_sym_8814 s
  invFun := aux_sym_8814 (-s)
  left_inv x := by
    simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, neg_add_cancel, aux_eq_lem_9915, Matrix.one_mulVec]
  right_inv x := by
    simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, add_neg_cancel, aux_eq_lem_9915, Matrix.one_mulVec]

theorem of_zmod_lem_256 (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)))
    {E E' : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 (fun ω => e (E ω)) fun ω => e (E' ω)) := by
  have h1 := AuxNs2909.aux_sym_4519 h (fun _ => e)
  have h2 := AuxNs2909.aux_sym_4519 h1.swap (fun _ => e)
  exact h2.swap

theorem of_zmod_nnreal_lem_33 {t : aux_decl_584 r} (ht : auxDef_3059 n t) {η : ℕ → ℝ → ℝ≥0} (hη : AuxNs5949 n η)
    (hle : ∀ i m μ, t i m μ ≤ η m μ) (v : AuxNs269) (E D' : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n))
    (h_step_10826 : AuxNs2909 (aux_sym_352 E D')) :
    zmodDef_159 S n t E v ⊞₂ aux_decl_413 S n (fun _ => η) D' =
      zmodDef_159 S n t (fun o => E o - D' o) v ⊞₂ aux_decl_413 S n (fun _ => η) D' := by
  have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o => E o - D' o) D') := by
    have h' := AuxNs2909.aux_lem_5600 h_step_10826 (fun d => -d)
    simpa only [sub_eq_add_neg] using h'
  have hD : AuxNs2909 D' := h_step_16059.swap.aux_decl_90
  cases v with
  | none =>
    have hL := aux_lem_3503 S (A := t ∘ Fin.rev) (B := fun _ => η) (fun i => ht _) (fun _ => hη)
      (fun α i μ _ => hle _ i μ) _ _ h_step_16059
    simp only [sub_add_cancel] at hL
    simp only [zmodDef_159, zmodDef_173]
    exact hL
  | some v =>
    have h_step_39700 : auxDef_3059 n (fun _ : Fin (r + 1) => η) := fun _ => hη
    have hc := aux_eq_lem_16253 S h_step_39700 (fun _ => rfl) hD (some v)
    have hp := of_zmod_lem_256 (auxDef_12074 (r := r) (v : ZMod (p ^ n))) h_step_16059
    have hL := aux_lem_3503 S (A := t) (B := fun _ => η) ht (fun _ => hη) (fun α i μ _ => hle α i μ) _ _ hp
    simp only [auxDef_12074, Equiv.coe_fn_mk, aux_sym_8814, ← Matrix.mulVec_add, sub_add_cancel] at hL
    simp only [zmodDef_159, zmodDef_34, aux_sym_8814] at hc ⊢
    rw [← hc]
    exact hL

theorem le_of_nnreal_lem_159 (aux_sym_5944 : AuxNs2909 Z) {t : aux_decl_584 r} (ht : auxDef_3059 n t) {η : ℕ → ℝ → ℝ≥0}
    (hη : aux_sym_9833.AuxNs5949 n η) (hle : ∀ i m μ, t i m μ ≤ η m μ) (u : AuxNs269) {Γ : Type} {V : aux_sym_1797 → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : aux_sym_34 V Y) :
    aux_sym_6129 (zmodDef_159 S n t Z u) Y ≤ aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n (fun _ => η) Z) Y := by
  obtain ⟨ρ, hρ⟩ := hη.2.1
  exact le_of_zmod_nnreal_lem_18 S (u := fun E => zmodDef_159 S n t E u) (fun E hE => aux_lem_11483 S ht hE u)
    (fun E hE => aux_lem_4526 S ht hE u) hη hρ (of_zmod_nnreal_lem_33 S ht hη hle u) aux_sym_5944 hV hY

end aux_sym_10207.AuxNs4689.AuxNs4960
