module

public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureZmodPrime101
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

namespace aux_sym_10207.AuxNs204

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

theorem le_of_zmod_dist_lem {u : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hu : Eqv u)
    (h_step_47938 : ∀ E, AuxNs2909 E → (u E).aux_sym_181 = 0) (hN : ∀ E, AuxNs2909 E → AuxNs3846 (u E))
    (hfix : ∀ E, AuxNs2909 E → aux_sym_34 E (u E)) {η : ℕ → ℝ → ℝ≥0} (hη : AuxNs5949 n η) {ρ : ℝ≥0}
    (h_step_2032 : ∀ m μ, η m μ ≤ ρ) {δ : ℝ}
    (hshift : ∀ E D' : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (aux_sym_352 E D') →
      dist (u E ⊞₂ zmodPrimeNnrealDef_6 S n η D') (u (fun o => E o - D' o) ⊞₂ zmodPrimeNnrealDef_6 S n η D') ≤ δ)
    {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {Γ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) :
    aux_sym_6129 (u E) (aux_sym_9505 W V) ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n η E) (aux_sym_9505 W V) + δ * aux_sym_2804 (aux_sym_9505 W V) := by
  clear hu h_step_47938
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_step_41553 : DependsOn (aux_sym_352 E V) ((I₁ ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273 hI₁ hI₂
  obtain ⟨C, J, h_step_11957, hC, h_step_23322⟩ := aux_lem_31689 (ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_47312 : DependsOn C (J : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_23322
  have h_step_28219 : Indep C (aux_sym_352 E V) := of_finset_lem_76 h_step_47312 h_step_41553 h_step_11957.symm
  have hCE : Indep C E :=
    h_step_28219.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_10186 E V)
  have h_step_35719 : Indep C V :=
    h_step_28219.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_2975 E V)
  have h_step_18098 : AuxNs2909 (aux_sym_352 C E) := aux_sym_3104.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, h_step_53407⟩ : ∃ A : aux_sym_1797 → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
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
  have h_step_21388 : (fun ω => A ω + id (C ω)) = E := by
    funext ω
    rw [h_step_53407]
    exact sub_add_cancel (E ω) (C ω)
  have h_step_30811 := aux_sym_460 S hη
  have h_step_33243 : AuxNs3846 (zmodPrimeNnrealDef_6 S n η A) := h_step_30811.aux_sym_3123 A hA
  have h_step_3727 : aux_sym_34 A (zmodPrimeNnrealDef_6 S n η A) := h_step_30811.eqv.aux_sym_35 hA
  have h_step_120 : AuxNs3846 (zmodPrimeNnrealDef_6 S n η E) := h_step_30811.aux_sym_3123 E hE
  have h_step_45468 : aux_sym_34 E (zmodPrimeNnrealDef_6 S n η E) := h_step_30811.eqv.aux_sym_35 hE
  have h_step_41594 : aux_sym_34 V (aux_sym_9505 W V) := aux_sym_9660 ⟨I₂, hI₂⟩
  have h_step_23429 : AuxNs3846 (u C) := hN C hC
  have hfC : aux_sym_34 C (u C) := hfix C hC
  have h_step_45528 : aux_sym_34 C (ρ • aux_sym_9505 W C) := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hC.1) ρ
  have h1 : aux_sym_6129 (u E) (aux_sym_9505 W V) ≤ aux_sym_6129 (u E ⊞₂ zmodPrimeNnrealDef_6 S n η A) (aux_sym_9505 W V) := by
    have hb := aux_sym_10020.aux_lem_27896 (aux_sym_9505 W V) (u E) (zmodPrimeNnrealDef_6 S n η A)
    have hp := aux_lem_3482 S hη hA (u := aux_sym_9505 W V) (h_step_41594.aux_lem_32935 ⟨I₂, hI₂⟩)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (u E), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (zmodPrimeNnrealDef_6 S n η A),
      aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hb
    linarith
  have h2 : aux_sym_6129 (u E ⊞₂ zmodPrimeNnrealDef_6 S n η A) (aux_sym_9505 W V) ≤
      aux_sym_6129 (u C ⊞₂ zmodPrimeNnrealDef_6 S n η A) (aux_sym_9505 W V) + δ * aux_sym_2804 (aux_sym_9505 W V) := by
    have hd := hshift E A h_step_7257
    rw [h_step_20197] at hd
    have hl := aux_sym_10020.dist_le_lem_5 (aux_sym_9505 W V) (u E ⊞₂ zmodPrimeNnrealDef_6 S n η A) (u C ⊞₂ zmodPrimeNnrealDef_6 S n η A)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd (aux_sym_10020.aux_sym_6881 (aux_sym_9505 W V))
    linarith
  have h0 : aux_sym_6129 (ρ • aux_sym_9505 W C) (aux_sym_9505 W V) = 0 :=
    aux_eq_zero_lem_338 h_step_35719 (AuxNs3846.smul (aux_lem_13361 hC.1) ρ) h_step_45528 h_step_41594
  have h3 : aux_sym_6129 (u C ⊞₂ zmodPrimeNnrealDef_6 S n η A) (aux_sym_9505 W V) ≤
      aux_sym_6129 ((u C ⊞₂ zmodPrimeNnrealDef_6 S n η A) ⊞₂ ρ • aux_sym_9505 W C) (aux_sym_9505 W V) := by
    have hb := aux_sym_10020.aux_lem_27896 (aux_sym_9505 W V) (u C ⊞₂ zmodPrimeNnrealDef_6 S n η A) (ρ • aux_sym_9505 W C)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (u C ⊞₂ zmodPrimeNnrealDef_6 S n η A), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (ρ • aux_sym_9505 W C),
      aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hb
    linarith
  have e1 : (u C ⊞₂ zmodPrimeNnrealDef_6 S n η A) ⊞₂ ρ • aux_sym_9505 W C = u C ⊞₂ (zmodPrimeNnrealDef_6 S n η A ⊞₂ ρ • aux_sym_9505 W C) := by
    rw [aux_sym_10020.aux_sym_7494 (u C) (zmodPrimeNnrealDef_6 S n η A), ← (dist_eq_lem_62 h_step_3160 h_step_33243 h_step_3727 hfC h_step_45528).2]
    exact AuxNs1721.aux_eq_lem_14527 h_step_3160 h_step_33243 h_step_3727 hfC h_step_45528
  have e2 : zmodPrimeNnrealDef_6 S n η A ⊞₂ ρ • aux_sym_9505 W C = zmodPrimeNnrealDef_6 S n η E ⊞₂ ρ • aux_sym_9505 W C := by
    have h := eq_of_zmod_nnreal_lem_49 S id hη (fun μ _ => h_step_2032 0 μ) hA h_step_3160
    rw [h_step_21388] at h
    exact h.symm
  have aux_sym_7858 : u C ⊞₂ (zmodPrimeNnrealDef_6 S n η E ⊞₂ ρ • aux_sym_9505 W C) = zmodPrimeNnrealDef_6 S n η E ⊞₂ (u C ⊞₂ ρ • aux_sym_9505 W C) :=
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
  have h5 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n η E ⊞₂ (u C ⊞₂ ρ • aux_sym_9505 W C)) (aux_sym_9505 W V) = aux_sym_6129 (zmodPrimeNnrealDef_6 S n η E) (aux_sym_9505 W V) := by
    rw [aux_sym_10020.aux_sym_7494]
    exact AuxNs2796.aux_eq_lem_7479 h_step_28219 hX h_step_40098 (h_step_45468.mono (aux_sym_1069.aux_sym_10186 E V))
      (h_step_41594.mono (aux_sym_1069.aux_sym_2975 E V))
  rw [e1, e2, aux_sym_7858, h5] at h3
  linarith

theorem le_of_zmod_nnreal_lem_34 {ξ η : ℕ → ℝ → ℝ≥0} (hξ : AuxNs5949 n ξ) (hη : AuxNs5949 n η)
    (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {Γ : Type} {V : aux_sym_1797 → Γ}
    (hV : Loc V) :
    aux_sym_6129 (zmodPrimeNnrealDef_6 S n ξ E) (aux_sym_9505 W V) ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n η E) (aux_sym_9505 W V) := by
  obtain ⟨B, hB⟩ := hη.2.1
  have hL := aux_sym_3613 S hξ hη (fun i μ _ => hle i μ)
  have h_step_39708 := aux_sym_460 S hξ
  have h := le_of_zmod_dist_lem S h_step_39708.eqv (fun E' h_step_42058 => (h_step_39708.aux_sym_3123 E' h_step_42058).aux_sym_181) h_step_39708.aux_sym_3123
    (fun E' h_step_42058 => h_step_39708.eqv.aux_sym_35 h_step_42058) hη hB (δ := 0) ?_ hE hV
  · simpa using h
  · intro E' D' h_step_10826
    have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o => E' o - D' o) D') := by
      have h' := AuxNs2909.aux_lem_5600 h_step_10826 (fun d => -d)
      simpa only [sub_eq_add_neg] using h'
    have h' := hL _ _ h_step_16059
    simp only [sub_add_cancel] at h'
    rw [h', dist_self]

end aux_sym_10207.AuxNs204
