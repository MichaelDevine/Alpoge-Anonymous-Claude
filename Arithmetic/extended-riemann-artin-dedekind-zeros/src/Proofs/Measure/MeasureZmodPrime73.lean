module

public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureFilterDist28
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

namespace aux_sym_10207.AuxNs200.AuxNs1422

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem of_zmod_lem_207 {F : aux_sym_1797 → σ → ZMod (p ^ n)} (hF : AuxNs2909 F) (α : σ) :
    AuxNs2909 fun ω => F ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α

theorem le_of_zmod_dist_lem_8 {s : ℕ → ℝ → ℝ≥0} (hs : AuxNs5949 n s) {u u₀ : (aux_sym_1797 → σ → ZMod (p ^ n)) → W.M.F}
    {δ δ₀ : ℝ} (hu : Eqv u) (hfix : ∀ E, AuxNs2909 E → aux_sym_34 E (u E))
    (hle : distDef_23 δ u fun E => aux_decl_413 S n (fun _ => s) E)
    (h_step_22970 : Eqv u₀) (hc₀ : ∀ E, AuxNs2909 E → aux_sym_10645 (u₀ E) = 0) (hN₀ : ∀ E, AuxNs2909 E → AuxNs3846 (u₀ E))
    (hf₀ : ∀ E, AuxNs2909 E → aux_sym_34 E (u₀ E)) (hd₀ : ∀ E, AuxNs2909 E → dist (u E) (u₀ E) ≤ δ₀)
    {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) {Γ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) :
    aux_sym_6129 (u E) (aux_sym_9505 W V) ≤ aux_sym_6129 (aux_decl_413 S n (fun _ => s) E) (aux_sym_9505 W V) + (δ + 3 * δ₀) * aux_sym_2804 (aux_sym_9505 W V) := by
  clear hu hfix h_step_22970 hc₀
  obtain ⟨ρ, hρ⟩ := hs.2.1
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_step_3100 : DependsOn (aux_sym_352 E V) ((I₁ ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273 hI₁ hI₂
  obtain ⟨C, J, h_step_11957, hC, h_step_23322⟩ := aux_lem_31689 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_47312 : DependsOn C (J : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_23322
  have h_step_28219 : Indep C (aux_sym_352 E V) := of_finset_lem_76 h_step_47312 h_step_3100 h_step_11957.symm
  have hCE : Indep C E :=
    h_step_28219.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_10186 E V)
  have h_step_35719 : Indep C V :=
    h_step_28219.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_2975 E V)
  have h_step_18098 : AuxNs2909 (aux_sym_352 C E) := aux_sym_3104.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, h_step_53407⟩ : ∃ A : aux_sym_1797 → σ → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : AuxNs2909 (aux_sym_352 A C) := by
    have h := AuxNs2909.aux_lem_5600 h_step_18098.swap (fun c => -c)
    rw [h_step_53407]
    simpa only [sub_eq_add_neg] using h
  have hCA : AuxNs2909 (aux_sym_352 C A) := hAC.swap
  have hA : AuxNs2909 A := hAC.aux_decl_90
  have h_step_3160 : Indep A C := hAC.aux_lem_150
  have h_step_26488 : Indep E C := hCE.symm
  have h_step_21388 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [h_step_53407]
    exact sub_add_cancel (E ω) (C ω)
  have h_step_55581 : (fun ω => C ω + A ω) = E := by
    funext ω
    rw [h_step_53407]
    exact add_sub_cancel (C ω) (E ω)
  have hB : ∀ _ : σ, AuxNs5949 n s := fun _ => hs
  have hNB := aux_lem_11819 S hB
  have h_step_46202 : AuxNs3846 (aux_decl_413 S n (fun _ => s) A) := hNB.aux_sym_3123 A hA
  have h_step_6376 : aux_sym_34 A (aux_decl_413 S n (fun _ => s) A) := aux_lem_11205 S hB hA
  have h_step_45879 : AuxNs3846 (aux_decl_413 S n (fun _ => s) E) := hNB.aux_sym_3123 E hE
  have h_step_41682 : aux_sym_34 E (aux_decl_413 S n (fun _ => s) E) := aux_lem_11205 S hB hE
  have h_step_41594 : aux_sym_34 V (aux_sym_9505 W V) := aux_sym_9660 ⟨I₂, hI₂⟩
  have h_step_23429 : AuxNs3846 (u₀ C) := hN₀ C hC
  have hfC : aux_sym_34 C (u₀ C) := hf₀ C hC
  have h_step_45528 : aux_sym_34 C (ρ • aux_sym_9505 W C) := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hC.1) ρ
  have hδ₀ : 0 ≤ δ₀ := dist_nonneg.trans (hd₀ C hC)
  have h_step_49045 : 0 ≤ aux_sym_2804 (aux_sym_9505 W V) := aux_sym_10020.aux_sym_6881 (aux_sym_9505 W V)
  have hpos : 0 ≤ aux_sym_6129 (aux_decl_413 S n (fun _ => s) A) (aux_sym_9505 W V) := by
    rw [aux_sym_10020.aux_sym_876]
    show 0 ≤ aux_sym_6129 (aux_sym_9505 W V) (aux_sym_4518 Finset.univ fun α => zmodPrimeNnrealDef_6 S n s fun ω => A ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_lem_175 (aux_sym_9505 W V) Finset.univ _)
    rw [aux_sym_10020.aux_sym_876]
    exact aux_lem_3482 S hs (of_zmod_lem_207 hA α) (h_step_41594.aux_lem_32935 ⟨I₂, hI₂⟩)
  have h1 : aux_sym_6129 (u E) (aux_sym_9505 W V) ≤ aux_sym_6129 (u E ⊞₂ aux_decl_413 S n (fun _ => s) A) (aux_sym_9505 W V) := by
    have hb := aux_sym_10020.aux_lem_27896 (aux_sym_9505 W V) (u E) (aux_decl_413 S n (fun _ => s) A)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (u E), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (aux_decl_413 S n (fun _ => s) A),
      aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hb
    linarith
  have h2 : aux_sym_6129 (u E ⊞₂ aux_decl_413 S n (fun _ => s) A) (aux_sym_9505 W V) ≤
      aux_sym_6129 (u C ⊞₂ aux_decl_413 S n (fun _ => s) A) (aux_sym_9505 W V) + δ * aux_sym_2804 (aux_sym_9505 W V) := by
    have hd : dist (u E ⊞₂ aux_decl_413 S n (fun _ => s) A) (u C ⊞₂ aux_decl_413 S n (fun _ => s) A) ≤ δ := by
      have h := hle C A hCA
      rw [h_step_55581] at h
      exact h
    have hl := aux_sym_10020.dist_le_lem_5 (aux_sym_9505 W V) (u E ⊞₂ aux_decl_413 S n (fun _ => s) A)
      (u C ⊞₂ aux_decl_413 S n (fun _ => s) A)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd h_step_49045
    linarith
  have h2' : aux_sym_6129 (u C ⊞₂ aux_decl_413 S n (fun _ => s) A) (aux_sym_9505 W V) ≤
      aux_sym_6129 (u₀ C ⊞₂ aux_decl_413 S n (fun _ => s) A) (aux_sym_9505 W V) + δ₀ * aux_sym_2804 (aux_sym_9505 W V) := by
    have hd : dist (u C ⊞₂ aux_decl_413 S n (fun _ => s) A) (u₀ C ⊞₂ aux_decl_413 S n (fun _ => s) A) ≤ δ₀ := by
      have h := aux_sym_10020.dist_lem_19 (u C) (aux_decl_413 S n (fun _ => s) A) (u₀ C) (aux_decl_413 S n (fun _ => s) A)
      rw [dist_self, add_zero] at h
      exact h.trans (hd₀ C hC)
    have hl := aux_sym_10020.dist_le_lem_5 (aux_sym_9505 W V) (u C ⊞₂ aux_decl_413 S n (fun _ => s) A)
      (u₀ C ⊞₂ aux_decl_413 S n (fun _ => s) A)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd h_step_49045
    linarith
  have h0 : aux_sym_6129 (ρ • aux_sym_9505 W C) (aux_sym_9505 W V) = 0 :=
    aux_eq_zero_lem_338 h_step_35719 (AuxNs3846.smul (aux_lem_13361 hC.1) ρ) h_step_45528 h_step_41594
  have h3 : aux_sym_6129 (u₀ C ⊞₂ aux_decl_413 S n (fun _ => s) A) (aux_sym_9505 W V) ≤
      aux_sym_6129 ((u₀ C ⊞₂ aux_decl_413 S n (fun _ => s) A) ⊞₂ ρ • aux_sym_9505 W C) (aux_sym_9505 W V) := by
    have hb := aux_sym_10020.aux_lem_27896 (aux_sym_9505 W V) (u₀ C ⊞₂ aux_decl_413 S n (fun _ => s) A) (ρ • aux_sym_9505 W C)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (u₀ C ⊞₂ aux_decl_413 S n (fun _ => s) A), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (ρ • aux_sym_9505 W C),
      aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hb
    linarith
  have e1 : (u₀ C ⊞₂ aux_decl_413 S n (fun _ => s) A) ⊞₂ ρ • aux_sym_9505 W C =
      u₀ C ⊞₂ (aux_decl_413 S n (fun _ => s) A ⊞₂ ρ • aux_sym_9505 W C) := by
    rw [aux_sym_10020.aux_sym_7494 (u₀ C) (aux_decl_413 S n (fun _ => s) A), ← (dist_eq_lem_62 h_step_3160 h_step_46202 h_step_6376 hfC h_step_45528).2]
    exact AuxNs1721.aux_eq_lem_14527 h_step_3160 h_step_46202 h_step_6376 hfC h_step_45528
  have e2 : aux_decl_413 S n (fun _ => s) A ⊞₂ ρ • aux_sym_9505 W C = aux_decl_413 S n (fun _ => s) E ⊞₂ ρ • aux_sym_9505 W C := by
    have h := of_nnreal_lem_357 S hB (fun _ μ _ => hρ 0 μ) A C hAC
    rw [h_step_21388] at h
    exact h.symm
  have aux_sym_7858 : u₀ C ⊞₂ (aux_decl_413 S n (fun _ => s) E ⊞₂ ρ • aux_sym_9505 W C) =
      aux_decl_413 S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • aux_sym_9505 W C) :=
    (AuxNs1721.aux_eq_lem_14527 h_step_26488 h_step_45879 h_step_41682 hfC h_step_45528).symm
  have h_step_33908 : aux_sym_9505 W C = aux_sym_9505 W (aux_sym_9859 J) :=
    (aux_sym_788.Is.top h_step_23322).symm.trans
      (aux_sym_788.Is.top ((aux_sym_1069.iff_of_finset_lem_31).2 (eq_of_finset_lem_348 J)))
  have hX : AuxNs3846 (u₀ C ⊞₂ ρ • aux_sym_9505 W C) := by
    have hk := AuxNs6681.aux_sym_10934 (W := W) (hfC.aux_sym_7447 h_step_47312)
    have h_step_10977 : auxDef_10762 (aux_sym_9505 W (aux_sym_9859 J)) :=
      ⟨J, (aux_sym_9660 (aux_sym_1069.of_finset_lem_390 J)).aux_sym_7447 (aux_sym_1069.of_finset_lem_354 J)⟩
    have h := (of_nnreal_lem_262 (of_finset_lem_244 J) ⟨aux_lem_13361 (aux_sym_1069.of_finset_lem_390 J), h_step_10977⟩
      ⟨DistNnrealNs3.of_finset_lem_215 J, ⟨J, DistNnrealNs3.of_finset_lem_296 J⟩⟩ h_step_23429 hk ρ).1
    rw [h_step_33908]
    exact h
  have h_step_40098 : aux_sym_34 C (u₀ C ⊞₂ ρ • aux_sym_9505 W C) := AuxNs1721.aux_sym_459 hfC h_step_45528
  have h5 : aux_sym_6129 (aux_decl_413 S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • aux_sym_9505 W C)) (aux_sym_9505 W V) =
      aux_sym_6129 (aux_decl_413 S n (fun _ => s) E) (aux_sym_9505 W V) := by
    rw [aux_sym_10020.aux_sym_7494]
    exact AuxNs2796.aux_eq_lem_7479 h_step_28219 hX h_step_40098 (h_step_41682.mono (aux_sym_1069.aux_sym_10186 E V))
      (h_step_41594.mono (aux_sym_1069.aux_sym_2975 E V))
  rw [e1, e2, aux_sym_7858, h5] at h3
  have aux_sym_8200 : 0 ≤ δ₀ * aux_sym_2804 (aux_sym_9505 W V) := mul_nonneg hδ₀ h_step_49045
  have hsplit : (δ + 3 * δ₀) * aux_sym_2804 (aux_sym_9505 W V) = δ * aux_sym_2804 (aux_sym_9505 W V) + δ₀ * aux_sym_2804 (aux_sym_9505 W V) + 2 * (δ₀ * aux_sym_2804 (aux_sym_9505 W V)) := by
    ring
  rw [hsplit]
  linarith

end aux_sym_10207.AuxNs200.AuxNs1422
