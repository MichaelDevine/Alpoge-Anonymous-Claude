module

public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Measure.MeasureDistNnrealLe9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureDistNs6

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355

variable (A : aux_sym_279) {Γ Δ Θ aux_sym_2771 : Type}

private theorem aux_eq_zero_lem_693 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (hZ' : Loc Z') {y : A.M.F}
    (hy : y.aux_sym_181 = 0) (hfix : aux_sym_34 Z y) : aux_sym_6129 y (aux_sym_9505 A.toAuxStruct53 Z') = 0 := by
  have aux_sym_6804 : AuxNs3846 (0 : A.M.F) := fun p _ => by simp
  have h' := (dist_eq_lem_155 h (aux_lem_17726 hy) aux_sym_6804 (by rw [aux_sym_4274]; exact aux_lem_17726 hy) hfix (aux_lem_5172 Z).1.zero
    (aux_lem_5172 Z').1.zero (aux_sym_9660 (W := A.toAuxStruct53) hZ')).2.1
  rw [aux_sym_4274, aux_sym_3680, aux_eq_zero_lem_235, aux_eq_zero_lem_1076, add_zero] at h'
  exact h'

theorem sqrt_eq_zero_of_dist_lem {X₀ : aux_sym_1797 → Γ} {D : aux_sym_1797 → Δ} {B' : aux_sym_1797 → Θ} {B'' : aux_sym_1797 → aux_sym_2771}
    (h_step_36059 : Loc X₀) (hD : Loc D) (hB' : Loc B') (h_step_54856 : Loc B'')
    (hi₁ : Indep (aux_sym_352 X₀ D) B') (hi₂ : Indep X₀ (aux_sym_352 B'' D))
    (hf₁ : auxDef_10189 (aux_sym_352 B'' X₀) (aux_sym_352 B' X₀)) (hf₂ : auxDef_10189 (aux_sym_352 B' X₀) (aux_sym_352 B'' X₀))
    {H₀ : ℝ} (h_step_265 : H X₀ ≤ H₀) (hH₁ : H B' ≤ H₀) (hH₂ : H B'' ≤ H₀)
    {x f : A.M.F} (hx₀ : x.aux_sym_181 = 0) (h_step_14239 : AuxNs3846 x) (hx : aux_sym_34 (aux_sym_352 X₀ D) x)
    (hf₀ : f.aux_sym_181 = 0) (hf : aux_sym_34 (aux_sym_352 B'' D) f)
    {e₁ e' Λ : ℝ} (he₁ : 0 ≤ e₁) (aux_sym_7719 : 0 ≤ e') (hΛ : 1 ≤ Λ)
    (hd : dist (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ≤ e₁)
    (hfB : aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 B'') ≤ e') :
    ∀ u : A.M.F, u.aux_sym_181 = 0 → aux_sym_34 X₀ u →
      aux_sym_6129 x u ≤ (e₁ + Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) +
        2 * e₁ * Real.sqrt H₀)) * aux_sym_2804 u := by
  intro u h_step_22970 hu
  have h_step_18777 : 0 ≤ H₀ := le_trans (aux_le_lem_8290 X₀) h_step_265
  have h_step_27875 : 0 ≤ Real.sqrt H₀ := Real.sqrt_nonneg _
  have hXD : Loc (aux_sym_352 X₀ D) := AuxNs325.aux_sym_9630 h_step_36059 hD Prod.mk
  have h_step_31101 : Indep X₀ B' := Indep.mono hi₁ (aux_sym_10186 X₀ D) (aux_lem_22342 B')
  have h_step_1891 : Indep B'' X₀ := Indep.mono (Indep.symm hi₂) (aux_sym_10186 B'' D) (aux_lem_22342 X₀)
  have hB'X : Indep B' X₀ := Indep.symm h_step_31101
  have h_step_54784 : Indep (aux_sym_352 (aux_sym_352 X₀ D) X₀) B' :=
    Indep.mono hi₁ (fun ω ω' h => by simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; tauto) (aux_lem_22342 B')
  have aux_sym_6804 : AuxNs3846 (0 : A.M.F) := fun p _ => by simp
  have hPN : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 X₀) := aux_lem_13361 h_step_36059
  have h_step_19019 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 B'') := aux_lem_13361 h_step_54856
  have h_step_327 : aux_sym_34 (aux_sym_352 X₀ D) (aux_sym_9505 A.toAuxStruct53 X₀) := aux_sym_34.mono (aux_sym_9660 h_step_36059) (aux_sym_10186 X₀ D)
  have h_step_11785 : aux_sym_34 (aux_sym_352 B'' D) (aux_sym_9505 A.toAuxStruct53 B'') := aux_sym_34.mono (aux_sym_9660 h_step_54856) (aux_sym_10186 B'' D)
  have hfN : AuxNs3846 f := aux_lem_17726 hf₀
  have h_step_7339 : AuxNs3846 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hf₀, h_step_19019.aux_sym_181, add_zero])
  have h_step_49750 : AuxNs3846 (x ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, h_step_14239.aux_sym_181, hPN.aux_sym_181, add_zero])
  have hfP : aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 X₀) = 0 := aux_eq_zero_lem_693 A (Indep.symm hi₂) h_step_36059 hf₀ hf
  have h_step_47360 : aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' X₀) = aux_sym_9505 A.toAuxStruct53 B'' ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀ := by
    rw [aux_eq_lem_12077 (W := A.toAuxStruct53) hf₂ hf₁]; exact (aux_sym_9780 h_step_1891).1
  have hswap : aux_sym_9505 A.toAuxStruct53 (aux_sym_352 X₀ B') = aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' X₀) :=
    aux_eq_lem_12077 (fun ω ω' h => by simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; tauto)
  have h_step_39762 := dist_eq_lem_155 (Indep.symm hi₂) hfN h_step_19019 h_step_7339 hf h_step_11785 (aux_lem_5172 X₀).1.zero
    (aux_sym_9660 (W := A.toAuxStruct53) h_step_36059)
  have h_step_16059 : aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 X₀ B')) ≤ e' := by
    rw [hswap, h_step_47360]
    have h := h_step_39762.2.1
    rw [aux_sym_4274, aux_eq_zero_lem_1076, add_zero] at h
    rw [h]; exact hfB
  have aux_sym_8976 : 0 ≤ aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 X₀) + e' := by rw [hfP]; linarith
  have h_step_42392 := sqrt_le_of_dist_lem_2 A.toAuxStruct53 h_step_36059 hB' hXD h_step_31101 h_step_54784 hf₀ h_step_14239 hx hΛ aux_sym_7719 h_step_265 hH₁
    ((dist_comm _ _).trans_le hd) h_step_16059 aux_sym_8976
  have h_step_53668 := dist_eq_lem_155 hi₁ h_step_14239 hPN h_step_49750 hx h_step_327 (aux_sym_9660 (W := A.toAuxStruct53) hB') (aux_lem_5172 B').1.zero
  have h_step_49800 : aux_sym_6129 (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 X₀) = aux_sym_6129 x (aux_sym_9505 A.toAuxStruct53 X₀) := by
    have h := h_step_53668.2.1
    rw [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at h
    exact h
  have h_step_38524 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 X₀) ≤ Real.sqrt H₀ :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [aux_eq_lem_12804 h_step_36059]; exact h_step_265))
  have h_step_12339 : aux_sym_6129 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 X₀) ≤ (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + e₁ * Real.sqrt H₀ := by
    have h1 := dist_le_lem_5 (aux_sym_9505 A.toAuxStruct53 X₀) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
    have h2 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 X₀) * dist (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ≤ Real.sqrt H₀ * e₁ :=
      mul_le_mul h_step_38524 ((dist_comm _ _).trans_le hd) dist_nonneg h_step_27875
    have c1 := aux_sym_876 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 X₀)
    have c2 := aux_sym_876 (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 X₀)
    linarith
  have h_step_45794 : f ⊞₂ (aux_sym_9505 A.toAuxStruct53 B'' ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) = (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀ := by
    have h := h_step_39762.2.2
    rw [aux_sym_4274, aux_sym_3680] at h
    exact h
  have h_step_56174 := AuxNs5859.dist_le_lem_32 A hB'X f
  rw [h_step_47360, h_step_45794, hfP] at h_step_56174
  have h_step_28296 : dist ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) ^ 2 ≤ 2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀ := by
    linarith
  have hdist : dist ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) ≤ Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt h_step_28296)
  have h_step_38320 := dist_eq_lem_155 (Indep.symm hi₂) h_step_7339 aux_sym_6804 (by rw [aux_sym_4274]; exact h_step_7339)
    ((aux_lem_5172 (aux_sym_352 B'' D)).1.box _ hf _ h_step_11785) (aux_lem_5172 (aux_sym_352 B'' D)).1.zero
    (aux_sym_9660 (W := A.toAuxStruct53) h_step_36059) hu
  have hfu : aux_sym_6129 ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) u = aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 X₀) u := by
    have h := h_step_38320.2.1
    rw [aux_sym_3680, aux_eq_zero_lem_235, zero_add] at h
    exact h
  have h_step_38913 : aux_sym_6129 u (aux_sym_9505 A.toAuxStruct53 B') = 0 := aux_eq_zero_lem_693 A h_step_31101 hB' h_step_22970 hu
  have c1 := aux_lem_27896 u x (aux_sym_9505 A.toAuxStruct53 B')
  have c2 := aux_lem_27896 u (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 X₀)
  have aux_sym_10146 := dist_le_lem_5 u ((x ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀)
  have h_step_38829 : dist ((x ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) ≤ e₁ := by
    have h := dist_lem_19 (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 X₀) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 X₀)
    rw [dist_self, add_zero] at h
    linarith
  have aux_sym_10046 := dist_le_lem_5 u ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀)
  have h_step_13830 := aux_sym_6881 u
  have aux_sym_4544 := mul_le_mul_of_nonneg_left h_step_38829 h_step_13830
  have aux_sym_6327 := mul_le_mul_of_nonneg_left hdist h_step_13830
  have aux_sym_6317 := aux_sym_876 x u
  have aux_sym_4986 := aux_sym_876 ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') ⊞₂ aux_sym_9505 A.toAuxStruct53 X₀) u
  have aux_sym_9575 := aux_sym_876 (aux_sym_9505 A.toAuxStruct53 X₀) u
  rw [add_mul]
  linarith

end aux_sym_10207.AuxNs204.MeasureDistNs6
