module
public import Proofs.Measure.MeasureZmodFilterDefs3
import Proofs.Measure.MeasureFilterNnrealLe11
import Proofs.Measure.MeasureFilterDist30
import Proofs.Measure.MeasureZmodPrimeEqZero4
import Proofs.Measure.MeasureDistSqrtEqZero
import Proofs.Measure.MeasureZmodFilterExists3
import Proofs.Measure.MeasureZmodFilter14
import Proofs.Measure.MeasureZmodFilterLe9
import Proofs.Measure.MeasureZmodFilterLe32
import Proofs.Measure.MeasureZmodFilterEqZero
import Proofs.Measure.MeasureFilterSqrtLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs77

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_sym_8686 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → (AuxStruct196 κ m → ZMod N₁)), AuxNs2909 (fun o => (X₀ o, D o)) →
    ∀ u : w.A.M.F, u.aux_sym_181 = 0 → aux_sym_34 X₀ u →
      aux_sym_6129 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_5 (X₀ o) (D o)) u ≤
        aux_sym_7357.aux_decl_302 sc 4 * aux_sym_2804 u := by
  obtain ⟨aux_sym_8737, cs, hS2⟩ := MeasureFilterNs22.dist_log_le_lem_37 hH
  obtain ⟨aux_sym_2554, cf, aux_sym_4641⟩ := MeasureZmodNs96.zmod_log_eq_zero_lem_2 hH
  obtain ⟨aux_sym_1951, cm, hM⟩ := MeasureZmodNs56.zmod_dist_le_lem_32 hH
  obtain ⟨AuxStruct232, aux_sym_822, hX⟩ := MeasureZmodNs38.zmod_log_eq_zero_lem hH
  obtain ⟨ce, hE⟩ := MeasureZmodNs37.aux_sym_6188
  refine ⟨aux_sym_8737 + aux_sym_2554 + aux_sym_1951 + AuxStruct232, cs + cf + cm + aux_sym_822 + ce + 11, ?_⟩
  intro w sc g h_step_31412 ε Θ r κ m N aux_sym_6804 ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q h_step_17208 h_step_8187 h_step_21208 J N₁ h_step_46961 hN₁ hN₁' X₀ D
    hXD u hu0 hu
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨B', h_step_832⟩ := MeasureZmodNs131.aux_sym_2695 (Q := Q) X₀ D hXD
  obtain ⟨hUX, h_step_34348, h_step_54600, h_step_15623, h_step_48162, hi₁, hi₂, hf₁, hf₂⟩ := MeasureZmodNs79.aux_decl_459 X₀ D B' h_step_832
  have hQ' : ∀ c' : ℕ, c' ≤ cs + cf + cm + aux_sym_822 + ce + 11 → ∀ i, aux_sym_2776 * sc.T ^ c' ≤ Q i :=
    fun c' hc' i => aux_le_lem_4027 sc (Nat.cast_nonneg _) hc' (h_step_8187 i)
  have h_step_23329 : ((aux_sym_2554 : ℝ) / ε) ^ r * sc.T ^ cf ≤ N₁ := by
    have h1 := aux_le_lem_1255 (C := aux_sym_8737 + aux_sym_2554 + aux_sym_1951 + AuxStruct232) (C' := aux_sym_2554) (c := cs + cf + cm + aux_sym_822 + ce + 11)
      (c' := cf + 11) (r := r) sc hS.ε_pos (by omega) (by omega)
    have h2 := hS.aux_sym_3267
    set A : ℝ := ((aux_sym_2554 : ℝ) / ε) ^ r * sc.T ^ cf with hA
    have h_step_37854 : 0 ≤ A := by
      have := hS.ε_pos
      positivity
    have e : ((aux_sym_2554 : ℝ) / ε) ^ r * sc.T ^ (cf + 11) = A * sc.T ^ 10 * sc.T := by
      rw [hA]; ring
    rw [e] at h1
    have h3 : A * sc.T ^ 10 * sc.T ≤ 2 * N₁ * sc.T ^ 10 := by linarith
    have hp : 0 < sc.T ^ 10 := by positivity
    have h4 : (A * sc.T) * sc.T ^ 10 ≤ (2 * N₁) * sc.T ^ 10 := by linarith
    have h5 : A * sc.T ≤ 2 * N₁ := le_of_mul_le_mul_right h4 hp
    have h_step_21645 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    nlinarith
  have hst := hS2 w sc g (h_step_31412.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 hinj aux_sym_2776
    h_step_29691 h_step_33487 Q (hQ' cs (by omega)) h_step_21208 J B' (fun o => zmodFinsetDef_5 (X₀ o) (D o)) hUX
  have aux_sym_3024 := hM w sc g (h_step_31412.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 hinj aux_sym_2776
    h_step_29691 h_step_33487 Q (hQ' cm (by omega)) h_step_21208 J N₁ hN₁ hN₁' X₀ D B' h_step_832
  have h_step_19489 := (aux_sym_4641 w sc g (h_step_31412.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 hinj
    aux_sym_2776 h_step_29691 h_step_33487 Q (hQ' cf (by omega)) h_step_21208 J N₁ hN₁ h_step_23329 X₀ D B' h_step_832).1
  obtain ⟨hx0, h_step_14239, hxF, aux_sym_706, h_step_20863⟩ := hX w sc g (h_step_31412.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565
    (hS.mono (by omega) (by omega)) 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q (hQ' aux_sym_822 (by omega)) h_step_21208 J N₁ hN₁ hN₁' X₀ D B' h_step_832
  obtain ⟨h_step_51876, h_step_14151⟩ := hE (aux_sym_8737 + aux_sym_2554 + aux_sym_1951 + AuxStruct232) sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono le_rfl (by omega)) 𝓔 hinj aux_sym_2776
    h_step_29691 h_step_33487 Q h_step_21208
  have hd : dist (((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_5 (X₀ o) (D o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') (((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
            (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤ 2 * aux_sym_7357.aux_decl_302 sc 2 := by
    have ht := dist_triangle (((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_5 (X₀ o) (D o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
      ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B' o) (zmodFinsetDef_5 (X₀ o) (D o))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
      (((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
            (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
    have h1 : dist (((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_5 (X₀ o) (D o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
      ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B' o) (zmodFinsetDef_5 (X₀ o) (D o))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤ aux_sym_7357.aux_decl_302 sc 2 := hst
    linarith
  have hΛ : (1 : ℝ) ≤ sc.T ^ (1 / 18 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have key := AuxNs204.MeasureDistNs6.sqrt_eq_zero_of_dist_lem w.A h_step_34348 h_step_54600 h_step_15623 h_step_48162 hi₁ hi₂ hf₁ hf₂ (h_step_51876 X₀ h_step_34348) (h_step_14151 B' h_step_15623)
    (h_step_14151 _ h_step_48162) hx0 h_step_14239 hxF aux_sym_706 h_step_20863 (by linarith [aux_sym_4207 sc 2]) (aux_sym_4207 sc 1) hΛ hd h_step_19489 u hu0 hu
  exact key.trans (mul_le_mul_of_nonneg_right (MeasureFilterNs2.aux_sym_373 sc h_step_31412.aux_sym_4140) (aux_sym_6881 u))

end aux_sym_10207.Filter.MeasureZmodNs77
