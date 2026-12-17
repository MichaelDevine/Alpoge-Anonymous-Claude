module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodPrimeEq41
public import Proofs.Measure.MeasureLogSqrtLe9
public import Proofs.Measure.MeasurableMeasureZmod41
public import Proofs.Measure.MeasurableMeasureZmod40
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureIntegralLinIndepEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem zmod_dist_le_lem_42 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      ∃ u₀ : (aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F,
        Eqv u₀ ∧ ∀ E, AuxNs2909 E → AuxNs3846 (u₀ E) ∧ aux_sym_34 E (u₀ E) ∧
          dist (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P E) (u₀ E) ≤ aux_sym_7357.aux_decl_302 sc 1 := by
  obtain ⟨c₁, h₁⟩ := MeasureZmodNs83.zmod_nnreal_le_lem_9
  obtain ⟨c₂, h₂⟩ := MeasureLogNs2.sqrt_nnreal_le_lem_2
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc h_step_46287 h_step_5876 P hP i
  obtain ⟨h7, L, B, N, ℓ, s, hn, hrp, h_step_16341, hℓ, hB, h_step_23817⟩ :=
    h₁ h_step_46287 (AuxNs1240.mono (le_max_left _ _) h_step_5876) P hP i
  have h_step_1806 := h₂ h_step_46287 (AuxNs1240.mono (le_max_right _ _) h_step_5876) P hP
  haveI : (w.core P).W'.IsDense := (w.core P).dense
  obtain ⟨u, hu⟩ := aux_sym_10207.AuxNs4689.zmod_dist_le_of_finset_lem (w.sys P h7) w.aux_sym_545 hn h7 hrp L h_step_16341 ℓ hℓ hB s
  have hT := aux_sym_10207.AuxNs4689.zmod_lem_148 (w.sys P h7) w.aux_sym_545 hn h7 hrp L hB s u
  let aux_sym_3783 : (Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
    Equiv.arrowCongr (Equiv.punitProd (Fin (aux_sym_637 β r + 1))) (Equiv.refl _)
  set t : ℝ≥0 := (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ with ht
  refine ⟨fun E => t • aux_sym_10207.AuxNs4689.zmodDef_156 (w.sys P h7) L B (fun o l => E o ((), l)) s u, ?_, fun E hE => ?_⟩
  · intro g E hE
    have h1 := Eqv.comp hT.2 (aux_sym_1256.aux_lem_18682 aux_sym_3783) g E hE
    rw [smul_comm]
    exact congrArg (t • ·) h1
  · have h_step_42058 : AuxNs2909 fun o l => E o ((), l) := AuxNs2909.comp hE (aux_sym_1256.aux_lem_18682 aux_sym_3783)
    obtain ⟨hIn, h_step_38548⟩ := hT.1 _ h_step_42058
    have hF : aux_sym_34 E (aux_sym_10207.AuxNs4689.zmodDef_156 (w.sys P h7) L B (fun o l => E o ((), l)) s u) :=
      aux_sym_34.mono h_step_38548 fun ω ω' hω => by simp only [hω]
    refine ⟨hIn.smul t, fun g hg => ?_, ?_⟩
    · rw [smul_comm, hF g hg]
    · rw [h_step_23817 E hE, aux_sym_10020.dist_eq_of_nnreal_lem]
      have hd : dist (aux_sym_10207.AuxNs4689.zmodFinsetDef_15 (w.sys P h7) L (aux_sym_637 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s)
          (aux_sym_10207.AuxNs4689.zmodDef_156 (w.sys P h7) L B (fun o l => E o ((), l)) s u) ≤
            Real.sqrt (aux_sym_10207.AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) := by
        have h2 := hu _ h_step_42058
        rw [AuxNs5099.aux_eq_zero_lem_2115, aux_sym_4274] at h2
        exact Real.le_sqrt_of_sq_le h2
      calc (t : ℝ) * dist _ _ ≤ t * Real.sqrt (aux_sym_10207.AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) :=
            mul_le_mul_of_nonneg_left hd t.coe_nonneg
        _ ≤ aux_sym_7357.aux_decl_302 sc 1 := h_step_1806

end aux_sym_10207.AuxNs200.AuxNs1422
