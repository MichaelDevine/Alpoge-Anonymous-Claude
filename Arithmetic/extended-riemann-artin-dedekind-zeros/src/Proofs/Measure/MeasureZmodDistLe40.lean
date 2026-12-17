module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodNnrealEq8
public import Proofs.Measure.MeasureZmodNnreal16
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureFilterDistLe15
import Proofs.Measure.MeasureZmodPrime87
import Proofs.ZMod.ZmodNnrealFinsetEqZero
import Proofs.Metric.DistNnrealFinset19
import Proofs.ZMod.ZmodFinsetCard20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3689

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

variable {w : AuxNs1686} {sc : AuxStruct286} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' aux_sym_9563 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

theorem dist_finset_le_of_zmod_lem_2 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → ZmodDistLogStruct2 w sc (q' α) (a α))
    (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
    (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)) (hU : AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (ρ : ℝ≥0) {δ : ℝ} (aux_sym_6035 : 0 ≤ δ)
    (hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k))) ^ 2 ≤ δ) :
    dist (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E)
        ((aux_sym_4518 Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E) ^ 2 ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
  obtain ⟨h_step_22935, h_step_51990⟩ := aux_iff_lem_1763.mp hU
  have h_step_30149 : ∀ k, AuxNs2909 (X₁ k) := fun k => (AuxNs2796.aux_lem_16389 (h_step_22935 k)).1
  have h_step_13705 : ∀ k, AuxNs2909 (X' k) := fun k => (AuxNs2796.aux_lem_16389 (AuxNs2796.aux_lem_16389 (h_step_22935 k)).2.1).2.1
  have h_step_32599 : ∀ k, AuxNs2909 (aux_sym_352 (X₁ k) (E k)) := fun k =>
    AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 _
      (AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.prodAssoc _ _ _).symm) _ (h_step_22935 k))
  have h_step_36880 : AuxNs2909 (fun ω k => (X₁ k ω, E k ω)) :=
    AuxNs207.aux_lem_24513 (aux_lem_5835 fun _ => AuxNs207.aux_lem_22755) _
      (AuxNs207.aux_lem_24513 (aux_lem_5835 fun _ => AuxNs207.aux_lem_18682 (Equiv.prodAssoc _ _ _).symm) _ hU)
  have h_step_16104 : ∀ k, AuxNs2909 (zmodFinsetDef_18 ch X₁ E X' k) :=
    (aux_iff_lem_1763.mp (of_zmod_lem_100 (ch := ch) X₁ E X' hU)).1
  have hA : ∀ k, aux_sym_34 (fun ω => (X₁ k ω, E k ω, X' k ω)) ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k)) ∧
      ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k)).aux_sym_181 = 0 := fun k =>
    ⟨aux_sym_34.mono ((J k.1).fix _ (h_step_16104 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [zmodFinsetDef_18, h.1, h.2.1, h.2.2],
      (J k.1).mean _ (h_step_16104 k)⟩
  have hB : ∀ k, aux_sym_34 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ∧
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)).aux_sym_181 = 0 := by
    intro k
    split_ifs with h
    · exact ⟨aux_sym_34.mono ((ζ' k.1 h).fix _ (h_step_13705 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.2.2,
        (ζ' k.1 h).mean _ (h_step_13705 k)⟩
    · exact ⟨aux_sym_34.mono ((J k.1).fix _ (h_step_30149 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.1,
        (J k.1).mean _ (h_step_30149 k)⟩
  have hC : ∀ k, aux_sym_34 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F)) ∧
      (if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F)).aux_sym_181 = 0 := by
    intro k
    split_ifs with h
    · exact ⟨aux_sym_34.mono ((AuxStruct302.aux_sym_8746 (w := w) ρ).fix _ (h_step_32599 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          simp only [aux_sym_352, e.1, e.2.1],
        (AuxStruct302.aux_sym_8746 (w := w) ρ).mean _ (h_step_32599 k)⟩
    · exact ⟨AuxNs207.aux_lem_18798 _, AuxNs207.aux_eq_zero_lem_312⟩
  have hAC : ∀ k, aux_sym_34 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F))).aux_sym_181 = 0 :=
    fun k => ⟨AuxNs5947.aux_sym_459 (hA k).1 (hC k).1, by rw [aux_sym_6440.aux_eq_lem_2289, (hA k).2, (hC k).2, add_zero]⟩
  have hBC : ∀ k, aux_sym_34 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F))).aux_sym_181 = 0 :=
    fun k => ⟨AuxNs5947.aux_sym_459 (hB k).1 (hC k).1, by rw [aux_sym_6440.aux_eq_lem_2289, (hB k).2, (hC k).2, add_zero]⟩
  have hcell := finset_eq_of_zmod_nnreal_lem_3 (w := w) (ch := ch) X₁ E h_step_36880 ρ
  have h_step_20499 : w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') =
      aux_sym_4518 Finset.univ fun k : σ × Fin N => (J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k) := rfl
  have aux_sym_4330 := (aux_sym_2044 h_step_51990 (fun k => ⟨(hA k).2, (hA k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  have aux_sym_8628 := (aux_sym_2044 h_step_51990 (fun k => ⟨(hB k).2, (hB k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  rw [hcell, h_step_20499, aux_sym_4330, aux_sym_8628, dist_finset_eq_lem_8 w.A h_step_51990 _ _ hAC hBC]
  calc ∑ k : σ × Fin N, dist ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k) ⊞₂
          (if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F)))
        ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
          (if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F))) ^ 2
        ≤ ∑ _k : σ × Fin N, δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k.1 ∈ ch
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            exact hδ k hk
          · have hr : zmodFinsetDef_18 ch X₁ E X' k = X₁ k := by
              funext ω
              simp only [zmodFinsetDef_18, hk, ↓reduceIte]
            simp only [hk, ↓reduceIte, ↓reduceDIte, hr, dist_self]
            norm_num
            exact aux_sym_6035
      _ = ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

end aux_sym_10207.AuxNs3689
