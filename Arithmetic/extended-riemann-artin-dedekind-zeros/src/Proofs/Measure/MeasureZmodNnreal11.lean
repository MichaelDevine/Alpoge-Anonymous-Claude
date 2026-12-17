module
public import Proofs.Measure.MeasureZmodNnreal9
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureNnrealFinsetEq2
public import Proofs.Metric.DistNnrealFinset16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3689

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207 aux_sym_10207.AuxNs207

variable {w : AuxNs1686} {sc : AuxStruct286} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' aux_sym_9563 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

theorem aux_lem_20868 {Γ Δ : Type} {A : aux_sym_1797 → Γ} (f : Γ → Δ) {y : w.A.M.F} (h : aux_sym_34 (fun o => f (A o)) y) :
    aux_sym_34 A y := by
  intro g hg
  refine h g (funext fun o => ?_)
  have h2 : A (g.1.symm o) = A o := congrFun hg o
  show f (A (g.1.symm o)) = f (A o)
  rw [h2]

theorem finset_lem_28 {τ τ₁ τ₀ : Type} [Fintype τ] [DecidableEq τ] [Fintype τ₁]
    [DecidableEq τ₁] [Fintype τ₀] [DecidableEq τ₀] (e : τ ≃ τ₁ ⊕ τ₀) {Γ : τ → Type} [∀ α, Fintype (Γ α)]
    (A : aux_sym_1797 → ∀ α, Γ α) (hA : AuxNs2909 A) (u : τ → w.A.M.F)
    (hu : ∀ α, aux_sym_34 (fun o => A o α) (u α) ∧ (u α).aux_sym_181 = 0) :
    aux_sym_4518 Finset.univ u =
      aux_sym_4518 Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ aux_sym_4518 Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53)
    ((aux_iff_lem_1763 (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨aux_lem_17726 (hu α).2, (hu α).1⟩)
  rw [h_step_11735.finset_eq_lem_158 e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact finset_eq_lem_92 h_step_11735 (u := u ∘ e.symm) (fun s => hmem _)

theorem finset_mem_of_zmod_nnreal_lem {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → ZmodDistLogStruct2 w sc (q' α) (a α)) (Z : aux_sym_1797 → AuxNs4588.aux_sym_5188 N ch q q')
    (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
    (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)) (hU : AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (hch : ∀ k (hk : k.1 ∈ ch) ω, X' k ω = (Z ω).1 ⟨k, hk⟩)
    (hoff : ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩) :
    (AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302)
        (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302)).Y Z =
      aux_sym_4518 Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k) := by
  have hc := ((aux_iff_lem_1763 (E := fun k ω => (X₁ k ω, E k ω, X' k ω))).1 hU).1
  have hX' : ∀ k, AuxNs2909 (X' k) := fun k => AuxNs2909.comp (AuxNs2909.comp (hc k) aux_lem_22134) aux_lem_22134
  have hX₁ : ∀ k, AuxNs2909 (X₁ k) := fun k => AuxNs2909.comp (hc k) aux_lem_22755
  let e : σ × Fin N ≃ {k : σ × Fin N // k.1 ∈ ch} ⊕ {k : σ × Fin N // k.1 ∉ ch} :=
    (Equiv.sumCompl fun k : σ × Fin N => k.1 ∈ ch).symm
  have hsplit := finset_lem_28 e (fun o k => (X₁ k o, E k o, X' k o)) hU
    (fun k => if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) (fun k => by
      by_cases h : k.1 ∈ ch
      · simp only [dif_pos h]
        exact ⟨aux_lem_20868 (fun t : ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) => t.2.2)
          ((ζ' k.1 h).toAuxStruct302.fix _ (hX' k)), (ζ' k.1 h).toAuxStruct302.mean _ (hX' k)⟩
      · simp only [dif_neg h]
        exact ⟨aux_lem_20868 (fun t : ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) => t.1)
          ((J k.1).fix _ (hX₁ k)), (J k.1).mean _ (hX₁ k)⟩)
  rw [hsplit]
  show aux_sym_4518 Finset.univ (fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302.Y (fun o => (Z o).1 k)) ⊞₂
      aux_sym_4518 Finset.univ (fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302.Y (fun o => (Z o).2 k)) = _
  congr 1
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_pos i.2]
    have hx : (fun o => (Z o).1 i) = X' i.1 := funext fun o => (hch i.1 i.2 o).symm
    rw [hx]
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_neg i.2]
    have hx : (fun o => (Z o).2 i) = X₁ i.1 := funext fun o => (hoff i.1 i.2 o).symm
    rw [hx]
    rfl

end aux_sym_10207.AuxNs3689
