module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureZmodFilter11
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3571

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem of_nnreal_lem_233 (w : aux_sym_9833.AuxNs1686) {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ φ, w.AuxNs3805 sc q (a φ)) :
    aux_sym_7087 (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun φ => (J φ).toAuxStruct96.toAuxStruct302))
      (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1) 0 := by
  classical
  intro X hX
  set V : σ × Fin (r + 1) → aux_sym_1797 → ZMod q := fun α o => X o α
  obtain ⟨hV, h_step_23585⟩ := aux_iff_lem_1763.1 (show AuxNs2909 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := aux_mem_lem_1470 h_step_23585 (x := fun α => (J α.1).toAuxStruct96.toAuxStruct302.Y (V α))
    (fun α => ⟨aux_lem_25551 w.A.prod ((J α.1).toAuxStruct96.toAuxStruct302.mean _ (hV α)), (J α.1).toAuxStruct96.toAuxStruct302.fix _ (hV α)⟩)
  have e : (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun φ => (J φ).toAuxStruct96.toAuxStruct302)).Y X =
      (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1).Y X := by
    show (aux_sym_4518 Finset.univ fun l : Fin (r + 1) => ((r - (l : ℕ) : ℕ) : ℝ≥0) •
        aux_sym_4518 Finset.univ fun φ : σ => (J φ).toAuxStruct96.toAuxStruct302.Y (V (φ, l))) =
      aux_sym_4518 Finset.univ fun α : σ × Fin (r + 1) =>
        (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0) • (J α.1).toAuxStruct96.toAuxStruct302.Y (V α)
    simp only [add_zero]
    have hu : ∀ α : σ × Fin (r + 1), ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) • (J α.1).toAuxStruct96.toAuxStruct302.Y (V α) ∈ 𝒦 :=
      fun α => hK.smul _ _ (hmem α)
    rw [hK.finset_eq_lem_158 (Equiv.prodComm (Fin (r + 1)) σ).toEmbedding hu
      (fun α hα => absurd ⟨(Equiv.prodComm (Fin (r + 1)) σ).symm α,
        (Equiv.prodComm (Fin (r + 1)) σ).apply_symm_apply α⟩ hα),
]
    refine Eq.symm ((hK.finset_eq_lem_2 (τ := σ)
      (w := fun p : Fin (r + 1) × σ => ((r - (p.1 : ℕ) : ℕ) : ℝ≥0) • (J p.2).toAuxStruct96.toAuxStruct302.Y (V (p.2, p.1)))
      (fun p => hu (p.2, p.1))).trans ?_)
    congr 1
    funext l
    exact (aux_sym_4249.aux_sym_1256.aux_sym_670 ((r - (l : ℕ) : ℕ) : ℝ≥0) Finset.univ
      fun φ : σ => (J φ).toAuxStruct96.toAuxStruct302.Y (V (φ, l))).symm
  rw [e, dist_self]

end aux_sym_10207.AuxNs259.AuxNs3571
