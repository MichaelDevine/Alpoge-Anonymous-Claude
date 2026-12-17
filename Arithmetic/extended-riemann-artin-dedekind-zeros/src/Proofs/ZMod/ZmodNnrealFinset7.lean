module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodNnrealDefs
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.ZmodNnrealNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem of_zmod_nnreal_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ}
    [∀ α, NeZero (q α)] (N : ℕ) {a : τ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α))
    (X : aux_sym_1797 → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : AuxNs2909 X) :
    (AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o i α => X o (α, i)) =
      w.zmodNnrealDef_11 N J (fun k ω => X ω k) := by
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : τ × Fin N, AuxNs3846 ((J k.1).toAuxStruct96.toAuxStruct302.Y fun ω => X ω k) ∧
      aux_sym_34 (fun ω => X ω k) ((J k.1).toAuxStruct96.toAuxStruct302.Y fun ω => X ω k) := fun k =>
    ⟨aux_lem_25551 w.A.prod ((J k.1).toAuxStruct96.toAuxStruct302.mean _ (hU k)), (J k.1).toAuxStruct96.toAuxStruct302.fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hI hx
  have hp := hK.finset_eq_lem_2 hmem
  have hc := hK.eq_of_finset_lem_68 (s := Finset.univ) (t := Finset.univ)
    (u := fun (α : τ) (i : Fin N) => (J α).toAuxStruct96.toAuxStruct302.Y fun ω => X ω (α, i))
    (fun α _ i _ => hmem (α, i))
  exact (hp.trans hc).symm

end aux_sym_10207.AuxNs200.AuxNs1625.ZmodNnrealNs3

end
