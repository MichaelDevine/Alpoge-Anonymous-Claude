module
public import Proofs.Measure.MeasureGaloisNumberField207
public import Proofs.Measure.MeasureGaloisNumberField197
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs404.GaloisNumberFieldNs61

open aux_sym_9833 aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_alg_hom_nnreal_lem_16 {w : AuxNs1686 L} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) {sc : AuxStruct286} {q : τ → ℕ} [∀ β, NeZero (q β)] {a : τ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ β, w.AuxNs3532 sc (q β) (a β)) {R D ε : ℝ} (h : AuxNs1108 w (fun α => J (e α)) R D ε) :
    AuxNs1108 w J R D ε := by
  classical
  intro X hX
  have hX' : AuxNs2909 fun o (α : σ) => X (e α) o :=
    aux_lem_17925 hX (Equiv.piCongrLeft' (fun β => aux_sym_8728 w.D (q β)) e.symm)
  have h_step_20499 : w.algHomNnrealFinsetDef J X = w.algHomNnrealFinsetDef (fun α => J (e α)) (fun α => X (e α)) := by
    have : w.W.IsDense := w.toExt.aux_lem_6289
    obtain ⟨h_step_45997, hXI⟩ := (aux_iff_lem_1763 (E := X)).mp hX
    have aux_sym_4296 := AuxNs1686.aux_lem_27160 w J X h_step_45997
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hXI (x := fun β => w.aux_sym_8035 (J β) (X β))
      fun β => ⟨(aux_sym_4296.1 β).2, (aux_sym_4296.1 β).1⟩
    have aux_sym_5060 := eq_of_finset_lem_402 hK e.toEmbedding Finset.univ
      (u := fun β => w.aux_sym_8035 (J β) (X β)) fun i _ => hmem i
    rw [Finset.map_univ_equiv] at aux_sym_5060
    unfold AuxNs1686.algHomNnrealFinsetDef
    exact aux_sym_5060
  rw [h_step_20499, ← Fintype.card_congr e]
  exact h _ hX'

end aux_sym_10207.AuxNs404.GaloisNumberFieldNs61
