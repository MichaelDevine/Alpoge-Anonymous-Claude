module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
import Proofs.Galois.GaloisNumberFieldDist6
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureZmodPrimeEq51
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Finset.NnrealFinsetCardEq5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

theorem finset_eq_lem_37 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i)) (hf : ∀ i, aux_sym_34 (X i) (y i))
    {ν' : Type} [Fintype ν'] (e : ν' ≃ ν) : aux_sym_4518 Finset.univ (y ∘ e) = aux_sym_4518 Finset.univ y := by
  have hI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  haveI := w.toExt.aux_lem_6289
  obtain ⟨K, hK, h_step_15471, -⟩ := aux_mem_lem_1470 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hm := hK.eq_of_finset_lem_98 e.toEmbedding (t := Finset.univ) (u := y) (fun i _ => h_step_15471 (e i))
  rw [Finset.map_univ_equiv] at hm
  exact hm.symm


theorem sum_eq_lem_800 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i)) (hy' : ∀ i, AuxNs3846 (y' i))
    (hf : ∀ i, aux_sym_34 (X i) (y i)) (hf' : ∀ i, aux_sym_34 (X i) (y' i)) :
    aux_sym_6129 (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ y') = ∑ i, aux_sym_6129 (y i) (y' i) := by
  have hI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  haveI := w.toExt.aux_lem_6289
  obtain ⟨-, -, hip, -⟩ := dist_finset_eq_lem_9 (W := w.W) (Z' := fun _ : aux_sym_1797 => ()) hI
    (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 hI.1)) (fun i => aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs99.aux_lem_5474 w.toAuxStruct6 (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y') (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)
    (y := 0) (y' := 0) (AuxNs423.aux_sym_10174 _) (AuxNs423.aux_sym_10174 _)
  simpa [aux_sym_6129] using hip


theorem dist_finset_eq_lem_5 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, AuxNs3846 (y i)) (hy' : ∀ i, AuxNs3846 (y' i))
    (hf : ∀ i, aux_sym_34 (X i) (y i)) (hf' : ∀ i, aux_sym_34 (X i) (y' i)) :
    dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ y') ^ 2 = ∑ i, dist (y i) (y' i) ^ 2 :=
  aux_sym_9833.Field.AuxNs305.dist_finset_eq_lem_8 w.toAuxStruct6 (aux_iff_lem_1763.mp hX).2 y y' (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)


end aux_sym_10207.AuxNs205
