module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Finset.NnrealFinset20
public import Proofs.Measure.MeasureTendstoNhdsEqZero2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem aux_lem_21799 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : aux_sym_1797 → Γ} {T' : aux_sym_1797 → Δ}
    (hT : AuxNs2909 (aux_sym_352 T T')) {A B : Set h.W.M.F} (hA : ∀ y ∈ A, aux_sym_34 T y) (hB : ∀ z ∈ B, aux_sym_34 T' z) :
    AuxNs2807 h A B := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := AuxNs6234.aux_lem_24768 (AuxNs1266.aux_lem_29603 hT)
  exact ⟨g, I, I', hd, fun y hy => ((hA y hy).smul g).aux_sym_7447 hI, fun z hz => ((hB z hz).smul g).aux_sym_7447 hI'⟩

end aux_sym_10207.AuxNs2966
