module

public import Proofs.Measure.MeasureMatrixTendsto17

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem aux_lem_2566 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, AuxStruct26.AuxNs457 𝒰 ι A) :
    AuxStruct26.AuxNs457 𝒰 ι (sSup s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.sup_id_eq_sSup]
  exact Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) fun A hA => h A hA
theorem aux_lem_10398 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, AuxStruct26.AuxNs457 𝒰 ι A) :
    AuxStruct26.AuxNs457 𝒰 ι (sInf s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.inf_id_eq_sInf]
  exact Finset.inf_induction (AuxStruct26.AuxNs457.top ι) (fun _ a _ b => a.inf b) fun A hA => h A hA
end aux_sym_3844

end aux_sym_4249
