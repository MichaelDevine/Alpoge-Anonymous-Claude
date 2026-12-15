module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem abs_mem_lem_34 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι A) :
    CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (sSup s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.sup_id_eq_sSup]
  exact Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) fun A hA => h A hA
theorem abs_eq_lem_496 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι A) :
    CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (sInf s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.inf_id_eq_sInf]
  exact Finset.inf_induction (CoreArithmeticNs170.ConvexMeasureNs104.top ι) (fun _ a _ b => a.inf b) fun A hA => h A hA
end ConvexMeasureNs826

end PlacedTensorLiouville
