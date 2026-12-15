module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSub

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem abs_mem_lem_34 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι A) : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

theorem abs_eq_lem_496 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι A) : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end ConvexMeasureNs826

end PlacedTensorLiouville
