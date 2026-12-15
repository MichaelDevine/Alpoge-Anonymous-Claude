import Proofs.WittSubspace.ArtinGaloisNs928ArtinGaloisNs2818
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.TensorLiouville.CoreArithmeticNs2694ConvexMeasure2

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs928.CoreArithmeticNs2694

theorem matrix_linear_exists_lem_198 : ArtinGaloisNs928.IsExpMonoSuppEventuallyPred := by
  intro Ω R _ _ _ _
  refine ⟨fun A q hY h => linear_recurrence_exists_lem A q hY h, fun ι _ y f h => ?_⟩
  obtain ⟨T, hT⟩ := witt_subspace_eq_lem_48 (Ω := Ω) y f fun hf O hO hlt => by
    have pos : (⊥ : O.ValueGroup) < O.valuation f :=
      lt_of_le_of_lt bot_le (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hf))
    exact absurd (h O hO) (not_le.2 ((Finset.sup_lt_iff pos).2 fun i _ => hlt i))
  exact ⟨T, fun O => hT O _ _ (UniformBounds.artin_galois_le_lem_100 _ O) (fun c m => UniformBounds.val_le_lem_190 (fun c : T => algebraMap Ω R c) O ⟨c, m⟩)
    (UniformBounds.val_le_lem_300 O y)⟩

end ArtinGaloisNs928.CoreArithmeticNs2694
