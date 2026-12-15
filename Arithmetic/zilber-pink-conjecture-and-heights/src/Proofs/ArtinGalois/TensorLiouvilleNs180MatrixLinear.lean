import Proofs.ArtinGalois.TensorLiouvilleNs180ArtinGaloisLe
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.ArtinGalois.FArtinGalois2266

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open IntermediateField

theorem IsMatrixLinearPropPred (val_lt_lem_128 : IsFinrankExistsPred106) (abs_subset_lem : F.IsAbsMemPred16) (S : WittSubspaceNs1120) : IsAbelianHeightsLtPred4 := artin_galois_prop_lem_2658 fun D C x hx i j => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : WittSubspaceNs1120, S.C D = C := ⟨⟨Function.update S.C D C⟩, Function.update_self D C S.C⟩
  have := adjoin.finiteDimensional ((S.C D).base 3 three_pos dvd_rfl).2.isIntegral
  refine isIntegral_trans (A := ℚ⟮(S.C D).ζ 3⟯) _ (IsAlgebraic.isIntegral ((MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 ℚ⟮(S.C D).ζ 3⟯.toSubfield
    (Module.finBasis ℚ ℚ⟮(S.C D).ζ 3⟯).equivFun.injective.countable).2.1 _
    (((abs_subset_lem D).1.image fun y => (S.C D).θ 3 y i / (S.C D).θ 3 y j).mono ?_)))
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := (S.C D).ex 3 σ three_pos dvd_rfl (f _ (mem_adjoin_simple_self ℚ _))
  obtain ⟨x', u, m, c⟩ := a x hx.1
  exact ⟨x', ((abs_subset_lem D).2.1 x' (b _ _ _ m c).2.1).2 ((val_lt_lem_128 S D σ x x' u m).1.trans (((abs_subset_lem D).2.1 x hx.1).1 hx)),
    (artin_galois_eq_lem_1270 (b _ _ _ m c).2.2 i j).trans (map_div₀ σ _ _).symm⟩

end PureShimura.TensorLiouvilleNs180
