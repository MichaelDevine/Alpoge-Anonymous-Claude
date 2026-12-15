module
public import Proofs.WittSubspace.HeightsInfPlaceFin
public import Proofs.ArtinGalois.PolynomialRingsNs518WittSubspaceEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Heights

open NumberField

theorem fin_place_eq_lem_46 : FinPlaceFinrankLogStruct8 := fun F L _ _ _ _ _ _ _ x hx => by
  simpa only [FinitePlace.coe_apply] using
    Arithmetic2.PolynomialRingsNs518.ArtinGaloisNs2032.fin_place_finite_of_finrank_lem (K := F) (L := L) x hx

end Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
