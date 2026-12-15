module
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightExists
public import Proofs.WittSubspace.Bounded2CardSumLe

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Module

theorem core_arithmetic_eq_lem_9868 : IsLogHeightFinrankNcardExistsPred := by
  intro d J
  obtain ⟨k, hk⟩ := Arithmetic2.V.Bounded2.witt_subspace_eq_lem_2220 d J
  refine ⟨k, fun F _ _ hF => ?_⟩
  obtain ⟨hfin, hcard⟩ := hk F hF
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hcard

end Arithmetic2.PolynomialRingsNs518
