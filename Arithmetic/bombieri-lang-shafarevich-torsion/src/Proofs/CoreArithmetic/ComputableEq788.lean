import Proofs.ArtinGalois.LLogHeightFinrank
import Proofs.ArtinGalois.ArtinGaloisNs2836DetSumExists

theorem ProjectiveVarieties.L.computable_eq_lem_788 : ProjectiveVarieties.C.PolynomialRingsStruct340 → ProjectiveVarieties.L.GaloisDiscrFinrankStruct → ProjectiveVarieties.L.IsDiscrFinrankCardExistsPred6 := fun o _ =>
  ⟨fun s => (1 + s.factorial + 2 + 1) * 4, ((o.val_fld_2690 _ _).2 (Computable.succ.comp ((o.val_fld_2690 _ _).2 ((o.val_fld_2690 _ _).2
    (Computable.const 1) ((o.val_fld_2690 _ _).2 Computable.id Computable.id).2.2.2).1 (Computable.const 2)).1)
      (Computable.const 4)).2.1, fun s _ _ _ _ _ _ _ _ p => ProjectiveVarieties.L.ArtinGaloisNs2836.ideal_exists_of_prime_lem o.hull s p⟩
