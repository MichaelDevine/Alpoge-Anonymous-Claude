import Proofs.AbelianHeights.CanonicalHeightsConvexMeasureLe
import Proofs.AbelianHeights.AbelianHeightsNs258IdealExistsPrime
import Proofs.ArtinGalois.ArtinGaloisNs2628IdealNormIdeal
import Proofs.MatrixLinear.MatrixLinearNs460ZmodPrime22
set_option autoImplicit false

theorem CanonicalHeights.P.artin_galois_eq_lem_9762 : CanonicalHeights.IsPrimeSpectrumIdealDiscrLePred2 := by
  intro K L _ _ N le MatrixLinearNs996 h
  letI : Algebra K L := (IntermediateField.inclusion le).toAlgebra
  refine CanonicalHeights.P.AbelianHeightsNs258.ideal_exists_of_prime_lem K L MatrixLinearNs996 AbelianHeightsNs446.F.MatrixLinearNs460.discr_finrank_le_of_prime_lem fun v c => ArtinGaloisNs2628.ideal_eq_lem (fun _ => rfl) v ?_
  rintro g ⟨E, a⟩
  refine h _ (AlgEquiv.ofRingEquiv (f := g.1) fun q => map_ratCast g.1 q) (fun m => c ?_) (fun x => g.2 x x.2) ⟨E.p, E.prime, E.e, E.above, fun z l => ?_⟩
  · have k : algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) N ∈ v.asIdeal := m
    rwa [map_natCast] at k
  · have k := a z l
    rw [pow_one] at k
    exact k
