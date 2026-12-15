import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionIdealExists64
import Proofs.ArtinGalois.DeductionEqPrimeSpectrum
import Proofs.ArtinGalois.DeductionArtinGaloisLe
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart4
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart10

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_exists_of_ideal_lem (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / idealCardIdealDef K M p ≤ localIndex K M p k) ∧
      (¬ IsInfPlaceIdealIdealExistsPred K M p → ∀ k, Module.finrank K M / idealCardIdealDef K M p ≤ localIndex K M p k) := by
  refine ⟨?_, fun hunr k => Local2.finrank_le_of_ideal_lem p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := Local2.artin_galois_le_lem_1458 (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ Local2.IsAbsExistsPred168 K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, Local2.artin_galois_eq_of_galois_lem_30]
    rfl
  have h1 := (Local2.ideal_ne_zero_of_prime_spectrum_lem_2 (M := M) v k (Local2.IsAbsExistsPred168 K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), Local2.ideal_finrank_eq_lem hcyc] at h1
  exact h1

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
