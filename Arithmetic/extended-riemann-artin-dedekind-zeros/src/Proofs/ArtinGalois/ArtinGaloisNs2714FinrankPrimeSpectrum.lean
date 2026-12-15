module

public import Proofs.ArtinGalois.ArtinGaloisNs2714DiffLt
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealNormIdealPart2

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem finrank_prop_of_prime_spectrum_rep_lem [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsPrimeSpectrumRepPropPred ρ v (P v)) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (mvpoly_poly_tot_deg_le_lem_206 : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) :
    IsDiffLtPred (zetaLseriesDef_10 ρ) (Module.finrank ℂ ρ.invariants) f := by
  refine ⟨hf, fun s hs => ?_⟩
  have h2 := (mvpoly_poly_tot_deg_le_lem_206 s hs).unique (CoreArithmeticNs70.ideal_norm_ideal_eq_of_prime_spectrum_rep_lem ρ P hP hs)
  have coeff_ne_zero_of_val_lem : (s - 1) ^ Module.finrank ℂ ρ.invariants ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_)
    rw [h] at hs
    simp at hs
  rwa [div_eq_iff coeff_ne_zero_of_val_lem] at h2

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
