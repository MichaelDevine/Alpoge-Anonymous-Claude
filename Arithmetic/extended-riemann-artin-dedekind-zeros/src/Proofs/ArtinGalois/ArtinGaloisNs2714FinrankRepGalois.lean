module

public import Proofs.ArtinGalois.ArtinGaloisNs2714DiffLt
public import Proofs.ArtinGalois.ArtinGaloisNs2714FinrankPrimeSpectrum

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem finrank_prop_of_rep_galois_lem (h : RepGaloisStruct) [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ f : ℂ → ℂ, IsDiffLtPred (zetaLseriesDef_10 ρ) (Module.finrank ℂ ρ.invariants) f := by
  obtain ⟨hex, core_arithmetic_eq_lem_7230⟩ := h K L V ρ
  choose P hP using hex
  obtain ⟨f, hfd, mvpoly_poly_tot_deg_le_lem_206⟩ := core_arithmetic_eq_lem_7230 P hP
  exact ⟨f, finrank_prop_of_prime_spectrum_rep_lem ρ P hP f hfd mvpoly_poly_tot_deg_le_lem_206⟩

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
