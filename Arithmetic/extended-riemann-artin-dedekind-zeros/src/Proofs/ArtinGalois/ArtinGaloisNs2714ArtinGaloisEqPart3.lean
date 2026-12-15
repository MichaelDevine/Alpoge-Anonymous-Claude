module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinZeroOrder
public import Proofs.ArtinGalois.ArtinGaloisNs2714FinrankPrimeSpectrum
public import Proofs.ArtinGalois.ArtinGaloisNs2714FinrankRepGalois
public import Proofs.ComplexAnalytic.ArtinGaloisNs2714ComplexAnalyticEq
public import Proofs.CoreArithmetic.ArtinGaloisNs2714CoreArithmetic1114
public import Proofs.ArtinGalois.ArtinGaloisNs2714Rep12
public import Proofs.ArtinGalois.ArtinGaloisNs2714ArtinGaloisRep
public import Proofs.ArtinGalois.ArtinGaloisNs2714MatrixZmod34
public import Proofs.ArtinGalois.ArtinGaloisRestrictNsRestrictArtinGaloisMem

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

theorem artin_galois_eq_lem_4518 (h : RepGaloisStruct) : ArtinZeroOrderRepresentationExists := by
  intro K L _ _ _ _ _ _ s₀ _
  classical
  let N : RepStruct (L ≃ₐ[K] L) := fun V _ _ _ ρ =>
    (analyticOrderAt (Classical.choose (finrank_prop_of_rep_galois_lem h ρ)) s₀).toNat
  have hN : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V) (f : ℂ → ℂ),
      IsDiffLtPred (zetaLseriesDef_10 ρ) (Module.finrank ℂ ρ.invariants) f →
        analyticOrderAt f s₀ = (N V ρ : ℕ∞) := by
    intro V _ _ _ ρ f hf
    have h1 := Classical.choose_spec (finrank_prop_of_rep_galois_lem h ρ)
    rw [complex_analytic_eq_lem_724 hf h1]
    exact (ENat.coe_toNat (analytic_order_ne_lem h1 s₀)).symm
  have matrix_linear_le_lem_250 : IsRepEqPred N := by
    refine ⟨?_, ?_⟩
    · intro V V' _ _ _ _ _ _ ρ ρ' ⟨e⟩
      obtain ⟨hc, hm⟩ := finrank_eq_of_rep_lem ρ ρ' e
      have key : ∀ f, IsDiffLtPred (zetaLseriesDef_10 ρ) (Module.finrank ℂ ρ.invariants) f →
          IsDiffLtPred (zetaLseriesDef_10 ρ') (Module.finrank ℂ ρ'.invariants) f := fun f hf => by
        rw [hc, hm] at hf
        exact hf
      have h2 := hN V' ρ' _ (key _ (Classical.choose_spec (finrank_prop_of_rep_galois_lem h ρ)))
      change (analyticOrderAt (Classical.choose (finrank_prop_of_rep_galois_lem h ρ)) s₀).toNat = N V' ρ'
      rw [h2, ENat.toNat_coe]
    · intro V W _ _ _ _ _ _ ρ σ
      have h1 := Classical.choose_spec (finrank_prop_of_rep_galois_lem h ρ)
      have h2 := Classical.choose_spec (finrank_prop_of_rep_galois_lem h σ)
      obtain ⟨hc, hm⟩ := finrank_eq_of_rep_lem_4 ρ σ
      have h3 : IsDiffLtPred (zetaLseriesDef_10 (ρ.prod σ)) (Module.finrank ℂ (ρ.prod σ).invariants)
          (Classical.choose (finrank_prop_of_rep_galois_lem h ρ) * Classical.choose (finrank_prop_of_rep_galois_lem h σ)) := by
        rw [hc, hm]
        exact core_arithmetic_prop_lem_1114 h1 h2
      have h4 := hN (V × W) (ρ.prod σ) _ h3
      rw [analyticOrderAt_mul (h1.1.analyticAt s₀) (h2.1.analyticAt s₀), hN V ρ _ h1,
        hN W σ _ h2] at h4
      exact_mod_cast h4.symm
  obtain ⟨W, _, _, _, τ, hτ⟩ := RepFinrankStruct matrix_linear_le_lem_250
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro V _ _ _ ρ P hP f hf mvpoly_poly_tot_deg_le_lem_206
    rw [hN V ρ f (finrank_prop_of_prime_spectrum_rep_lem ρ P hP f hf mvpoly_poly_tot_deg_le_lem_206), hτ]
  · intro M Z IsConvexMeasureExistsPred82 h_step_hyp_9294
    rw [hN _ _ Z (rep_finrank_prop_of_dedekind_zeta_galois_lem M Z IsConvexMeasureExistsPred82 h_step_hyp_9294), hτ, rep_finrank_eq_lem]

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
