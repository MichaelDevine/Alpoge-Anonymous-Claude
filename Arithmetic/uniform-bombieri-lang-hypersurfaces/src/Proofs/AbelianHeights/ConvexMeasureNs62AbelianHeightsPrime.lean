module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField

theorem abelian_heights_prop_of_prime_spectrum_ideal_lem_6 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a : F →+* L) (w : HeightOneSpectrum (𝓞 L)) (P : HeightOneSpectrum (𝓞 F))
    (h_supp_mem_hyp_66 : ∀ x : 𝓞 F, x ∈ P.asIdeal ↔ w.valuation L (a x) < 1) (x : F) :
    (primeSpectrumIdealPrimeSpectrumDef (F := ℚ) w : ℤ) * valPrimeSpectrumDef_6 P x =
      (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * valPrimeSpectrumDef_6 w (a x) := by
  let := a.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hlo : w.asIdeal.LiesOver P.asIdeal := by
    refine ⟨Ideal.ext fun y => ?_⟩
    rw [h_supp_mem_hyp_66 y, Ideal.under_def, Ideal.mem_comap,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    rfl
  have zmodDef_48 := HeightOneSpectrum.valuation_liesOver L P w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot] at zmodDef_48
  have h_step_hyp_6498 : w.asIdeal.ramificationIdx (𝓞 ℚ) =
      P.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower _ _
  have hax : algebraMap F L x = a x := rfl
  unfold valPrimeSpectrumDef_6 primeSpectrumIdealPrimeSpectrumDef
  rw [← hax, ← zmodDef_48, WithZero.log_pow, h_step_hyp_6498]
  push_cast
  simp only [nsmul_eq_mul]
  ring

end Corollaries.ConvexMeasureNs62
