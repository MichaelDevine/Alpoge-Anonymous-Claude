import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisLocNs4

theorem ring (hP : PrimeSpectrumFinPlaceValStruct) (F : Type) [Field F] [NumberField F]
    (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have e : O = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F w.maximalIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    ext a
    rw [hO, hP F w.maximalIdeal a, NumberField.FinitePlace.mk_apply,
      NumberField.FinitePlace.norm_embedding_eq]
  subst e
  generalize w.maximalIdeal = l
  have coeff_ne_zero_of_val_lem := l.ne_bot
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ coeff_ne_zero_of_val_lem
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F l)
  refine ⟨hd, ?_⟩
  have : Finite (NumberField.RingOfIntegers F ⧸ l.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient coeff_ne_zero_of_val_lem
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal l.asIdeal _).toEquiv

theorem abs_le_lem_6 (h_eq_hyp_2486 : MatrixLinearNs2916) (h_step_hyp_20206 : ArtinGaloisNs1996) (h_step_hyp_18424 : WittSubspacePointsNs4) (M : ArtinGaloisNs80) (g : ℕ)
    (w : AbsoluteValue M.F ℝ) (hw : ∀ a, a ∈ (algebraMap M.O M.F).range ↔ w a ≤ 1)
    (hg : IsFinrankEventuallyPred M.F M.K g) : IsFinrankSurjAbsIffPred M.K g w := by
  obtain ⟨Γ⟩ := h_eq_hyp_2486 M
  obtain ⟨-, -, -, hconst, -⟩ := h_step_hyp_20206 M Γ
  obtain ⟨hgen, φ, hφ, IsPolyCoeffNatDegLePred6⟩ := h_step_hyp_18424 M Γ g hg
  refine ⟨Γ.V, M.PolynomialRingsStruct14, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, φ,
    fun a => (hconst a).trans (hw a), Γ.combinatorics_graph_eq_lem_462, ?_, hgen, ?_, IsPolyCoeffNatDegLePred6⟩
  · ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hm : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨b, rfl⟩ := (hconst a).1 hm
      have hf : f = ⟨_, Γ.base b⟩ := Subtype.ext (ha.symm.trans
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm)
      exact ⟨IsLocalRing.residue M.O b, by rw [hf, Γ.const b]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
      exact ⟨⟨_, Γ.base b⟩, ⟨algebraMap M.O M.F b,
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm⟩, Γ.const b⟩
  · rintro ⟨c, hc⟩
    exact hφ (hc ▸ isAlgebraic_algebraMap c)

end ArtinGaloisLocNs4

theorem ArtinGaloisLocNs4 : IsCoreArithmeticEqPred882 := by
  intro formHeight h_eq_hyp_2486 h_step_hyp_20206 h_step_hyp_18424 h_step_hyp_53692 F K _ _ _ _ w O 𝒜 g hO
  obtain ⟨h_step_hyp_16378, hfin⟩ := ArtinGaloisLocNs4.ring h_step_hyp_53692 F w O hO
  refine ⟨⟨h_step_hyp_16378, hfin⟩, fun hA hg => ?_⟩
  have h_eq_hyp_9734 : IsFunctionField F K := (((formHeight F K).1 g).1 hg).1
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have hw : ∀ a, a ∈ (algebraMap O F).range ↔ w.1 a ≤ 1 := fun a =>
    (⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩ : a ∈ (algebraMap O F).range ↔ a ∈ O).trans
      (hO a)
  exact ArtinGaloisLocNs4.abs_le_lem_6 h_eq_hyp_2486 h_step_hyp_20206 h_step_hyp_18424
    { O := O, F := F, K := K, function := h_eq_hyp_9734, artin_galois_iff_of_mvpoly_poly_lem_72 := 𝒜, atlas := hA } g w.1 hw hg

end Arithmetic2.SmoothCurve
