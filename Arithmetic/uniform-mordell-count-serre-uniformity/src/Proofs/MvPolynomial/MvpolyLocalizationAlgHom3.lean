module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries2
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Localization.Cardinality

@[expose] public section

namespace AuxNs3019

open Cardinal

private abbrev mvpolyLocalizationComplexDef (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial ℂ K)

private abbrev auxDef_2062 (K : Type) [Field K] : Type :=
  AlgebraicClosure (mvpolyLocalizationComplexDef K)

private theorem complex_eq_lem_40 (K : Type) [Field K] [Countable K] :
    #(auxDef_2062 K) = #ℂ := by
  apply le_antisymm
  · calc #(auxDef_2062 K)
        ≤ max #(mvpolyLocalizationComplexDef K) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = max #(MvPolynomial ℂ K) ℵ₀ := by rw [Cardinal.mk_fractionRing]
      _ ≤ max (#K ⊔ #ℂ ⊔ ℵ₀) ℵ₀ := max_le_max MvPolynomial.cardinalMk_le_max le_rfl
      _ = #ℂ := by
          have hK : #K ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
          simp [hK, Cardinal.aleph0_le_continuum]
  · let f : ℂ → auxDef_2062 K := fun z ↦
      algebraMap (mvpolyLocalizationComplexDef K) (auxDef_2062 K)
        (algebraMap (MvPolynomial ℂ K) (mvpolyLocalizationComplexDef K) (MvPolynomial.X z))
    have hf : Function.Injective f :=
      (algebraMap (mvpolyLocalizationComplexDef K) (auxDef_2062 K)).injective.comp
        ((IsFractionRing.injective (MvPolynomial ℂ K) (mvpolyLocalizationComplexDef K)).comp
          MvPolynomial.X_injective)
    exact Cardinal.mk_le_of_injective hf

theorem aux_lem_4394 : ringHomComplexDef_16 := by
  intro K _ _ _
  have hM : ℵ₀ < #(auxDef_2062 K) := by
    rw [complex_eq_lem_40, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hM
    (Cardinal.eq.1 (complex_eq_lem_40 K))
  exact ⟨e.toRingHom.comp (algebraMap K (auxDef_2062 K))⟩

end AuxNs3019
