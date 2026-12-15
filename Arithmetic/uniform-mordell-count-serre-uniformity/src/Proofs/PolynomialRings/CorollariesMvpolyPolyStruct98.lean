module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Localization.Cardinality

@[expose] public section

namespace Corollaries

open Cardinal

private abbrev MvpolyPolyStruct98 (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial ℂ K)

private abbrev PolynomialRingsStruct84 (K : Type) [Field K] : Type :=
  AlgebraicClosure (MvpolyPolyStruct98 K)

private theorem polynomial_rings_eq_lem_346 (K : Type) [Field K] [Countable K] :
    #(PolynomialRingsStruct84 K) = #ℂ := by
  apply le_antisymm
  · calc #(PolynomialRingsStruct84 K)
        ≤ max #(MvpolyPolyStruct98 K) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = max #(MvPolynomial ℂ K) ℵ₀ := by rw [Cardinal.mk_fractionRing]
      _ ≤ max (#K ⊔ #ℂ ⊔ ℵ₀) ℵ₀ := max_le_max MvPolynomial.cardinalMk_le_max le_rfl
      _ = #ℂ := by
          have hK : #K ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
          simp [hK, Cardinal.aleph0_le_continuum]
  · let f : ℂ → PolynomialRingsStruct84 K := fun z ↦
      algebraMap (MvpolyPolyStruct98 K) (PolynomialRingsStruct84 K)
        (algebraMap (MvPolynomial ℂ K) (MvpolyPolyStruct98 K) (MvPolynomial.X z))
    have hf : Function.Injective f :=
      (algebraMap (MvpolyPolyStruct98 K) (PolynomialRingsStruct84 K)).injective.comp
        ((IsFractionRing.injective (MvPolynomial ℂ K) (MvpolyPolyStruct98 K)).comp
          MvPolynomial.X_injective)
    exact Cardinal.mk_le_of_injective hf

theorem polynomial_rings_lt_lem_30 : AbelianHeightsStruct92 := by
  intro K _ _ _
  have hM : ℵ₀ < #(PolynomialRingsStruct84 K) := by
    rw [polynomial_rings_eq_lem_346, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hM
    (Cardinal.eq.1 (polynomial_rings_eq_lem_346 K))
  exact ⟨e.toRingHom.comp (algebraMap K (PolynomialRingsStruct84 K))⟩

end Corollaries
