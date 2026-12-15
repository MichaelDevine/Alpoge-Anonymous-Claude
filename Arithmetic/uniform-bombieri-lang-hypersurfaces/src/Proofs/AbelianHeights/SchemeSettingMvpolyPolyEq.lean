module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq
import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module IsDedekindDomain

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

private lemma mvpoly_poly_eq_lem_568 {F : Type} [Field F] [Algebra ℚ F] (x : F) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 0)
        (mvpolyPolyDef_560.map (algebraMap (𝓞 ℚ) ℚ)) = x * (x - 1) := by
  simp [mvpolyPolyDef_560]

private lemma mvpoly_poly_eq_lem_1380 {F : Type} [Field F] [Algebra ℚ F] {x : F} (hx : x ≠ 0) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 1)
        (mvpolyPolyDef_560.map (algebraMap (𝓞 ℚ) ℚ)) = (x - 1) / x ^ 2 := by
  simp [mvpolyPolyDef_560]
  field_simp

private lemma val_ne_of_prime_spectrum_lem_2
    (core_arithmetic_eq_lem_15176 : schemesCurvesDef_468.IsWittMvpolyPropPred12 idealSchemeDef_44 mvpolyPolyDef_560)
    {F : Type} [Field F] [NumberField F] [Algebra ℚ F] {x : F} (hx : x ≠ 0)
    {w : HeightOneSpectrum (𝓞 F)}
    (hw : schemesCurvesDef_468.IsPrimeSpectrumIdealPropPred idealSchemeDef_44 ![1, x] w) :
    w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1 := by
  obtain ⟨b, -, -, hlt⟩ := hw mvpolyPolyDef_560 core_arithmetic_eq_lem_15176
  by_contra! coeff_ne_zero_of_val_lem
  obtain ⟨h1, h2⟩ := coeff_ne_zero_of_val_lem
  change Fin 2 at b
  fin_cases b
  · have e := mvpoly_poly_eq_lem_568 (F := F) x
    erw [e] at hlt
    rw [map_mul, h1, h2, mul_one] at hlt
    exact lt_irrefl _ hlt
  · have e := mvpoly_poly_eq_lem_1380 (F := F) hx
    erw [e] at hlt
    rw [map_div₀, map_pow, h1, h2, one_pow, div_one] at hlt
    exact lt_irrefl _ hlt

private lemma sum_le_of_abs_lem_24 {α : Type*} {p q : α → Prop} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hq : {a | q a}.Finite) (h : ∀ a, p a → q a) :
    (∑ᶠ (a : α) (_ : p a), f a) ≤ ∑ᶠ (a : α) (_ : q a), f a := by
  have hp : {a | p a}.Finite := hq.subset fun a ha => h a ha
  change (∑ᶠ (a : α) (_ : a ∈ {a | p a}), f a) ≤ ∑ᶠ (a : α) (_ : a ∈ {a | q a}), f a
  rw [finsum_mem_eq_finite_toFinset_sum f hp, finsum_mem_eq_finite_toFinset_sum f hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => hq.mem_toFinset.2 (h a (hp.mem_toFinset.1 ha))) fun a _ _ => hf a

theorem abelian_heights_ne_zero_lem_134 : IsArtinGaloisEqPred1418 := by
  classical
  intro core_arithmetic_eq_lem_15176 F _ _ inst x hx0 hx1
  have h_step_hyp_8388 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    refine (Corollaries.primeSpectrumFinPlaceValDef x ∪ Corollaries.primeSpectrumFinPlaceValDef (x - 1)).finite_toSet.subset ?_
    intro v hv'
    rcases hv' with h | h
    · exact Finset.mem_union_left _ ((Corollaries.val_iff_of_prime_spectrum_lem_14 hx0).2 h)
    · exact Finset.mem_union_right _ ((Corollaries.val_iff_of_prime_spectrum_lem_14 h_step_hyp_8388).2 h)
  have hsum := sum_le_of_abs_lem_24 (f := fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) (fun _ => Real.log_natCast_nonneg _) hS
      (p := fun w => schemesCurvesDef_468.IsPrimeSpectrumIdealPropPred idealSchemeDef_44 ![1, x] w)
      fun w hw => val_ne_of_prime_spectrum_lem_2 core_arithmetic_eq_lem_15176 hx0 hw
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  unfold SchemesCurvesNs610.idealDef_112 AbcStatement.logarithmicRadical
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end Arithmetic2.V.SchemeSetting
