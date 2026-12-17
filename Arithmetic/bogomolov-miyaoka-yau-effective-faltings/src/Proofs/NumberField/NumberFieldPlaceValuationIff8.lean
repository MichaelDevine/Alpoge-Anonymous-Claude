import Proofs.Scheme.MeasureIntegralSchemeDefs

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open NumberField

namespace AuxNs621

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E]

theorem aux_lem_556 (v : FinitePlace E) (a : E) : a ∈ aux_decl_65 v ↔ v a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  rfl

theorem ne_of_place_lem_2 (v : FinitePlace E) : aux_decl_65 v ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have h1 : v (algebraMap (𝓞 E) E x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (K := E) (v := v.maximalIdeal) x).mpr hx
  have aux_sym_8036 : algebraMap (𝓞 E) E x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx0
  have h2 : (algebraMap (𝓞 E) E x)⁻¹ ∈ aux_decl_65 v := by rw [h]; trivial
  rw [aux_lem_556, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.mpr aux_sym_8036)] at h2
  exact absurd h1 (not_lt.mpr h2)

theorem aux_lem_19358 (O : ValuationSubring E) (x : 𝓞 E) : (x : E) ∈ O := by
  have aux_sym_6589 := Valuation.valuationSubring.integers (v := O.valuation)
  have hi : IsIntegral O.valuation.valuationSubring (x : E) :=
    (RingOfIntegers.isIntegral_coe x).tower_top
  exact O.mem_of_valuation_le_one _ (aux_sym_6589.mem_of_integral hi)

theorem aux_lem_242 (O : ValuationSubring E) (y : O) (hy : y ∉ IsLocalRing.maximalIdeal O) :
    (y : E)⁻¹ ∈ O := by
  have hu : IsUnit y := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hy
  have h1 : O.valuation (y : E) = 1 := (O.valuation_eq_one_iff y).mp hu
  apply O.mem_of_valuation_le_one
  rw [map_inv₀, h1, inv_one]

theorem aux_lem_23519 (O : ValuationSubring E) (hO : O ≠ ⊤) : ∃ v : FinitePlace E, aux_decl_65 v = O := by
  let f : 𝓞 E →+* O := (algebraMap (𝓞 E) E).codRestrict O (fun x => aux_lem_19358 O x)
  let P' : Ideal (𝓞 E) := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hP' : P' ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have aux_sym_9715 : f b ∉ IsLocalRing.maximalIdeal O := by
      intro hm
      have h_step_29513 : b ∈ P' := hm
      rw [hbot] at h_step_29513
      exact aux_sym_989 ((Submodule.mem_bot _).mp h_step_29513)
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (aux_lem_19358 O a) (aux_lem_242 O (f b) aux_sym_9715)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P', inferInstance, hP'⟩
  refine ⟨FinitePlace.mk P, ?_⟩
  have hball : aux_decl_65 (FinitePlace.mk P) = (P.valuation E).valuationSubring := by
    simp only [aux_decl_65, FinitePlace.maximalIdeal_mk]
  rw [hball, ← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hO
  intro y hy
  rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hy
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P y hy
  have hd : f d ∉ IsLocalRing.maximalIdeal O := d.2
  have aux_sym_6653 : (d : 𝓞 E) ≠ 0 := fun h => d.2 (h ▸ P.asIdeal.zero_mem)
  have aux_sym_8036 : algebraMap (𝓞 E) E d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr aux_sym_6653
  have hy' : y = algebraMap (𝓞 E) E n * (algebraMap (𝓞 E) E d)⁻¹ := by
    rw [← hnd, mul_inv_cancel_right₀ aux_sym_8036]
  rw [hy']
  exact O.mul_mem _ _ (aux_lem_19358 O n) (aux_lem_242 O (f d) hd)

end AuxNs621

theorem AuxNs621 : auxDef_13459 := fun _ _ _ =>
  ⟨AuxNs621.aux_lem_556, fun O => ⟨AuxNs621.aux_lem_23519 O, fun ⟨v, aux_sym_6589⟩ => aux_sym_6589 ▸ AuxNs621.ne_of_place_lem_2 v⟩⟩

end aux_sym_5167.AuxNs6225.aux_sym_956
