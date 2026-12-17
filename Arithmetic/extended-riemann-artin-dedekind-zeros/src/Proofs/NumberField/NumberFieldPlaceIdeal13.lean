import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_851

variable {K : Type*} [Field K] [NumberField K]

noncomputable def aux_sym_184 (c : aux_sym_851 K) (n : ℕ) : ℂ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0

variable (K) in
def aux_sym_62 : aux_sym_851 K where
  toFun _ := 1
  modulus := ⊤
  aux_sym_4017 := ∅
  aux_sym_10837 := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

end aux_sym_851

namespace aux_sym_193

noncomputable def aux_sym_3132 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

noncomputable def aux_sym_7919 (hFE : numberFieldComplexDerivDef) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  (hFE K).choose

variable (hFE : numberFieldComplexDerivDef) (K : Type) [Field K] [NumberField K]

theorem complex_deriv_lem_117 : Differentiable ℂ (aux_sym_7919 hFE K) :=
  (hFE K).choose_spec.1

theorem eq_of_complex_lem_531 (s : ℂ) : aux_sym_7919 hFE K (1 - s) = aux_sym_7919 hFE K s :=
  (hFE K).choose_spec.2.1 s

theorem complex_eq_lem_151 {s : ℂ} (hs : 1 < s.re) : aux_sym_7919 hFE K s = s * (s - 1) *
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s :=
  (hFE K).choose_spec.2.2 s hs

end aux_sym_193

end AuxNs288
