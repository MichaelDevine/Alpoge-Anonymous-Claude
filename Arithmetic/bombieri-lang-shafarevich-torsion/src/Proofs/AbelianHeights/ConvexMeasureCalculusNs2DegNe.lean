import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.ArtinGalois.ConvexMeasureCalculusNs2SubmoduleMem6
set_option autoImplicit false

namespace CanonicalHeights.P.ConvexMeasureCalculusNs2
open NumberField Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Neron

theorem deg_ne_lem {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} {m : AbelianHeightsNs168 L K g} {𝔞 : Set L'} {H H' : ℝ}
    (h : H ≤ H') : IsSchemesCurvesPropPred32 m 𝔞 H → IsSchemesCurvesPropPred32 m 𝔞 H' := fun ⟨I, a, b, c⟩ => ⟨I, a, b, c.trans h⟩

theorem matrix_linear_eq_lem_13264 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {m : AbelianHeightsNs168 L K g} {H H' : ℝ}
    (h : H ≤ H') : IsAbelianHeightsEqPred10 m H → IsAbelianHeightsEqPred10 m H' := fun ⟨L₁, i, j, a, k⟩ => ⟨L₁, i, j, a, fun L' K' _ _ _ _ _ b hb => deg_ne_lem h (k L' K' b hb)⟩

theorem prime_spectrum_ideal_norm_ideal_le_lem_36 (lb : IsFinrankLePred60) (matrixLinearDef_1370 : CoreArithmeticNs2408.IsArtinGaloisIffPred58) (complexAnalyticDef_134 : SchemesCurvesNs198) : IsPrimeSpectrumIdealNormIdealLePred8 := by
  intro K _ A H H'
  have main : ∀ {H H' : ℝ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))), 1 ≤ H → (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
      (∀ ω : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, ω.Regular2 → IsAbelianHeightsEqPred10 ω H') → Below A H := fun S h1 h2 h3 h4 h5 =>
    ⟨h1, ⟨S, h2, h3⟩, fun ω hω => ⟨matrix_linear_eq_lem_13264 h4 (h5 ω hω), lb _ _ _ ω _ (fun x hx => by
      obtain ⟨L, _, _, _, y, hy⟩ := ArtinGaloisStruct202 hx
      obtain ⟨A', ψ, c⟩ := complexAnalyticDef_134 K L (algebraMap K L) A
      exact submodule_mem_lem_6 ψ hx hy c.1 c.2.1) hω (matrix_linear_eq_lem_13264 h4 (h5 ω hω)), fun 𝒩 h => (matrixLinearDef_1370 K A ω 𝒩 hω h _).2 (matrix_linear_eq_lem_13264 h4 (h5 ω hω))⟩⟩
  exact ⟨fun h ⟨h1, ⟨S, h2, h3⟩, h5⟩ => main S (h1.trans h) h2 (h3.trans h) h fun ω hω => (h5 ω hω).1, main⟩

end CanonicalHeights.P.ConvexMeasureCalculusNs2
