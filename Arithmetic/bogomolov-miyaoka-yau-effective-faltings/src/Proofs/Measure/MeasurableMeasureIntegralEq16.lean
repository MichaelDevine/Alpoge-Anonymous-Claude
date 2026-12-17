import Proofs.Measure.MeasureComplexDeriv7
import Proofs.Measure.MeasurableMeasureIntegralEq26

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs4829
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {n : ℕ}

theorem det_norm_of_complex_lem (A : AuxStruct22 n →L[ℂ] AuxStruct22 n) :
    ENNReal.ofReal |(A.restrictScalars ℝ).det| = ‖A.det‖ₑ ^ 2 := by
  have h : (A.restrictScalars ℝ).det = ‖A.det‖ ^ 2 := by
    have h₁ := LinearMap.det_restrictScalars (R := ℝ) (f := (A : AuxStruct22 n →ₗ[ℂ] AuxStruct22 n))
    rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq] at h₁
    exact h₁
  rw [h, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem measurable_integral_eq_of_ennreal_lem {T : AuxStruct22 n → AuxStruct22 n} {O : Set (AuxStruct22 n)} (hO : IsOpen O) (hT : DifferentiableOn ℂ T O)
    (hi : InjOn T O) (G : AuxStruct22 n → ℝ≥0∞) :
    MeasurableSet (T '' O) ∧ ∫⁻ η in T '' O, G η = ∫⁻ ξ in O, ‖(fderiv ℂ T ξ).det‖ₑ ^ 2 * G (T ξ) := by
  have hd : ∀ ξ ∈ O, HasFDerivWithinAt T ((fderiv ℂ T ξ).restrictScalars ℝ) O ξ := fun ξ hξ =>
    ((hT.differentiableAt (hO.mem_nhds hξ)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hO.measurableSet hd hi, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hO.measurableSet hd hi]
  simp only [det_norm_of_complex_lem]

theorem norm_eq_of_complex_ennreal_lem {X : Type} [TopologicalSpace X] {U V : aux_sym_2191 X n} {J : X → ℂ} (h : U.auxDef_8378 V J)
    {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (hσ : U.auxDef_2664 O σ) (hV : MapsTo σ O V.Ω) (hi : InjOn (V.p ∘ σ) O)
    {G : X → ℝ≥0∞} (hG : ∀ x ∉ σ '' O, G x = 0) : V.aux_sym_127 G = U.aux_sym_127 fun x => ‖J x‖ₑ ^ 2 * G x := by
  have hc : (aux_sym_23 U V).auxDef_2664 O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hV hξ, (hσ.2.2 ξ hξ).2⟩⟩
  have hT : DifferentiableOn ℂ (V.p ∘ σ) O := differentiableOn_pi.2 fun i => aux_lem_23835 h i O σ hc
  obtain ⟨hm, he⟩ := measurable_integral_eq_of_ennreal_lem hσ.1 hT hi fun η => G (σ (Function.invFunOn (V.p ∘ σ) O η))
  have hinv := hi.leftInvOn_invFunOn
  rw [integral_eq_of_measurable_lem_4 (U := V) (σ := fun η => σ (Function.invFunOn (V.p ∘ σ) O η)) hm, he,
    integral_eq_of_measurable_lem_4 hσ.1.measurableSet hσ.2.2]
  · refine setLIntegral_congr_fun hσ.1.measurableSet fun ξ hξ => ?_
    rw [hinv hξ, h.2.2.2.2.2.2 O σ hσ ξ hξ (hV hξ)]
  · intro x _ hx
    rw [hG x hx, mul_zero]
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [hinv hξ]
    exact ⟨hV hξ, rfl⟩
  · intro x _ hx
    refine hG x ?_
    rintro ⟨ξ, hξ, rfl⟩
    exact hx ⟨_, ⟨ξ, hξ, rfl⟩, by simp only; rw [hinv hξ]⟩

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs4829
