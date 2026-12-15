module
public import Proofs.SchemesCurves.AbelianHeightsDiffOnDiff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry Filter Topology Module

private theorem schemes_curves_exists_of_deriv_lem {g : ℕ} {ι : Type*}
    (f : ι → (Fin g → ℂ) → ℂ) (z₀ : Fin g → ℂ)
    (hstrict : ∀ s, HasStrictFDerivAt (f s) (fderiv ℂ (f s) z₀) z₀)
    (hsep : ∀ v : Fin g → ℂ, v ≠ 0 → ∃ s, fderiv ℂ (f s) z₀ v ≠ 0) :
    ∃ (s : Fin g → ι) (L : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)),
      HasStrictFDerivAt (fun z i => f (s i) z) (L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) z₀ := by
  let D : ι → Dual ℂ (Fin g → ℂ) := fun s => (fderiv ℂ (f s) z₀ : (Fin g → ℂ) →ₗ[ℂ] ℂ)
  have h_mem_hyp_2074 : Submodule.span ℂ (Set.range D) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun z hz => by
      obtain ⟨s, hs⟩ := hsep z hz
      exact ⟨D s, ⟨s, rfl⟩, hs⟩
  obtain ⟨b, h_le_hyp_6578, h_eq_hyp_8328, h_eq_hyp_1432⟩ := exists_linearIndependent ℂ (Set.range D)
  let B : Basis b ℂ (Dual ℂ (Fin g → ℂ)) :=
    Basis.mk h_eq_hyp_1432 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, h_eq_hyp_8328, h_mem_hyp_2074])
  let e : Fin g ≃ b := ((Pi.basisFun ℂ (Fin g)).dualBasis).indexEquiv B
  have hex : ∀ i, ∃ s, D s = (e i : Dual ℂ (Fin g → ℂ)) := fun i => h_le_hyp_6578 (e i).2
  choose s hs using hex
  let h_eq_hyp_3676 : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) := LinearMap.pi fun i => D (s i)
  have hinj : Function.Injective h_eq_hyp_3676 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hb : ∀ φ ∈ b, φ z = 0 := by
      intro φ hφ
      obtain ⟨i, hi⟩ := e.surjective ⟨φ, hφ⟩
      have := congrFun hz i
      simp only [h_eq_hyp_3676, LinearMap.pi_apply, Pi.zero_apply, hs] at this
      rw [hi] at this
      exact this
    have core_arithmetic_eq_lem_7230 : ∀ φ : Dual ℂ (Fin g → ℂ), φ z = 0 := by
      intro φ
      have hle : Submodule.span ℂ b ≤ LinearMap.ker (Dual.eval ℂ (Fin g → ℂ) z) :=
        Submodule.span_le.2 fun φ hφ => by simpa using hb φ hφ
      rw [h_eq_hyp_8328, h_mem_hyp_2074] at hle
      simpa using hle (Submodule.mem_top (x := φ))
    exact (Submodule.mem_bot ℂ).2 ((forall_dual_apply_eq_zero_iff ℂ z).1 core_arithmetic_eq_lem_7230)
  refine ⟨s, (LinearEquiv.ofInjectiveEndo h_eq_hyp_3676 hinj).toContinuousLinearEquiv, ?_⟩
  rw [hasStrictFDerivAt_pi']
  intro i
  convert hstrict (s i) using 1
  ext x
  simp [h_eq_hyp_3676, D]

theorem schemes_curves_eq_lem_2088 : IsSchemesCurvesEqPred336 := by
  intro hA hB F _ A σ U t u N M hM hu hN W hW h_analytic_hyp_30 z₀ hz
  let G : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hG : ∀ z, G z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [G, Matrix.toLin'_apply, Matrix.mulVec_smul]
  refine schemes_curves_exists_of_deriv_lem _ z₀ (fun s => ?_)
    (hB F A σ U t u N M hM hu hN W hW h_analytic_hyp_30 z₀ hz)
  obtain ⟨hO, hd⟩ := hu.coreArithmeticDef_1122 W s
  have hcomp : (fun z => AbelianVariety.sectionValue (Additive.toMul (A.matrixDef_676 u N M z)).left W s)
      = (fun w => AbelianVariety.sectionValue (Additive.toMul (u w)).left W s) ∘ G := by
    funext z
    simp only [Function.comp_apply, hG, AbelianVariety.matrixDef_676]
  have hz₀ : z₀ ∈ G ⁻¹' {w | ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ W} := by
    have := hz.self_of_nhds
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hG, AbelianVariety.matrixDef_676] using this
  rw [hcomp]
  exact hA _ _ _ z₀ (hO.preimage G.continuous) hz₀
    (hd.comp G.differentiableOn fun z hz => hz)

end Arithmetic2.AbelianHeights
