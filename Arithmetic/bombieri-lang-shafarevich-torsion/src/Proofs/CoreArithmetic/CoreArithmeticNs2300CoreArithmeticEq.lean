import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs2300CoreArithmeticNs40
import Proofs.ConvexMeasure.KDiffDiffOn

namespace CoreArithmeticNs1462.CoreArithmeticNs2300

open SchemesCurvesNs36 Matrix Complex Filter Topology Polynomial
open PolynomialRingsNs922 (IsPolynomialRingsExistsPred456)
variable {ν ν' ι A A' : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [AddCommGroup A] [AddCommGroup A']
  {π : (ν → ℂ) →+ A} {π' : (ν' → ℂ) →+ A'} {f : (ν → ℂ) → ι → ℂ} {P : ℂ × ℂ} {ψ α : ℂ × ℂ → A}
  {σ : RingAut ℂ}

omit [Fintype ι] in
theorem core_arithmetic_eq_lem_7596 {x y : ι → ℂ} (h : IsPolynomialRingsExistsPred456 x y) : IsPolynomialRingsExistsPred456 y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype ι] in
theorem core_arithmetic_eq_lem_21160 {x y z : ι → ℂ} (h : IsPolynomialRingsExistsPred456 x y) (k : IsPolynomialRingsExistsPred456 y z) : IsPolynomialRingsExistsPred456 x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := k
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [smul_smul]⟩

omit [Fintype ι] in
theorem core_arithmetic_eq_lem_10584 {x y : ι → ℂ} (h : IsPolynomialRingsExistsPred456 x y) (i : ι) : (x i)⁻¹ • x = (y i)⁻¹ • y := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem core_arithmetic_eventually_lem_66 (h : CoreArithmeticNs40 π f) (z₀ : ν → ℂ) : ∃ (i : ι) (G : (ι → ℂ) → ν → ℂ), f z₀ i ≠ 0 ∧
    AnalyticAt ℂ G ((f z₀ i)⁻¹ • f z₀) ∧ ∀ᶠ z in 𝓝 z₀, G ((f z i)⁻¹ • f z) = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne z₀)
  replace hi : f z₀ i ≠ 0 := hi
  have artinGaloisDef_1592 : AnalyticAt ℂ f z₀ :=
    CoreArithmeticNs1168.K.analytic_prop_of_diff_on_diff_lem_2 isOpen_univ h.diff.differentiableOn z₀ trivial
  have polynomial_rings_eq_lem_3548 : AnalyticAt ℂ (fun z => f z i) z₀ := analyticAt_pi_iff.1 artinGaloisDef_1592 i
  obtain ⟨ch, hch⟩ : ∃ ch : (ν → ℂ) → ι → ℂ, ch = fun z => (f z i)⁻¹ • f z := ⟨_, rfl⟩
  have ac : AnalyticAt ℂ ch z₀ := hch ▸ (polynomial_rings_eq_lem_3548.inv hi).smul artinGaloisDef_1592
  have ev : f =ᶠ[𝓝 z₀] fun z => f z i • ch z := by
    filter_upwards [polynomial_rings_eq_lem_3548.continuousAt.eventually_ne hi] with z hz
    rw [hch, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have d := (polynomial_rings_eq_lem_3548.differentiableAt.hasFDerivAt.fun_smul ac.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ev
  have inj : LinearMap.ker (fderiv ℂ ch z₀ : (ν → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    replace ht : fderiv ℂ ch z₀ t = 0 := ht
    refine h.core_arithmetic_eq_lem_19028 z₀ t (fderiv ℂ (fun z => f z i) z₀ t * (f z₀ i)⁻¹) ?_
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ht, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply]
    rw [hch, smul_smul]
  obtain ⟨L₀, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L := LinearMap.toContinuousLinearMap L₀
  have galoisPrimeDef_2 : AnalyticAt ℂ (L ∘ ch) z₀ := (L.analyticAt _).comp ac
  have matrixLinearDef_724 : HasFDerivAt (L ∘ ch) (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν → ℂ) z₀ := by
    refine (L.hasFDerivAt.comp z₀ ac.differentiableAt.hasFDerivAt).congr_fderiv ?_
    ext1 t
    exact LinearMap.congr_fun hL t
  have artinGaloisDef_1328 : ContDiffAt ℂ ⊤ (L ∘ ch) z₀ := galoisPrimeDef_2.contDiffAt
  have n0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨i, artinGaloisDef_1328.localInverse matrixLinearDef_724 n0 ∘ L, hi, ?_, ?_⟩
  · have := (artinGaloisDef_1328.to_localInverse matrixLinearDef_724 n0).analyticAt
    refine AnalyticAt.comp ?_ (L.analyticAt _)
    convert this using 1
    rw [hch]; rfl
  · have := (artinGaloisDef_1328.hasStrictFDerivAt' matrixLinearDef_724 n0).eventually_left_inverse
    subst hch
    exact this

theorem CoreArithmeticNs40.norm_exists_of_closed_lem (h : CoreArithmeticNs40 π f) : IsSubmoduleSubmoduleExistsPred2 π := by
  obtain ⟨i, G, -, -, e⟩ := core_arithmetic_eventually_lem_66 h 0
  refine eventually_nhdsWithin_iff.2 (e.mono fun z hz z0 p => z0 ?_)
  rw [core_arithmetic_eq_lem_10584 ((h.inj z 0).2 (by rw [p, map_zero])) i, e.self_of_nhds] at hz
  exact hz.symm

end CoreArithmeticNs1462.CoreArithmeticNs2300
